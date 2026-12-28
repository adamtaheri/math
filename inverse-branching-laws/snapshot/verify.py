"""Rebuild the Inverse20 proof closure, inspect endpoints, then replay in Lean's kernel.

Run after obtaining the pinned Mathlib cache, with
    lake env python3 -X utf8 verify.py
The temporary output directory is removed at the end of the run.
"""
import argparse
import concurrent.futures as futures
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_sources():
    expected = {}
    for line in Path("SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sha, name = line.split("  ", 1)
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts, "Invalid file path")
        require(path not in expected and digest(path) == sha, f"Check the digest of {name}")
        expected[path] = sha
    files = {p for p in Path(".").rglob("*.lean") if p.parts[0] != ".lake"}
    require(files == {p for p in expected if p.suffix == ".lean"}, "Unexpected Lean source set")
    helpers = {Path("audit/Replay.lean"), Path("audit/Statements.lean")}
    require(helpers <= files, "Missing audit drivers")
    print(f"Verified {len(expected)} source and configuration digests.", flush=True)
    return {".".join(p.with_suffix("").parts): p for p in files - helpers}


def proof_graph(sources):
    """Require a single connected library rooted at Inverse20."""
    deps = {}
    order = []
    active = set()

    def visit(name):
        if name in order:
            return
        require(name in sources, f"Missing project module {name}")
        require(name not in active, f"Import cycle at {name}")
        active.add(name)
        text = sources[name].read_text(encoding="utf-8")
        flags = re.findall(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_cmd|implemented_by|extern)\b", text)
        require(not flags, f"Flagged tokens in {name}: {flags}")
        deps[name] = set()
        for child in re.findall(r"^import\s+([.\w]+)", text, re.M):
            if child.split(".")[0] != "Mathlib":
                visit(child)
                deps[name].add(child)
        active.remove(name)
        order.append(name)

    visit("Inverse20")
    require(set(order) == set(sources), "The source directory contains unconnected project files")
    print(f"Verified the import graph of {len(order)} proof modules.", flush=True)
    return order, deps


def build(sources, order, deps, out, jobs):
    def compile_module(name):
        src = sources[name]
        target = out / src.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", str(target), str(src)], check=True)

    waiting = list(order)
    built = set()
    running = {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while waiting or running:
            for name in waiting.copy():
                if len(running) == jobs:
                    break
                if deps[name] <= built:
                    running[pool.submit(compile_module, name)] = name
                    waiting.remove(name)
            require(running, "Cannot resolve dependencies")
            for future in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                future.result()
                name = running.pop(future)
                print("Compiled", name, flush=True)
                built.add(name)


def main():
    import tempfile
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean processes, use 1 on small machines")
    args = parser.parse_args()
    require(args.jobs > 0, "Use at least one process")
    require(os.environ.get("LEAN_PATH"), "Run this script via lake env")
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("797c613eb9b6d4ec95db23e3e00af9ac6657f24b" in version, "Use the pinned Lean 4.24.0 release")
    print("Lean 4.24.0, Mathlib v4.24.0", flush=True)
    sources = validate_sources()
    order, deps = proof_graph(sources)
    Path(".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="verify-", dir=".lake") as work:
        out = Path(work).resolve()
        paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        paths = [p for p in paths if p not in {ROOT, ROOT/".lake/build/lib/lean"}]
        os.environ["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *paths])
        os.environ.setdefault("LEAN_NUM_THREADS", "2")
        build(sources, order, deps, out, args.jobs)
        print("Definitions, theorem statements and individual axiom checks", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "audit/Statements.lean"], check=True)
        print("Independent replay in a fresh Mathlib environment", flush=True)
        subprocess.run(["lean", "--run", "audit/Replay.lean", *order], check=True)
    print("Verification passed.", flush=True)


if __name__ == "__main__":
    main()
