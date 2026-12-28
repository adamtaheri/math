"""Run from package root with 'lake env python3 audit/verify.py' after installing Mathlib's cache.
No local .olean file from another run is reused. All proof files below the
RealBound and Transmission library roots are required. No network operations.
"""
from pathlib import Path
from hashlib import sha256
import os, sys, re, json, tempfile, subprocess

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    res = subprocess.run(cmd, stdout=subprocess.PIPE if capture else None, text=True, check=True)
    if capture:
        print(res.stdout, end="", flush=True)
    return res.stdout

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

print("A1 independent build and kernel replay")
require(Path("lean-toolchain").read_text().strip()=="leanprover/lean4:v4.24.0", "toolchain pin differs")
require("797c613eb9b6d4ec95db23e3e00af9ac6657f24b" in run("lean", "--version", capture=True), "wrong compiler")
deps = json.loads(Path("lake-manifest.json").read_text())["packages"]
require(any(d["name"]=="mathlib" and d["rev"]=="f897ebcf72cd16f89ab4577d0c826cd14afaafc7" for d in deps), "Mathlib pin differs")
for d in deps:
    print(f"Dependency {d['name']} {d['rev']}")
files = []
for lib in ("RealBound", "Transmission"):
    files += [Path(lib+".lean")] + sorted(Path(lib).rglob("*.lean"))
mods = {".".join(p.with_suffix("").parts):p for p in files}
expected = [Path(p) for p in ("lake-manifest.json", "lean-toolchain", "lakefile.toml", "audit/verify.py", "audit/IndependentReplay.lean")] + files
for p in expected:
    print(digest(p), " ", p)
od = []
visiting = set()
def visit(m):
    if m in od or m=="Mathlib":
        return
    require(m in mods, "unexpected source dependency " + m)
    require(m not in visiting, "cyclic imports at " + m)
    visiting.add(m)
    s = mods[m].read_text(encoding="utf-8")
    flags = re.findall(r"(?<!\w)(sorry|admit|axiom|unsafe|partial|native_decide|run_cmd|implemented_by|extern)(?!\w)", s)
    require(not flags, f"review flagged text {flags} in {mods[m]}")
    for dep in re.findall(r"^import\s+([.\w]+)", s, re.M):
        visit(dep)
    od.append(m)
    visiting.remove(m)
for m in mods:
    visit(m)
print("Proof sources", len(od), flush=True)
with tempfile.TemporaryDirectory(prefix="verify-", dir=".lake") as folder:
    out = Path(folder).resolve()
    old = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    old = [p for p in old if p != ROOT and p != ROOT/".lake/build/lib/lean"]
    os.environ["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *old])
    for m in od:
        p = mods[m]
        obj = out / p.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-DwarningAsError=true", "-o", str(obj.relative_to(ROOT)), str(p))
    names = ["Model.maps_simplex","Model.fixed_iff","realize","exact_counts","counterexample20","every_dimension","amplified"]
    check = out/"Endpoints.lean"
    extra = sys.argv[1:]
    for t in extra:
        require(re.fullmatch(r"[.\w'«»]+",t), "invalid theorem name")
    check.write_text("".join(f"import {m}\n" for m in od)
        + "".join(f"#check {t}\n#print axioms {t}\n" for t in ["Transmission."+n for n in names] + extra), encoding="utf-8")
    run("lean", "-DwarningAsError=true", str(check.relative_to(ROOT)))
    run("lean", "--run", "audit/IndependentReplay.lean", *od)
print("Verification passed.", flush=True)
