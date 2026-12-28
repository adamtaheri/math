#!/usr/bin/env python3
"""Regenerate the Lean certificate modules using Python 3.9 or later.

Usage from the project directory:
  python3 SpeedGenerate.py
  python3 SpeedGenerate.py --check

No Python computation is trusted by the proof. Each generated part is checked
using Lean's kernel. References to earlier parts are discharged in SpeedChecked.
The exact split depends only on the constants below and the four input files.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path

PART_LIMIT = 500
MODULE_LIMIT = 8500
CONFIG = {"A": "⟨6,0⟩", "B": "⟨5,4⟩", "C": "⟨5,5⟩", "D": "⟨4,1⟩"}
SEED = {"A": "path5", "B": "path4", "C": "pathC", "D": "spoke"}

# Every part has a standalone proof of its successful evaluation. A part
# contains at most a few hundred steps, keeping reduction memory bounded.
HEADER = """
namespace Rainbow6.Charge.Cert.Speed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

"""
VARIABLES = """variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}

"""
FOOTER = "end Rainbow6.Charge.Cert.Speed\n"


@dataclass
class Node:
    state: tuple
    body: bytes
    children: list
    weight: int
    depth: int


@dataclass
class Part:
    state: tuple
    depth: int
    weight: int
    payload: bytes
    refs: list


def require(condition, message):
    if not condition:
        raise ValueError(message)


def split(seed, directory):
    path = directory / f"compact-final{seed}.txt"
    data = path.read_bytes()
    require(all(65 <= x <= 90 for x in data), f"Non-alphabetic input in {path}")
    source = iter(x - 65 for x in data)
    k = {"A": 5, "B": 4, "C": 5, "D": 1}[seed]
    edges = {}
    initial = ()
    for i in range(k):
        extra = seed == "C" and i == 4
        x, y = (5, 0) if extra else (i, i + 1)
        edges[x, y] = edges[y, x] = i
        entry = ((x, y, i),)
        initial = entry + initial if extra else initial + entry

    roots = []

    def parse(n, k, es):
        count = next(source)
        if count == 0:
            # Vertices and colors alternate in one word, low nibble first.
            size = next(source)
            xs = [next(source) for _ in range(size)]
            require(5 <= size <= 7 and max(xs) < 16, "Invalid witness path")
            word = xs[0]
            for j, (x, y) in enumerate(zip(xs, xs[1:])):
                color = edges[x, y]
                require(color < 16, "Witness color does not fit four bits")
                word |= (color << (4 + 8*j)) | (y << (8 + 8*j))
            return Node((), bytes([127 + size]) + word.to_bytes(7, "little"), [], 1, 1)

        header = [count]
        rows = []
        for _ in range(count):
            x = next(source)
            ys = [next(source) for _ in range(next(source))]
            cs = [next(source) for _ in range(next(source))]
            header.extend([x, len(ys), *ys, len(cs), *cs])
            rows.append((x, ys, cs))
        children = []
        # Reconstruct the same branch order used by the verifier.
        for x, ys, cs in rows:
            for y in range(n + 1):
                if x == y or y in ys:
                    continue
                for z in range(k + 1):
                    if z in cs:
                        continue
                    if any(a == z and i in (x, y) for (i, _), a in edges.items()):
                        continue
                    require((x, y) not in edges, "Duplicate edge")
                    edges[x, y] = edges[y, x] = z
                    step = parse(max(n, y + 1), max(k, z + 1), ((x, y, z),) + es)
                    children.append(step)
                    del edges[x, y], edges[y, x]

        # Prefer cutting off large subtrees. A reference has unit weight,
        # a path has unit weight and a cover row is assigned weight eight.
        weight = 8*count + sum(ch.weight for ch in children)
        while weight > PART_LIMIT:
            pos = max(range(len(children)), key=lambda i: children[i].weight, default=-1)
            if pos < 0 or children[pos].weight <= 1:
                break
            child = children[pos]
            weight -= child.weight - 1
            # Keep a wrapper so future partitions see its small cost.
            children[pos] = Node((), b"", [len(roots)], 1, 1)
            roots.append(child)

        depth = 1 + max((ch.depth for ch in children), default=0)
        return Node((n, k, es), bytes(header), children, weight, depth)

    try:
        roots.append(parse(k + 1, k, initial))
    except StopIteration as exc:
        raise ValueError(f"Truncated certificate {path}") from exc
    require(next(source, None) is None, f"Trailing data in {path}")

    def emit(nd, refs):
        if not nd.body:
            refs.append(nd.children[0])
            return bytes([0, len(refs) - 1])
        return nd.body + b"".join(emit(child, refs) for child in nd.children)

    result = []
    for nd in roots:
        refs = []
        payload = emit(nd, refs)
        result.append(Part(nd.state, nd.depth, nd.weight, payload, refs))
    return result


def state_literal(state):
    n, k, es = state
    triples = ",".join(f"({i},{j},{r})" for i, j, r in es)
    return f"⟨{n},{k},[{triples}]⟩"


def raw(seed, parts, i):
    part = parts[i]
    root = state_literal(part.state)
    refs = ",\n    ".join(state_literal(parts[h].state) for h in part.refs)
    encoded = part.payload[::-1].hex()
    return f"""def data{seed}{i} : Nat := 0x{encoded}
theorem part{seed}{i} : check {CONFIG[seed]} [{refs}] data{seed}{i} {part.depth}
    {root} 0 = some {len(part.payload)} := by decide +kernel

"""


def glue(seed, parts, i):
    root = state_literal(parts[i].state)
    name = f"private theorem done{seed}{i}"
    if i == len(parts) - 1:
        root = SEED[seed]
        name = f"theorem unseen{seed}"
    proof = "Speed.empty"
    for h in reversed(parts[i].refs):
        require(h < i, "Non-decreasing subtree reference")
        proof = f"(Speed.next (done{seed}{h} H) {proof})"
    return f"""{name} (H : Minimal G col) : Unseen G col {CONFIG[seed]} {root} :=
  check_sound H part{seed}{i} {proof}

"""


def generate(directory):
    imports = ["import Speed\n"]
    assembly = []
    blocks, weight = [], 0
    result = {}

    def flush():
        if blocks:
            name = f"SpeedProof{len(result):02d}"
            imports.append(f"import {name}\n")
            result[name + ".lean"] = "import SpeedCore\n" + HEADER + "".join(blocks) + FOOTER
            blocks.clear()

    for seed in "ABCD":
        parts = split(seed, directory)
        print(f"{seed}: {len(parts)} parts")
        for i, part in enumerate(parts):
            if weight + part.weight > MODULE_LIMIT:
                flush()
                weight = 0
            blocks.append(raw(seed, parts, i))
            weight += part.weight
            assembly.append(glue(seed, parts, i))
        assembly.append(f"#print axioms unseen{seed}\n\n")
    flush()
    result["SpeedChecked.lean"] = "".join(imports) + HEADER + VARIABLES + "".join(assembly) + FOOTER
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare existing sources without writing")
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    modules = generate(args.directory)
    for name, code in modules.items():
        dst = args.directory / name
        body = code.encode("utf-8")
        if args.check:
            require(dst.read_bytes() == body, f"Generated source differs: {name}")
        else:
            dst.write_bytes(body)
    print(f"{len(modules)} modules " + ("matched" if args.check else "generated"))


if __name__ == "__main__":
    main()
