#!/usr/bin/env python3
"""Readable replay of the uncompressed trees from Section 6, Python 3.9+.

No imports from the search, packing program or proof assistant. This program
is optional. All the certificates also have formal proofs in Lean.
"""
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def replay(case, data):
    seed, special, rooted = {
        "A": ([0, 1, 2, 3, 4, 5], 0, 6),
        "B": ([0, 1, 2, 3, 4], 4, 5),
        "C": ([5, 0, 1, 2, 3, 4], 5, 5),
        "D": ([0, 1], 1, 4),
    }[case]
    colors = [4, 0, 1, 2, 3] if case == "C" else list(range(len(seed) - 1))
    adj = [{} for _ in seed]
    for x, y, c in zip(seed, seed[1:], colors):
        adj[x][y] = adj[y][x] = c

    cursor = nodes = leaves = depth = 0

    def read():
        nonlocal cursor
        require(cursor < len(data), "truncated input")
        v = data[cursor] - ord("A")
        cursor += 1
        require(v >= 0, "invalid digit")
        return v

    def sequence():
        return [read() for _ in range(read())]

    def visit(k, level):
        nonlocal nodes, leaves, depth
        count = read()
        n = len(adj)
        if count == 0:
            path = sequence()
            require(len(path) == 7 or (len(path) == rooted + 1 and path[0] == 0),
                    "wrong path length or root")
            require(len(set(path)) == len(path) and max(path) < n, "invalid vertices")
            used = {adj[x][y] for x, y in zip(path, path[1:])}
            require(len(used) == len(path) - 1, "repeated path color")
            leaves += 1
            return

        nodes += 1
        depth = max(depth, level)
        rows = {}
        too_small = False
        total = 0
        for _ in range(count):
            x = read()
            ys = sequence()
            cs = sequence()
            require(x < n and x not in rows, "invalid or repeated row vertex")
            require(all(y < n for y in ys) and all(c < k for c in cs), "unknown label")
            require(set(adj[x]) <= set(ys), "uncovered existing neighbor")
            cost = len(ys) + len(cs)
            need = 7 if x == 0 else 6 if x == special else 4
            too_small |= cost < need
            total += cost
            rows[x] = (set(ys), set(cs))

        inside = sum(x < y and y in rows for x in rows for y in adj[x])
        require(too_small or total <= 3*count + inside, "insufficient cover inequality")
        # One new label of each kind suffices for a single additional edge.
        for x, (targets, palette) in rows.items():
            for y in range(n + 1):
                if y == x or y in targets:
                    continue
                if y == n:
                    adj.append({})
                for c in range(k + 1):
                    if c in palette or c in adj[x].values() or c in adj[y].values():
                        continue
                    adj[x][y] = adj[y][x] = c
                    visit(max(k, c + 1), level + 1)
                    del adj[x][y], adj[y][x]
                if y == n:
                    adj.pop()

    visit(len(colors), 0)
    require(cursor == len(data), "trailing bytes")
    return f"{case}  nodes={nodes}  forbidden={leaves}  depth={depth} bytes={cursor}"


if __name__ == "__main__":
    for case in "ABCD":
        filename = Path(__file__).with_name(f"compact-final{case}.txt")
        print(replay(case, filename.read_bytes()))
