#!/usr/bin/env python3
"""Independent decoder for the frozen order-nine numerical input.

Run with Python 3.10+ from the directory containing cache.bin and cost.bin,
or give that directory as the single argument. No production headers or
third-party Python modules are used. This checks the packed operator and
range assumptions, not the generation of the graph or exhaustive search.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from mmap import ACCESS_READ, mmap
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
assert sys.byteorder == "little" and len(sys.argv) <= 2
base = Path(sys.argv[1] if len(sys.argv) == 2 else ".")
stride, cap = 88, 72


def check_hash(blob, name, expected):
    # Digests from the G9-79 Dependencies.md, not inferred from this run.
    digest = sha256(blob).hexdigest()
    print(name, digest, flush=True)
    assert digest == expected


@cache
def masks(sizes):
    """All group unions except the unions of eight people."""
    assert 1 <= len(sizes) <= 8 and sum(sizes) == 9 and min(sizes) > 0
    return tuple(d for d in range(1 << len(sizes))
                 if sum(v for i, v in enumerate(sizes) if (d >> i) & 1) != 8)


def old_union(incidences, new_union):
    # An old group is wholly inside iff all of its destinations are.
    return sum(1 << i for i, d in enumerate(incidences) if d & new_union == d)


def check_graph(blob):
    def uint():
        b = blob.read(4)
        assert len(b) == 4
        return int.from_bytes(b, "little")

    def vec(fmt="B"):
        n = uint()
        start = blob.tell()
        size = {"B": 1, "i": 4, "H": 2}[fmt]
        blob.seek(n * size, 1)
        assert blob.tell() <= len(blob)
        return memoryview(blob)[start:blob.tell()].cast(fmt)

    n, k = uint(), uint()
    assert (n, k) == (87455, 66833)
    proper = full = n_arcs = 0
    for _ in range(n):
        first, cost = uint(), uint()
        part = tuple(vec("i"))
        assert tuple(sorted(part)) == part and all(part)
        assert cost == sum(-v for v in part if v < 0) > 0
        raw_masks = tuple(vec("i"))
        assert raw_masks == masks(tuple(map(abs, part))) and len(raw_masks) <= 255
        sizes, costs = vec("i"), vec()
        assert len(sizes) == len(costs) == 1 << len(part)
        limits = vec("i")
        n_arcs_here = uint()
        blob.seek(8 * n_arcs_here, 1)
        n_arcs += n_arcs_here
        values = vec("H")
        off4, off8 = uint(), uint()
        assert 0 <= off4 <= off8 <= n_arcs_here
        if first == 9999:
            assert not values and not limits and not n_arcs_here
            continue
        z = len(raw_masks)
        assert 0 <= first <= cap and len(limits) == z
        assert len(values) == stride * (z + 1)
        # Only budgets 0..72 enter the search. Ignore the padding lanes.
        for row in range(1, z):
            v = max(values[row * stride:row * stride + cap + 1])
            assert v <= limits[row - 1] <= 85
            proper = max(proper, v)
        full = max(full, max(values[z * stride:z * stride + cap + 1]))
    print("nodes", n, "edges", n_arcs, "max_proper", proper, "max_full", full)
    assert n_arcs == 58694139 and proper <= 85 and full <= 508

    ids = set()
    frequencies = Counter()
    n_rows = n_terms = row_max = 0
    for _ in range(k):
        j = uint()
        assert j < k and j not in ids
        ids.add(j)
        old, new, incid = bytes(vec()).split(b"\0")
        op = vec()
        assert len(old) == len(incid)
        assert all(0 < v < 1 << len(new) for v in incid)
        signed = tuple(v - 10 for v in new)
        assert tuple(sorted(signed)) == signed and all(signed)
        r = sum(v < 0 for v in signed)
        assert 1 <= r <= 4 and all(v <= -2 for v in signed[:r])
        # Every idle group has exactly one source, and no old group splits
        # into two idle groups. This is needed by the wire-order argument.
        for a in range(r, len(new)):
            assert sum((v >> a) & 1 for v in incid) == 1
        assert all((v >> r).bit_count() <= 1 for v in incid)
        src = masks(old)
        dst = masks(tuple(map(abs, signed)))
        idx = {x: i + 1 for i, x in enumerate(src)}
        offset = 0
        for d in dst:
            marked = d & ((1 << r) - 1)
            w = op[offset]
            assert w == 1 << marked.bit_count()
            # Enumerate omissions of disjoint marked gates from the queried
            # output union. Internal row order may reflect an earlier sorting.
            omitted, want = marked, []
            for i in range(1, w + 1):
                want.append(idx[old_union(incid, d ^ omitted)])
                assert (op[offset + i] == len(src)) == (d == dst[-1] and i == w)
                omitted = (omitted - 1) & marked
            assert sorted(want) == sorted(op[offset + 1:offset + w + 1])
            offset += w + 1
            n_rows += 1
            n_terms += w
            row_max = max(row_max, w)
        assert offset == len(op)
        frequencies[r] += 1
    assert blob.tell() == len(blob) and row_max <= 16
    print("operators", len(ids), "by_marked_count", sorted(frequencies.items()))
    print("rows", n_rows, "terms", n_terms, "max_row_length", row_max)
    return n


with (base / "cache.bin").open("rb") as fh, mmap(fh.fileno(), 0, access=ACCESS_READ) as data:
    check_hash(data, "cache.bin", "d546d49f6fad063add3cca5e91f646cbace0cf328884b9abab8499a562636a88")
    n_nodes = check_graph(data)

gains = (base / "cost.bin").read_bytes()
check_hash(gains, "cost.bin", "63f381e506e29b8374c47c3c58e4555a7cef2b764e17fca4a7f2cbdcf59e3eed")
assert len(gains) == n_nodes * stride * 2
max_gain = max(memoryview(gains).cast("H"))
assert max_gain <= 36 * 15 * 85 < 65536
print("max_stored_gain", max_gain)
print("PASS for the decoded transfer and range assumptions only")
