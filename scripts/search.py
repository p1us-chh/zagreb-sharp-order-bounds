"""Exact edge-table bounds for connected Zagreb counterexamples of degrees 2..5.

Run with Python 3.10+; only the standard library is used.
"""

import argparse
import hashlib
import json
from itertools import combinations_with_replacement
from pathlib import Path

DEGREES = (2, 3, 4, 5)
CELLS = tuple(combinations_with_replacement(range(4), 2))
CELL_ID = {pair: index for index, pair in enumerate(CELLS)}


def least_pair_cost(stubs):
    """Exact minimum cost over unrestricted pairings of this multiset of stubs."""
    counts = list(stubs)
    low, high = 0, 3
    total = 0
    while low <= high:
        if counts[low] == 0:
            low += 1
        elif counts[high] == 0:
            high -= 1
        elif low == high:
            return total + counts[low] // 2 * DEGREES[low] ** 2
        else:
            pairs = min(counts[low], counts[high])
            total += pairs * DEGREES[low] * DEGREES[high]
            counts[low] -= pairs
            counts[high] -= pairs
    return total


def populations(n):
    for n2 in range(1, n):
        for n3 in range(n - n2):
            for n4 in range(n - n2 - n3):
                n5 = n - n2 - n3 - n4
                if (n3 + n5) % 2 == 0:
                    yield (n2, n3, n4, n5)


def strict_tables(pop, stubs, ceiling):
    """List all simple-capacity tables with M2 <= ceiling and the given row sums."""
    capacity = [
        pop[i] * (pop[i] - 1) // 2 if i == j else pop[i] * pop[j] for i, j in CELLS
    ]
    table = [0] * len(CELLS)
    remaining = list(stubs)

    def visit(first_partner, cost):
        if cost + least_pair_cost(remaining) > ceiling:
            return
        i = next((i for i in range(4) if remaining[i]), None)
        if i is None:
            yield tuple(table)
            return
        # Canonical order: least degree first, its partners in increasing order.
        for j in range(max(i, first_partner), 4):
            cell = CELL_ID[i, j]
            if remaining[j] <= int(i == j) or table[cell] == capacity[cell]:
                continue
            remaining[i] -= 1
            remaining[j] -= 1
            table[cell] += 1
            yield from visit(j if remaining[i] else 0, cost + DEGREES[i] * DEGREES[j])
            table[cell] -= 1
            remaining[j] += 1
            remaining[i] += 1

    yield from visit(0, 0)


def support_level(sizes, edges):
    """Necessary quotient conditions for connectivity, no bridges and no cut vertex."""
    active = {i for i, size in enumerate(sizes) if size}
    neighbors = {i: set() for i in active}
    for i, j, count in edges:
        if count and i != j:
            neighbors[i].add(j)
            neighbors[j].add(i)

    def joins(nodes, omit=None):
        if not nodes:
            return True
        seen = {min(nodes)}
        stack = list(seen)
        while stack:
            i = stack.pop()
            for j in neighbors[i] & (nodes - seen):
                if omit != (min(i, j), max(i, j)):
                    seen.add(j)
                    stack.append(j)
        return seen == nodes

    if not joins(active):
        return 0
    if any(
        c == 1 and i != j and not joins(active, (min(i, j), max(i, j)))
        for i, j, c in edges
    ):
        return 1
    if any(sizes[i] == 1 and not joins(active - {i}) for i in active):
        return 2
    return 3


def bipartitions(pop, table):
    """Enumerate oriented table lifts on eight degree/color classes.

    A[i][j] counts i-on-the-left to j-on-the-right edges (indices 0..3).
    Both color orientations are included.
    """
    arcs = [[0] * 4 for _ in range(4)]
    off_diagonal = []
    for (i, j), count in zip(CELLS, table):
        if i == j:
            arcs[i][i] = count
        elif count:
            off_diagonal.append((i, j, count))

    def orient(index):
        if index != len(off_diagonal):
            i, j, count = off_diagonal[index]
            for forward in range(count + 1):
                arcs[i][j] = forward
                arcs[j][i] = count - forward
                yield from orient(index + 1)
            return
        left_stubs = [sum(row) for row in arcs]
        if any(s % d for s, d in zip(left_stubs, DEGREES)):
            return
        left = tuple(s // d for s, d in zip(left_stubs, DEGREES))
        right = tuple(p - a for p, a in zip(pop, left))
        pairs = [(i, j) for i in range(4) for j in range(4) if arcs[i][j]]
        if any(arcs[i][j] > left[i] * right[j] for i, j in pairs):
            return
        level = support_level(left + right, [(i, j + 4, arcs[i][j]) for i, j in pairs])
        if level:
            yield level

    yield from orient(0)


CLASSES = (
    "strict",
    "connected",
    "bridgeless",
    "biconnected",
    "bipartite",
    "bipartite_bridgeless",
    "bipartite_biconnected",
)


def search(limit):
    orders, first = [], {}
    for n in range(6, limit + 1):
        tables = {name: [] for name in CLASSES}
        for pop in populations(n):
            stubs = tuple(d * p for d, p in zip(DEGREES, pop))
            m = sum(stubs) // 2
            m1 = sum(d * s for d, s in zip(DEGREES, stubs))
            ceiling = (m * m1 - 1) // n
            if least_pair_cost(stubs) > ceiling:
                continue
            for table in strict_tables(pop, stubs, ceiling):
                tables["strict"].append(table)
                general = support_level(
                    pop, [(i, j, c) for (i, j), c in zip(CELLS, table) if c]
                )
                if general:
                    for key in CLASSES[1 : 1 + general]:
                        tables[key].append(table)
                    color = max(bipartitions(pop, table), default=0)
                    for key in CLASSES[4 : 4 + color]:
                        tables[key].append(table)
        row = {"n": n, "counts": {}, "sha256": {}}
        for key, items in tables.items():
            items.sort()
            row["counts"][key] = len(items)
            packed = json.dumps(items, separators=(",", ":")).encode("ascii")
            row["sha256"][key] = hashlib.sha256(packed).hexdigest()
            if items and key not in first:
                first[key] = {"n": n, "tables": items}
        row["tables"] = tables
        orders.append(row)
    return {
        "cell_order": [(DEGREES[i], DEGREES[j]) for i, j in CELLS],
        "orders": orders,
        "first": first,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=115)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = search(args.limit)
    print(json.dumps(result["first"]))
    if args.out:
        args.out.write_bytes((json.dumps(result, indent=2) + "\n").encode("ascii"))
