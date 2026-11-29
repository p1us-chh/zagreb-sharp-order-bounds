"""Exact edge-table bounds for connected Zagreb counterexamples of degrees 2..5.

Run with Python 3.10+; only the standard library is used.
"""

import argparse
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
        pop[i] * (pop[i] - 1) // 2 if i == j else pop[i] * pop[j]
        for i, j in CELLS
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


def connected_support(sizes, occupied_pairs):
    """Every cut of the occupied classes must have at least one crossing edge."""
    active = {i for i, size in enumerate(sizes) if size}
    neighbors = [set() for _ in sizes]
    for i, j in occupied_pairs:
        neighbors[i].add(j)
        neighbors[j].add(i)
    seen = {min(active)}
    stack = list(seen)
    while stack:
        new = neighbors[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    return seen == active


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
        if connected_support(left + right, ((i, j + 4) for i, j in pairs)):
            yield {"left": left, "right": right, "arcs": [list(row) for row in arcs]}

    yield from orient(0)


def search(limit):
    orders = []
    first_general = []
    first_bipartite = []
    for n in range(6, limit + 1):
        stats = dict(n=n, populations=0, pass_pair_bound=0, strict_tables=0,
                     connected_support=0, bipartite_support=0)
        general_here = []
        bipartite_here = []
        for pop in populations(n):
            stats["populations"] += 1
            stubs = tuple(d * p for d, p in zip(DEGREES, pop))
            m = sum(stubs) // 2
            m1 = sum(d * s for d, s in zip(DEGREES, stubs))
            ceiling = (m * m1 - 1) // n
            if least_pair_cost(stubs) > ceiling:
                continue
            stats["pass_pair_bound"] += 1
            for table in strict_tables(pop, stubs, ceiling):
                stats["strict_tables"] += 1
                if not connected_support(pop, (pair for pair, c in zip(CELLS, table) if c)):
                    continue
                stats["connected_support"] += 1
                m2 = sum(DEGREES[i] * DEGREES[j] * c for (i, j), c in zip(CELLS, table))
                record = dict(pop=pop, table=table, n=n, m=m, M1=m1, M2=m2,
                              gap=m*m1 - n*m2)
                if not first_general:
                    general_here.append(record)
                lifts = list(bipartitions(pop, table))
                if lifts:
                    stats["bipartite_support"] += 1
                    if not first_bipartite:
                        bipartite_here.append(dict(**record, lifts=lifts))
        if general_here:
            first_general = general_here
        if bipartite_here:
            first_bipartite = bipartite_here
        orders.append(stats)
        print(n, *(v for k, v in stats.items() if k != "n"), flush=True)
        if first_bipartite:
            break
    return {"cell_order": [(DEGREES[i], DEGREES[j]) for i, j in CELLS],
            "orders": orders, "first_general": first_general,
            "first_bipartite": first_bipartite}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    print("n populations pass_pair_bound strict_tables connected_support bipartite_support")
    result = search(args.limit)
    print(json.dumps({key: result[key] for key in ("first_general", "first_bipartite")}))
    if args.out:
        args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
