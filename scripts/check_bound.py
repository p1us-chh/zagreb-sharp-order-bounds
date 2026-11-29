"""Independent exhaustive audit using the quadratic Zagreb identity and explicit cuts."""

import argparse
import hashlib
import json
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

DEGREES = range(2, 6)
PAIRS = tuple(combinations_with_replacement(DEGREES, 2))
X, Y = (2, 5), (3, 3)
OTHERS = tuple(t for t in PAIRS if t not in (X, Y))
T = {t: 60 // t[0] + 60 // t[1] for t in PAIRS}
P = {t: t[0] * t[1] for t in PAIRS}
CLASSES = (
    "strict",
    "connected",
    "bridgeless",
    "biconnected",
    "bipartite",
    "bipartite_bridgeless",
    "bipartite_biconnected",
)


def coefficient(a, b):
    return (T[a] - T[b]) * (P[a] - P[b])


def quotient_level(sizes, edges):
    """Enumerate every bipartition, also after deleting a singleton class."""
    active = tuple(i for i, size in sizes.items() if size > 0)

    def smallest_cut(vertices):
        if len(vertices) <= 1:
            return 2
        best = 2
        allowed = set(vertices)
        for size in range(1, len(vertices)):
            for left in combinations(vertices, size):
                if vertices[0] not in left:
                    continue
                right = allowed.difference(left)
                total = sum(
                    c
                    for i, j, c in edges
                    if (i in left and j in right) or (j in left and i in right)
                )
                best = min(best, total)
                if best == 0:
                    return 0
        return best

    cut = smallest_cut(active)
    if cut < 2:
        return cut
    for v in active:
        if sizes[v] == 1 and smallest_cut([i for i in active if i != v]) == 0:
            return 2
    return 3


def color_level(table, pop):
    """Complete a transportation matrix one integral left-degree row at a time."""
    # Test the color balance of the degree-three cut before solving all rows.
    differences = {0}
    for d in (2, 4, 5):
        c = table[tuple(sorted((3, d)))]
        possible = (-c, c) if pop[d] == 1 else range(-c, c + 1, 2)
        differences = {v + w for v in differences for w in possible}
    if not any(v % 3 == 0 for v in differences):
        return 0
    matrix = {(i, j): (table[i, i] if i == j else 0) for i in DEGREES for j in DEGREES}

    def rows(i):
        if i == 6:
            sizes = {}
            for d in DEGREES:
                left = sum(matrix[d, j] for j in DEGREES)
                right = sum(matrix[j, d] for j in DEGREES)
                if left % d or right % d or left + right != d * pop[d]:
                    return 0
                sizes[d], sizes[-d] = left // d, right // d
            arcs = [(i, -j, c) for (i, j), c in matrix.items() if c]
            if any(c > sizes[i] * sizes[j] for i, j, c in arcs):
                return 0
            return quotient_level(sizes, arcs)
        targets = [j for j in DEGREES if j > i and table[i, j]]
        fixed = sum(matrix[i, j] for j in DEGREES if j <= i)
        best = 0
        for amounts in product(*(range(table[i, j] + 1) for j in targets)):
            if (fixed + sum(amounts)) % i:
                continue
            for j, c in zip(targets, amounts):
                matrix[i, j], matrix[j, i] = c, table[i, j] - c
            best = max(best, rows(i + 1))
            if best == 3:
                break
        return best

    return rows(2)


def audit(limit):
    if coefficient(X, Y) != 2 or any(
        coefficient(a, b) > 0 for a, b in combinations(PAIRS, 2) if {a, b} != {X, Y}
    ):
        raise ArithmeticError("positive coefficient classification failed")
    weight = {t: min(-coefficient(t, X), -coefficient(t, Y)) for t in OTHERS}
    budget = (3 * limit - 1) // 4
    results = {n: {k: [] for k in CLASSES} for n in range(6, limit + 1)}
    for counts in product(*(range(budget // weight[t] + 1) for t in OTHERS)):
        h = dict(zip(OTHERS, counts))
        if sum(weight[t] * c for t, c in h.items()) > budget:
            continue
        used = sum(T[t] * c for t, c in h.items())
        A = -sum(coefficient(t, X) * c for t, c in h.items())
        B = -sum(coefficient(t, Y) * c for t, c in h.items())
        C = -sum(coefficient(a, b) * h[a] * h[b] for a, b in combinations(OTHERS, 2))
        for x in range(1, (60 * limit - used - 40) // 42 + 1):
            for y in range(1, (60 * limit - used - 42 * x) // 40 + 1):
                n, remainder = divmod(used + 42 * x + 40 * y, 60)
                if n < 6 or remainder or 2 * x * y <= A * x + B * y + C:
                    continue
                table = {**h, X: x, Y: y}
                stubs = {
                    d: sum(c * ((i == d) + (j == d)) for (i, j), c in table.items())
                    for d in DEGREES
                }
                if any(s % d for d, s in stubs.items()):
                    continue
                pop = {d: s // d for d, s in stubs.items()}
                if any(
                    c > (pop[i] * (pop[i] - 1) // 2 if i == j else pop[i] * pop[j])
                    for (i, j), c in table.items()
                ):
                    continue
                cells = [table[t] for t in PAIRS]
                found = results[n]
                found["strict"].append(cells)
                level = quotient_level(
                    pop, [(i, j, c) for (i, j), c in table.items() if c]
                )
                for k in CLASSES[1 : 1 + level]:
                    found[k].append(cells)
                if level:
                    for k in CLASSES[4 : 4 + color_level(table, pop)]:
                        found[k].append(cells)
    orders, first = [], {}
    for n, columns in results.items():
        row = {"n": n, "counts": {}, "sha256": {}}
        for k, cells in columns.items():
            cells.sort()
            row["counts"][k] = len(cells)
            row["sha256"][k] = hashlib.sha256(
                json.dumps(cells, separators=(",", ":")).encode("ascii")
            ).hexdigest()
            if cells and k not in first:
                first[k] = {"n": n, "tables": cells}
        row["tables"] = columns
        orders.append(row)
    return {"cell_order": [list(p) for p in PAIRS], "orders": orders, "first": first}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=115)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    evaluated = audit(args.limit)
    if args.compare:
        original = json.loads(args.compare.read_text(encoding="utf-8"))
        if evaluated != original:
            raise ValueError("independent edge tables, counts, digests or minima differ")
    print(
        f"{len(evaluated['orders'])} orders, {len(CLASSES)} columns; "
        f"comparison {'passed' if args.compare else 'not requested'}."
    )
    print({key: data["n"] for key, data in evaluated["first"].items()})
