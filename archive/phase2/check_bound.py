"""Independent finite certificate from the Zagreb edge-pair identity, up to order 73."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


LIMIT = 73
PAIRS = tuple(combinations_with_replacement(range(2, 6), 2))
X, Y = (2, 5), (3, 3)
OTHERS = tuple(t for t in PAIRS if t not in (X, Y))
T = {t: 60 // t[0] + 60 // t[1] for t in PAIRS}
P = {t: t[0] * t[1] for t in PAIRS}


def coefficient(a, b):
    return (T[a] - T[b]) * (P[a] - P[b])


def verify(condition, message):
    if not condition:
        raise ValueError(message)


WEIGHT = {t: min(-coefficient(t, X), -coefficient(t, Y)) for t in OTHERS}


def exceptional_patterns():
    # 4 W < 3 n follows from 2xy > W(x+y), 4xy <= (x+y)^2, 40(x+y) <= 60n.
    budget = (3*LIMIT - 1) // 4
    ranges = [range(budget // WEIGHT[t] + 1) for t in OTHERS]
    for counts in product(*ranges):
        h = dict(zip(OTHERS, counts))
        if sum(WEIGHT[t]*v for t, v in h.items()) <= budget:
            yield h


def has_all_degree_cuts(table, active):
    for size in range(1, len(active)):
        for subset in combinations(active, size):
            if not any(c and ((i in subset) != (j in subset)) for (i, j), c in table.items()):
                return False
    return True


def passes_mod_three_cut(table, pop):
    # A degree-3 endpoint of a crossing edge has the opposite color to its
    # non-3 neighbor. If there is only one vertex of that degree, all these
    # endpoints have the same color. Otherwise we relax the color choices.
    values = {0}
    for d in (2, 4, 5):
        count = table[tuple(sorted((3, d)))]
        signs = (-count, count) if pop[d] == 1 else range(-count, count+1, 2)
        values = {v + s for v in values for s in signs}
    return any(v % 3 == 0 for v in values)


def audit():
    verify(coefficient(X, Y) == 2, "wrong exceptional pair")
    verify(all(coefficient(a, b) <= 0 for a, b in combinations(PAIRS, 2)
               if {a, b} != {X, Y}), "another positive coefficient")
    by_order = {n: Counter() for n in range(6, LIMIT+1)}
    patterns = defaultdict(Counter)
    for h in exceptional_patterns():
        used = sum(T[t]*v for t, v in h.items())
        penalty_x = -sum(coefficient(t, X)*v for t, v in h.items())
        penalty_y = -sum(coefficient(t, Y)*v for t, v in h.items())
        penalty_other = -sum(coefficient(a, b)*h[a]*h[b] for a, b in combinations(OTHERS, 2))
        for x in range(1, (60*LIMIT-used-40)//42 + 1):
            for y in range(1, (60*LIMIT-used-42*x)//40 + 1):
                numerator = 42*x + 40*y + used
                if numerator % 60 or 2*x*y <= penalty_x*x + penalty_y*y + penalty_other:
                    continue
                n = numerator // 60
                if n < 6:
                    continue
                table = {**h, X: x, Y: y}
                stubs = {d: sum(c*((i == d) + (j == d)) for (i, j), c in table.items())
                         for d in range(2, 6)}
                if any(s % d for d, s in stubs.items()):
                    continue
                pop = {d: s//d for d, s in stubs.items()}
                verify(sum(pop.values()) == n, "degree count mismatch")
                if any(c > (pop[i]*(pop[i]-1)//2 if i == j else pop[i]*pop[j])
                       for (i, j), c in table.items()):
                    continue
                by_order[n]["strict_tables"] += 1
                if not has_all_degree_cuts(table, [d for d, c in pop.items() if c]):
                    continue
                by_order[n]["connected_support"] += 1
                pattern = tuple((i, j, c) for (i, j), c in h.items() if c)
                patterns[pattern][n] += 1
                if passes_mod_three_cut(table, pop):
                    by_order[n]["mod_three"] += 1
    return by_order, patterns


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="optional JSON from search.py")
    args = parser.parse_args()
    counts, patterns = audit()
    for pattern, rows in sorted(patterns.items()):
        print(pattern, "first order", min(rows), "through 72", sum(rows.values())-rows[73],
              "at 73", rows[73])
    for key in ("connected_support", "mod_three"):
        print(key, {n: row[key] for n, row in counts.items() if row[key]})
    if args.compare:
        reference = json.loads(args.compare.read_text(encoding="utf-8"))["orders"]
        verify([r["n"] for r in reference] == list(counts), "order range mismatch")
        for row in reference:
            independent = counts[row["n"]]
            for key in ("strict_tables", "connected_support"):
                verify(row[key] == independent[key], f"{key} mismatch at {row['n']}")
            verify(row["bipartite_support"] == independent["mod_three"],
                   f"color/multiplicity tests disagree at {row['n']}")
        print("All three per-order count columns agree at each of the 68 orders.")
