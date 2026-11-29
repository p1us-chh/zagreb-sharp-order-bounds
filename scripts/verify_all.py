# /// script
# requires-python = ">=3.12"
# dependencies = ["networkx==3.7"]
# ///
"""Audit raw edge lists without importing the generator or either table search."""

import argparse
import hashlib
import json
import re
from collections import Counter, deque
from pathlib import Path

import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
SPECIAL = {
    "graph46": (46, False, False, False),
    "bridgeless62": (62, False, True, False),
    "biconnected87": (87, False, True, True),
    "biconnected_bipartite93": (93, True, True, True),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def reached(adj, vertex=None, edge=None):
    start = 1 if vertex == 0 else 0
    seen, stack = {start}, [start]
    while stack:
        u = stack.pop()
        for v in adj[u] - seen:
            if v == vertex or (edge is not None and (min(u, v), max(u, v)) == edge):
                continue
            seen.add(v)
            stack.append(v)
    return len(seen)


def color_certificate(adj):
    color, parent, queue = {0: 0}, {0: None}, deque([0])
    while queue:
        u = queue.popleft()
        for v in sorted(adj[u]):
            if v not in color:
                color[v], parent[v] = 1 - color[u], u
                queue.append(v)
            elif color[v] == color[u]:
                a, b = [u], [v]
                while parent[a[-1]] is not None:
                    a.append(parent[a[-1]])
                while b[-1] not in a:
                    b.append(parent[b[-1]])
                cycle = a[: a.index(b[-1]) + 1] + list(reversed(b[:-1]))
                require(
                    len(cycle) % 2
                    and all(
                        cycle[(i + 1) % len(cycle)] in adj[w]
                        for i, w in enumerate(cycle)
                    ),
                    "bad odd cycle",
                )
                return None, cycle
    require(all(color[u] != color[v] for u in color for v in adj[u]), "bad coloring")
    return [color[i] for i in range(len(adj))], None


def verify(path):
    if path.stem in SPECIAL:
        expected_order, want_bip, want_edge, want_vertex = SPECIAL[path.stem]
    else:
        match = re.fullmatch(r"graph(\d+)", path.stem)
        require(match and int(match[1]) >= 73, f"unrecognized witness name {path.name}")
        expected_order, want_bip, want_edge, want_vertex = (
            int(match[1]),
            True,
            False,
            False,
        )
    raw = path.read_bytes()
    edges = set()
    for number, line in enumerate(raw.decode("ascii").splitlines(), 1):
        u, v = map(int, line.split())
        pair = (min(u, v), max(u, v))
        require(
            u >= 0 and v >= 0 and u != v and pair not in edges,
            f"{path.name} invalid or duplicate edge at line {number}",
        )
        edges.add(pair)
    edges = sorted(edges)
    labels = {v for pair in edges for v in pair}
    n = len(labels)
    require(n == expected_order and labels == set(range(n)), "order or label mismatch")
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    degree = [len(a) for a in adj]
    require(
        (min(degree), max(degree)) == (2, 5) and reached(adj) == n,
        "degree/connectivity failure",
    )
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    bridges = [e for e in edges if reached(adj, edge=e) != n]
    cuts = [v for v in range(n) if reached(adj, vertex=v) != n - 1]
    require(
        set(bridges) == {tuple(sorted(e)) for e in nx.bridges(graph)},
        "bridge disagreement",
    )
    require(
        set(cuts) == set(nx.articulation_points(graph)), "articulation disagreement"
    )
    color, odd_cycle = color_certificate(adj)
    bip = color is not None
    require(
        nx.is_bipartite(graph) == bip
        and (bip, not bridges, not cuts) == (want_bip, want_edge, want_vertex),
        "subclass disagreement",
    )
    m = len(edges)
    m1 = sum(d * d for d in degree)
    m2 = sum(degree[u] * degree[v] for u, v in edges)
    gap = m * m1 - n * m2
    require(gap > 0, "Zagreb inequality holds")
    triangles = sum(len(adj[u] & adj[v]) for u, v in edges) // 3
    require(triangles == 0, "triangle detected")
    types = Counter(tuple(sorted((degree[u], degree[v]))) for u, v in edges)
    side_counts = (
        [
            [
                sum(degree[i] == d and color[i] == c for i in range(n))
                for d in range(2, 6)
            ]
            for c in (0, 1)
        ]
        if bip
        else None
    )
    planar, embedding = nx.check_planarity(graph)
    require(planar, "planarity failed")
    embedding.check_structure()
    half_edges = {(i, j) for i in range(n) for j in adj[i]}
    require(set(embedding.edges()) == half_edges, "embedding contains different edges")
    visited = set()
    faces = 0
    for u, v in sorted(half_edges):
        if (u, v) not in visited:
            embedding.traverse_face(u, v, visited)
            faces += 1
    require(visited == half_edges and n - m + faces == 2, "face or Euler check failed")
    rotation = []
    for v in range(n):
        row = list(embedding.neighbors_cw_order(v))
        cut = row.index(min(row))
        rotation.append(row[cut:] + row[:cut])
    return {
        "n": n,
        "m": m,
        "M1": m1,
        "M2": m2,
        "mM1": m * m1,
        "nM2": n * m2,
        "D": gap,
        "simple": True,
        "connected": True,
        "delta": min(degree),
        "Delta": max(degree),
        "degree_counts": [degree.count(d) for d in range(2, 6)],
        "edge_types": {f"{a}{b}": v for (a, b), v in sorted(types.items())},
        "bridges": bridges,
        "cut_vertices": cuts,
        "edge_connectivity": 1 if bridges else 2,
        "vertex_connectivity": 1 if cuts else 2,
        "edge_deletions": m,
        "vertex_deletions": n,
        "triangles": triangles,
        "bipartite": bip,
        "side_degree_counts": side_counts,
        "color": color,
        "odd_cycle": odd_cycle,
        "planar": True,
        "faces": faces,
        "clockwise_neighbors": rotation,
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness-dir", type=Path, default=ROOT / "witnesses")
    parser.add_argument("--file", type=Path, help="check one named raw witness")
    parser.add_argument(
        "--out", type=Path, help="save exact metrics, color and rotation certificates"
    )
    args = parser.parse_args()
    paths = [args.file] if args.file else sorted(args.witness_dir.glob("*.edges"))
    require(paths, "no edge lists")
    if not args.file:
        required = set(SPECIAL) | {f"graph{n}" for n in range(73, 116)}
        require(required <= {p.stem for p in paths}, "release witness missing")
    result = {p.name: verify(p) for p in paths}
    for p, r in result.items():
        if p[:-6] in SPECIAL or r["n"] in (73, 74) or args.file:
            print(
                p,
                *(
                    f"{k}={r[k]}"
                    for k in (
                        "n",
                        "m",
                        "M1",
                        "M2",
                        "D",
                        "edge_connectivity",
                        "vertex_connectivity",
                        "faces",
                        "bipartite",
                    )
                ),
            )
    print(
        f"{len(paths)} raw graphs verified; {sum(r['m'] for r in result.values())} edge "
        f"deletions, {sum(r['n'] for r in result.values())} vertex deletions."
    )
    if args.out:
        rows = [
            json.dumps(k) + ": " + json.dumps(v, separators=(",", ":"))
            for k, v in result.items()
        ]
        args.out.write_bytes(("{\n" + ",\n".join(rows) + "\n}\n").encode("ascii"))
