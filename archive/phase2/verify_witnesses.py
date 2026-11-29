# /// script
# requires-python = ">=3.12"
# dependencies = ["networkx==3.7"]
# ///
"""Read only the raw edge files; independently check simplicity, indices and subtypes."""

import json
from collections import Counter
from pathlib import Path

import networkx as nx


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(path, order):
    vertices = set(range(order))
    edges = set()
    for line_no, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        u, v = map(int, line.split())
        require(u in vertices and v in vertices and u != v, f"invalid edge on line {line_no}")
        edge = (min(u, v), max(u, v))
        require(edge not in edges, f"duplicate edge on line {line_no}")
        edges.add(edge)
    adjacency = [set() for _ in vertices]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    degree = [len(row) for row in adjacency]
    require((min(degree), max(degree)) == (2, 5), "wrong degree range")
    graph = nx.Graph()
    graph.add_nodes_from(sorted(vertices))
    graph.add_edges_from(sorted(edges))
    require(nx.is_connected(graph), "disconnected")
    m = len(edges)
    m1 = sum(d*d for d in degree)
    m2 = sum(degree[u]*degree[v] for u, v in edges)
    gap = m*m1 - order*m2
    require(gap > 0, "Zagreb inequality holds")
    edge_types = Counter(tuple(sorted((degree[u], degree[v]))) for u, v in edges)
    triangles = sum(len(adjacency[u] & adjacency[v]) for u, v in edges) // 3
    require(triangles == 0, "triangle detected")
    bipartite = nx.is_bipartite(graph)
    side_counts = None
    if bipartite:
        color = nx.bipartite.color(graph)
        require(all(color[u] != color[v] for u, v in edges), "invalid coloring")
        side_counts = sorted([sum(color[v] == s and degree[v] == d for v in vertices)
                              for d in range(2, 6)] for s in (0, 1))
    planar, embedding = nx.check_planarity(graph)
    require(planar, "no planar embedding")
    embedding.check_structure()
    darts = set()
    faces = 0
    for u, v in embedding.edges():
        if (u, v) not in darts:
            embedding.traverse_face(u, v, darts)
            faces += 1
    require(len(darts) == 2*m and order-m+faces == 2, "invalid spherical embedding")
    return dict(n=order, m=m, simple=True, connected=True, delta=min(degree),
                Delta=max(degree), degree_counts=[degree.count(d) for d in range(2, 6)],
                nonzero_edge_types={f"{i}{j}": c for (i, j), c in sorted(edge_types.items())},
                M1=m1, M2=m2, mM1=m*m1, nM2=order*m2, gap=gap,
                triangles=triangles, bipartite=bipartite, bipartition_degrees=side_counts,
                planar=planar, faces=faces, bridges=sorted(sorted(e) for e in nx.bridges(graph)))


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    for n, expected in [(46, (67, 436, 635, False)), (73, (107, 700, 1026, True))]:
        result = verify(here / f"graph{n}.edges", n)
        require(tuple(result[k] for k in ("m", "M1", "M2", "bipartite")) == expected,
                "graph does not match the claimed indices or subclass")
        print(json.dumps(result, ensure_ascii=False))
