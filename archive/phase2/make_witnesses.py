"""Deterministic, zero-indexed edge lists for the two sharp Zagreb bounds."""

from pathlib import Path


HERE = Path(__file__).resolve().parent


def subdivided_cycle(h):
    """Replace each edge of an odd h-cycle by two or three length-two paths."""
    edges = []
    new_vertex = h
    for i in range(h):
        for _ in range(2 + i % 2):
            edges.extend([(i, new_vertex), (new_vertex, (i + 1) % h)])
            new_vertex += 1
    connector = new_vertex
    edges.append((0, connector))
    return edges, connector


def prism(r, start):
    """Two r-cycles and the matching between corresponding vertices."""
    edges = []
    for i in range(r):
        j = (i + 1) % r
        edges.extend([(start+i, start+j), (start+r+i, start+r+j),
                      (start+i, start+r+i)])
    return edges


def order_46():
    edges, connector = subdivided_cycle(7)
    block = prism(10, 25)
    block.remove((25, 35))
    return edges + block + [(25, 45), (35, 45), (connector, 45)]


def order_73():
    edges, connector = subdivided_cycle(11)
    # Join two planar cubic bipartite prisms after deleting one vertex from each.
    block = [(u, v) for u, v in prism(14, 0) + prism(4, 28)
             if u not in (0, 28) and v not in (0, 28)]
    block.extend([(1, 29), (13, 31), (14, 32)])
    old_vertices = [v for v in range(36) if v not in (0, 28)]
    label = {v: i for i, v in enumerate(old_vertices, start=connector+1)}
    return edges + [(label[u], label[v]) for u, v in block] + [(connector, label[1])]


if __name__ == "__main__":
    for n, edges in [(46, order_46()), (73, order_73())]:
        pairs = sorted((min(u, v), max(u, v)) for u, v in edges)
        (HERE / f"graph{n}.edges").write_text(
            "".join(f"{u} {v}\n" for u, v in pairs), encoding="ascii")
