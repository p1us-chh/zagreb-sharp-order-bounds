"""Generate canonical labelled Zagreb witnesses; the constructions use no graph library."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def cycle_core(h):
    """One distinct subdivision vertex for each parallel copy of a cycle edge."""
    edges = []
    new = h
    for i in range(h):
        for _ in range(2 + i % 2):
            edges.extend([(i, new), (new, (i + 1) % h)])
            new += 1
    return edges, new


def prism(r, start):
    edges = []
    for i in range(r):
        j = (i + 1) % r
        edges.extend(
            [
                (start + i, start + j),
                (start + r + i, start + r + j),
                (start + i, start + r + i),
            ]
        )
    return edges


def cubic_bipartite(s, start):
    """A planar cubic bipartite block of every even order s >= 14."""
    if s < 14 or s % 2:
        raise ValueError("block order must be even and at least 14")
    if s % 4 == 0:
        return prism(s // 2, start)
    r = (s - 6) // 2
    cube = 2 * r
    deleted = {0, cube}
    source = prism(r, 0) + prism(4, cube)
    edges = [(a, b) for a, b in source if a not in deleted and b not in deleted]
    edges.extend([(1, cube + 1), (r - 1, cube + 3), (r, cube + 4)])
    remaining = (i for i in range(cube + 8) if i not in deleted)
    names = {i: start + j for j, i in enumerate(remaining)}
    return [(names[a], names[b]) for a, b in edges]


def spectrum(n):
    if n < 73:
        raise ValueError("the bipartite spectrum begins at 73")
    u = 3 if n % 2 else 2
    v = (n - 36 - 7 * u) // 2
    core, connector = cycle_core(5 + 2 * u)
    w = connector + 1
    return core + [(0, connector), (connector, w)] + cubic_bipartite(18 + 2 * v, w)


def connected46():
    core, connector = cycle_core(7)
    block = prism(10, 25)
    block.remove((25, 35))
    return core + [(0, connector), (connector, 45), (25, 45), (35, 45)] + block


def bridgeless62():
    core, z = cycle_core(8)
    core.remove((8, 1))
    core.extend([(8, z), (z, z + 1), (z + 1, 1)])
    block = prism(16, 30)
    block.remove((30, 46))
    return core + block + [(z, 30), (z, 46)]


def biconnected87():
    core, q = cycle_core(12)
    core.remove((12, 1))
    core.append((q, 1))
    block = prism(22, 43)
    block.remove((43, 65))
    return core + block + [(12, 43), (q, 65)]


def biconnected_bipartite93():
    core, start = cycle_core(13)
    core.remove((0, 13))
    block = prism(24, start)
    block.remove((start, start + 24))
    return core + block + [(0, start), (13, start + 24)]


def write(path, edges):
    pairs = sorted((min(u, v), max(u, v)) for u, v in edges)
    # Fixed line endings preserve the original 46/73 certificates on all platforms.
    path.write_bytes("".join(f"{u} {v}\r\n" for u, v in pairs).encode("ascii"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=ROOT / "witnesses")
    parser.add_argument(
        "--order", type=int, help="generate one member of the infinite bipartite family"
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.order is not None:
        write(args.out_dir / f"graph{args.order}.edges", spectrum(args.order))
    else:
        for filename, construction in (
            ("graph46", connected46),
            ("bridgeless62", bridgeless62),
            ("biconnected87", biconnected87),
            ("biconnected_bipartite93", biconnected_bipartite93),
        ):
            write(args.out_dir / f"{filename}.edges", construction())
        for n in range(73, 116):
            write(args.out_dir / f"graph{n}.edges", spectrum(n))
        print("Wrote four extremal certificates and all 43 bipartite orders 73..115.")
