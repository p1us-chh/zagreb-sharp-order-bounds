# /// script
# requires-python = ">=3.12"
# dependencies = ["networkx==3.7"]
# ///
"""Regenerate and compare the complete finite release in a temporary directory."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SAVED = ROOT / "witnesses"


def run(script, *args):
    subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / script), *map(str, args)],
        check=True,
    )


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    with TemporaryDirectory(prefix="zagreb-replay-") as folder:
        fresh = Path(folder)
        run("search.py", "--limit", 115, "--out", fresh / "search.json")
        run("check_bound.py", "--limit", 115, "--compare", fresh / "search.json")
        run("make_witnesses.py", "--out-dir", fresh)
        run(
            "verify_all.py",
            "--witness-dir",
            fresh,
            "--out",
            fresh / "verification.json",
        )
        require(
            {p.name for p in fresh.iterdir()} == {p.name for p in SAVED.iterdir()},
            "generated and stored inventories differ",
        )
        for p in fresh.iterdir():
            require(
                p.read_bytes() == (SAVED / p.name).read_bytes(), f"{p.name} differs"
            )
        search = json.loads((fresh / "search.json").read_bytes())
        verified = json.loads((fresh / "verification.json").read_bytes())
        for column, label in (
            ("connected", "graph46"),
            ("bipartite", "graph73"),
            ("bridgeless", "bridgeless62"),
            ("biconnected", "biconnected87"),
            ("bipartite_bridgeless", "biconnected_bipartite93"),
            ("bipartite_biconnected", "biconnected_bipartite93"),
        ):
            graph = verified[label + ".edges"]
            table = [
                graph["edge_types"].get(f"{a}{b}", 0) for a, b in search["cell_order"]
            ]
            require(
                search["first"][column] == {"n": graph["n"], "tables": [table]},
                f"{column} lower-bound table disagrees with edge list",
            )
        for n in range(73, 116):
            u = 3 if n % 2 else 2
            v = (n - 36 - 7 * u) // 2
            row = verified[f"graph{n}.edges"]
            require(
                row["D"] == u * v - 22
                and row["edge_types"]
                == {"24": 1, "25": 25 + 10 * u, "33": 24 + 3 * v, "34": 3},
                "spectrum formula mismatch",
            )
        for n in (46, 73):
            path = f"graph{n}.edges"
            require(
                (SAVED / path).read_bytes()
                == (ROOT / "archive" / "phase2" / path).read_bytes(),
                "original certificate differs",
            )
    print(
        "Release replay passed: every file reproduced byte-for-byte, and all sharp "
        "tables and finite spectrum samples matched the independent raw graph audit."
    )


if __name__ == "__main__":
    main()
