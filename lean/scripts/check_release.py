"""Check the statement locks, literal edge lists, and the nine Lean audit lines."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
NAMES = (
    "connected_min_ge_46", "order46_has_bridge", "bridgeless_min_ge_62",
    "order62_has_cut_vertex", "bipartite_min_ge_73", "order73_bipartite_has_bridge",
    "biconnected_min_ge_87", "bridgeless_bipartite_min_ge_93", "five_sharp_witnesses",
)
EDGES = {
    46: "graph46", 62: "bridgeless62", 73: "graph73", 87: "biconnected87",
    93: "biconnected_bipartite93",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, help="also check the output of lake build")
    args = parser.parse_args()
    entries = [line.split() for line in (ROOT / "locked.sha256").read_text().splitlines()]
    require(sorted(name for _, name in entries) == ["ZagrebLean/Defs.lean", "ZagrebLean/Target.lean"],
            "unexpected lock inventory")
    for expected, name in entries:
        actual = sha256((ROOT / name).read_bytes()).hexdigest()
        require(actual == expected, f"{name}: SHA-256 mismatch")
        print(f"{actual}  {name}")
    target = (ROOT / "ZagrebLean/Target.lean").read_text(encoding="utf-8")
    for n, stem in EDGES.items():
        body = re.search(rf"^def edges{n}\b[^\n]*:=\s*\[([^\]]+)\]", target, re.M)
        require(body, f"missing edge-list literal for order {n}")
        pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", body[1])]
        source = (ROOT.parent / "witnesses" / (stem + ".edges")).read_text().splitlines()
        original = [tuple(map(int, line.split())) for line in source if line.strip()]
        require(pairs == original, f"order {n}: literal edge list differs from the archived input")
        print(f"order {n}: {len(pairs)} ordered records match")
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|partial)\b"
                           r"|Lean\.ofReduceBool|decide\s+\+native\b")
    for f in [ROOT / "ZagrebLean.lean", *(ROOT / "ZagrebLean").rglob("*.lean")]:
        require(not forbidden.search(f.read_text(encoding="utf-8")), f"forbidden term in {f.name}")
    if args.log:
        log = args.log.read_text(encoding="utf-8-sig")
        require("Build completed successfully" in log and not re.search(r"(?mi)^\s*(warning|error):", log),
                "build log reports a failure or warning")
        audits = re.findall(r"'Zagreb\.([a-z0-9_]+)' depends on axioms:\s*\[([^\]]*)\]", log)
        require(Counter(name for name, _ in audits) == Counter(NAMES), "unexpected theorem audit inventory")
        for name, listed in audits:
            found = {x.strip() for x in listed.split(",") if x.strip()}
            require(found <= {"propext", "Classical.choice", "Quot.sound"}, f"{name}: {found}")
        print(f"{len(audits)} kernel dependency lists verified")


if __name__ == "__main__":
    main()
