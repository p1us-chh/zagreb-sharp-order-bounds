"""Regenerate the finite Lean certificates from the five locked edge lists."""
from collections import deque
from pathlib import Path
from random import Random

LEAN = Path(__file__).resolve().parents[1]
FILES = {
    46: "graph46",
    62: "bridgeless62",
    73: "graph73",
    87: "biconnected87",
    93: "biconnected_bipartite93",
}


def make_trees(n, edges, neighbors, want_edges, want_vertices):
    def bfs(root, skip_vertex=None, skip_edge=None):
        parent = [-1] * n
        rank = [0] * n
        parent[root] = root
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in neighbors[u]:
                if v == skip_vertex or parent[v] >= 0 or (min(u, v), max(u, v)) == skip_edge:
                    continue
                parent[v] = u
                rank[v] = rank[u] + 1
                queue.append(v)
        if skip_vertex is not None:
            v = skip_vertex
            parent[v] = neighbors[v][0]
            rank[v] = rank[parent[v]] + 1
        assert -1 not in parent
        return root, parent, rank

    candidates = [bfs(root) for root in range(n)]
    if want_edges:
        candidates += [bfs(0, skip_edge=e) for e in edges]
    if want_vertices:
        candidates += [bfs(int(z == 0), skip_vertex=z) for z in range(n)]

    if want_edges or want_vertices:
        # Diversify the family with deterministic random spanning trees. Every
        # selected tree and every coverage claim is checked again by Lean.
        rng = Random(n)
        for _ in range(400):
            component = list(range(n))
            selected = [[] for _ in range(n)]
            shuffled = list(edges)
            rng.shuffle(shuffled)

            def find(v):
                while component[v] != v:
                    component[v] = component[component[v]]
                    v = component[v]
                return v

            for u, v in shuffled:
                cu, cv = find(u), find(v)
                if cu != cv:
                    component[cu] = cv
                    selected[u].append(v)
                    selected[v].append(u)
            root = rng.randrange(n)
            par, rank = [-1] * n, [0] * n
            par[root] = root
            queue = deque([root])
            while queue:
                u = queue.popleft()
                for v in selected[u]:
                    if par[v] < 0:
                        par[v], rank[v] = u, rank[u] + 1
                        queue.append(v)
            candidates.append((root, par, rank))

    def covers(tree):
        root, parent, _ = tree
        used = {(min(i, p), max(i, p)) for i, p in enumerate(parent) if i != root}
        covered = set()
        if want_edges:
            covered.update(("e", i) for i, e in enumerate(edges) if e not in used)
        if want_vertices:
            covered.update(("v", z) for z in set(range(n)) - set(parent))
        return covered

    required = ({("e", i) for i in range(len(edges))} if want_edges else set())
    if want_vertices:
        required.update(("v", z) for z in range(n))
    trees = []
    choices = {}
    pool = [(tree, covers(tree)) for tree in candidates]
    while required:
        tree, covered = max(pool, key=lambda item: len(required & item[1]))
        gain = required & covered
        assert gain
        choices.update((tag, len(trees)) for tag in gain)
        trees.append(tree)
        required -= gain
    return trees or [candidates[0]], choices


def array(values, typ):
    entries = [str(v) for v in values]
    rows = [",".join(entries[i:i+22]) for i in range(0, len(entries), 22)]
    return "(#[" + ",\n    ".join(rows) + "] : Array (" + typ + "))"


def certificate(n, stem):
    path = LEAN.parent / "witnesses" / (stem + ".edges")
    edges = [tuple(map(int, line.split())) for line in path.read_text().splitlines() if line.strip()]
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    degree = list(map(len, neighbors))
    trees, choices = make_trees(n, edges, neighbors, n in (62, 93), n in (87, 93))
    k = len(trees)
    prefix = f"""module
public import ZagrebLean.WitnessTools

@[expose] public section
namespace Zagreb.Witness{n}
open Zagreb.Target

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private abbrev es := edges{n}
private abbrev G := listedGraph es
private def degree (v : Fin {n}) := {array(degree,"ℕ")}[v.val]!

private theorem counts :
    (∀ v, G.degree v=degree v) ∧ size G={len(edges)} ∧
    M1 G={sum(d*d for d in degree)} ∧ M2 G={sum(degree[u]*degree[v] for u,v in edges)} := by
  have loops := List.all_eq_true.mp
    (by decide +kernel : es.all (fun p => decide (p.1≠p.2))=true)
  obtain ⟨d,m,f,p⟩ := listed_numbers es degree (fun p h => of_decide_eq_true (loops p h))
    (by decide +kernel) (by decide +kernel)
  exact ⟨d,m.trans (by decide +kernel),f.trans (by decide +kernel),p.trans (by decide +kernel)⟩
"""
    pieces = [prefix]
    for j, (root, parent, rank) in enumerate(trees):
        pieces.append(f"""private def tree{j} : Tree {n} where
  root := {root}
  parent v := {array(parent, f"Fin {n}")}[v.val]!
  rank v := {array(rank, "ℕ")}[v.val]!

private theorem valid{j} : tree{j}.Valid G := by decide +kernel
""")
    if k > 1:
        valid_cases = "\n".join(f"  · exact valid{j}" for j in range(k))
        pieces.append(f"""private def trees (j : Fin {k}) : Tree {n} :=
  {array([f"tree{i}" for i in range(k)], f"Tree {n}")}[j.val]'(by exact j.isLt)

private theorem valid (i : Fin {k}) : (trees i).Valid G := by
  fin_cases i
{valid_cases}
""")
    if n in (62, 93):
        owners = [choices[("e", i)] for i in range(len(edges))]
        pieces.append(f"""private def edgeOwner (i : Fin es.length) : Fin {k} :=
  {array(owners,f"Fin {k}")}[i.val]!

private theorem bridgeless : IsBridgeless G := by
  apply listed_bridgeless es trees valid
  intro p hp
  obtain ⟨i,hi⟩ := List.get_of_mem hp
  have cover : ∀ j : Fin es.length, (trees (edgeOwner j)).Avoid (es.get j) := by decide +kernel
  exact ⟨edgeOwner i,hi ▸ cover i⟩
""")
    if n in (87, 93):
        owners = [choices[("v", v)] for v in range(n)]
        pieces.append(f"""private def leafOwner (v : Fin {n}) : Fin {k} :=
  {array(owners,f"Fin {k}")}[v.val]!

private theorem biconnected : IsBiconnected G := by
  apply listed_biconnected es trees (by decide +kernel) valid
  have cover : ∀ z, (trees (leafOwner z)).Leaf z := by decide +kernel
  exact fun z => ⟨_,cover z⟩
""")
    if n in (73, 93):
        rank = trees[0][2]
        color = ["true" if v % 2 else "false" for v in rank]
        assert all(color[u] != color[v] for u, v in edges)
        pieces.append(f"""private def color (i : Fin {n}) : Bool := {array(color,"Bool")}[i.val]!

private theorem bipartite : IsBipartite G := by
  apply listed_coloring es color
  have ok := List.all_eq_true.mp (by decide +kernel : es.all (fun p => decide (color p.1≠color p.2))=true)
  exact fun p hp => of_decide_eq_true (ok p hp)
""")
    pred, witness = {
        46: ("True", "True.intro"), 62: ("IsBridgeless H", "bridgeless"),
        73: ("IsBipartite H", "bipartite"), 87: ("IsBiconnected H", "biconnected"),
        93: ("IsBridgeless H ∧ IsBipartite H ∧ IsBiconnected H", "⟨bridgeless,bipartite,biconnected⟩")
    }[n]
    pieces.append(f"""theorem sharp : Explicit edges{n} (fun {'_' if n==46 else 'H'} [_] => {pred}) := by
  apply explicit_of_numbers es degree _ counts (tree0.connected valid0)
    (by decide +kernel) ⟨{degree.index(2)},by decide +kernel⟩
    ⟨{degree.index(5)},by decide +kernel⟩ (by decide +kernel) {witness}

end Zagreb.Witness{n}""")
    result = "\n".join(pieces).replace("public import ZagrebLean.WitnessTools\n", "public import ZagrebLean.WitnessTools\nimport Mathlib.Tactic.FinCases\n") if k > 1 else "\n".join(pieces)
    out = LEAN / "ZagrebLean" / f"Witness{n}.lean"
    out.write_bytes((result + "\n").encode())
    print(f"{n} vertices, {len(edges)} edges, {k} spanning trees")


if __name__ == "__main__":
    for n, stem in FILES.items():
        certificate(n, stem)
