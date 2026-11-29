# Zagreb inequalities in Lean 4

With [elan](https://github.com/leanprover/elan) on the path and Python 3.12 or later, run this command from the **repository root**.

```sh
python lean/scripts/replay.py
```

The runner checks both statement hashes and all five edge lists, fetches the Mathlib cache for the imports used by this project, clears this package's compiled outputs, runs `lake build`, and checks the nine dependency reports. Its log is `lean/.lake/last-build.txt`. The [archived build](build.txt) records the release run. From this directory, `lake build` builds the library directly.

## Statements and scope

The project pins Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Defs.lean](ZagrebLean/Defs.lean) defines the indices and graph predicates on Mathlib's `SimpleGraph`. [Target.lean](ZagrebLean/Target.lean) fixes the universe-polymorphic statements and the five literal edge lists. The hashes of both files are recorded in [locked.sha256](locked.sha256).

| Export in namespace `Zagreb` | Conclusion |
|---|---|
| `connected_min_ge_46` | A connected strict counterexample has at least 46 vertices. |
| `order46_has_bridge` | Every 46-vertex counterexample has a bridge. |
| `bridgeless_min_ge_62` | A bridgeless counterexample has at least 62 vertices. |
| `order62_has_cut_vertex` | Every bridgeless 62-vertex counterexample has a cut vertex. |
| `bipartite_min_ge_73` | A bipartite counterexample has at least 73 vertices. |
| `order73_bipartite_has_bridge` | Every bipartite 73-vertex counterexample has a bridge. |
| `biconnected_min_ge_87` | A vertex-biconnected counterexample has at least 87 vertices. |
| `bridgeless_bipartite_min_ge_93` | A bridgeless bipartite counterexample has at least 93 vertices. |
| `five_sharp_witnesses` | All five labelled edge lists attain their respective bounds. The 93-vertex graph is also vertex-biconnected. |

All statements assume minimum degree two and maximum degree five. [Proof.lean](ZagrebLean/Proof.lean) exports the nine theorems and prints the axioms of each. The infinite bipartite spectrum, planarity and triangle-freeness are treated in the [manuscript](../proofs/manuscript.md). The formalized scope is the table above.

## How the proofs work

[CountingTools](ZagrebLean/CountingTools.lean) and [Profile](ZagrebLean/Profile.lean) count both ends of each unordered edge, recovering degree incidences and the two Zagreb indices. [PairIdentity](ZagrebLean/PairIdentity.lean) proves the identity for an arbitrary list of cells. [Arithmetic](ZagrebLean/Arithmetic.lean) applies it to all ten types and proves the strict budget `4W < 3n`. [Minimization](ZagrebLean/Minimization.lean) derives the nine integral rows of Table 1 and their bounds using the translated variables and the seven possible small values of the first variable.

[Cuts](ZagrebLean/Cuts.lean) proves the consequences of a one-edge cut and the effect of deleting the unique degree-four vertex. [Colors](ZagrebLean/Colors.lean) counts directed incidences in a two-coloring to obtain the signed degree-three identity and the mixed cut. [LowerBounds](ZagrebLean/LowerBounds.lean) combines these results for arbitrary finite vertex types.

For each witness, [ListGraphs](ZagrebLean/ListGraphs.lean) relates the raw edge pairs to Mathlib's neighbor and edge finsets. [Trees](ZagrebLean/Trees.lean) proves connectivity by induction on a parent rank. Edge deletion uses a certified tree avoiding the edge. Vertex deletion uses a certified tree in which the deleted vertex is a leaf distinct from the root. Lean checks all parent edges, rank inequalities, certificate coverage, degrees, both indices, and the two requested colorings. The certificate generator is deterministic and its output can be regenerated with `python lean/scripts/make_certificates.py` from the repository root. The build reads the checked-in Lean data.

[SanityCheck](ZagrebLean/SanityCheck.lean) checks the indices on the complete graph of order four, colors the four-cycle, excludes a coloring of the three-cycle, and verifies a bridge and cut vertex in a three-vertex path.
