# Sharp order bounds for bipartite and bridgeless Zagreb counterexamples

Haohe Chen

[![v1.0.0 DOI 10.5281/zenodo.24661969](https://zenodo.org/badge/DOI/10.5281/zenodo.24661969.svg)](https://doi.org/10.5281/zenodo.24661969)

For a finite connected simple graph with minimum degree 2 and maximum degree 5, put $D=mM_1-nM_2$. A strict counterexample has $D>0$. The smallest bipartite example has **73 vertices**, and a planar bipartite example exists at **every order from 73**. Requiring a bipartite graph to survive deletion of any edge raises the minimum to **93**.

[Research manuscript](proofs/manuscript.md) · [Review PDF](proofs/manuscript.pdf) · [Self-contained TeX source](proofs/manuscript.tex) · [简体中文](README_zh.md) · [Priority record](proofs/priority.md)

| Graph class | Minimum order | Labelled planar, triangle-free witness |
|---|---:|---|
| Connected | 46 | [67 edges](witnesses/graph46.edges) |
| Planar | 46 | [Same graph](witnesses/graph46.edges) |
| Triangle-free | 46 | [Same graph](witnesses/graph46.edges) |
| Bipartite | 73 | [107 edges](witnesses/graph73.edges) |
| Planar bipartite | 73 | [Same graph](witnesses/graph73.edges) |
| Bridgeless | 62 | [91 edges](witnesses/bridgeless62.edges) |
| Biconnected | 87 | [127 edges](witnesses/biconnected87.edges) |
| Bridgeless bipartite | 93 | [136 edges](witnesses/biconnected_bipartite93.edges) |
| Biconnected bipartite | 93 | [Same graph](witnesses/biconnected_bipartite93.edges) |

Every connected extremizer at 46 and every bipartite extremizer at 73 has a forced bridge. The 62-vertex bridgeless extremizers have a cut vertex of degree four. The 93-vertex construction survives deletion of any single vertex.

## Reproduce

From the repository root, with Python 3.12+ and uv, run

~~~sh
uv run scripts/reproduce.py
~~~

The command regenerates the release in a temporary directory and compares every certificate byte-for-byte. Two independent integer searches agree at all 110 orders from 6 through 115 in seven columns, comparing each complete sorted list of ten-cell tables, its length and its SHA-256. The raw-graph verifier checks 47 edge lists, all 6,387 single-edge deletions and all 4,330 single-vertex deletions. It saves a two-coloring or an odd cycle and a planar rotation system for each graph. An unrestricted pairing bound and degree-class cuts eliminate candidates. The manuscript proves the thresholds without running either enumeration. [Per-order tables](witnesses/search.json) · [Raw-graph certificates](witnesses/verification.json)

To check the shipped graphs without regenerating them, run

~~~sh
uv run scripts/verify_all.py
~~~

To construct and verify a single member of the infinite family, choose any $n\ge73$. For example,

~~~sh
python scripts/make_witnesses.py --order 111 --out-dir build
uv run scripts/verify_all.py --file build/graph111.edges
~~~

## Lean verification

The five sharp orders and the three forced separations also have kernel-checked proofs over Mathlib's finite simple graphs. The Lean project checks the five labelled edge lists and reports the axioms of all nine theorems. With elan and Python installed, run the following command from the repository root. [Formalization and theorem index](lean/README.md) · [Release build output](lean/build.txt)

~~~sh
python lean/scripts/replay.py
~~~

## Why the boundaries differ

In the expansion of $60D$ by unordered pairs of edge types, only the product $2e_{25}e_{33}$ has a positive coefficient. A small edge budget leaves very few ways to join the degree-three vertices to the rest. At 73 a unique edge joins degrees two and four across a cut. At 62 the two sides have two connections each, all through the same degree-four vertex. At 93 a two-edge switch joins a subdivided hub cycle to an even prism, preserving both the coloring and vertex biconnectivity.

The infinite planar bipartite construction joins an odd cycle of hubs, whose parallel edges have each been subdivided, to a cubic bipartite block by a path of length two. Two choices of hub count give orders $73+2t$ and $74+2t$, with respective gaps $2+3t$ and $2+2t$ for all integers $t\ge0$. Thus the least eventual threshold is $N_0=73$.

## Relation to previous work

Ghalavand posed the general order question. Husain obtained the sharp connected threshold 46, its first profile, and all general orders from 46. Husain's supplementary report records the order-46 bridge and older switch-based upper bounds at 115 and eventually 127. Schubr gives the planar spectrum from 46 and an explicit bridge decomposition of the first extremizers. The sharp subclass boundaries and sharp planar bipartite spectrum above were not found in the three specified sources. The priority record distinguishes earlier implications from the theorems explicitly stated there. [Ghalavand](https://doi.org/10.46793/match.96-2.04725) · [Husain project and supplement](https://github.com/adnanrh/experiment-004-zagreb-indices/tree/d370bd622922b91a90ff863e8030bc0ef8907127) · [Schubr manuscript](https://research.luminaryoddities.org/counting-smallest-counterexamples-zagreb-index-inequality/v/1/files/Zagreb_Inequality_Smallest_Counterexamples.pdf)

## Cite the software release

Chen, H. (2026). *Sharp order bounds for bipartite and bridgeless Zagreb counterexamples* (v1.0.0) [Computer software]. Zenodo. [DOI 10.5281/zenodo.24661969](https://doi.org/10.5281/zenodo.24661969)

~~~bibtex
@software{chen2026zagreb,
  author    = {Chen, Haohe},
  title     = {Sharp order bounds for bipartite and bridgeless {Zagreb} counterexamples},
  year      = {2026},
  version   = {v1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24661969}
}
~~~

## Repository

- [proofs/](proofs/) contains the manuscript, its standalone LaTeX and PDF versions, and the scope of the literature check. The TeX source compiles directly with pdfLaTeX. With TeX installed, run `uv run scripts/typeset.py` to rebuild the paper from Markdown.
- [scripts/search.py](scripts/search.py) enumerates degree counts and stubs. [scripts/check_bound.py](scripts/check_bound.py) enumerates exceptional edge counts and independently solves the color and cut constraints.
- [scripts/make_witnesses.py](scripts/make_witnesses.py), [scripts/verify_all.py](scripts/verify_all.py) and [scripts/reproduce.py](scripts/reproduce.py) generate, independently check, and replay the release.
- [witnesses/](witnesses/) contains the five extremal examples, the even spectrum seed, and all other spectrum samples through 115. Files named **graph** followed by an order of at least 73 are members of the connected bipartite spectrum family. The separately named examples at 87 and 93 attain stronger connectivity.
- [archive/phase2/](archive/phase2/) preserves the eight original research files. Both original labelled witnesses are byte-identical to the corresponding release edge lists.
- [CITATION.cff](CITATION.cff) supplies citation metadata. The repository uses the [MIT license](LICENSE).
