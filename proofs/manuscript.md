# Sharp order bounds for bipartite and bridgeless Zagreb counterexamples

*Haohe Chen*

## Abstract

For a connected simple graph of minimum degree two and maximum degree five, consider the strict inequality $mM_1>nM_2$ between its Zagreb indices. We prove that the minimum order of a bipartite example is 73, and that a planar bipartite example exists at every order starting at 73. The minimum order rises to 93 when the bipartite graph is required to be bridgeless, and is still 93 under vertex biconnectivity. Without the bipartite requirement the corresponding minima are 62 and 87. Every upper bound is attained by a triangle-free planar graph. The proof reduces all ten edge types to a short list of integral profiles using an edge-degree identity, degree-class cuts and a congruence modulo three. Two independent finite enumerations and explicit labelled graphs accompany the proofs.

**Keywords.** Zagreb indices, joint degree matrix, bipartite graph, edge connectivity, extremal order.  
**Mathematics Subject Classification (2020).** 05C09, 05C40.

## 1. Statement and previous work

Throughout, graphs are finite, simple, undirected and connected, with $\delta(G)=2$ and $\Delta(G)=5$. Write $n=|V|$, $m=|E|$, $M_1=\sum_v d(v)^2$, $M_2=\sum_{vw\in E}d(v)d(w)$ and $D=mM_1-nM_2$. We call a graph with $D>0$ a counterexample. A bridgeless graph stays connected after deletion of any edge. A biconnected graph has at least three vertices and stays connected after deletion of any vertex. In this degree range these two conditions are respectively equivalent to edge connectivity two and vertex connectivity two.

Hansen and Vukičević [1] proved the normalized Zagreb inequality for maximum degree at most four. Andova, Cohen and Škrekovski [2, §5] constructed planar counterexamples, including one of order 137 in the present degree range. Ghalavand [3, Theorem 1 and §3] identified this range as the only possible exception for degree spread at most three and asked for the sharp connected threshold. Husain [4] proved the threshold 46, classified the first profile, and constructed connected examples at every order from 46. His project explicitly records the forced bridge at 46. Schubr [5, Theorems 1.1 and 4.1] proved the planar spectrum from 46 and described the bridge decomposition of all connected examples at 46.

Husain's accompanying comparison [4, supplement §§4.1–4.2] also specializes earlier switches between complete bipartite blocks to order 115 and all orders from 127. Its stated conclusions concern connected graphs. Choosing consistent block colors preserves bipartiteness, and the switch in Lemma 4.2 preserves biconnectivity. Thus examples in these subclasses already follow from earlier methods. The sharp subclass thresholds and the sharp *planar bipartite* spectrum below were not located in the three specified works. This is a statement about the sources inspected. A dated source-by-source record accompanies the repository.

**Theorem 1.1 (minimum orders).** The minimum orders are as follows. Adding planarity and triangle-freeness simultaneously leaves every entry unchanged.

| Required connectivity | No color restriction | Bipartite |
|---|---:|---:|
| Connected | 46 | 73 |
| Bridgeless | 62 | 93 |
| Biconnected | 87 | 93 |

**Theorem 1.2 (spectrum).** The orders of connected bipartite counterexamples, and of connected planar bipartite counterexamples, are exactly the integers $n\ge73$.

**Theorem 1.3 (separations at the boundary).** Every connected counterexample at 46 has a bridge of type $23$. Every bipartite counterexample at 73 has a bridge of type $24$. Every bridgeless counterexample at 62 has a cut vertex of degree four.

## 2. Edge types and the integer bound

Write $e_{ij}$ for the number of edges of unordered type $ij$, $2\le i\le j\le5$, and $n_k$ for the number of degree-$k$ vertices. Extend $e_{ij}$ symmetrically when addressing a row. The nonnegative integers satisfy

$$
k n_k=2e_{kk}+\sum_{j\ne k} e_{kj},\qquad n_2,n_5\ge1,\qquad
n=\sum_k n_k,\qquad 2m=\sum_k k n_k .
$$

Simplicity gives $e_{ii}\le\binom{n_i}{2}$ and $e_{ij}\le n_in_j$ for $i<j$. Put $x=e_{25}$, $y=e_{33}$. For a type $t=ij$ put $T_t=60/i+60/j$, $p_t=ij$, and write $e_t=e_{ij}$.

**Lemma 2.1 (edge budget).** A counterexample has $x,y>0$ and $4W<3n$, where the weights in the last row below give $W=\sum_{t\ne25,33} w_t e_t$.

| Type $t$ | 22 | 23 | 24 | 34 | 35 | 44 | 45 | 55 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_t$ | 108 | 32 | 6 | 14 | 50 | 72 | 150 | 270 |
| $B_t$ | 100 | 30 | 5 | 15 | 48 | 70 | 143 | 256 |
| $w_t$ | 100 | 30 | 5 | 14 | 48 | 70 | 143 | 256 |

*Proof.* Each vertex contributes one to the sum of inverse endpoint degrees over its incident edges. Hence $60n=\sum T_t e_t$. Also $60M_1=\sum T_t p_t e_t$ and $M_2=\sum p_t e_t$. Expansion gives the edge-degree identity

$$
60D=\sum_{s<t}(T_s-T_t)(p_s-p_t)e_s e_t .
$$

In increasing order of $p_t$, the types are $22,23,24,33,25,34,35,44,45,55$ and their $T_t$ values are $60,50,45,40,42,35,32,30,27,24$. Thus the only positive pair coefficient is that of $xy$, equal to 2. The negatives of the coefficients against $x,y$ are respectively $A_t,B_t$ as tabulated, and $w_t=\min(A_t,B_t)$. A positive gap requires $2xy>W(x+y)$ with $x,y>0$. Now $4xy\le(x+y)^2$ and $60n\ge42x+40y\ge40(x+y)$ give the claim. $\square$

For $n\le93$, the integral budget is $W\le69$. The types $22,44,45,55$ vanish. Denote the remaining exceptional multiplicities by $(a,b,c,d)=(e_{23},e_{24},e_{34},e_{35})$. We have

$$
30a+5b+14c+48d\le69,\qquad b+c=4n_4 .
$$

**Lemma 2.2 (cuts and colors).** The cut sizes of the degree-three class and of the union of degrees two and five are respectively $a+c+d$ and $a+b+d$. Both are at least one, and in a bridgeless graph both are at least two. In a bipartition let $h_L,h_R$ count boundary edges of the degree-three class according to the color of their degree-three endpoint. Then

$$
h_L-h_R=3(|L_3|-|R_3|).
$$

*Proof.* The two classes defining each cut are nonempty by $x,y>0$. Listing the crossing types gives the stated sizes. A unique crossing edge is a bridge. The degree sums of the two colors of degree-three vertices each count every $33$ edge once. Subtract them. $\square$

**Lemma 2.3 (integer minimization).** For the patterns with $d=0$ used below, Table 1 gives the least order compatible with the incidence congruences and $D>0$ in that pattern.

| $(a,b,c)$ | $(x_0,y_0)$ | $H$ | $K$ | minimizing $(u,v)$ | least $n$ |
|---|---|---:|---:|---|---:|
| $(1,0,0)$ | $(15,16)$ | 22 | 8 | $(2,5)$ | 46 |
| $(0,3,1)$ | $(15,16)$ | 24 | 10 | $(2,6)$ | 50 |
| $(0,2,2)$ | $(20,20)$ | 30 | 16 | $(2,9)$ | 62 |
| $(0,1,3)$ | $(25,24)$ | 36 | 22 | $(3,8)$ | 73 |
| $(2,0,0)$ | $(30,32)$ | 44 | 32 | $(3,11)$ | 87 |
| $(1,3,1)$ | $(30,32)$ | 46 | 36 | $(3,13)$ | 93 |
| $(0,6,2)$ | $(30,32)$ | 48 | 40 | $(3,14)$ | 97 |
| $(1,2,2)$ | $(35,36)$ | 52 | 48 | $(4,13)$ | 106 |
| $(0,5,3)$ | $(35,36)$ | 54 | 52 | $(4,14)$ | 110 |

Table 1. Each row uses $x=x_0+10u,\ y=y_0+3v,\ n=H+7u+2v,\ D=uv-K$.

*Proof.* Put $A=32a+6b+14c$, $B=30a+5b+15c$, $U=50a+45b+35c$, $C=10ab+90ac+40bc$. These last three pair coefficients follow by multiplying the corresponding differences in Lemma 2.1. Then

$$
60D=2xy-Ax-By-C,\qquad 60n=42x+40y+U .
$$

Take $x_0=B/2,\ y_0=A/2$. The incidences are $2n_2=x+a+b$, $3n_3=2y+a+c$, $4n_4=b+c$, $5n_5=x$. In particular $x\equiv x_0\pmod {10}$, since $x_0=15a+10n_4+5c$ and $b,c$ have the same parity. Also $y\equiv a+c\equiv y_0\pmod 3$. Positivity of $D$ forces $x>x_0$ and $y>y_0$. Substitution gives Table 1 with $H=(42x_0+40y_0+U)/60$ and $K=(2x_0y_0+C)/60$. For each row the minimum is $H+\min_{u\ge1}(7u+2\lfloor K/u\rfloor+2)$. It suffices to substitute $u=1,\ldots,7$ since $u\ge8$ costs at least 58 and every displayed minimizing cost is at most 56. These comparisons give unique minimizing pairs. $\square$

## 3. Sharp necessary conditions

**Proposition 3.1 (connected and bipartite minima, lower bounds).** A connected counterexample has order at least 46. At 46 its only nonzero types are $(e_{23},x,y)=(1,35,31)$. A bipartite counterexample has order at least 73. At 73 its only nonzero types are $(b,x,y,c)=(1,55,48,3)$.

*Proof.* For $n\le46$, $W\le34$. If $a>0$ then $a=1,b=c=d=0$. Otherwise the cut of the degree-three class forces $c>0$, since $d$ costs 48. The budget and $4\mid b+c$ leave only $(b,c)=(3,1)$. Table 1 gives 46 and 50. In the first row, equality in the order bound forces $(u,v)=(2,5)$.

For $n\le73$ the budget is 54. If $d>0$, there is exactly one edge out of the degree-three class. If $a>0$, then $a=1,d=0$ and $c=0$: $c=1$ entails $b\ge3$ and cost at least 59, while $c\ge2$ costs at least 58 including $a$. A single boundary edge contradicts Lemma 2.2 modulo three. Thus $a=d=0$ and $1\le c\le3$. Again $c=1$ fails the color condition. If $c=2$ then $b=2$, hence $n_4=1$. The two degree-three endpoints are adjacent to the same degree-four vertex, so $h_L-h_R=\pm2$, impossible. If $c=3$, then $b=1$. Table 1 gives 73 uniquely at $(u,v)=(3,8)$. At 46 the degree-three cut has size one, and at 73 the cut of degrees two and five has size one. This proves the two bridge assertions of Theorem 1.3. $\square$

**Proposition 3.2 (bridgeless and biconnected minima, lower bounds).** Bridgeless counterexamples require $n\ge62$, biconnected counterexamples require $n\ge87$, and bridgeless bipartite counterexamples require $n\ge93$.

*Proof.* Work through $n=93$ inclusive. Lemma 2.2 gives $\min(a+b+d,a+c+d)\ge2$. If $d=1$, the remaining budget is 21, so $a=0$ and $b,c$ must both be positive. Their smallest allowed cost is $5\cdot3+14=29$, a contradiction. Larger $d$ costs too much. With $d=0$ the following is the entire case split.

| $a$ | possibilities for $(b,c)$ |
|---:|---|
| 0 | $(2,2),(6,2),(5,3)$ |
| 1 | $(3,1),(2,2)$ |
| 2 | $(0,0)$ |

Indeed $a\le2$. For each $c$ from $\max(0,2-a)$ through $\lfloor(69-30a)/14\rfloor$, take $b\ge\max(0,2-a)$ congruent to $-c\bmod4$ with $5b\le69-30a-14c$. This gives the six entries above. By Table 1 the first possible order is 62 with $(b,c)=(2,2)$. In that pattern $n_4=1$, and removing this vertex separates all degree-three vertices from those of degrees two and five. It also has $h_L-h_R=\pm2$ in any candidate two-coloring. The pattern therefore has neither vertex biconnectivity nor bipartiteness. The first remaining row is $(a,b,c)=(2,0,0)$ at 87.

In this last row the two $23$ edges must have opposite-colored degree-three endpoints, since the possible differences are $-2,0,2$. Hence one degree-two endpoint is left and the other is right. The set $L_2\cup R_5$ contains the left endpoint. Its $25$ edges stay inside it, and just one $23$ edge leaves it. This is a nontrivial one-edge cut. The bridgeless bipartite minimum is consequently at least 93. Its unique possible row there is $(1,3,1)$, with $(x,y)=(60,71)$. At 62 and at 87 the unique rows for the asserted connectivities have $(x,y)=(40,47)$ and $(60,65)$ respectively. $\square$

## 4. Planar realizations and the infinite spectrum

Let $P_r=C_r\square K_2$ denote the prism on $2r$ vertices. Its two rings are labelled $0,\ldots,r-1$ and $r,\ldots,2r-1$ when local labels are needed. For $h\ge3$ define $H_h$ by replacing edge $i(i+1\bmod h)$ of a cycle by $2+(i\bmod2)$ paths of length two, all with distinct internal vertices. Call the old vertices hubs. The graph $H_h$ is simple, bipartite and planar. It is biconnected: one path on each segment forms a cycle, and adding a path with new interior between two distinct old vertices preserves biconnectivity, as is seen after deleting any one vertex. For even $h$ all hubs have degree five. For odd $h$ only hub 0 has degree four and there are $(5h-1)/2$ internal vertices.

**Lemma 4.1 (cubic blocks).** There is a connected simple cubic planar bipartite graph $B_s$ for every even $s\ge14$.

*Proof.* For $4\mid s$ use $P_{s/2}$. For $s\equiv2\pmod4$ take $P_{(s-6)/2}$ and a cube, remove one vertex from each, and match the three exposed neighbors of one to the three of the other in boundary order. Both prism rings have even length in these cases. Each punctured prism stays connected, every exposed neighbor has lost exactly one edge, and the order is $(s-6)+8-2=s$. Exposed neighbors on each side are monochromatic. Interchange the colors on one block if needed. The matching is drawable between the two punctures, reversing the orientation of one drawing as necessary. All new edges join distinct vertices of different blocks. $\square$

**Lemma 4.2 (two-edge switch).** In disjoint biconnected graphs delete edges $ab$ and $cd$, then add $ac,bd$. The result is simple and biconnected. The operation preserves planarity, triangle-freeness and bipartiteness when both inputs have the respective property.

*Proof.* The two added edges have distinct endpoints. Each deleted edge lay on a cycle, so each punctured block is connected. After removing an interior vertex from one block, paths in that block which formerly used its deleted edge can detour through the other block and both new edges. After removing an endpoint, the rest of its block is connected and the second new edge still joins it to the other punctured block. This proves biconnectivity. Place both deleted edges on outer faces and join the endpoint pairs across the outer face, reflecting a block if needed. No triangle can traverse the matching cut. In bipartite inputs the two exposed endpoints of each edge have opposite colors, allowing a consistent color choice. $\square$

**Proposition 4.3 (finite sharp examples).** The following examples attain the bounds of Theorem 1.1. All are planar and triangle-free.

1. **Order 46.** Subdivide a rung of $P_{10}$ by $w$ and join hub 0 of $H_7$ to $w$ by a length-two path with a new middle vertex. This is the cycle and prism construction of [5, §3], with a rung chosen for subdivision. The connecting path can be drawn in the outer face and both blocks are triangle-free.
2. **Order 62.** In $H_8$ replace a path $0,p,1$ by $0,p,z,q,1$, introducing $z,q$. Subdivide one rung of $P_{16}$, identifying its new subdivision vertex with $z$. This is a one-vertex union of biconnected planar blocks. Every edge belongs to a cycle, deletion of $z$ disconnects the result, and no triangle is created.
3. **Order 87.** Subdivide one half of a path $0,p,1$ in $H_{12}$ so it reads $0,p,q,1$. Switch the middle edge $pq$ with a rung of $P_{22}$ as in Lemma 4.2. Subdivision preserves biconnectivity and creates no triangle. The resulting graph has two edges of type $23$.
4. **Order 93, bipartite.** In $H_{13}$ choose an edge from hub 0 to a subdivision vertex. Switch it with a rung of $P_{24}$. Both inputs are biconnected and bipartite, so Lemma 4.2 applies. The switch trades one $24$ edge and one $33$ edge for one $34$ and one $23$ edge.

In items 1–4, the triples $(a,b,c)$ are respectively $(1,0,0),(0,2,2),(2,0,0),(1,3,1)$, with $(x,y)=(35,31),(40,47),(60,65),(60,71)$ and $d=0$. These profiles give the indices below. The two additional rows are the seeds of Proposition 4.4. Each row was also recomputed directly from its labelled edge list.

| $n$ | $(n_2,n_3,n_4,n_5)$ | $m$ | $M_1$ | $M_2$ | $D$ |
|---:|---|---:|---:|---:|---:|
| 46 | $(18,21,0,7)$ | 67 | 436 | 635 | 2 |
| 62 | $(21,32,1,8)$ | 91 | 588 | 863 | 2 |
| 73 | $(28,33,1,11)$ | 107 | 700 | 1026 | 2 |
| 74 | $(23,41,1,9)$ | 109 | 702 | 1034 | 2 |
| 87 | $(31,44,0,12)$ | 127 | 820 | 1197 | 1 |
| 93 | $(32,48,1,12)$ | 136 | 876 | 1281 | 3 |

**Proposition 4.4 (planar bipartite spectrum).** For $u,v$ as specified below there is a planar bipartite graph with $n=36+7u+2v$ and $D=uv-22$.

*Proof.* Join hub 0 of $H_{5+2u}$ to any vertex $w$ of $B_{18+2v}$ by a path of length two with a fresh middle vertex. Pick embeddings with the chosen vertices on outer faces. The joining path preserves simplicity, connectivity, planarity and bipartiteness. Hub 0 becomes degree five and $w$ becomes degree four. The new edge ending at $w$ has type $24$, and its three block edges have type $34$. The $5+2u$ hubs give $x=25+10u$. The cubic block contributes $y=3(18+2v)/2-3=24+3v$. The $(0,1,3)$ row of Table 1 gives the asserted order and gap.

For $u=3,\ v=8+t$ we obtain $n=73+2t,\ D=2+3t$. For $u=2,\ v=12+t$ we obtain $n=74+2t,\ D=2+2t$. Both gaps are positive for all integers $t\ge0$. The two progressions cover every $n\ge73$. Together with Proposition 3.1 this proves Theorem 1.2, including the sharp least eventual threshold $N_0=73$. Propositions 3.1–4.4 give Theorems 1.1 and 1.3. $\square$

## 5. Reproducibility and formal verification

The preceding lower bounds use only the cases displayed in Sections 2–3. A first Python enumeration fixes integral degree counts and fills all ten edge cells, pruning by the optimal unrestricted pairing of remaining stubs in opposite degree order. A second enumerates the eight exceptional multiplicities under Lemma 2.1, then $x,y$, and constructs feasible color rows independently. Both enforce degree divisibility, simple-graph capacities and cuts in the quotient by degree, or by color and degree. Candidate biconnectivity additionally checks deletion of any quotient class consisting of a single vertex. These are necessary filters. Existence at each claimed boundary follows from the explicit graphs.

At every order from 6 through 115 the two searches agree in all seven columns, including every entry of each sorted list of ten-cell tables, its length and its digest. A separate verifier reads the original edge pairs, rejects repeated pairs or loops, deletes each edge and each vertex in turn, checks a coloring or an odd cycle, and traverses every face of a planar rotation system. There are 47 labelled witnesses, including all 43 orders from 73 through 115. The two progressions in Proposition 4.4 prove the infinite assertion.

In addition, all five sharp lower bounds (46, 62, 73, 87 and 93), the three boundary separation theorems of Theorem 1.3, and the five corresponding sharp finite witnesses (including vertex biconnectivity at 87 and 93) are formally verified in Lean 4 (version 4.36.0) against mathlib. Every lower-bound theorem is quantified over arbitrary finite vertex types and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); planarity and the infinite spectrum of Theorem 1.2 remain proved in Section 4 above. All scripts, labelled edge lists, Lean 4 proofs and replay instructions are publicly available at [https://github.com/p1us-chh/zagreb-sharp-order-bounds](https://github.com/p1us-chh/zagreb-sharp-order-bounds).

## References

1. P. Hansen and D. Vukičević. *Comparing the Zagreb Indices*. Croatica Chemica Acta **80** (2007), 165–168. [Journal article](https://hrcak.srce.hr/en/12846).
2. V. Andova, N. Cohen and R. Škrekovski. *Graph Classes (Dis)satisfying the Zagreb Indices Inequality*. MATCH Commun. Math. Comput. Chem. **65** (2011), 647–658. [Journal PDF](https://match.pmf.kg.ac.rs/electronic_versions/Match65/n3/match65n3_647-658.pdf).
3. A. Ghalavand. *On a Conjecture about Comparing the First and Second Zagreb Indices of Graphs*. MATCH Commun. Math. Comput. Chem. **96** (2026), 441–452. [DOI](https://doi.org/10.46793/match.96-2.04725).
4. A. Husain. *The Sharp Order Threshold for the Zagreb-Index Inequality with Minimum Degree Two and Maximum Degree Five*. Public manuscript and project, November 2026, revision d370bd6. [Manuscript](https://github.com/adnanrh/experiment-004-zagreb-indices/blob/d370bd622922b91a90ff863e8030bc0ef8907127/manuscript/arxiv/main.pdf). [Project comparison, §§4.1–4.2](https://github.com/adnanrh/experiment-004-zagreb-indices/blob/d370bd622922b91a90ff863e8030bc0ef8907127/research/Zagreb_004_Independent_Novelty_Report.md).
5. S. Schubr. *Counting the smallest counterexamples to the Zagreb index inequality at degrees two through five*. Luminary Research Archive, public edition 1, 26 November 2026. [Manuscript](https://research.luminaryoddities.org/counting-smallest-counterexamples-zagreb-index-inequality/v/1/files/Zagreb_Inequality_Smallest_Counterexamples.pdf).
