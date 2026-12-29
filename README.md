# Hedetniemi-compatible graphs

Hedetniemi's conjecture, `χ(G × H) = min(χ(G), χ(H))`, is false (Shitov 2019). This Lean 4 / Mathlib
project asks which finite graphs `G` never take part in a counterexample. Following Sauer and Zhu (1992), we call them *persistent*.
Earlier versions said *compatible*.

| Result | Lean | Status |
| --- | --- | --- |
| Definitions | `Persistent`, `WeaklyPersistent` | |
| Persistent iff `χ(K_n^G) ≤ n`, `n = χ(G) - 1` | `persistent_iff_colorGraph` | known |
| Only `H` with `χ(H) = χ(G)` matter | `persistent_iff_forall_chromaticNumber_eq` | likely folklore |
| `χ(G) ≤ 4` is sufficient | `persistent_of_chromaticNumber_le_four` | El-Zahar–Sauer 1985 |
| Clique/component condition is sufficient | `persistent_of_components` | not found in the literature |
| Any two disjoint edges joined by an edge | `persistent_of_turzik` | Turzík 1983 |
| `R ∨ K_j` with `χ(R) = 4` | `persistent_join_complete` | not found in the literature |
| Clique of size `χ - 4` with non-3-colourable common neighbourhood | `persistent_of_clique_neighbors` | not found in the literature |
| Joins of connected graphs with `χ ≤ 3` | `Robust.join`, `Robust.persistent` | not found in the literature |
| Hubs of odd wheels are frozen | `frozen_hubVertices` | not found in the literature |
| Recursive sufficient condition | `sectional_of_components` | not found in the literature |
| Skeleton theorem: components outside a clique skeleton are bipartite or of low degree | `persistent_of_skeleton` | note |
| Vertices of degree `≥ χ` lie in `(χ-1)`-cliques | `persistent_of_degree` | note |
| Sets of weight `≥ 1/(χ-1)` are joined by edges | `Expanding.persistent` | note |
| `d`-regular with `χ < 2 + d/λ` | `persistent_of_spectralBound` | note |
| Persistent graphs of any `χ` and large girth; no finite basis | `exists_persistent_large_girth`, `no_finite_basis` | note |
| Both hypotheses above survive adding a cone vertex | `SkeletonCondition.cone`, `Expanding.cone` | note |
| Wide colourings are excluded when `χ ≥ 5` | `Persistent.not_isWide` | from Tardif 2023 |
| Odd girth at most `4⌈log₂ N⌉ + 1` when `χ ≥ 5` | `Persistent.exists_closed_walk` | corollary |
| `K(2k + r, k)` is nonpersistent, `r ≥ 3`, `k` large; `r = 3`, `k ≥ 32767` | `not_persistent_kneser`, `not_persistent_kneser_three` | note |
| Hajós sums at a pinned-incompatible vertex are nonpersistent | `not_persistent_hajosSum` | note |
| Critical with `ω = χ - 1` is not sufficient | `exists_critical_not_persistent_clique` | note |
| Large odd girth is never sufficient for `χ ≥ 5` | `exists_not_persistent_large_odd_girth` | note |
| `4`-chromatic graphs have colour-symmetric selectors | `GraphCity.Selector.hasSelector_three` | strengthens El-Zahar–Sauer 1985 |
| `R ∨ S` with `χ(R) = 4` and `S` robust, e.g. an odd cycle | `persistent_join_of_four`, `persistent_join_four_three` | not found in the literature |
| Persistent with `ω ≥ χ - 1` ⇒ all iterated cones are persistent | `Persistent.join_top` | not found in the literature |
| `5`-chromatic, no independent set separates two odd cycles ⇒ `G ∨ K_j` is persistent for large `j` | `persistent_join_top_of_unseparated` | not found in the literature |
| `K(2k + 3, k) ∨ K_j` is persistent for large `j`; so a cone can be persistent over a nonpersistent graph | `persistent_kneser_three_join_top`, `exists_persistent_cone_not_persistent` | not found in the literature |
| `K(m, 2)` is persistent for all `m` | `persistent_kneser_two` | not found; a case of a conjecture of the note |
| A Hajós sum with `K_{n+1}` is persistent iff the other graph is not pinned-incompatible | `persistent_hajosSum_top_iff` | not found in the literature |
| Pinned-incompatible critical graphs exist iff nonpersistent critical graphs with `ω = χ - 1` do | `exists_pinned_iff_exists_clique` | not found in the literature |
| Clique of size `χ - 4` joined to an odd cycle, e.g. `χ = 5` with an odd wheel: `G ∨ K_j` is persistent iff `χ(K_n^G) ≤ n + j`, `n = χ(G) - 1` | `persistent_join_top_iff_of_hasHub` | not found in the literature |
| The same graphs: if `G` is persistent, so are its iterated cones | `Persistent.join_top_of_hasHub` | not found in the literature |
| Graphs of large chromatic number without selectors, even with extra colours | `GraphCity.Selector.exists_not_hasSelector` | not found in the literature |
| **Every graph:** `G ∨ K_j` is persistent for all `j ≥ 64 \|V(G)\|^3` | `persistent_join_top_of_cubic_le` | not found in the literature |
| The same for `j ≥ w(w + n)L`, where `w = \|V(G)\|`, `χ(G) = n + 1`, `n + j < 2^L`: about `w^2 log w` cones | `persistent_join_top_of_order` | not found in the literature |
| `G` persistent ⇒ `G ∨ K_j` persistent for all `j ≥ J(χ(G))` | `exists_forall_persistent_join_top` | not found in the literature |
| `χ(G) = 5`: `G ∨ K_j` is persistent for `j ≥ χ(K_4^G) + 5`, and for `j ≥ 8` if `G` is persistent | `persistent_join_top_of_five`, `Persistent.join_top_of_five` | not found in the literature |
| `χ(G) = 5`, `G` persistent, any four vertices of some odd cycle have a common neighbour ⇒ all `G ∨ K_j` persistent | `Persistent.join_top_of_hasSharedHub` | not found in the literature |
| Few vertices, `χ ≤ 2^L`: `17 (\|V(G)\| - χ)^2 L ≤ χ`, or `\|V(G)\| ≤ χ + 2` | `persistent_of_sq_card_sub_le`, `persistent_of_card_le_add_two` | not found in the literature |
| **Few edges**, `χ = n + 1 ≤ 2^L`: `\|E(G)\| ≤ n(n+1)/2 + n √((n+1)/(68L))`, or `2\|E(G)\| < n(n+4)` | `persistent_of_sq_card_edgeFinset_sub_le`, `persistent_of_card_edgeFinset_lt` | not found in the literature |
| **Not sufficient:** for each `χ ≥ 9`, nonpersistent graphs with exactly `N` vertices for all `N ≥ χ + 2(√χ + 2)^2`, and with exactly `E` edges for all `E ≥ (5/2)χ^2 + 11χ(√χ + 2)` | `exists_not_persistent_card_eq`, `exists_not_persistent_card_edgeFinset_eq` | construction of Wrochna 2020 with cones |
| Few missing edges: `m` nonadjacent pairs, `10 m^2 L ≤ \|V(G)\| ≤ 2^L` | `persistent_of_sq_card_compl_le` | not found in the literature |
| Many edges: more than the Turán graph with `χ - 1` parts | `persistent_of_card_turanGraph_lt` | from Turán 1941 |
| Minimum degree more than `(3n - 4)/(3n - 1) \|V(G)\|`, `χ = n + 1` | `persistent_of_lt_minDegree` | from Andrásfai–Erdős–Sós 1974 |
| **Surfaces:** `χ(G) = h - q` with `h` the Heawood number and `60(q + 1)^2 L + 4(q + 1) ≤ χ(G) ≤ 2^L` | `persistent_of_heawood` | not found in the literature |
| **Not sufficient:** vertex-transitive with `χ(G) = \|V(G)\|/α(G)`, so `χ` equals the fractional and the circular chromatic number | `exists_not_persistent_vertexTransitive` | not found in the literature |
| **Not sufficient:** degeneracy `χ - 1`, the least possible value | `exists_isDegenerate_not_persistent` | not found in the literature |
| **Not sufficient:** tree-width `χ + 1`; the least possible value is `χ - 1` | `exists_not_persistent_eliminationWidth` | not found in the literature |
| **Spectral gap:** all eigenvalues of the random walk, except the trivial one, have absolute value at most `1/(χ - 2)` | `persistent_of_walkEigenvalue_adjMatrix` | not found in the literature |
| **Vertex expansion:** sets with at least `N/(χ-1)` of the `N` vertices have at least `(1 - 1/(χ-1)) N` neighbours | `persistent_of_card_neighbors` | not found in the literature |
| **These bounds are sharp:** `1/(χ - 2) + ε` is not sufficient for any `ε > 0` and large `χ`, even if the second eigenvalue is at most `ε` and the conductance at least `(1 - ε)/2` | `exists_not_persistent_expander` | not found in the literature |
| **Not sufficient:** Hoffman's bound, or the vector chromatic number, is equal to `χ` | `exists_not_persistent_hoffman` | not found in the literature |
| Persistent graphs need not have selectors | `exists_persistent_not_hasSelector` | not found in the literature |
| In a colouring with `χ` colours of a persistent graph, `χ ≥ 5`, some walk of length 7 has ends of the same colour; for `χ ≥ 6` also some walk of length 5 | `Persistent.exists_walk_seven`, `Persistent.exists_walk_five` | [notes]; Wrochna 2020 for length 5 with a weaker bound |
| Reduction to lists of colours outside the `(χ-1)`-cliques | `persistent_iff_extensions`, `persistent_of_list_tests` | [notes], extended |
| Joins of graphs with selectors and graphs with partial selectors | `persistent_join_of_partialSelector` | [notes], extended |
| Every finite `X` has a graph of large girth which is persistent iff `X` is; nonpersistent graphs of any girth and `χ ≥ 5` | `exists_large_girth_persistent_iff`, `exists_not_persistent_large_girth` | [notes] |
| **Random graphs** `G(N, D/N)`, conditioned on `χ = k` and on large girth, are persistent with probability tending to 1 | `tendsto_persistent` | [notes], with explicit `D` |
| Persistent graphs all of whose critical subgraphs with the same `χ` are nonpersistent | `exists_connected_persistent_critical` | [notes] |
| **Characterizations** with `χ - 1` linear orders on tuples of closed sets, and with marked trees | `persistent_iff_orders`, `persistent_iff_exists_tree` | [notes] |
| A nonpersistent `G` has a partner with at most `b^\|V(G)\|` vertices, `b < χ - 1` | `exists_small_partner_of_not_persistent` | [notes], with a smaller `b` |
| **Kneser graphs:** every induced subgraph of `K(m, 2)` with chromatic number `m - 2` is persistent; which ones these are | `persistent_induce_kneser`, `tfae_kneser_deletion` | [notes], shorter proof |
| **Small tests are not sufficient:** a persistent and a nonpersistent graph with the same `χ ≥ 5`, large girth, the same degrees, and the same numbers of all small subgraphs | `exists_same_tests`, `exists_large_partners` | [notes], other construction |
| **Any two sets of three vertices are joined by an edge** (so `α ≤ 2`), e.g. complements of graphs of girth at least 5 | `persistent_of_threeSets`, `Conjectures.persistent_compl` | not found in the literature |
| Vertex-transitive with `ω ≥ χ - 1` | `persistent_of_vertexTransitive` | not found; quick from Burr–Erdős–Lovász 1976 |
| Circular cliques `K_{p/q}`, and all `G` with `K_{p/q} → G`, `p/q > χ(G) - 1` | `persistent_circularClique`, `persistent_of_circularClique` | not found; quick from Burr–Erdős–Lovász 1976 |
| Line graphs of regular graphs (Vizing's theorem is a hypothesis) | `persistent_lineGraph`, `persistent_lineGraph_of_regular` | not found in the literature |
| `χ(G) = χ(G') = n + 1`: `G × G'` is persistent with `χ = n + 1` iff `G` and `G'` are; `G ⊔ G'` is iff `K_n^G × K_n^{G'}` is `n`-colourable | `persistent_product_iff`, `persistentAt_sum_iff` | not found in the literature |
| **Not sufficient:** excluding a graph with a cycle (`χ ≥ 5`); containing a graph `F` with `χ(F) < χ`, for large `χ` | `exists_not_persistent_free`, `exists_not_persistent_isIndContained` | not found in the literature |

"Note" means the unpublished note *Hedetniemi compatible graphs*, an earlier session of this project.
"[notes]" means the notes [`NOTES.md`](https://github.com/elazarg/fresh/blob/main/algebra/hedetniemi/NOTES.md) and
[`CLASSIFICATION.md`](https://github.com/elazarg/fresh/blob/main/algebra/hedetniemi/CLASSIFICATION.md) in `elazarg/fresh`, which were
written by GPT Astra. See Section 27 of [docs/theorems.md](docs/theorems.md).

Statements, human proofs and references: [docs/theorems.md](docs/theorems.md).

Conjectures and partial results: [HedetniemiCompatible/Conjectures/](HedetniemiCompatible/Conjectures/README.md).

## Layout

* `HedetniemiCompatible/`: results about persistence. `Audit.lean` checks the axioms.
* `HedetniemiCompatible/Conjectures/`: open statements with partial results.
* `graph_city/`: submodule of [GraphCity](https://github.com/R-Peleg/graph_city), branch
  `hedetniemi`, holding the generic graph theory.

## Build

```sh
git submodule update --init
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

Limiting threads keeps memory use low on small machines. Do not build Mathlib from source.
