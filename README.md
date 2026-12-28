# Hedetniemi-compatible graphs

Hedetniemi's conjecture, `χ(G × H) = min(χ(G), χ(H))`, is false (Shitov 2019). This Lean 4 / Mathlib
project asks which finite graphs `G` never take part in a counterexample.

| Result | Lean | Status |
| --- | --- | --- |
| Definitions | `Compatible`, `WeaklyCompatible` | |
| Compatible iff `χ(K_n^G) ≤ n`, `n = χ(G) - 1` | `compatible_iff_colorGraph` | known |
| Only `H` with `χ(H) = χ(G)` matter | `compatible_iff_forall_chromaticNumber_eq` | likely folklore |
| `χ(G) ≤ 4` is sufficient | `compatible_of_chromaticNumber_le_four` | El-Zahar–Sauer 1985 |
| Clique/component condition is sufficient | `compatible_of_components` | not found in the literature |
| Any two disjoint edges joined by an edge | `compatible_of_turzik` | Turzík 1983 |
| `R ∨ K_j` with `χ(R) = 4` | `compatible_join_complete` | not found in the literature |
| Clique of size `χ - 4` with non-3-colourable common neighbourhood | `compatible_of_clique_neighbors` | not found in the literature |
| Joins of connected graphs with `χ ≤ 3` | `Robust.join`, `Robust.compatible` | not found in the literature |
| Hubs of odd wheels are frozen | `frozen_hubVertices` | not found in the literature |
| Recursive sufficient condition | `sectional_of_components` | not found in the literature |
| Skeleton theorem: components outside a clique skeleton are bipartite or of low degree | `compatible_of_skeleton` | note |
| Vertices of degree `≥ χ` lie in `(χ-1)`-cliques | `compatible_of_degree` | note |
| Sets of weight `≥ 1/(χ-1)` are joined by edges | `Expanding.compatible` | note |
| `d`-regular with `χ < 2 + d/λ` | `compatible_of_spectralBound` | note |
| Compatible graphs of any `χ` and large girth; no finite basis | `exists_compatible_large_girth`, `no_finite_basis` | note |
| Both hypotheses above survive adding a cone vertex | `SkeletonCondition.cone`, `Expanding.cone` | note |
| Wide colourings are excluded when `χ ≥ 5` | `Compatible.not_isWide` | from Tardif 2023 |
| Odd girth at most `4⌈log₂ N⌉ + 1` when `χ ≥ 5` | `Compatible.exists_closed_walk` | corollary |
| `K(2k + r, k)` is incompatible, `r ≥ 3`, `k` large; `r = 3`, `k ≥ 32767` | `not_compatible_kneser`, `not_compatible_kneser_three` | note |
| Hajós sums at a pinned-incompatible vertex are incompatible | `not_compatible_hajosSum` | note |
| Critical with `ω = χ - 1` is not sufficient | `exists_critical_not_compatible_clique` | note |
| Large odd girth is never sufficient for `χ ≥ 5` | `exists_not_compatible_large_odd_girth` | note |
| `4`-chromatic graphs have colour-symmetric selectors | `GraphCity.Selector.hasSelector_three` | strengthens El-Zahar–Sauer 1985 |
| `R ∨ S` with `χ(R) = 4` and `S` robust, e.g. an odd cycle | `compatible_join_of_four`, `compatible_join_four_three` | not found in the literature |
| Compatible with `ω ≥ χ - 1` ⇒ all iterated cones are compatible | `Compatible.join_top` | not found in the literature |
| `5`-chromatic, no independent set separates two odd cycles ⇒ `G ∨ K_j` is compatible for large `j` | `compatible_join_top_of_unseparated` | not found in the literature |
| `K(2k + 3, k) ∨ K_j` is compatible for large `j`; so a cone can be compatible over an incompatible graph | `compatible_kneser_three_join_top`, `exists_compatible_cone_not_compatible` | not found in the literature |
| `K(m, 2)` is compatible for all `m` | `compatible_kneser_two` | not found; a case of a conjecture of the note |
| A Hajós sum with `K_{n+1}` is compatible iff the other graph is not pinned-incompatible | `compatible_hajosSum_top_iff` | not found in the literature |
| Pinned-incompatible critical graphs exist iff incompatible critical graphs with `ω = χ - 1` do | `exists_pinned_iff_exists_clique` | not found in the literature |
| Clique of size `χ - 4` joined to an odd cycle, e.g. `χ = 5` with an odd wheel: `G ∨ K_j` is compatible iff `χ(K_n^G) ≤ n + j`, `n = χ(G) - 1` | `compatible_join_top_iff_of_hasHub` | not found in the literature |
| The same graphs: if `G` is compatible, so are its iterated cones | `Compatible.join_top_of_hasHub` | not found in the literature |
| Graphs of large chromatic number without selectors, even with extra colours | `GraphCity.Selector.exists_not_hasSelector` | not found in the literature |
| **Every graph:** `G ∨ K_j` is compatible for all `j ≥ 64 \|V(G)\|^3` | `compatible_join_top_of_cubic_le` | not found in the literature |
| `G` compatible ⇒ `G ∨ K_j` compatible for all `j ≥ J(χ(G))` | `exists_forall_compatible_join_top` | not found in the literature |
| `χ(G) = 5`: `G ∨ K_j` is compatible for `j ≥ χ(K_4^G) + 5`, and for `j ≥ 8` if `G` is compatible | `compatible_join_top_of_five`, `Compatible.join_top_of_five` | not found in the literature |
| `χ(G) = 5`, `G` compatible, any four vertices of some odd cycle have a common neighbour ⇒ all `G ∨ K_j` compatible | `Compatible.join_top_of_hasSharedHub` | not found in the literature |
| Compatible graphs need not have selectors | `exists_compatible_not_hasSelector` | not found in the literature |

"Note" means the unpublished note *Hedetniemi compatible graphs*, an earlier session of this project.

Statements, human proofs and references: [docs/theorems.md](docs/theorems.md).

Conjectures and partial results: [HedetniemiCompatible/Conjectures/](HedetniemiCompatible/Conjectures/README.md).

## Layout

* `HedetniemiCompatible/`: results about compatibility. `Audit.lean` checks the axioms.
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

## GraphCity branches

Each branch builds on its own against GraphCity's `master` pins. Open pull requests in this order;
a stacked branch contains its base.

| Branch | Content | Based on |
| --- | --- | --- |
| `feat/categorical-product` | Product, universal property, `χ(G × H) ≤ min` | `master` |
| `feat/graph-join` | Join, `χ(G ∨ H) = χ(G) + χ(H)`, induced subgraphs of given `χ` | `master` |
| `feat/periodic-walks` | Odd periodic walks and bipartiteness | `master` |
| `feat/exponential-graph` | `K^G` and its adjunction | `feat/categorical-product` |
| `feat/clique-rigidity` | Product colourings are constant over `n`-cliques | `feat/categorical-product` |
| `feat/el-zahar-sauer` | `K_3` is multiplicative, section form | `feat/categorical-product`, `feat/periodic-walks` |
| `feat/wide-colorings` | Tardif's theorem | `feat/exponential-graph` |
| `feat/touching-families` | Touching families, Turzík's theorem | `feat/exponential-graph` |
| `feat/expander-mixing` | Expander mixing lemma | `master` |
| `feat/degree-choosability` | Brooks' theorem; Borodin and Erdős–Rubin–Taylor | `master` |
| `feat/list-rigidity` | List colourings of products over Gallai trees | `feat/clique-rigidity`, `feat/degree-choosability` |
| `feat/hajos-sum` | Hajós sums of critical graphs | `master` |
| `feat/sparse-expanders` | `k`-colourable expanders of large girth | `master` |
| `feat/pinned-shitov` | Pinned version of Shitov's counterexample | `feat/exponential-graph` |
| `feat/octahedral-tucker` | Octahedral Tucker lemma | `master` |
| `feat/kneser-graphs` | Kneser graphs, Lovász's theorem | `feat/octahedral-tucker` |
| `feat/kneser-wide` | Wide colourings of Kneser graphs | `feat/wide-colorings`, `feat/kneser-graphs` |
| `feat/big-families` | Families of vertex sets that touch and decide every bipartition | `master` |
| `feat/color-selectors` | Selectors, cones, touching families, large cliques | `feat/exponential-graph`, `feat/graph-join` |
| `feat/selector-three` | Colour-symmetric El-Zahar–Sauer theorem | `feat/color-selectors`, `feat/big-families`, `feat/el-zahar-sauer` |
| `feat/selector-four` | Selectors at level four with extra colours | `feat/color-selectors`, `feat/big-families` |
| `feat/kneser-connected` | Kneser graphs are connected | `feat/kneser-graphs` |
| `feat/kneser-separation` | Potentials on cube layers; independent sets do not separate odd cycles in `K(m, k)` | `feat/kneser-graphs` |
| `feat/kneser-pairs` | Colour classes and selectors of `K(m, 2)` | `feat/kneser-graphs`, `feat/color-selectors` |
| `feat/shift-graphs` | Shift graphs of tuples and their chromatic number | `master` |
| `feat/selector-hub` | Selectors from a clique joined to an odd cycle | `feat/selector-three` |
| `feat/selector-sweep` | Sweeps, graphs without selectors at level four | `feat/color-selectors`, `feat/shift-graphs` |
| `feat/selector-shared-hub` | Selectors from common neighbours of four vertices | `feat/selector-hub` |
| `feat/polynomial-hash` | Separating families and hash functions from polynomials | `master` |
| `feat/cone-codes` | Colouring `K_{n+j}^{G ∨ K_j}` by codes | `feat/exponential-graph`, `feat/graph-join` |
| `feat/cone-bounds` | Explicit bounds for `j` | `feat/cone-codes`, `feat/polynomial-hash` |
| `feat/cone-codes-four` | The case of graphs which are not `4`-colourable | `feat/selector-hub`, `feat/cone-codes` |

`hedetniemi` merges all of them for use here.
