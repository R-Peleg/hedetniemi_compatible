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

"Note" means the unpublished note *Hedetniemi compatible graphs*, an earlier session of this project.

Statements, human proofs and references: [docs/theorems.md](docs/theorems.md).

## Layout

* `HedetniemiCompatible/`: results about compatibility. `Audit.lean` checks the axioms.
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

`hedetniemi` merges all of them for use here.
