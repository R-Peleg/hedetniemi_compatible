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
| Wide colourings are excluded when `χ ≥ 5` | `Compatible.not_isWide` | from Tardif 2023 |
| Odd girth at most `4⌈log₂ N⌉ + 1` when `χ ≥ 5` | `Compatible.exists_closed_walk` | corollary |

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

`hedetniemi` merges all of them for use here.
