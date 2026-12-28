# Conjectures and partial results

Nothing in this folder is needed elsewhere. Open statements are Lean definitions of type `Prop`; they
are never assumed. Every theorem here is proved, and the partial results are listed below.
"Note" is the unpublished note *Hedetniemi compatible graphs*. Section numbers refer to
[docs/theorems.md](../../docs/theorems.md).

| Statement | Lean | Status |
| --- | --- | --- |
| `G` compatible ⇒ `G ∨ K_1` compatible (note, Conjecture 2) | `ConeConjecture` | open |
| `G`, `H` compatible ⇒ `G ∨ H` compatible | `JoinConjecture` | open, implies the cone conjecture |
| Compatible graphs have selectors | `SelectorConjecture` | open, implies the cone conjecture and excludes `RepairStatement` |
| `G ∨ K_1` compatible ⇒ `G` compatible | | **false**, `exists_compatible_cone_not_compatible` |
| Every graph has a compatible iterated cone | `RepairStatement` | open question, excludes `SelectorConjecture` |
| `K(m, k)` compatible for fixed `k`, large `m` (note, Conjecture 3) | `KneserConjecture` | open for `k ≥ 3` |
| `α(G) ≤ 2` ⇒ compatible (note, Conjecture 4) | `IndependenceTwoConjecture` | open |
| Pinned-incompatible `(n+1)`-critical graphs for all `n ≥ 4` (note, Conjecture 5) | `PinningConjecture` | open, true for large `n` |
| Incompatible `(n+1)`-critical graphs with `K_n`, for all `n ≥ 4` | `CliqueConjecture` | equivalent to the previous one |

## Cones and joins: [Cone.lean](Cone.lean)

The cone conjecture holds for `G` if one of the following is true.
* `χ(G) ≤ 4`.
* `ω(G) ≥ χ(G) - 1`.
* `G` contains a clique of size `χ(G) - 4` completely joined to a connected non-bipartite subgraph
  (20.3). For `χ(G) = 5` this means that `G` contains an odd wheel. So for `χ = 5` the open case is that
  of graphs in which all neighbourhoods are bipartite.
* `G` has a selector (Section 15): robust graphs, expanding graphs, Turzík's condition, `K(m, 2)`.
* `G` satisfies the hypothesis of the skeleton theorem (14.2).

More generally `G ∨ H` is compatible if `G` has a selector and `H` is `(χ(H) - 1)`-robust (15.4). The
first open join is that of two `4`-chromatic graphs. If a map uses at most three colours on each side,
one has to choose on which side to read off the colour, and we do not know a consistent choice.

## Repair by cones: [Repair.lean](Repair.lean)

Does every finite graph have a compatible iterated cone? This is true for
* connected `5`-chromatic graphs in which no independent set separates two odd cycles (17.1), for example
  the incompatible graphs `K(2k + 3, k)`;
* graphs which contain a clique of size `χ(G) - 4` completely joined to a connected non-bipartite
  subgraph (20.2), for example if `ω(G) ≥ χ(G) - 1`, or if `χ(G) = 5` and `G` contains an odd wheel. Here
  the number of cone vertices needed is exactly `χ(K_n^G) - n`, where `n = χ(G) - 1`.

Both proofs give selectors with extra colours, and this method cannot work in general: for every `k`
there are graphs with `χ(G) > k` which have no selector at any level `n ≥ 4`, for any finite set of extra
colours (Section 21). Such graphs are shift graphs. So `SelectorConjecture` and `RepairStatement` are not
both true (21.4). The next case is that of `5`-chromatic graphs in which all neighbourhoods are bipartite
and some independent set separates two odd cycles. For all `χ ≥ 5` shift graphs are the test case.

## Kneser graphs with fixed `k`: [Kneser.lean](Kneser.lean)

* True for `k = 1`, and for `k = 2` with all `m` (18.1).
* If `K(m, k)` is compatible, so is `K(t, k) ∨ K_{m-t}` for `2k ≤ t ≤ m`. For `t = 2k + 3` and large `m`
  this consequence is true by 17.3, although `K(2k + 3, k)` is incompatible for large `k`.
* What fails for `k ≥ 3`: in 18.1 the colour classes which are not stars are small, and larger ones
  touch. For `k ≥ 3` there are large intersecting families which are not stars.

## Independence number two: [IndependenceTwo.lean](IndependenceTwo.lean)

True if `|V(G)| ≥ 2 χ(G) - 1` and any two disjoint triangles are joined by an edge. In this case any
two sets of three vertices touch, so `G` has a selector.

## Pinning: [Pinning.lean](Pinning.lean)

The note derives the clique form from the pinned form. The converse holds too (19.4). So the first
case is: does some incompatible `5`-critical graph contain `K_4`?

## Not formalized

* **Random graphs (note, Conjecture 1).** `G(N, 1/2)` is compatible with probability tending to 1.
* **Generation (note, Conjecture 6).** Let `𝓒` be the smallest class of `5`-chromatic graphs which
  contains every `5`-chromatic `G` with `χ(Γ_{4k+1}(G)) ≤ 2^k` for some `k`, contains every Hajós sum of
  a member with a `5`-critical graph, and contains `G'` if `G ∈ 𝓒`, `G' → G` and `χ(G') = 5`. Then every
  incompatible `5`-chromatic graph is in `𝓒`. *Remark.* By 19.2 the Hajós sum of `F` with `K_5` at `x` is
  incompatible only if `F` is pinned-incompatible at `x`. So all members of `𝓒` are incompatible only if
  each of them is pinned-incompatible at every vertex that is not isolated.
