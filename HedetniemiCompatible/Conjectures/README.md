# Conjectures and partial results

Nothing in this folder is needed elsewhere. Open statements are Lean definitions of type `Prop`; they
are never assumed. Every theorem here is proved, and the partial results are listed below.
"Note" is the unpublished note *Hedetniemi compatible graphs*. Section numbers refer to
[docs/theorems.md](../../docs/theorems.md).

| Statement | Lean | Status |
| --- | --- | --- |
| `G` persistent ⇒ `G ∨ K_1` persistent (note, Conjecture 2) | `ConeConjecture` | open |
| `G`, `H` persistent ⇒ `G ∨ H` persistent | `JoinConjecture` | open, implies the cone conjecture |
| Persistent graphs have selectors | | **false**, `exists_persistent_not_hasSelector` |
| `G ∨ K_1` persistent ⇒ `G` persistent | | **false**, `exists_persistent_cone_not_persistent` |
| Every graph has a persistent iterated cone | | **true**, `persistent_join_top_of_cubic_le` |
| `K(m, k)` persistent for fixed `k`, large `m` (note, Conjecture 3) | `KneserConjecture` | open for `k ≥ 3` |
| `α(G) ≤ 2` ⇒ persistent (note, Conjecture 4) | `IndependenceTwoConjecture` | open |
| Pinned-incompatible `(n+1)`-critical graphs for all `n ≥ 4` (note, Conjecture 5) | `PinningConjecture` | open, true for large `n` |
| Nonpersistent `(n+1)`-critical graphs with `K_n`, for all `n ≥ 4` | `CliqueConjecture` | equivalent to the previous one |
| `\|V(G)\| ≤ (1 + ε) χ(G)` ⇒ persistent, for some fixed `ε > 0` | `LinearExcessStatement` | open question |
| Tree-width at most `χ(G) - 1 + d` ⇒ persistent | `TreewidthStatement d` | open question for `d = 0, 1`; **false** for `d = 2` |

## Cones and joins: [Cone.lean](Cone.lean)

The cone conjecture holds for `G` if one of the following is true.
* `χ(G) ≤ 4`.
* `ω(G) ≥ χ(G) - 1`.
* `G` contains a clique of size `χ(G) - 4` completely joined to a connected non-bipartite subgraph
  (20.3). For `χ(G) = 5` this means that `G` contains an odd wheel. So for `χ = 5` the open case is that
  of graphs in which all neighbourhoods are bipartite.
* `G` has a selector (Section 15): robust graphs, expanding graphs, Turzík's condition, `K(m, 2)`.
* `G` satisfies the hypothesis of the skeleton theorem (14.2).

*Only boundedly many cones are open.* If `G` is persistent, then `G ∨ K_j` is persistent for all
`j ≥ J(χ(G))` (22.5). If `χ(G) = 5`, then `J = 8` is enough (22.6). So a persistent `5`-chromatic `G` with a
nonpersistent `G ∨ K_j` has `j ≤ 7` and only bipartite neighbourhoods. Moreover it has no odd cycle in which any
four vertices have a common neighbour (23.4). This leaves in particular the triangle-free graphs.

*Where a counterexample has to live.* If `χ(G) = 5` and `φ : G ∨ K_1 → K_5^H` with `χ(H) ≥ 6`, then the
neighbourhood of `φ(z)` in `K_5^H`, for the cone vertex `z`, contains an image of `G` but no odd wheel (23.5). We
do not know whether such neighbourhoods exist for any `H`. If not, the cone conjecture holds for `χ = 5`.

Selectors cannot prove the conjecture: iterated cones over shift graphs are persistent without having a
selector (22.7).

More generally `G ∨ H` is persistent if `G` has a selector and `H` is `(χ(H) - 1)`-robust (15.4). The
first open join is that of two `4`-chromatic graphs. If a map uses at most three colours on each side,
one has to choose on which side to read off the colour, and we do not know a consistent choice.

## Answered: repair by cones

We asked whether every finite graph has a persistent iterated cone. It does: `G ∨ K_j` is persistent for
all `j ≥ 64 |V(G)|^3` (22.3). For `χ(G) = 5` the least such `j_0` satisfies `χ(K_4^G) - 4 ≤ j_0 ≤ χ(K_4^G) + 5`
(22.6). The exact value is known if `G` contains an odd wheel, and then it is the lower bound (20.2).

## Kneser graphs with fixed `k`: [Kneser.lean](Kneser.lean)

* True for `k = 1`, and for `k = 2` with all `m` (18.1). For `k = 2` even all induced subgraphs with the same chromatic number are
  persistent (27.10).
* If `K(m, k)` is persistent, so is `K(t, k) ∨ K_{m-t}` for `2k ≤ t ≤ m`. For `t = 2k + 3` and large `m`
  this consequence is true by 17.3, although `K(2k + 3, k)` is nonpersistent for large `k`.
* What fails for `k ≥ 3`: in 18.1 the colour classes which are not stars are small, and larger ones
  touch. For `k ≥ 3` there are large intersecting families which are not stars.

## Independence number two: [IndependenceTwo.lean](IndependenceTwo.lean)

True if any two disjoint triangles are joined by an edge, that is, if the complement contains no
`K_{3,3}` (30.1). In this case any two sets of three vertices touch, and Tutte's theorem gives a touching
family, so `G` has a selector. So the open case is that of complements of triangle-free graphs which
contain `K_{3,3}`.

Also true if `|V(G)| ≤ 8` (`persistent_of_independence_two_of_card_le_eight`, 9.2). The
proof reduces to a vertex-critical `5`-chromatic graph on eight vertices and uses the degree
criterion (`persistent_of_degree`).

## Pinning: [Pinning.lean](Pinning.lean)

The note derives the clique form from the pinned form. The converse holds too (19.4). So the first
case is: does some nonpersistent `5`-critical graph contain `K_4`?

## The number of vertices and edges: [EdgeCount.lean](EdgeCount.lean)

If `χ(G) = k` and `|V(G)| ≤ k + √(k / (17⌈log₂ k⌉))`, then `G` is persistent (24.5), and for all `k ≥ 9` there are nonpersistent
graphs with at most `k + 2(√k + 2)²` vertices, which is about `3k` (24.10). For edges the bounds are about
`k²/2 + c k^{3/2} / √(log k)` and `5k²/2`. The right order of the excess over `k` and `k(k-1)/2` is open. We have no strong reason to
believe `LinearExcessStatement`. It would give the right order for edges too (`LinearExcessStatement.edges`). To get beyond
the exponent `1/2` one needs a better bound than the one in 24.4 for the number of cones which make a small graph persistent.

## Tree-width: [Treewidth.lean](Treewidth.lean)

The tree-width of a graph is at least `χ(G) - 1`. For each `χ ≥ 8` there is a nonpersistent graph with tree-width `χ + 1` (25.11). Is a
graph persistent if its tree-width is `χ(G) - 1`, or `χ(G)`? For `χ(G) ≤ 4` this holds by El-Zahar–Sauer. An equivalent form for
`χ(G) - 1 = n`: if `H` is not `n`-colourable, then the local consistency test with `n + 1` pebbles does not find out that
`K_n^H` is not `n`-colourable.

## Expansion

All eigenvalues of the random walk on `G`, except the trivial one, being at most `1/(χ(G) - 2)` in absolute value is sufficient, and for large
`χ(G)` no larger constant is (26.3, 26.6). The examples are not regular. Is `1/(χ(G) - 2)` also the exact constant for regular graphs?

## Not formalized

* **Random graphs (note, Conjecture 1).** `G(N, 1/2)` is persistent with probability tending to 1. For sparse random graphs with a
  prescribed chromatic number this is true (27.6), but the proof needs that `χ(G)` stays bounded.
* **Generation (note, Conjecture 6).** Let `𝓒` be the smallest class of `5`-chromatic graphs which
  contains every `5`-chromatic `G` with `χ(Γ_{4k+1}(G)) ≤ 2^k` for some `k`, contains every Hajós sum of
  a member with a `5`-critical graph, and contains `G'` if `G ∈ 𝓒`, `G' → G` and `χ(G') = 5`. Then every
  nonpersistent `5`-chromatic graph is in `𝓒`. *Remark.* By 19.2 the Hajós sum of `F` with `K_5` at `x` is
  nonpersistent only if `F` is pinned-incompatible at `x`. So all members of `𝓒` are nonpersistent only if
  each of them is pinned-incompatible at every vertex that is not isolated.
