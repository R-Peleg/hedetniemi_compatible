# Theorems and human proofs

Graphs are simple; `G × H` is the categorical product; `n` is a number of colours.
"Known" means the statement is in the cited literature. "Not found" means a short search
(December 2026) did not turn it up: Zhu's 2025 survey, Turzík 1983, Broere–Matsoha 2017,
arXiv:1810.00648 and arXiv:1911.09799, and for Sections 15–19 and 24 a few web searches. We could not read
Zhu's 1998 survey, Sauer's 2001 survey or Sauer–Zhu 1992. So "not found" is weaker than a claim of
novelty.

## 1. Definitions

* `G` is **persistent** if `χ(G × H) = min(χ(G), χ(H))` for every finite `H`.
* `G` is **weakly persistent** if `χ(G × H) = χ(G)` for every finite `H` with `χ(H) ≥ χ(G)`.

The two are equivalent for finite `G`, by 2.2 (3 ⇒ 1). The term is due to Sauer and Zhu (1992). They fix `n` and call `G` with
`χ(G) > n` persistent if `χ(G × H) = n + 1` for all `H` with `χ(H) = n + 1`. For `n = χ(G) - 1` this is the same. Earlier versions of
these notes said *compatible* instead of *persistent*.

## 2. Characterizations

Let `G` be finite, `χ(G) = n + 1`. Let `K_n^G` have all maps `V(G) → [n]` as vertices, with
`f ~ g` iff `f(u) ≠ g(v)` for every edge `uv` of `G`.

**2.1 (known, El-Zahar–Sauer 1985).** `G × H` is `n`-colourable iff `H → K_n^G`.

**2.2 (not found; likely folklore).** The following are equivalent.
1. `G` is persistent.
2. For every finite `H`: if `G × H` is `n`-colourable, so is `H`.
3. `χ(G × H) = χ(G)` for every finite `H` with `χ(H) = χ(G)`.
4. `χ(K_n^G) ≤ n`.

*Proof.* 2 ⇔ 4 is 2.1.
2 ⇒ 1: we need, for all `k ≤ n`, that `G × H` `k`-colourable implies `H` `k`-colourable. Let `H'` be
the join of `H` and `K_{n-k}`. Colour `G × H'` by the `k` colours on `G × H` and a new colour for
each of the sets `V(G) × {i}`, which are independent. So `G × H'` is `n`-colourable, hence `H'` is.
The `n - k` joined vertices use up `n - k` colours, so `H` is `k`-colourable.
3 ⇒ 2: if `H` is not `n`-colourable, the first `n + 1` classes of an optimal colouring of `H` induce
a subgraph `H₀` with `χ(H₀) = n + 1`. By 3, `G × H₀` is not `n`-colourable, so neither is `G × H`. ∎

**2.3 (closure under products).** If `G` and `G'` are persistent, so is `G × G'`.

*Proof.* `χ((G × G') × H) = χ(G × (G' × H)) = min(χ(G), min(χ(G'), χ(H))) = min(χ(G × G'), χ(H))`.
Here `G' × H` is finite when `G'` is. ∎

**2.4 (monotonicity).** If `G → G'`, `χ(G) = χ(G')` and `G` is persistent, then `G'` is persistent.
So it is enough to find a persistent subgraph of the same chromatic number.

## 3. Chromatic number at most four

**3.1 (known, El-Zahar–Sauer 1985).** If `χ(G) ≤ 4`, then `G` is persistent.

The 2025 survey states this as "the conjecture holds for `n ≤ 3`", where `n` counts the colours of
the product, so it includes `χ(G) = 4`. By Tardif (2023), 4 cannot be replaced by 5.

We prove a sharper **section form**. Let `G`, `H` be connected and `φ` a proper 3-colouring of
`G × H`. Then there is `s : V(G) → V(H)` such that `x ↦ φ(x, s(x))` is a proper colouring of `G`, or
the same with `G` and `H` exchanged.

*Proof.* Colours are in `Z/3`; `d(a,b) ∈ {-1,0,1}` is the signed step from `a` to `b`. If `a ≠ y ≠ b`,
then `d(a,y) + d(y,b) = -2 d(a,b)`. For a closed walk `u` of length `m` in `G` let

    w_u(h) = Σ_{i<m} d(φ(u_i,h), φ(u_{i+2},h)).

*Constancy.* For `h ~ h'`, `-2 w_u(h) = Σ_i [d(φ(u_i,h),φ(u_{i+1},h')) + d(φ(u_i,h'),φ(u_{i+1},h))]`.
The right side is symmetric in `h, h'`, so `w_u` is constant on `H`.

*Parity.* Let `u`, `v` be closed walks of odd lengths `m`, `n` in `G`, `H`. Consider
`A = Σ_{i,j} d(φ(u_i,v_j), φ(u_{i+2},v_{j+2}))`. By the identity, `A` is minus a sum of `mn` terms
`±1`, so it is odd. Both ends of each double step, and the corner `φ(u_{i+2},v_j)`, differ from
`φ(u_{i+1},v_{j+1})`. On two values `d` is additive, so `A = n w_u + m w_v`. Hence exactly one of
`w_u`, `w_v` is even.

*Colouring.* Let `u` have odd length `2l+1` and let `w_u` be even. Put
`K(h) = Σ_{j≤l} d(φ(u_{2j},h), φ(u_{2j+2},h))` and `e(h) = w_u - 2K(h)`. Then `e` is even. Reducing
mod 3 gives `e(h) ≡ φ(u_1,h) - φ(u_0,h)`, so `e(h) = 0` implies `φ(u_0,h) = φ(u_1,h)`. For `h ~ h'`,
the first identity gives
`e(h) + e(h') = d(φ(u_0,h),φ(u_1,h')) + d(φ(u_0,h'),φ(u_1,h)) ∈ {-2,0,2}`.
Let `c(h) = φ(u_0,h)` if `e(h) ≤ 0`, and `φ(u_1,h)` otherwise. If `h ~ h'` choose different indices,
their colours differ as `φ` is proper. If both have `e ≤ 0`, the bound forces one to be `0`, and
there `u_0` may be replaced by `u_1`. If both have `e > 0`, the sum is at least 4, impossible.

If both factors have odd closed walks, the parity step lets us apply the colouring step to one of
them. If a factor is bipartite, use the two ends of an edge of the other factor. ∎

## 4. Main sufficient condition

**4.1 Rigidity (after Burr–Erdős–Lovász 1976, Duffus–Sands–Woodrow 1985).** Let `H` be connected
and not `n`-colourable, `φ` a proper `n`-colouring of `G × H`, and `x` in an `n`-clique of `G`.
Then `φ(x, h)` does not depend on `h`.

*Proof.* Let `Q ∋ x` be the clique. If some layer `φ(·,h)` repeats a colour `c` on `Q`, then a
neighbouring layer avoids `c` on `Q`, so it also repeats a colour. By connectedness all layers do,
and `h ↦` (a repeated colour) is a proper `n`-colouring of `H`, a contradiction. So all layers are
bijections `Q → [n]`. For `h ~ h'`, `φ(x,h) = φ(y,h')` for some `y ∈ Q`, and `y ≠ x` is impossible. ∎

**4.2 Theorem (not found).** Let `χ(G) = n + 1` and let `T` be a set of vertices each lying in an
`n`-clique. Suppose every component `C` of `G - T` satisfies one of:

* `C` is bipartite;
* some `Q ⊆ T` is completely joined to `C` and `χ(G[Q]) ≥ n - 3`.

Then `G` is persistent.

*Proof.* Suppose `φ` is a proper `n`-colouring of `G × H` and `H` is not `n`-colourable. We may take
`H` connected; it has no isolated vertex. By 4.1, `φ(x,h) = φ(x)` for `x ∈ T`. We find for each
component `C` a map `s : C → V(H)` with `y ↦ φ(y, s(y))` proper on `C`.

If `C` is bipartite, send its sides to the two ends of an edge of `H`. Otherwise `φ` restricted to
`Q` is a proper colouring of `G[Q]`, so it uses at least `n - 3` colours. For `y ∈ C`, `q ∈ Q` and
`h' ~ h` we get `φ(y,h) ≠ φ(q,h') = φ(q)`. So `C × H` uses at most 3 colours. By the section form in
3.1 there is a section over `C`, or a proper `n`-colouring of `H`, which is excluded.

Now colour `T` by `φ` and `y ∈ C` by `φ(y, s(y))`. For `x ∈ T`, `y ~ x` and any `h' ~ s(y)`,
`φ(x) = φ(x,h') ≠ φ(y,s(y))`. So this is a proper `n`-colouring of `G`, a contradiction. ∎

**Corollaries.**
* (known) Every vertex in a `(χ(G)-1)`-clique: take `T = V`.
* (known) `χ(G) = 4`: take `n = 3`, `T = Q = ∅`.
* (folklore) `ω(G) = χ(G)`, in particular every perfect graph.
* (slight extension of Broere–Matsoha 2017, Theorem 3) The vertices in no `(χ(G)-1)`-clique induce
  a bipartite graph.
* (not found) Joins `R ∨ K`, where `χ(R) = 4`, `R` contains a triangle, and every vertex of `K` lies
  in a `χ(K)`-clique. For complete `K`, Section 6 removes the triangle.
* (pairwise; Broere–Matsoha 2017, Theorem 4) If `H` is connected and the part of `G` outside its `n`-cliques maps to `H`,
  then `G × H` `n`-colourable implies `H` `n`-colourable.

With 2.4, each applies whenever some subgraph of the same chromatic number satisfies it.

**Contrapositive.** If `G` takes part in a counterexample, then `χ(G) ≥ 5`, `ω(G) < χ(G)`, and every
subgraph `F` with `χ(F) = χ(G)` has an odd cycle that avoids all `(χ(G)-1)`-cliques of `F`.

## 5. Necessary conditions

A colouring is *wide at `ℓ`* if no walk of length exactly `ℓ` joins two vertices of equal colour.

**5.1 (Tardif 2023, stated for the universal graphs `Ω_{4k+1}(K_{2^k})`).** Let `k ≥ 1`, `n ≥ 4`. If
`G` is not `n`-colourable and has a colouring with at most `2^k` colours that is wide at `4k + 1`,
then `K_n^G` is not `n`-colourable. The proof is in `graph_city/GraphCity/Coloring/Wide.lean`.

**5.2.** So a persistent graph with `χ(G) ≥ 5` has no such colouring for any `k ≥ 1`.

**5.3 (not found in this form).** A persistent graph with `χ(G) ≥ 5` and `N` vertices has an odd
closed walk of length `4⌈log₂ N⌉ + 1`. So its odd girth is at most `4⌈log₂ N⌉ + 1`.

*Proof.* Give each vertex its own colour and take `k = ⌈log₂ N⌉`. If there is no closed walk of
length `4k + 1`, this colouring is wide at `4k + 1`, contradicting 5.2. ∎

## 6. Turzík's condition and robust graphs

**6.1 (known, Turzík 1983).** If any two disjoint edges of `G` are joined by an edge, then `G` is
persistent.

**6.2 (small extension).** Call two vertex sets *touching* if an edge of `G` joins them. Let `D` be a
family of sets, pairwise touching and each touching itself, such that every map `V(G) → [n]` is
constant on some member of `D`. Then `K_n^G` is `n`-colourable. So `G` is persistent if
`χ(G) = n + 1`.

*Proof.* Colour `f` by its value `c(f)` on a member `D_f` where it is constant. If `f ~ g`, take an
edge `ab` with `a ∈ D_f`, `b ∈ D_g`. Then `c(f) = f(a) ≠ g(b) = c(g)`. ∎

Turzík's theorem is the case where `D` is the set of edges. The edges of any graph `F` on `V(G)` with
`χ(F) > n` also suffice, if they pairwise touch in `G`.

**6.3 Definition.** A colour `c` is *safe* for `f : V(G) → [n]` if every vertex of `G` has a
neighbour coloured `c`. Then no `g ~ f` uses `c`. `G` is *`m`-robust* if for any `f ~ g` using at
most `m` colours together, `f` or `g` has a safe colour.

**6.4 Theorem (not found).**
1. An `n`-robust graph with `χ(G) = n + 1` is persistent.
2. If `G` is `a`-robust and `H` is `b`-robust (both nonempty), the join `G ∨ H` is
   `(a+b+1)`-robust. So "`(χ-1)`-robust" is closed under joins.
3. Nonempty graphs are 0-robust, graphs with an edge are 1-robust, and connected non-bipartite
   graphs are 2-robust.

Hence every join of connected graphs with `χ ≤ 3` is persistent. Example: `K_j ∨ C_5 ∨ C_5`, which
has `χ = j + 6` and `ω = j + 4`.

*Proof.* 1. Colour `f` by a safe colour if there is one, and by the colour of a fixed vertex
otherwise. This is always a colour of `f`. If `f ~ g`, one of them has a safe colour, which the other
does not use.

2. Let `F = (f, f')`, `F' = (g, g')` be co-proper on `G ∨ H` without safe colours, with at most
`a + b + 1` colours. A colour used by both `f` and `f'` is safe for `F`, so `f`, `f'` use disjoint
colours; so do `g`, `g'`. By co-properness so do `f`, `g'` and `f'`, `g`. So the set `A` of colours
used on `G` is disjoint from the set `B` used on `H`, and `|A| ≤ a` or `|B| ≤ b`. Say `|A| ≤ a`. Then
`f` or `g` has a safe colour on `G`. It is seen by every vertex of `H` too, so it is safe for the
join, a contradiction.

3. Zero colours are impossible, and one colour is impossible at an edge. Let `f ~ g` use two
colours on a connected non-bipartite graph. For an edge `xy`, `g(y)` is the colour other than
`f(x)`, and `f(y)` the one other than `g(x)`. So `f(x) = g(x)` implies `f(y) = g(y)`. If this holds
everywhere, `f` is a proper 2-colouring, which is impossible. So `f ≠ g` everywhere, which gives
`f(y) = f(x)` along edges. Thus `f` is constant, and its colour is safe. ∎

## 7. Odd wheel rigidity

Call `T ⊆ V(G)` **frozen** (for `n`) if in every proper `n`-colouring `φ` of `G × H`, with `H`
connected and not `n`-colourable, `φ(x, h)` does not depend on `h` for `x ∈ T`. By 4.1, the vertices
of `n`-cliques are frozen.

**7.1 Theorem (not found).** Let `u` be a closed walk of odd length in `G` and `Q` a clique of size
`n - 3`, completely joined to `u`. Then `Q` is frozen.

If `u` is a triangle, `Q ∪ u` is an `n`-clique. For longer odd cycles `Q` need not meet an
`n`-clique.

*Proof.* Let `X = Q ∪ u`. Call a layer `h` *safe* if some colour is seen, inside `X`, by every
vertex of `X`. Neighbouring layers do not use that colour on `X`.

*Layers without a safe colour.* A colour repeated on `Q`, a colour shared by `Q` and `u`, and the
colour of a constant rim would all be safe. So `Q` is rainbow with colour set `P_h`, `|P_h| = n-3`,
the rim uses the three other colours, and it is not constant.

*Adjacent such layers `h ~ h'` agree on `Q`.* The rim colours at both layers avoid `P_h ∪ P_{h'}`.
If `P_h ≠ P_{h'}`, at most two colours remain. Co-proper maps with two colours on an odd closed
walk are constant, a contradiction. So `P_h = P_{h'}`, and as in 4.1 each `q ∈ Q` keeps its colour.

*Winding numbers.* Identify the three colours outside `P_h` with `Z/3`, depending only on `P_h`, and
let `w(h)` be the winding number of 3.1 along `u`. It is equal at adjacent layers without a safe
colour. Call `h` *good* if it is safe or `w(h)` is even. If `h` is safe and `h' ~ h` is not, the safe
colour of `h` is missing from `X` at `h'`. So the rim uses only two of its three colours, and then
`w(h') = 0`. Hence goodness passes to neighbours, and so to all of `H`.

*Conclusion.* If all layers are good, colour a safe layer by its safe colour. Colour the others by
the colouring step of 3.1, which picks one of the colours on the rim. Every colour picked occurs on
`X`, so a safe layer differs from its neighbours. Two adjacent layers without safe colours differ
by 3.1. So `H` is `n`-colourable, a contradiction. Hence no layer is good. In particular no layer is
safe, and the colours on `Q` are constant. ∎

**7.2.** If `T` is frozen and `x` sees at least `n - 1` colours of `T` in every proper `n`-colouring
of `G[T]`, then `T ∪ {x}` is frozen.

## 8. The recursive condition

`G` is **`n`-sectional** if every `φ` as above has a map `s : V(G) → V(H)` with `x ↦ φ(x, s(x))`
proper. If `χ(G) = n + 1`, this means that no such `φ` exists, so `G` is persistent.

**8.1 Examples.** Bipartite graphs (any `n`); connected graphs for `n ≤ 3` (by 3.1); graphs that are
not `n`-colourable but for which `K_n^G` is (Section 6).

**8.2 Theorem (not found).** Let `T` be frozen for `n`. Suppose that for each component `C` of
`G - T` there are `j ≥ 0` and `Q ⊆ T`, completely joined to `C`, such that `χ(G[Q]) ≥ j` and `C` is
`(n - j)`-sectional. Then `G` is `n`-sectional.

*Proof.* The proof of 4.2, with 3 replaced by `n - j`: at least `j` colours appear on `Q`, so `C × H`
uses at most `n - j` colours. Sections over the components extend by any values on `T`. ∎

**8.3 Corollary (strengthened main theorem).** In 4.2, `T` may also contain hubs of odd wheels, i.e.
members of `(n-3)`-cliques whose common neighbourhood is not bipartite.

**8.4 Corollary (not found).** If `χ(R) = 4`, then `R ∨ K_j` is persistent for every `j`.

*Proof.* `n = j + 3`, and `R` is not bipartite. So `K_j` is frozen by 7.1. Apply 8.3 with
`T = Q = K_j`. ∎

**8.5 Corollary (not found).** If `G` has a clique `Q` of size `χ(G) - 4` whose common neighbourhood
is not 3-colourable, then `G` is persistent.

*Proof.* The common neighbourhood `R` has `χ(R) = 4` and `R ∨ K_{|Q|} → G`. Use 8.4 and 2.4. ∎

This contains both `χ(G) = 4` (`Q = ∅`) and `ω(G) = χ(G) ≥ 4`. Example: let `R` be the Grötzsch
graph, which is triangle-free with `χ = 4`. The cone `R ∨ K_1` has `χ = 5` and no 4-clique, so no
theorem based on `(χ-1)`-cliques applies.

## 9. Application: small graphs

**9.1 (not found; not formalized).** If `|V(G)| ≤ χ(G) + 3`, then `G` is persistent.

*Proof.* Let `k = χ(G)`. We may assume `k ≥ 5`. By Fukasaku–Furuya–Higashitani (arXiv:1911.09799,
Lemma 3.4), a `k`-critical subgraph of `G` is `K_k`, `K_{k-3} ∨ C_5`, or `K_{k-4} ∨ A` with `A`
4-critical on 7 vertices. In the first two every vertex lies in a `(k-1)`-clique. The third is
8.4. Use 2.4. ∎

For `|V(G)| ≤ χ(G) + 2` a formalized proof is in 24.5, with consequences for the number of edges.

Theorem 3.2 of the paper of Fukasaku, Furuya and Higashitani says that, for `k ≥ 6`, all `G`, `H` with `min(χ(G), χ(H)) = k`,
`|V(G)| ≤ k + 3` and `|V(H)| ≤ k + 4` satisfy `χ(G × H) = k` iff
`χ((K_{k-4} ∨ H₀) × (K_{k-6} ∨ C_5 ∨ C_5)) = k`, where `H₀` is a certain 4-critical graph. By 8.4 this
equality holds; 6.4 gives a second proof using the other factor. We do not know whether it was
settled elsewhere.

**9.2 Theorem, partial case of Conjecture 4 (not found; formalized).** If `α(G) ≤ 2` and
`|V(G)| ≤ 8`, then `G` is persistent.

*Proof.* Graphs with `χ(G) ≤ 4` are persistent by 3.1, and those with `|V(G)| ≤ χ(G) + 2` by 24.5.
So it remains to consider `χ(G) = 5` and `|V(G)| = 8`. Take an induced subgraph `U` with `χ(G[U]) = 5`
and `|U|` minimal. If `|U| ≤ 7`, then `U` is persistent by 24.5, hence so is `G` by 2.4. Otherwise
`U = V`, and `G` is `5`-critical: `G - v` is `4`-colourable for every `v`.

By 10.2 (the degree criterion) it suffices that every vertex of degree at least `5` lies in a
`K_4`. If `deg(v) ≥ 6`, the neighbourhood `N(v)` has at least `6` vertices and cannot contain an
independent triple, so by `R(3,3) = 6` it contains a triangle; adding `v` gives a `K_4`.

Let `deg(v) = 5` and suppose `v` lies in no `K_4`. Then `N = N(v)` has `5` vertices and is
triangle-free. Let `M = V ∖ (N ∪ {v})`; then `|M| = 2`, say `M = {m₁, m₂}`, and `m₁m₂` is an edge
since otherwise `{v, m₁, m₂}` is independent. A triangle-free graph on five vertices
without independent triples is a `5`-cycle, so `N` is a `5`-cycle. Suppose that some `m ∈ M` is
nonadjacent to some `x ∈ N`, and let `M = {m, m'}`. Then `N ∖ {x}` is a path `p q r s`, and it is
covered by the nonadjacent pairs `{p, r}` and `{q, s}`. Together with `{m, x}` and `{v, m'}` these are
four disjoint nonadjacent pairs which cover all eight vertices. Colouring each pair with one colour
gives a `4`-colouring of `G`, a contradiction.

Thus every vertex of `M` is adjacent to every vertex of `N`. In a `4`-colouring of `G - v`, the
adjacent vertices `m₁, m₂` use two distinct colours, and neither colour is used on `N`. Hence `N`
uses at most two colours. Since `α(G) ≤ 2`, each colour class has size at most two, contradicting
`|N| = 5`. Therefore every vertex of degree at least `5` lies in a `K_4`, and `G` is persistent. ∎

## 10. Skeletons and components of low degree

The results of Sections 10–14 marked [note] come from the note *Hedetniemi compatible graphs*, an
earlier session of this project. The note calls them "derived here". We did not search the literature
for them separately.

Let `χ(G) = n + 1`. A **skeleton** is a vertex set obtained from the set of all vertices in
`n`-cliques by repeatedly adding a vertex `v` whose neighbours in the current set `W` show at least
`n - 1` colours in every proper `n`-colouring of `G[W]`. By 4.1 and 7.2 skeletons are frozen.

**10.1 Skeleton theorem [note, 3.4].** Let `W` be a skeleton of `G`. If every component of `G - W` is
bipartite, or has only vertices of degree at most `n` in `G`, then `G` is persistent.

The Lean version `persistent_of_frozen_components` is more general. `W` may be any frozen set, and
"bipartite" may be replaced by the condition of 8.2.

*Proof.* As in 4.2, we need a proper colouring of each component `D` that uses for `u ∈ D` a colour
from the list `L(u) = [n] \ φ(N(u) ∩ W)`. Bipartite `D` are treated in 4.2. If the degrees are at
most `n`, then `|L(u)| ≥ n - |N(u) ∩ W| ≥ deg_D(u)`, and the layers of `φ` colour `D × H` from the
lists. Suppose `D` has no colouring from the lists. By the theorem of Borodin and of
Erdős–Rubin–Taylor, `D` is a Gallai tree: each block `B` is a complete graph or an odd cycle, and
has a set `R_B` of colours, as many as the degree in `B`, such that `L(u)` is the disjoint union of
the `R_B` with `B ∋ u`.

Claim: for no Gallai tree is there a proper colouring `f` of `D × H` from the lists. For a single
block this is `χ(K_{r+1} × H) = r + 1`, or that `D × H` is not bipartite when `D` is an odd cycle.
Otherwise let `B` be a leaf block with cut vertex `x`. The set `B - x` is coloured from `R_B`. If `B`
is complete, 4.1 shows that `f` is constant over `B - x` in the second variable. If `B` is an odd
cycle, `B - x` is a path with an even number of vertices, its layers are its two 2-colourings, and
again there is no dependence on `h`, as `H` is connected and not bipartite. In both cases the
neighbours of `x` in `B` show all of `R_B`. So `f(x, ·)` avoids `R_B`, and `f` is a colouring of
`(D - (B - x)) × H` from the lists of a smaller Gallai tree. Use induction. ∎

**10.2 Corollary [note, 3.5].** If every vertex of degree at least `χ(G)` lies in a clique of size
`χ(G) - 1`, then `G` is persistent.

## 11. Expansion

**11.1 Expansion theorem [note, 3.7].** Let `χ(G) = n + 1`, `n ≥ 1`. Suppose there is a probability
weight `μ` on `V(G)` such that any two sets of weight at least `1/n`, possibly overlapping, are joined
by an edge. Then `G` is persistent.

*Proof.* Apply 6.2 to the sets of weight at least `1/n`: every `f : V(G) → [n]` is constant on one of
them, by averaging. ∎

**11.2 Spectral condition [note, 3.8].** Let `G` be `d`-regular and let all eigenvalues except one
copy of `d` have absolute value at most `λ`, where `λ > 0`. If `χ(G) < 2 + d/λ`, then `G` is
persistent.

*Proof.* Let `A`, `B` have densities `α ≤ β` and no edge between them. The expander mixing lemma
gives `d αβ ≤ λ √(α(1-α)β(1-β))`, so `α ≤ λ/(d+λ) < 1/n`. Use 11.1 with uniform `μ`. ∎

Both theorems are improved in Section 26, which also shows that the constants are the best possible.

**11.3 Persistent graphs of large girth [note, 3.9].** For all `k ≥ 2` and `g` there is a persistent
graph with chromatic number `k` and girth greater than `g`.

*Proof.* Let `a = k - 1`, let `t` be large, and take `k` parts of `m = a²t` vertices. Choose a sequence
of `K = Ct` pairs of vertices in different parts, uniformly and independently, with `C = C(k)`. For
`t`-sets `S`, `T` in different parts and a set `I` of at most `r` places, the probability that all
pairs joining `S` and `T` are at places in `I` is at most `(1 - δ)^{K - r}`, with `δ = δ(k) > 0`. A
union bound over at most `4^{km} K^r` choices gives a total below `1/2`. The expected number of
cycles of length at most `g` is at most `r/2`, for some `r = r(k, g)`. So for large `t` some sequence
has at most `r` short cycles, and any such `S`, `T` are joined by a pair outside any `r` places.
Remove one pair from each short cycle.

Let `|A|, |B| ≥ km/a`. Any part contains at most `m` vertices of `A`, and `km/a - m = m/a = at`. So
`A` has at least `t` vertices in some part other than any given one, and likewise `B`. Hence `A` and
`B` are joined by an edge. With `A = B` a colour class, this shows `χ > a`. Use 11.1. ∎

The note also gives such graphs with girth at least `γ log |V|`, so that 5.3 is sharp up to a
constant factor. This rate is not formalized.

**11.4 No finite basis [note, 3.10].** Let `n ≥ 3`. No finite set `𝓑` of `n`-chromatic graphs has the
property that an `n`-chromatic `G` is persistent iff some `B ∈ 𝓑` maps to `G`.

*Proof.* Take `G` from 11.3 with girth larger than all `|V(B)|`. The image of `B` in `G` would be a
forest, so `χ(B) ≤ 2`. ∎

## 12. Kneser graphs

`K(m, k)` has the `k`-subsets of `[m]` as vertices, with disjoint sets adjacent. The formalization
includes a proof of Lovász's theorem `χ(K(m, k)) = m - 2k + 2` (known; Matoušek's combinatorial proof
from the octahedral Tucker lemma).

**12.1 [note, 4.4].** Let `d` be odd, `w = dr`, and let `N` be a power of 2 with `w² < N ≤ 2k + r`. Then
`K(2k + r, k)` has a colouring with `2N` colours which is wide at `d`.

*Proof.* Write a set `A` as a vector `x_A ∈ {±1}^{2k+r}`. If `A ∩ A' = ∅`, then `x_{A'} = -x_A` except
at `r` places. So along a walk of length `d`, `x' = -x` except at `w` places. Let `z_1, …, z_N` be the
rows of a Hadamard matrix, on the first `N` coordinates. By Parseval, `Σ_j ⟨x, z_j⟩² = N²`, so
`|⟨x, z_j⟩| ≥ √N > w` for some `j`. Colour `x` by such a `j` and the sign of `⟨x, z_j⟩`. If `x`, `x'`
had the same colour, then `|⟨x, z_j⟩ + ⟨x', z_j⟩| > 2w`, but this sum is at most `2w`. ∎

**12.2 [note, 4.5].** For each `r ≥ 3`, `K(2k + r, k)` is nonpersistent for all large `k`. So is every
finite graph with chromatic number at least 5 which maps to it.

*Proof.* Take `d = 4j + 1` and `2N = 2^j ≥ 4w²`, and use 5.2. ∎

The general form applies to Schrijver graphs, whose chromatic number is also `r + 2` (Schrijver 1978;
known, not formalized).

**12.3 [note, 4.6].** `K(2k + 3, k)`, with chromatic number 5, is nonpersistent for all `k ≥ 32767`.

*Proof.* `j = 17`, `d = 69`, `w = 207`, `w² = 42849 < N = 2^16 ≤ 2k + 3`. ∎

## 13. Pinned incompatibility and Hajós sums

`G` is **pinned-incompatible** at `x` (for `n`) if for each colour `α` the subgraph of `K_n^G` on the
maps with `f(x) = α` is not `n`-colourable.

**13.1 Pinned Shitov theorem [note, 5.2].** Let `F` have `N` vertices and no closed walk of length 5. Let
`F[K_q]` be its blowup by cliques of size `q`, and let `n ≥ 4q + 2N + 2`. Then `F[K_q]` is
pinned-incompatible at every vertex.

*Proof.* Suppose `Ψ` colours the maps with `f(x₀) = α`. For `i ≠ α` let `e_i` be `α` at `x₀` and `i`
elsewhere. These maps are pairwise adjacent, so we may assume `Ψ(e_i) = i`. Let `A` be the set of
those `f` which avoid `α` on `N(x₀)`. Then `Ψ(f) ∈ Im f` for `f ∈ A`, since otherwise `f ~ e_{Ψ(f)}`.

Fix disjoint `B₁, B₂ ⊆ [n] \ {α}` of size `q`, and `T₀ = [n] \ (B₁ ∪ B₂ ∪ {α})`. For an injection
`φ : V(F) → T₀` let `f_φ(u, i) = φ(u)`, except that `f_φ(x₀) = α`. Two such maps with disjoint images
are adjacent. So after removing at most `N` colours from `T₀` we get a set `T` such that
`Ψ(f_φ) ∈ Im φ` for all `φ : V(F) → T`. For `v ∈ V(F)` let `R_v` be the set of `t = φ(v) = Ψ(f_φ)`.
Some `v` has `|R_v| > |T| - N`, as otherwise we could choose all `φ(v) ∉ R_v` greedily.

For `t ∈ R_v` let `μ_t(u, i)` be `b₁(i)` if `dist(u, v) ∈ {0, 2}`, `b₂(i)` if `dist(u, v) = 1`, and `t`
otherwise, with `μ_t(x₀) = α`. As `F` has no closed walks of length 3 or 5, the `μ_t` are pairwise
adjacent, and `μ_t ~ f_φ` if `φ` witnesses `t ∈ R_v`. So the colours `Ψ(μ_t)` are distinct, and lie in
`B₁ ∪ B₂ ∪ {α}`. Hence `2q + 1 ≥ |R_v| > n - 2q - 1 - 2N ≥ 2q + 1`, a contradiction. ∎

The Lean proof asks only for "no closed walk of length 5"; this also excludes triangles.

**13.2 Hajós sums [note, 5.4].** Let `n ≥ 2` and let `F`, `R` be `(n + 1)`-critical. If `F` is
pinned-incompatible at `x`, every Hajós sum of `F` and `R` which identifies `x` with a vertex of `R` is
`(n + 1)`-critical and nonpersistent.

*Proof.* Let `xy ∈ E(F)`, `ab ∈ E(R)` be the edges used, with `x = a`. Let `φ` be an `n`-colouring of
`R - ab`. Then `φ(a) = φ(b) = α`, as `R` is not `n`-colourable. Extend each map `h` with `h(x) = α` by
`φ` on `R`. This preserves adjacency. For the new edge `yb`, `h(y) ≠ h'(x) = α = φ(b)`. So an
`n`-colouring of `K_n^S` for the sum `S` would colour the pinned graph of `F`. Criticality of Hajós
sums is known (Hajós 1961). ∎

*Correction.* The note does not state `n ≥ 2`. For `n = 1` the sum of two copies of `K_2` has an
isolated vertex, so it is not critical.

**13.3 [note, 5.5].** For all large `n`:
1. some `(n + 1)`-critical graph is pinned-incompatible at a vertex;
2. some `(n + 1)`-critical nonpersistent graph has clique number `n`;
3. for every `(n + 1)`-critical `R` and every edge `ab`, some `(n + 1)`-critical nonpersistent graph
   contains `R - ab`.

*Proof.* 1. The construction of 11.3, with `k = 6`, gives `F` with girth greater than 5 and
independence number less than `|F|/5`. Let `q = ⌊n/5⌋ + 1`. An `n`-colouring of `F[K_q]` would give `q|F| ≤ n α(F) < q|F|`. So
`F[K_q]` has an `(n + 1)`-critical subgraph, and it inherits pinned incompatibility from 13.1.
3 is 13.2. 2 is 3 with `R = K_{n+1}`: a nonpersistent graph contains no `K_{n+1}`. ∎

## 14. Conditions that are not sufficient, and cones

**14.1 [note, 6.1].** None of the following implies persistence.
* `G` is critical and `ω(G) = χ(G) - 1`, by 13.3.
* `χ(G) = n`, for any fixed `n ≥ 5`, and odd girth larger than any prescribed bound: take the Kneser
  graphs of 12.2, whose colourings of 12.1 exclude short odd closed walks. By 27.4 this is also true for
  the girth.
* Equality in Lovász's topological bound: it holds for Kneser graphs. (The bound itself is not
  formalized.)

The note also lists `χ_f(G) = χ(G)`. This part is not formalized.

**14.2 Cones [note, 7.1].** Let `G ∨ K_1` be the cone over `G`, and `χ(G) = n + 1`.
1. If `G` satisfies the hypothesis of 11.1 (`n ≥ 1`), so does `G ∨ K_1`.
2. If `G` satisfies the hypothesis of 10.1 and `n ≥ 2`, so does `G ∨ K_1`.

*Proof.* Let `z` be the new vertex. 1. Let `s` be the largest weight below `1/n` of a set. Give `z`
the weight `w < 1/(n+1)` and scale `μ` by `1 - w`. As `w → 1/(n+1)`, `(1-w)s` tends to
`ns/(n+1) < 1/(n+1)`. So for `w` close to `1/(n+1)`, a set `A ∌ z` of new weight at least `1/(n+1)`
has `μ(A) ≥ 1/n`. Hence two such sets are joined by an edge. If `z ∈ A`, then `B` has weight more
than `w`, so it contains a neighbour of `z`.

2. First, `G` has an `n`-clique. Otherwise its only skeleton is `∅`, and some component is not
`n`-colourable, so it has degrees at most `n`. By Brooks' theorem it is `K_{n+1}`, or `n = 2` and it
has an edge. Both give an `n`-clique. So `z` lies in an `(n+1)`-clique, and if `W` is a skeleton of
`G`, then `W ∪ {z}` is one of the cone: an added vertex sees `n - 1` colours on `W` and the colour of
`z`. The remaining components are unchanged and degrees grow by one. ∎

## 15. Selectors

Persistence of `G` concerns the graph `K_n^G` for one palette of `n = χ(G) - 1` colours. The
following stronger notion treats all palettes at once. It behaves well under joins.

**15.1 Definition.** Let `E` be a set of *extra colours*. A **selector** for `G` at level `n` with
extra colours `E` consists of a map `Ψ : {f : V(G) → [N]} → [N] ⊔ E` for every `N`, such that
* if `Ψ(f) ∈ [N]`, then `Ψ(f)` is a value of `f`;
* if `f`, `g` are co-proper (`f(u) ≠ g(v)` for all edges `uv`) and `|Im f ∪ Im g| ≤ n`, then
  `Ψ(f) ≠ Ψ(g)`.

If `E = ∅`, then `Ψ` for `N = n` is a proper `n`-colouring of `K_n^G`. So a graph with a selector
without extra colours, at level `χ(G) - 1`, is persistent.

**15.2 (not found).** The following graphs have selectors without extra colours at level `n`.
1. Nonempty `n`-robust graphs (6.3); graphs satisfying the hypothesis of 6.2 or of 11.1.
2. Graphs `G` with `χ(G) = n + 1` and an `n`-clique which are persistent.

*Proof.* 1. In 6.4 take a safe colour. In 6.2 and 11.1 take the value on a member of the touching
family. The number of values is used only through `|Im f ∪ Im g| ≤ n`.

2. Let `Q` be the clique. If `f` repeats a value on `Q`, let `Ψ(f)` be such a value `c`. Let `g` be
co-proper to `f`, with at most `n` values in total. Every vertex of `Q` has a neighbour in `Q` of
`f`-colour `c`, so `g` misses `c` on `Q`. Then `g` has at most `n - 1` values on `Q`, so it repeats a
value too, and `Ψ(g) ≠ c`. Now let `f` and `g` both be injective on `Q`. If they are co-proper with
at most `n` values in total, both have the same palette `S`, with `|S| = n`. For these maps use a
proper `n`-colouring of `S^G`, normalised so that each map gets one of its values (El-Zahar–Sauer:
constant maps are pairwise adjacent, so after renaming the constant map `c` has colour `c`; and `f`
is co-proper to the constant map `c` if `c ∉ Im f`). ∎

**15.3 Trading extra colours for cone vertices (not found).** If `G` has a selector at level `n` with
a finite set `E` of extra colours and `j ≥ |E|`, then `G ∨ K_j` has a selector at level `n + j`
without extra colours. So if `χ(G) = n + 1`, then `G ∨ K_j` is persistent for all `j ≥ |E|`.

*Proof.* We may assume `V(K_j) = E`. If `F : V(G) ∪ E → [N]` has a safe colour, let `Φ(F)` be one.
Otherwise the values of `F` on `E` are distinct and are not used on `G`, since a repeated value of
this kind would be safe. Let `Φ(F) = Ψ(F|_G)` if this is a colour, and `Φ(F) = F(e)` if
`Ψ(F|_G) = e ∈ E`. Let `F`, `F'` be co-proper with at most `n + j` values in total. If `F` has a safe
colour, then `F'` does not use it. Suppose neither has one. The `j` values of `F` on `E` are not used
on `G` by `F` or `F'`. So `F|_G`, `F'|_G` have at most `n` values in total, and
`Ψ(F|_G) ≠ Ψ(F'|_G)`. If both are colours, or if one is a colour and one is extra, then
`Φ(F) ≠ Φ(F')`, because `F` and `F'` are co-proper across the join. If they are different extra
colours `e`, `e'`, then `F(e) ≠ F'(e')`, as `e`, `e'` are adjacent. ∎

**15.4 Joins with robust graphs (not found).** If `G` has a selector at level `a` and `H` is nonempty
and `b`-robust, then `G ∨ H` has a selector at level `a + b + 1` with the same extra colours.

*Proof.* Let `Φ(F)` be a safe colour of `F` if there is one, and `Ψ(F|_G)` otherwise. Let `F`, `F'` be
co-proper without safe colours, with at most `a + b + 1` values in total. Let `A` and `B` be the sets
of values of both maps on `G` and on `H`. They are disjoint, as in 6.4. If `|B| ≤ b`, then `F|_H` or
`F'|_H` has a safe colour, and it is safe on the join. So `|B| ≥ b + 1`, `|A| ≤ a`, and
`Ψ(F|_G) ≠ Ψ(F'|_G)`. ∎

**15.5 Corollaries (not found).** Let `S` be `(χ(S) - 1)`-robust, for example a complete graph, an odd
cycle, or a join of connected graphs with `χ ≤ 3`.
1. If `G` is persistent and `ω(G) ≥ χ(G) - 1`, then `G ∨ S` is persistent. In particular all iterated
   cones over `G` are persistent.
2. If `χ(R) = 4`, then `R ∨ S` is persistent, by 16.1. For `S` complete this is 8.4.

## 16. A colour-symmetric El-Zahar–Sauer theorem

**16.1 Theorem (strengthens El-Zahar–Sauer 1985; this form not found).** Every finite graph `G` which
is not `3`-colourable has a selector at level `3` without extra colours.

The proof needs a tool which is also used in Section 17. Let `N(X)` be the set of vertices with a
neighbour in `X`.

**16.2 Big families (not found).** A family `𝒟` of vertex sets is *big* if it is closed under supersets
and under `X ↦ N(X)`, and any two members meet. Then any two members `X`, `Y` are joined by an edge,
as `N(X) ∩ Y ≠ ∅`. If `G` is not bipartite, every big family extends to one that contains `X` or
`V ∖ X`, for every `X ⊆ V`.

*Proof.* Take a maximal big family `𝒟` above the given one (Zorn's lemma, if `G` is infinite). Suppose
it contains neither `X` nor its complement. Let `xy` be an edge inside `X`. Then `x` lies in all
iterated neighbourhoods `N^k(X)`, so these pairwise meet. If they meet all members of `𝒟`, we could
add them and their supersets to `𝒟`, a contradiction. So `N^k(X) ∩ Z = ∅` for some `Z ∈ 𝒟`. Then
`X ∩ N^k(Z) = ∅`, and the complement of `X` contains `N^k(Z) ∈ 𝒟`, a contradiction. So `X` is
independent. In the same way its complement is independent, and `G` is bipartite. ∎

*Proof of 16.1.* A selector for a component is one for `G`, so let `G` be connected. Let `𝒟` be a big
family as in 16.2, starting from `∅`. For now let the palette be `ℤ/3`.

A **lift** of `f : V → ℤ/3` is `P : V → ℤ` with `P ≡ f` and `|P(v) - P(w)| ≤ 1` whenever `v`, `w` have a
common neighbour. (Lifts to `ℤ` are the point of view of Tardif–Wrochna 2019.)

(a) Let `f`, `g` be co-proper and let `P` be a lift of `f`. Then `g` has a lift `Q` with
`Q(u) - P(v) ∈ {1, 2}` for every edge `uv`. Choose a neighbour `v₀` of `u`, let `r ∈ {1, 2}` be the
residue of `g(u) - f(v₀)`, and set `Q(u) = P(v₀) + r`. For another neighbour `v`, the number
`Q(u) - P(v)` lies in `[0, 3]` and is not divisible by 3.

(b) Two lifts `P`, `P'` of `f` differ by a constant multiple of 3. The difference takes equal values
at vertices with a common neighbour, so it alternates along walks. If it is not constant, it is a
`2`-colouring of `G`.

(c) Let `med(P)` be the largest `t` with `{P ≥ t} ∈ 𝒟`. Then `{P = t}` is the intersection of a member
of `𝒟` with the complement of a non-member, so `med(P)` is a value of `P`. In (a),
`med(Q) - med(P) ∈ {1, 2}`: the neighbours of `{P ≥ t}` lie in `{Q ≥ t + 1}`, and the neighbours of
`{P ≤ t}` lie in `{Q ≤ t + 2}`.

For `f` with a lift let `col(f) = med(P) mod 3`; by (b) this is well defined. For the other maps let
`col` be a proper `3`-colouring of `K_3^G`, which exists by El-Zahar–Sauer (3.1). By (a), of two
co-proper maps both or neither have a lift. So `col` is a proper colouring.

If all values of `f` are among `a`, `b`, then `f` has a lift with two consecutive or equal values. One
of the sets `{f = a}`, `{f = b}` is in `𝒟`. If this is `{f = c}`, then `col(f) = c`. This does not
depend on the names of the colours. If `f` has no lift, it has all three values, and `col(f)` is
trivially one of them.

Now let the palette be `[N]`. For each `T ⊆ [N]` with `|T| ≤ 3` choose an injection `ε_T : T → ℤ/3`.
Let `Ψ(f)` be the value `c` of `f` with `ε_T(c) = col(ε_T ∘ f)`, `T = Im f`. If `S ⊇ T` and `|S| ≤ 3`,
then `ε_S(Ψ(f)) = col(ε_S ∘ f)`: either `S = T`, or `f` has at most two values and we use the previous
paragraph. So for co-proper `f`, `g` with all values in `S`, `Ψ(f) = Ψ(g)` would give
`col(ε_S ∘ f) = col(ε_S ∘ g)`, a contradiction. ∎

## 17. Cone vertices can repair nonpersistence

**17.1 Theorem (not found).** Let `G` be finite and connected with `χ(G) = 5`. Suppose that no
independent set separates two odd cycles: if `V = I ∪ A ∪ B` with `I` independent, `A ∩ B = ∅` and no
edges between `A` and `B`, then `G[A]` or `G[B]` is bipartite. Then `G` has a selector at level `4`
with at most `4^{|V|}` extra colours. Hence `G ∨ K_j` is persistent for all `j ≥ 4^{|V|}`.

*Proof.* Call `X ⊆ V` **small** if `G[X]` is bipartite, or if `X ⊆ I ∪ B` with `I` independent, `G[B]`
bipartite and `N(B) ⊆ I ∪ B`.

(a) *If `N(X)` is small, so is `X`.* If `G[N(X)]` is bipartite, then so is `G[X]`, as only vertices
of `X ∩ N(X)` have neighbours in `X`. If `N(X) ⊆ I ∪ B`, the vertices of `X ∖ (I ∪ B)` have all their
neighbours in `I ∪ B`, in fact in `I`, since `N(B) ⊆ I ∪ B`. Add them to `B`.

(b) *Two small sets do not cover `V`.* Otherwise `G` is `4`-colourable. For two bipartite sets this is
clear. Let `X ⊆ I ∪ B` as above, and let `Y ⊆ I' ∪ B'` be covered by an independent and a bipartite
set. Colour `B` with colours 1, 2, the rest of `I` with 3, the rest of `B'` with 1, 2, and the
remaining vertices, which lie in `I'`, with 4. Edges leaving `B` end in `I`.

By (a) and (b) the complements of small sets form a big family. Let `𝒟` be an extension of it as in
16.2. For `f : V → [N]` let `Ψ(f) = c` if `{f = c} ∈ 𝒟`; members of `𝒟` meet, so there is at most one
such `c`. Otherwise let `Ψ(f)` be an extra colour which records the *rank function* of `f`:
`v ↦ |{c ∈ Im f : c < f(v)}|`.

Let `f`, `g` be co-proper with at most four values in total. If `Ψ(f) = Ψ(g) = c` is a colour, there is
an edge between `{f = c}` and `{g = c}`, a contradiction. Suppose that `Ψ(f) = Ψ(g)` is an extra colour.
Then `f` and `g` have the same level sets, in the same order. No level set is in `𝒟`. So two level
sets never cover `V`, and there are at least three.

*Four level sets.* Then `f` and `g` have the same four values, in the same order, so `f = g`. So `f` is
co-proper to itself, which is a proper `4`-colouring of `G`.

*Three level sets* `X₁, X₂, X₃`. Let `a₁ < a₂ < a₃` be the values of `f` and `b₁ < b₂ < b₃` those of
`g`, all among four colours. If `a_i = b_j`, there are no edges between `X_i` and `X_j`. Two triples
in a set of four colours share at least two values, and one of the following holds.
* `a_i = b_i` for two indices `i`. Then two level sets are independent, and their union is bipartite,
  hence small. So the third level set is in `𝒟`, a contradiction.
* `a_i = b_i` for one index and `a_j = b_k` for the other two. Then `X_i` is independent and there are
  no edges between `X_j` and `X_k`. By assumption one of them, say `X_k`, is bipartite. So
  `X_i ∪ X_k` is small and `X_j ∈ 𝒟`, a contradiction.
* `a_1 = b_2` and `a_2 = b_3`, or the same with `f`, `g` exchanged. Then there are no edges from `X_2`
  to the other level sets, and `G` is not connected.

There are at most `4^{|V|}` rank functions. The last statement is 15.3. ∎

**17.2 Theorem (not found).** Let `k ≥ 1` and `m ≥ 2k + 2`. No independent set separates two odd cycles
of the Kneser graph `K(m, k)`.

This reflects that the neighbourhood complex of `K(m, k)` is simply connected (Lovász 1978). The proof
is elementary.

*Proof.* Let `I`, `A`, `B` be as in 17.1. Consider sets `X ⊆ [m]` with `k ≤ |X| ≤ m - k`. All
`k`-subsets of `X` are adjacent to all `k`-subsets of `Xᶜ`. Say that `X` *sees* a label `I`, `A`, `B` if
some `k`-subset of `X` or of `Xᶜ` has this label. If `X` sees both `A` and `B`, then all `k`-subsets with
labels `A` and `B` are on the same side of `X`, and the other side has only label `I`. The *type*
`t(X)` is
* `0` if `X` does not see `B`; `2` if `X` sees `B` but not `A`;
* `3` if `X` sees both, inside `X`; `1` if `X` sees both, inside `Xᶜ`.

*Types `0` and `2` do not occur at `X` and `X + x`.* There are a `k`-set `S ⊆ X` and a `k`-set
`T ⊆ (X + x)ᶜ`. They are adjacent, so one of them has label `A` or `B`. Both sets see this label.

So along an edge `X, X + x` the type stays or moves by one step on the cycle `0, 1, 2, 3`. Let
`δ ∈ {-1, 0, 1}` be this step. *The sum of `δ` around a square `X, X + x, X + x + y, X + y` is zero.*
Take a `k`-set `S ⊆ X`; it is contained in all four sets. If its label is `I`, no type is `3`. If its
label is `A` or `B`, no type is `1`. So the types stay on a path in the cycle.

The layers `k, …, m - k` are at least three consecutive layers of the cube. *On them every closed `δ`
is the difference of a function `h`*: `h(X + x) = h(X) + δ(X, X + x)`. Here is a proof for the layers
`k, k + 1, k + 2`, by induction on `k - |F|`, for the sets containing a given set `F` with `|F| ≤ k`.
It is enough to define `h` on the first two layers, because any two elements of a set in a higher
layer are related by a square. If `|F| = k`, the lowest layer is `{F}`, and we integrate from `F`. If
`|F| < k`, choose `e ∉ F`. By induction there is `h` on the sets containing `F + e`. For `X ∌ e` set
`h(X) = h(X + e) - δ(X, X + e)`; the squares `X, X + e, X + x, X + x + e` show that this works.
Further layers are added one at a time in the same way.

Taking complements exchanges the types `1` and `3` and reverses inclusions. So `δ(Xᶜ - x, Xᶜ) =
δ(X, X + x)` and `h(X) + h(Xᶜ)` is a constant `C`. Also `h - t` is constant modulo `4`.

Let `S`, `T` be adjacent vertices in `A`. Each `Z` with `S ⊆ Z ⊆ Tᶜ` has type `0`: a `k`-set with label
`B` in `Z` or `Zᶜ` would be adjacent to `T` or `S`. So `h(S) = h(Tᶜ) = C - h(T)`. If `2h(S) ≠ C` for all
`S ∈ A`, the sign of `2h - C` is a proper `2`-colouring of `A`. The same holds for `B`, with type `2`.
So if neither is bipartite, there are `S ∈ A` and `T ∈ B` with `h(S) = C/2 = h(T)`. But `t(S) = 0` and
`t(T) = 2`, and `h - t` is constant modulo `4`, a contradiction. ∎

**17.3 Theorem (not found).** Let `k ≥ 32767`. The graph `K(2k + 3, k)` is nonpersistent, but
`K(2k + 3, k) ∨ K_j` is persistent for all `j ≥ 4^{C(2k+3, k)}`.

*Proof.* The first part is 12.3. `K(2k + 3, k)` is connected, since two `k`-sets which differ in one
element have a common neighbour. It has chromatic number `5`. So 17.1 and 17.2 give the second part. ∎

**17.4 Corollary (not found).** There is a finite nonpersistent graph `G` such that the cone `G ∨ K_1` is
persistent.

*Proof.* Take `G = K(2k + 3, k) ∨ K_j` with `j` maximal such that `G` is nonpersistent. ∎

So the converse of the cone conjecture (14.2) is false. The bound on `j` is far from optimal, and we do
not know the `j` at which the change happens.

## 18. The Kneser graphs `K(m, 2)`

**18.1 Theorem (not found; the first open case of [note, Conjecture 3]).** `K(m, 2)`, the complement of
the line graph of `K_m`, is persistent for every `m`. For `m ≥ 4`, so are its joins with
`(χ - 1)`-robust graphs.

*Proof.* If `m ≤ 3` there are no edges. Let `m ≥ 4`, so `χ = m - 2`. A family of pairs is a *star* if its
members have a common point.

(a) *Let `𝒜`, `ℬ` be families of pairs such that each `A ∈ 𝒜` meets each `B ∈ ℬ`. If `𝒜` is not a star,
then `|ℬ| ≤ 4`.* Let `{p, q} ∈ 𝒜`. Every `B ∈ ℬ` contains `p` or `q`. Some member of `𝒜` avoids `p`. The
`B` containing `p` meet it, so there are at most two of them. The same holds for `q`.

So two families which are not stars and have at least five members are joined by an edge of `K(m, 2)`.

(b) *If the pairs in `[m]` are coloured with `s ≤ m - 3` colours, some colour class is not a star and has
at least five members.* Suppose not. Let `s₁` colour classes be stars, and choose a centre of each. Let
`T` be the set of the other points, `|T| ≥ m - s₁`. The pairs inside `T` have one of the other
`s - s₁ ≤ |T| - 3` colours, each used at most four times. So `C(t, 2) ≤ 4(t - 3)` with `t = |T| ≥ 3`,
i.e. `t² - 9t + 24 ≤ 0`. This has no real solution.

So the value on a class as in (b) is a selector at level `m - 3` (15.2). Now use 15.1 and 15.4. ∎

In 27.10 we determine which induced subgraphs of `K(m, 2)` have chromatic number `m - 2`, and show that all of them are persistent.

## 19. Which Hajós sums are persistent?

Let `χ(F) = χ(R) = n + 1`, `n ≥ 2`, let `xy ∈ E(F)`, `ab ∈ E(R)`, and let `S` be the Hajós sum with
`x = a`: delete `xy` and `ab`, add `yb`. For the notions *frozen* and *pinned-incompatible* see Sections
7 and 13.

**19.1 Theorem (not found).** Let `R` be persistent, let `R - ab` be `n`-colourable, and let `a` and `b`
be frozen in `R - ab`. Then `S` is persistent iff `F` is not pinned-incompatible at `x`. In particular
`S` is persistent if `F` is.

*Proof.* If `F` is pinned-incompatible at `x`, then `S` is nonpersistent, by the proof of 13.2. For the
converse let `H` be connected and not `n`-colourable, and let `φ` be a proper `n`-colouring of `S × H`.
As `a` and `b` are frozen, `φ(a, ·) = α` and `φ(b, ·) = β` are constant. If `α ≠ β`, then `φ` is a proper
colouring of `R × H`, and `H` is `n`-colourable because `R` is persistent, a contradiction. So `α = β`.
For an edge `ww'` of `H` we have `φ(y, w) ≠ φ(b, w') = α = φ(x, w')`. So `φ` is a proper colouring of
`F × H`, with constant value `α` over `x`. The maps `φ(·, w)` for `w ∈ H` give a homomorphism from `H`
to the subgraph of `K_n^F` on the maps with value `α` at `x`. By permuting colours, `α` can be replaced
by any other colour. If `F` is not pinned-incompatible at `x`, one of these subgraphs is
`n`-colourable, and so is `H`, a contradiction. If `F` is persistent, `K_n^F` is `n`-colourable. ∎

**19.2 Corollary (not found).** The Hajós sum of `F` and `K_{n+1}` at `x` is persistent iff `F` is not
pinned-incompatible at `x`. For sums of copies of `K_{n+1}` persistence is due to Sauer–Zhu 1992.

*Proof.* In `K_{n+1} - ab` both `a` and `b` lie in `n`-cliques, so they are frozen by 4.1. ∎

**19.3 (not found).** If `x` is frozen in `F`, for example in an `n`-clique, then `F` is
pinned-incompatible at `x` iff it is nonpersistent.

*Proof.* As in 19.1: a proper `n`-colouring of `F × H` is constant over `x`. ∎

**19.4 Corollary (not found).** For each `n ≥ 2` the following are equivalent.
1. Some `(n + 1)`-critical graph is pinned-incompatible at some vertex.
2. Some `(n + 1)`-critical nonpersistent graph contains `K_n`.

*Proof.* 1 ⇒ 2 is in the note: take the Hajós sum with `K_{n+1}` (13.2). 2 ⇒ 1 is 19.3. ∎

So the first case `n = 4` of [note, Conjecture 5] asks if there is a nonpersistent `5`-critical graph
which contains `K_4`.

## 20. How many cone vertices are needed?

Let `m ≥ 0`. We say that `G` has an **`m`-hub** if it contains a clique `Q` of size `m` which is completely
joined to a connected non-bipartite subgraph `R`. If `ω(G) ≥ m + 3`, take for `R` a triangle. Every
non-bipartite graph has a `0`-hub. A graph has a `1`-hub iff it contains an odd wheel, that is, iff some
neighbourhood is not bipartite.

**20.1 Theorem (not found).** Let `G` be finite with `χ(G) > n = m + 3` and with an `m`-hub. If
`χ(K_n^G) ≤ n + j`, then `G` has a selector at level `n` with `j` extra colours.

*Proof.* Let `U = V(R)`. For a map `f : V → [N]` call a colour `c` *safe* if it is used by `f` on `Q ∪ U`
and every vertex of `Q ∪ U` has a neighbour (in `G`) with colour `c`. Define `Ψ(f)` as follows.
1. If there is a safe colour, choose one.
2. If not, and `f|_U` has a lift to `ℤ` in the sense of Section 16, take the median colour of `f|_U`.
   Lifts are defined after naming the values by `ℤ/3`. A map with at most two values has a lift. For three
   values neither the lift nor the median colour depends on the names.
3. If not, let `S = f(Q ∪ U)`. If `|S| = n` and `f(V) ⊆ S`, take the colour of `f` in a fixed
   `(n + j)`-colouring of `K_S^G`, in which constant maps get their value. So every other map gets one of
   its values or one of `j` extra colours. In the remaining cases take any value of `f`.

Let `f`, `g` be co-proper with at most `n` values in total, and let `S` be a set of `n` colours containing
them.

*(a) A safe colour of `f` is not used by `g` on `Q ∪ U`.* If `g(y) = c`, `y` has a neighbour `z` with
`f(z) = c`.

*(b) If `f` has no safe colour, then `f` is injective on `Q` and `f(Q) ∩ f(U) = ∅`.* If `f(q) = f(r)` with
`q ≠ r` in `Q`, or `f(q) = f(u)`, this colour is seen by all of `Q ∪ U`.

*(c) If moreover `f|_U` has no lift, then `f(Q ∪ U)` has `n` elements.* `f|_U` has at least three values,
and `f(Q)` has `m`. So `f(Q ∪ U)` is the whole palette.

If `f` has a safe colour, then `Ψ(f) ∉ g(Q ∪ U)`. In cases 1 and 2 for `g`, `Ψ(g) ∈ g(Q ∪ U)`. In case 3
`g(Q ∪ U)` is the whole palette by (c), so this case does not occur. So let `f`, `g` have no safe
colours. The values of `f` and `g` on `U` avoid `f(Q) ∪ g(Q)`: for `f(U)` and `g(Q)` this is
co-properness. So they lie in a set of at most `n - m = 3` colours. By 16.1 for `R`, if `f|_U` has a lift, so
has `g|_U`, and the medians differ. Otherwise both maps are in case 3 with the same palette by (c), and
the fixed colouring separates them. ∎

**20.2 Theorem (not found).** Let `G` be finite with `χ(G) = n + 1`, and `j ≥ 0`.
1. If `G ∨ K_j` is persistent, then `χ(K_n^G) ≤ n + j`.
2. `χ(K_n^G) ≤ n + j` iff `χ(G × H) = χ(G)` for all finite `H` with `χ(H) ≥ χ(G) + j`.
3. Suppose `n ≥ 3` and `G` has an `(n - 3)`-hub. Then the converse of 1 holds: `G ∨ K_j` is persistent iff
   `χ(K_n^G) ≤ n + j`, that is, iff `χ(G × H) = χ(G)` for all finite `H` with `χ(H) ≥ χ(G) + j`.

*Proof.* 1. Send `f : V → [n]` to the map on `G ∨ K_j` which uses `j` new colours on `K_j`. This is a
homomorphism `K_n^G → K_{n+j}^{G ∨ K_j}`. By 2.2 the second graph is `(n + j)`-colourable.
2. If `χ(G × H) ≤ n`, then `H → K_n^G`. Conversely take `H = K_n^G`.
3. Use 20.1 and 15.3. ∎

So for graphs with an `(n - 3)`-hub, `χ(K_n^G) - n` is the exact number of cone vertices needed. By
22.2 it is at most `n(|V| - 2)`, and with `G ∨ K_j` also `G ∨ K_{j+1}` is persistent. This applies if `ω(G) ≥ χ(G) - 1`, and to all
`5`-chromatic graphs which contain an odd wheel.

**20.3 Corollary (not found; extends 15.5).** Let `G` be finite and persistent with `χ(G) = m + 4` and
with an `m`-hub. Then all `G ∨ K_j` are persistent, and so are the joins of `G` with
`(χ - 1)`-robust graphs. In particular the cone conjecture is true for `5`-chromatic graphs which
contain an odd wheel.

## 21. Graphs without selectors

At level `3` every non-`3`-colourable finite graph has a selector (16.1). At level `4` this fails, and
extra colours do not help.

A **sweep** of `G` is a sequence of partitions `V = X_t ∪ I_t ∪ Y_t`, `0 ≤ t ≤ T`, such that `I_t` is
independent, there are no edges between `X_t` and `Y_t`, between `X_t` and `Y_{t+1}`, and between `I_t` and
`I_{t+1}`, and `Y_0 = ∅ = X_T`.

**21.1 Theorem (not found).** A graph with a sweep has no selector at level `4`, for any finite set `E` of
extra colours.

*Proof.* Let `Ψ` be a selector for the palette `{0, 1, …, M}`. For `0 < x < y` let `F_t^{xy}` have the value
`x` on `X_t`, `0` on `I_t` and `y` on `Y_t`. Its *kind* is `X`, `I`, `Y`, if `Ψ(F_t^{xy})` is `x`, `0`, `y`, and
`e` if it is the extra colour `e`. Colour the pair `x < y` by the sequence of the kinds for
`t = 0, …, T`. This is a finite number of colours. If `M` is large, some consecutive pairs `x < y < z`
have the same colour (Erdős–Hajnal 1968). The maps `F_t^{xy}` and `F_t^{yz}` are co-proper and have the
values `0, x, y, z`. So they get different colours, and the kind is `X` or `Y`. For `t = 0` it is `X`,
as `Y_0 = ∅`. If it is `X` for `t`, it is `X` for `t + 1`: otherwise `Ψ(F_t^{yz}) = y = Ψ(F_{t+1}^{xy})`. These
two maps are co-proper, as they agree only on `X_t × Y_{t+1}` and `I_t × I_{t+1}`, a contradiction. So it
is `X` for `T`. But `X_T = ∅`. ∎

**21.2 Theorem (not found).** The shift graphs of `5`-tuples have sweeps: the vertices are the `5`-tuples
`v_0 < ⋯ < v_4` in `{0, …, N - 1}`, and `(a_0, …, a_4)` is adjacent to `(a_1, …, a_5)`.

*Proof.* Let `w` be the word `XXIII IXXYY YXIIY YXXYY YIIIY Y`, with letters `w_0, …, w_25`. For
`0 ≤ t ≤ 5N` put `v` in the set `w_p`, where `p = Σ_i min(max(t - 5v_i, 0), 5)`. So `v` reads the word from
the first to the last letter; it reads five letters from the time `5v_i` on, for each `i`, and waits
otherwise. Let `u = (a_0, …, a_4)`, `v = (a_1, …, a_5)` and `P = Σ_{i ≤ 5} min(max(t - 5a_i, 0), 5)`. Then
`u` is at `min(P, 25)` and `v` is at `max(P - 5, 0)`, and in one step `P` grows by at most one. So we have
to check a condition for each `P ≤ 30`. It says that the word is compatible with its shift by five
letters. This is a finite check. ∎

The word was found by a computer search. For blocks of `2`, `3` or `4` letters there is no such word, of any
length.

**21.3 Corollary (not found).** For every `k` there is a finite graph which is not `k`-colourable and has no
selector at any level `n ≥ 4`, for any finite set of extra colours. So there is a graph `G` such that no
iterated cone `G ∨ K_j` has a selector at level `χ(G ∨ K_j) - 1`.

*Proof.* The chromatic number of the shift graphs of `5`-tuples is unbounded (Erdős–Hajnal 1968). Selectors
at level `n` give selectors at lower levels. A selector for `G ∨ K_j` at level `n + j` gives one for `G` at
level `n` with `j` extra colours: use `j` new colours on `K_j`. ∎

We first took this as a hint that shift graphs have no persistent iterated cones. The next section
shows that they do.

## 22. Every graph has persistent iterated cones

A selector has to choose a colour for `f` without knowing the palette. In `G ∨ K_j` a colouring of `K_j`
tells us the palette which is left for `G`. This is enough.

**22.1 Lemma (not found).** Let `N = n + j` and `V = V(G) ≠ ∅`. Suppose that each pair `(f, S)` with
`f : V → [N]` and `S ⊆ [N]` has a *code*, which is a value of `f` or one of `j` extra symbols, such that
`(f, S)` and `(g, T)` have different codes if `|S| = |T| = n`, `f`, `g` have all values in `S ∩ T`, and
`f`, `g` are co-proper. Then `χ(K_N^{G ∨ K_j}) ≤ N`. So if `χ(G) = n + 1`, then `G ∨ K_j` is persistent.

*Proof.* A map `F` on `G ∨ K_j` is a pair `(f, κ)`. If two vertices of `K_j`, or a vertex of `K_j` and one of
`G`, have the same colour `c`, then all vertices of `G ∨ K_j` have a neighbour of colour `c`. Select `c`; maps
which are co-proper to `F` do not use it. Otherwise `κ` is injective, and `S = [N] ∖ Im κ` has `n` elements
and contains all values of `f`. If the code of `(f, S)` is a value of `f`, select it. If it is the symbol
`e ∈ [j]`, select the colour `κ(e)`.

Let `F = (f, κ)`, `F' = (f', κ')` be co-proper, both of the second kind, with palettes `S`, `S'`. Each vertex of
`K_j` is adjacent to all of `G`, so `Im f'` avoids `Im κ` and `Im f` avoids `Im κ'`. So `f`, `f'` have all
values in `S ∩ S'`, and the codes are different. Two different values are different colours. A value of `f` is not
a colour of `κ'`, again since `G` and `K_j` are completely joined. For different symbols `e ≠ e'`, the vertices
`e`, `e'` of `K_j` are adjacent, so `κ(e) ≠ κ'(e')`. The last claim is 2.2. ∎

**22.2 Lemma (not found).** Let `χ(G) > n`, and let `U ⊆ V` meet a monochromatic edge of each map `V → [n]`, for
example `U = V ∖ {x}`, or the complement of any independent set. Then `χ(K_n^G) ≤ n |U|`.

*Proof.* Give `f` the colour `(u, f(u))`, where `u ∈ U` has a neighbour `w` with `f(w) = f(u)`. If `g` has the
same colour, then `f(w) = f(u) = g(u)`, so `f`, `g` are not co-proper. ∎

**22.3 Theorem (not found).** For every finite graph `G`, the graph `G ∨ K_j` is persistent for all
`j ≥ 64 |V(G)|³`.

*Proof.* Let `χ(G) = n + 1` and `N = n + j`.

(a) *Suppose there is a family `𝒜` of subsets of `[N]` such that for all `S ⊆ [N]` with `|S| = n` and all `c ∈ S`
some `A ∈ 𝒜` has `A ∩ S = {c}`. If `|U| |𝒜| ≤ j` for some `U` as in 22.2, then `G ∨ K_j` is persistent.* The code of
`(f, S)` is `(u, A)`, where `u ∈ U` has a neighbour `w` with `f(w) = f(u) =: c` and `A ∩ S = {c}`. Let `(g, T)`
have the same code, with `f`, `g` as in 22.1. Then `g(u) ∈ A ∩ T`, and `g(u) ∈ S`. So `g(u) ∈ A ∩ S = {c}`, and
`g(u) = f(w)`, although `u` and `w` are adjacent. So `f` and `g` are not co-proper.

(b) *Such families from polynomials* (Kautz–Singleton 1964). Let `p > 2n` be a prime with `N ≤ p³`. Identify the
elements of `[N]` with polynomials of degree at most two over `𝔽_p`. Let `A_{x,y}` be the set of the polynomials
with value `y` at `x`. Two polynomials agree in at most two points. So for given `c ∈ S` there is `x` such that
`c(x) ≠ s(x)` for all other `s ∈ S`, and `A_{x, c(x)} ∩ S = {c}`. These are `p²` sets.

(c) Let `m` be minimal with `N ≤ m³`. Then `m ≥ 4|V|`. By Bertrand's postulate there is a prime `p` with
`m < p ≤ 2m`. We have `(|V| - 1) p² ≤ 4(|V| - 1) m² ≤ (m - 4) m² ≤ (m - 1)³ + 1 - n ≤ N - n = j`. ∎

*Remark.* By 24.4 `j ≥ C |V|² log |V|` is enough too. By 20.2, `j ≥ χ(K_n^G) - n` is necessary.

**22.4 Corollary (not found).** Let `Q` be a clique in a finite graph `G` which is completely joined to a set
`W`, with `|Q| ≥ 64 |W|³`. If `χ(G) ≤ χ(G[W]) + |Q|`, then `G` is persistent.

*Proof.* `G[W] ∨ K_{|Q|} → G`; use 22.3 and 2.4. ∎

**22.5 Theorem (not found).** For each `n` there is `J` such that for all persistent `G` with `χ(G) = n + 1` and all
`j ≥ J` the graph `G ∨ K_j` is persistent. More generally `J` depends only on `n` and `q` if `χ(K_n^G) ≤ q`.

So in the cone conjecture, for given `χ(G)`, only a bounded number of cone vertices is open.

*Proof.* *Suppose there is a family `ℋ` of functions `[N] → [n]` such that each `S` with `|S| = n` is mapped
injectively by some `h ∈ ℋ`. If `q |ℋ| ≤ j`, then `G ∨ K_j` is persistent.* Let `ψ` be a `q`-colouring of `K_n^G`.
The code of `(f, S)` is `(h, ψ(h ∘ f))`, with `h` injective on `S`. If `f`, `g` are as in 22.1 and `h` is injective on
`S`, then `h ∘ f` and `h ∘ g` are co-proper, as `f`, `g` have values in `S`. So `ψ(h ∘ f) ≠ ψ(h ∘ g)`.

For `N ≤ p^{n+2}` and `p > n²(n + 1)` identify `[N]` with polynomials of degree at most `n + 1`. For given `S` there is
`x` at which all members of `S` have different values. So the functions given by a point `x` and an ordered `n`-tuple
of values suffice, and `|ℋ| = p^{n+1}`. With Bertrand's postulate `q p^{n+1} ≤ j` for all large `j`. ∎

**22.6 Theorem (not found).** Let `χ(G) = 5` and `q = χ(K_4^G)`.
1. `G ∨ K_j` is persistent for all `j ≥ q + 5`, and nonpersistent for all `j < q - 4`.
2. `G ∨ K_j` is persistent for all `j ≥ 4 |V(G)| + 1`.
3. If `G` is persistent, then `G ∨ K_j` is persistent for all `j ≥ 8`.

*Proof.* The second part of 1 is 20.2. For the other parts let `Ψ` be a selector for `G` at level `3` (16.1). Let
`f` have the image `T ⊆ S = {s_0 < s_1 < s_2 < s_3}`, and let `c = Ψ(f) ∈ T`. The code of `(f, S)` is the colour `c`, or
one of the symbols `B_0, …, B_3`, or a symbol `A_x`, where `x = α(f, S)` is a name of the colour of `f` in a
colouring of `K_S^G`.

| `T` | `c` | code |
| --- | --- | --- |
| `S` | any | `A_x` |
| three elements | the middle one | `A_x` |
| `s_0 s_1 s_2` or `s_1 s_2 s_3` | not the middle one | `c` |
| `s_0 s_2 s_3` or `s_0 s_3` | `s_0`, `s_3` | `B_0`, `B_2` |
| `s_0 s_1 s_3` | `s_0`, `s_3` | `B_1`, `B_3` |
| `s_2 s_3` | `s_2` | `A_x` |
| `s_0 s_1` | `s_1` | `A_x` |
| all other cases | | `c` |

Let `(f, S)`, `(g, S')` be as in 22.1 with the same code, `T = Im f`, `T' = Im g`, `c = Ψ(f)`, `d = Ψ(g)`. Then
`T, T' ⊆ S ∩ S'`. If `|T ∪ T'| ≤ 3`, then `c ≠ d`. If `|T ∪ T'| = 4`, then `S = S' = T ∪ T'`.

*The code is a colour.* Then `c = d`, so `S = S' = T ∪ T'`. By the table, two sets with the code `c` do not cover `S`:
for `c = s_0, s_1, s_2, s_3` they are all contained in `S ∖ {s_3}`, `S ∖ {s_0}`, `S ∖ {s_3}`, `S ∖ {s_0}`, respectively.

*The code is `B_0` or `B_1`.* Then `c = min S` and `d = min S'`. As `c ∈ S'` and `d ∈ S`, `c = d`. So `S = S' = T ∪ T'`. But `T`
and `T'` both miss `s_1`, or both miss `s_2`. For `B_2`, `B_3` use the maxima.

*The code is `A_x`, and `S ≠ S'`.* Then `|T ∪ T'| ≤ 3` and `c ≠ d`. If `|T| = |T'| = 3`, then `T = T'`, and `c = d` is the middle
element. Let `T` consist of the two largest elements of `S`. If `T'` consists of the two largest elements of `S'`, then
`T = T'`, since `T, T' ⊆ S ∩ S'`. So `c = d`. If `|T'| = 3`, then `T ⊆ T' ⊆ S`, so `c` is the middle element of `T'`, and
`c = d`. The same holds for the two smallest elements. It remains the case (*) that `T` consists of the two largest elements
of `S` and `T'` of the two smallest ones of `S'`, or conversely.

*The names.* If `q = 4`, choose the colouring of `K_S^G` by `S` such that constant maps get their value. Then every map gets
one of its values. Let `α(f, S) ∈ {0, 1, 2, 3}` be the position of this value in `S`. If `S = S'`, then `α` is different for
`f` and `g`. In case (*) one position is in `{2, 3}` and the other one in `{0, 1}`. These are `4 + 4` symbols. For general
`q`, let `α(f, S)` be the colour in a `q`-colouring, but for `T = {s_0, s_1}` one new symbol. Then (*) is excluded. If
`S = S'` and both maps have the new symbol, then `T = T'` and `c = d = s_1`, a contradiction. These are `q + 1 + 4` symbols.

2. `q ≤ 4(|V| - 1)` by 22.2. ∎

For example `K(2k + 3, k) ∨ K_j` is persistent for all `j ≥ 4 C(2k + 3, k) + 1`. This improves the
exponential bound of 17.3.

*Remark (computer search, not a formal proof).* The table was found by a SAT solver. No code with seven symbols
depends only on the positions of `T`, `c` and `x` in `S`. Codes which depend on `S`, `T`, `c`, and on the colours of `f` in
fixed `4`-colourings of all `K_{S'}^G` with `T ⊆ S'`, do not exist for `j = 1`. So this method does not
prove the cone conjecture for `χ = 5`. For `2 ≤ j ≤ 7` we do not know whether there are such codes.

**22.7 Corollary (not found).** There is a persistent finite graph `G` which has no selector at level `χ(G) - 1`.

*Proof.* Take `G₀ ∨ K_j` with `G₀` as in 21.3 and `j = 64 |V(G₀)|³`. ∎

So selectors are sufficient but not necessary for persistence, and the cone conjecture cannot be proved
by showing that persistent graphs have selectors.

## 23. Four vertices with a common neighbour

By 20.3, the cone conjecture holds for `5`-chromatic graphs with an odd wheel. The hub of the wheel need not be a single
vertex.

**23.1 Theorem (not found).** Let `n = m + 4`, and let `G` be finite with `χ(G) > n`. Suppose that `G` contains a clique `Q` of
size `m` completely joined to a connected non-bipartite subgraph `R` with vertex set `U`, such that any four
vertices of `U` have a common neighbour which is adjacent to all of `Q` (a *shared `m`-hub*). If `χ(K_n^G) ≤ n + j`,
then `G` has a selector at level `n` with `j` extra colours.

An `(m + 1)`-hub gives a shared `m`-hub: any vertex of the clique is the common neighbour. For `m = 0` the condition is that
any four vertices of `U` have a common neighbour.

*Proof.* Define safe colours and `Ψ` as in 20.1, with `S = f(V)` in case 3. We only need the following.

*(a) If `f` has values in `S` with `|S| ≤ n` and has no safe colour, then some `c ∈ S ∖ (f(Q) ∪ f(U))` is seen by all vertices
of `Q ∪ U`.* As in 20.1, `f` is injective on `Q` and `f(Q) ∩ f(U) = ∅`. So `|S ∖ f(Q)| ≤ 4`. Suppose that for each
`c ∈ S ∖ f(Q)` there is `u_c ∈ U` such that no neighbour of `u_c` which is adjacent to all of `Q` has the colour `c`. Let `x` be
a common neighbour of the at most four vertices `u_c`, adjacent to all of `Q`. Then `f(x)` is not in `S ∖ f(Q)`, so
`f(x) = f(q)` with `q ∈ Q`. This colour is seen by `U` and `Q ∖ {q}` through `q`, and by `q` through `x`. So it is safe, a
contradiction. Hence some `c ∈ S ∖ f(Q)` is seen by all of `U`, through vertices adjacent to all of `Q`, and so by all of `Q ∪ U`.
As `c` is not safe, it is not in `f(U)`.

*(b) If moreover `f|_U` has no lift, then `|S| = n`, and each colour of `S` is used on `Q ∪ U` or seen by all of `Q ∪ U`.* There
are `m` colours in `f(Q)`, three in `f(U)`, and `c`.

Let `f`, `g` be co-proper with values in `S`, `|S| ≤ n`. Let `f` have the safe colour `Ψ(f) = d`. Then `g` does not use `d` on
`Q ∪ U`. In the cases 1 and 2 for `g`, `Ψ(g) ∈ g(Q ∪ U)`. In case 3, by (b) for `g`, `d` is seen in `g` by all of `Q ∪ U`. So `f` does not
use `d` on `Q ∪ U`, a contradiction. Now let `f`, `g` have no safe colours, and let `c` be as in (a) for `f`. On `U`
both maps avoid `f(Q) ∪ {c}`: for `g` this is co-properness. So on `U` they have values in a set of three colours. If
`f|_U` has a lift, so has `g|_U`, and the medians differ. Otherwise `f(V) = g(V) = S` by (b), and the fixed colouring of
`K_S^G` separates them. ∎

**23.2 Corollary (not found).** Let `χ(G) = m + 5`, and let `G` have a shared `m`-hub. Then `G ∨ K_j` is persistent iff
`χ(K_{m+4}^G) ≤ m + 4 + j`. If `G` is persistent, then so are all `G ∨ K_j` and the joins with robust graphs.

**23.3 Example.** Let `D` be a `5`-cycle together with a new vertex `x_b` for each vertex `b` of the cycle, adjacent to the other
four vertices of the cycle. Any four vertices of the cycle have a common neighbour. All neighbourhoods are bipartite: the
one of `x_b` is a path, and in the one of a vertex of the cycle all edges join the cycle to the new vertices. So `D` has a
shared `0`-hub, but contains no odd wheel. If `G` contains `D` as an induced subgraph, 23.2 applies with `m = 0`.

The condition needs triangles: two adjacent vertices of `U` have a common neighbour. So 23.2 says nothing about triangle-free
graphs.

**23.4 Corollary (not found).** If a persistent graph `G` with `χ(G) = 5` has a nonpersistent cone `G ∨ K_j`, then `j ≤ 7`, and `G`
contains no connected non-bipartite induced subgraph in which any four vertices have a common neighbour in `G`. In particular
all neighbourhoods in `G` are bipartite.

*Proof.* 22.6 and 23.2. If the neighbourhood of `x` is not bipartite, take a non-bipartite component of it. ∎

**23.5 Theorem (not found).** Let `G` be persistent with `χ(G) = m + 5`, and `N = m + 4 + j`. Let `H` be finite with `χ(H) > N`, and
let `φ : G ∨ K_j → K_N^H` be a homomorphism, so that `H` shows that `G ∨ K_j` is nonpersistent. Then the common neighbourhood in
`K_N^H` of the images of the `j` cone vertices has no shared `m`-hub.

*Proof.* Let `D` be the graph induced on this common neighbourhood. Restriction to `G` is a homomorphism
`K_n^{G ⊔ D} → K_n^G`, where `n = m + 4`. So `χ(K_n^{G ⊔ D}) ≤ n`. If `D` has a shared `m`-hub, then so has `G ⊔ D`, and by 23.1 it
has a selector at level `n`. By 15.3 `χ(K_N^{(G ⊔ D) ∨ K_j}) ≤ N`. But `φ` and the inclusion of `D` give a homomorphism
`(G ⊔ D) ∨ K_j → K_N^H`, and so `H → K_N^{(G ⊔ D) ∨ K_j}`. So `χ(H) ≤ N`, a contradiction. ∎

So for `χ(G) = 5` a counterexample to the cone conjecture gives a vertex `z` of some `K_5^H` with `χ(H) ≥ 6` whose
neighbourhood contains an image of `G`, but no odd wheel. If a neighbourhood in `K_5^H` which is not `4`-colourable always
contained an odd wheel, then the cone conjecture would hold for `χ = 5`. We do not know whether this is true.

## 24. The number of vertices and edges

Every graph with `χ(G) = k` has at least `k` vertices and at least `k(k-1)/2` edges. We show that graphs which are close to
these bounds are persistent, and so are graphs with very many edges. Proofs of 24.1–24.3 are in
[GraphCity](../graph_city/GraphCity/Coloring/CliqueJoin.lean).

**24.1 König's theorem (Kőnig 1931).** Let `r` be a relation between finite sets `A` and `B`. There are `T ⊆ A` and `R ⊆ B` such that no
pair in `r` lies between `A ∖ T` and `B ∖ R`, and such that `r` contains injections `T → B ∖ R` and `R → A ∖ T`.

*Proof.* Let `(T, R)` be a cover with `|T| + |R|` minimal. For `Y ⊆ T` let `N ⊆ B ∖ R` be the set of the elements related to `Y`. Then
`(T ∖ Y, R ∪ N)` is a cover, so `|Y| ≤ |N|`. Hall's theorem gives the first injection, and the second one is symmetric. ∎

**24.2 Theorem (not found in this form).** Let `χ(G) = k` and `|V(G)| ≤ k + p`. There are a clique `Q` and a set `W` completely joined to
`Q` with `|W| ≤ 3p`, `|Q| ≥ k - 2p` and `χ(G) = χ(G[W]) + |Q|`.

For `k`-critical graphs with at most `2k - 2` vertices, Gallai (1963) proved that the complement is disconnected. Here `G`
is arbitrary, and the proof is short.

*Proof.* Two nonadjacent vertices can share a colour. So if there are `s` disjoint nonadjacent pairs, then `k ≤ |V| - s`, and
`s ≤ p`. Take `s` maximal. Let `W₀` be the set of the `2s` vertices in the pairs, and `Q₀` its complement, a clique by maximality. Apply
24.1 to the nonadjacent pairs between `W₀` and `Q₀`. We get `T ⊆ W₀` and `R ⊆ Q₀` such that `W₀ ∖ T` is completely joined to
`Q = Q₀ ∖ R`, and the elements of `T` and `R` have distinct nonadjacent partners in `Q` and `W₀ ∖ T`. These are `|T| + |R|`
disjoint nonadjacent pairs, so `|T| + |R| ≤ s`. Let `W = (W₀ ∖ T) ∪ R`. Then `|W| ≤ 2s + |R| ≤ 3p`, and
`|Q| = |V| - 2s - |R| ≥ (k + s) - 3s ≥ k - 2p`. Colour `W` with `χ(G[W])` colours and `Q` with `|Q|` new ones, and give each `t ∈ T` the
colour of its partner in `Q`. This is a proper colouring of `G`. The other inequality is clear. ∎

**24.3 Lemma (Dirac 1952).** If `G` is not `n`-colourable, then some set `U` of vertices has `G[U]` not `n`-colourable and
`n |U| ≤ 2 |E(G)|`.

*Proof.* Take `U` minimal. Each `u ∈ U` has at least `n` neighbours in `U`, since otherwise an `n`-colouring of `G[U ∖ {u}]` extends
to `u`. Sum the degrees. ∎

**24.4 Theorem, a better bound for the cones (not found).** Let `χ(G) = n + 1`, `w = |V(G)|` and `n + j < 2^L`. If `w(w + n)L ≤ j`,
then `G ∨ K_j` is persistent.

This improves 22.3 from `w³` to about `w² log w`. The proof is in [GraphCity](../graph_city/GraphCity/Coloring/ConeOrder.lean).

*Proof.* We use codes as in 22.1. So let `f : V → S` with `|S| = n`, `S ⊆ [N]`, `N = n + j`. For a vertex `u` let `B(u)` be the set of the colours
in `S` which `f` does not use on the neighbours of `u`. A vertex `u` and a linear order `σ` of `[N]` *serve* `(f, S)` if `f(u)` is
`σ`-larger than all elements of `B(u)`.

(a) *If `f`, `g` are co-proper, `f, g : V → S ∩ T`, then no `(u, σ)` serves `(f, S)` and `(g, T)`.* The colour `g(u)` is in `S`, and `f` does not use
it on the neighbours of `u`. So `g(u) ∈ B(u)`, and `g(u) < f(u)`. By symmetry `f(u) < g(u)`.

(b) *There is a nonempty set `D ⊆ V` such that `|B(u)| < |D|` and `f(u) ∉ B(u)` for all `u ∈ D`.* Let `V₀` be the set of the vertices with a neighbour of
the same colour. If the sets `B(u)`, `u ∈ V₀`, satisfied Hall's condition, we could give the vertices in `V₀` distinct new colours from
these sets. The result would be a proper colouring of `G` with colours in `S`. So Hall's condition fails for some `D ⊆ V₀`.

(c) *A random pair `(u, σ)` serves `(f, S)` with probability at least `1/w`.* The vertex `u` is in `D` with probability `|D|/w`. In this case `f(u)`
is the largest element of `B(u) ∪ {f(u)}` with probability at least `1/|D|`.

(d) There are less than `2^{(w+n)L}` pairs `(f, S)`. We choose pairs `(u, σ)` one after the other, such that each serves at least the fraction
`1/w` of the `(f, S)` which are not yet served. After `w` steps at most half of them are left. So `w(w + n)L ≤ j` pairs serve all
`(f, S)`. These are the codes. ∎

**24.5 Theorem, few vertices (not found).** Let `χ(G) = k ≤ 2^L`.
1. If `17 (|V(G)| - k)² L ≤ k`, then `G` is persistent. So `|V(G)| ≤ k + √(k / (17⌈log₂ k⌉))` is sufficient.
2. If `|V(G)| ≤ k + 2`, then `G` is persistent, for every `k`.

*Proof.* Let `p = |V(G)| - k`, and take `Q`, `W` from 24.2. Then `G[W] ∨ K_{|Q|}` is a subgraph of `G` with chromatic number `k`. By 2.4 it is
enough that it is persistent. We have `|W| ≤ 3p` and `χ(G[W]) = k - |Q| ≤ 2p`. By 24.4 it is persistent if
`3p(3p + 2p)L ≤ |Q|`, and this holds if `15p²L ≤ k - 2p`. This gives 1. For 2 we may assume `k ≥ 5`, by 3.1. Now `χ(G[W]) ≤ 4`. Move
`4 - χ(G[W])` vertices from `Q` to `W`. Then `χ(G[W]) = 4`, and `G[W] ∨ K_{k-4}` is persistent by 8.4. ∎

Part 2 is weaker than 9.1, but it does not use the classification of small critical graphs, and it is formalized.

**24.6 Theorem, few edges (not found).** Let `χ(G) = n + 1 ≤ 2^L`.
1. If `17 (2|E(G)| - n(n+1))² L ≤ (n+1) n²`, then `G` is persistent. So
   `|E(G)| ≤ n(n+1)/2 + n √((n+1) / (68⌈log₂(n+1)⌉))` is sufficient.
2. If `2|E(G)| < n(n+4)`, then `G` is persistent, for every `n`.

*Proof.* Let `2|E(G)| < n(n + p + 2)`. By 24.3 there is `U` with `χ(G[U]) = n + 1` and `|U| ≤ n + 1 + p`. By 2.4 it is enough that `G[U]` is
persistent. Apply 24.5, with `p = ⌊(2|E(G)| - n(n+1))/n⌋` for 1, and `p = 2` for 2. ∎

There is no condition on the number of vertices here: `G` may be large and sparse.

**24.7 Remark (not formalized).** For `k`-critical graphs with `k + p` vertices, `2 ≤ p ≤ k - 1`, Gallai (1963) proved
`|E| ≥ k(k-1)/2 + pk - p(p+1)/2 - 1`. We know this bound only from later papers which quote it. It increases with `p`. Together with 9.1 it gives:
if `χ(G) = k ≥ 5` and `|E(G)| < k(k-1)/2 + 4k - 11`, then `G` is persistent. For example every `5`-chromatic graph with at most `18` edges
is persistent. (A critical subgraph with `p ≤ 3` is persistent by 9.1. For `4 ≤ p ≤ k - 1` it has at least
`k(k-1)/2 + 4k - 11` edges by Gallai's bound, and for `p ≥ k` at least `(k-1)(k+p)/2 ≥ k(k-1)`, which is more.) The same bound
improves the constant in 24.6 by a factor of about `2`.

**24.8 Theorem (Schrijver 1978; wide colourings: Simonyi–Tardos 2006, Gyárfás–Jensen–Stiebitz 2004).** For all `t ≥ 2` and odd `ℓ` there is a
finite graph `G` with `χ(G) ≥ t` and a colouring with `t` colours such that no walk of length `ℓ` joins two vertices of the same colour.

*Proof* ([GraphCity](../graph_city/GraphCity/Families/StableKneser.lean)). Let `m = t(2a + 1)` and `k = ta + 1`. The vertices of `G` are the `k`-subsets of `[m]` without two
consecutive elements, adjacent if disjoint. We have `χ(G) ≥ m - 2k + 2 = t` (Schrijver's theorem; the proof is Matoušek's proof for Kneser graphs, with the
length of the longest alternating subsequence in place of the number of nonzero signs). Divide `[m]` into `t` intervals with `2a + 1` elements. Each
vertex has at least `a + 1` elements in some interval, and then it contains exactly the elements at the places `1, 3, …, 2a + 1` of it. Take the number of this
interval as colour. Two sets of the same colour have at least `a + 1` common elements. But the ends of a walk of odd length `ℓ` have at most
`ℓ(m - 2k) = ℓ(t - 2)` common elements. Take `a ≥ ℓ(t - 2)`. ∎

**24.9 Theorem (Wrochna 2020, Theorem 3.1, after Tardif).** Let `k + 1 ≤ n` and `n + k + 1 ≤ c`. There is a graph `H = H(n, k, c)` with
`χ(H) = c + 1` and `c + 1 + 2n(k + 1)` vertices such that `χ(G × H) ≤ c` for all graphs `G` with a colouring with `nk` colours in which no walk of
length 5 joins two vertices of the same colour.

*Definition.* Let `J` be the set of the colours `n + 1, …, n + k + 1`, and let `X_i ⊆ [n] ∖ {i}` with `|X_i| = k`. The vertices of `H` are a clique `z_1, …, z_c`, and
`r`, `s_{ij}`, `t_{ij}` for `i ∈ [n]`, `j ∈ J`. The other edges are
* `r z_a` for `a ∉ [n]`; `s_{ij} z_a` for `a ∉ {i, j}`; `t_{ij} z_a` for `a ∉ X_i ∪ {j}`;
* `r s_{ij}`, `s_{ij} t_{ij}`, and `t_{ij} t_{ij'}` for `j ≠ j'`.

*Proof* ([GraphCity](../graph_city/GraphCity/Constructions/WideFactor.lean)). *`H` is not `c`-colourable.* We may assume that `z_a` has colour `a`. Then `r` has a colour `i ∈ [n]`. So `s_{ij}` has
the colour `j`, and `t_{ij}` has a colour in `X_i`. But the `k + 1` vertices `t_{ij}`, `j ∈ J`, form a clique, and `|X_i| = k`.

*`H` is `(c+1)`-colourable.* Give `r` a new colour, `s_{ij}` the colour `i` and `t_{ij}` the colour `j`.

*`G × H` is `c`-colourable.* Let `γ = (α, β) : V(G) → [n] × [k]` be the colouring of `G`, and `X_i = {x_{i1}, …, x_{ik}}`. Colour `(v, z_a)` with `a`, and `(v, r)` with `α(v)`. Colour `(v, s_{ij})`
with `j` if `v` has a neighbour `u` with `α(u) = i`, and with `i` otherwise. Colour `(v, t_{ij})` with `x_{ib}` if a walk of length two leads from `v` to a vertex with
`γ = (i, b)`, where we choose one such `b = b(v, i)`, and with `j` if there is none. The edges between `(v, t_{ij})` and `(v', t_{ij'})` are the only ones where
wideness is needed: if both have the colour `x_{ib}`, there is a walk of length `2 + 1 + 2` between two vertices of colour `(i, b)`. ∎

**24.10 Theorem (general numbers which are not sufficient).** Formalized in
[`ExplicitNonpersistent.lean`](../HedetniemiCompatible/ExplicitNonpersistent.lean).
1. Let `k + 1 ≤ n`, `n + k + 1 ≤ c` and `c + 1 + j ≤ nk`. Then `H(n, k, c) ∨ K_j` is nonpersistent. It has chromatic number `χ = c + 1 + j` and
   `χ + 2n(k + 1)` vertices.
2. For `2m + 3 ≤ χ ≤ m(m + 1)` there is a nonpersistent graph with chromatic number `χ`, exactly `χ + 2(m + 1)²` vertices, and
   at most `χ²/2 + 2χ(m + 1)² + (m + 1)³` edges.
3. For every `χ ≥ 9` there is a nonpersistent graph with chromatic number `χ`, at most `χ + 2(√χ + 2)²` vertices and at most
   `(5/2)χ² + 11χ(√χ + 2)` edges. (Here `√χ` can be replaced by `⌊√χ⌋`.)
4. For every `χ ≥ 9`, every `N ≥ χ + 2(√χ + 2)²` and every `E ≥ (5/2)χ² + 11χ(√χ + 2)` there are nonpersistent graphs with chromatic number `χ`
   and exactly `N` vertices, and with chromatic number `χ` and exactly `E` edges.

*Proof.* 1. Take `G` from 24.8 with `t = nk` and `ℓ = 5`. By 24.9 `χ(G × H) ≤ c`. With one new colour for each cone vertex we get
`χ(G × (H ∨ K_j)) ≤ c + j`. But `χ(G) ≥ nk ≥ c + j + 1 = χ(H ∨ K_j)`.

2. Take `n = m + 1`, `k = m`, `c = 2m + 2` and count the edges: at most `C(c, 2) + c + n(k + 1)(2c + k + 3)` in `H`, and
`j|V(H)| + C(j, 2)` more in the cone.

3. Take `m = ⌊√χ⌋ + 1` in 2. (For `χ = 9, 10` take `m = 3`.)

4. If `G` is nonpersistent and `R → G`, then the disjoint union `G ⊔ R` is nonpersistent with the same chromatic number, by 2.4 for
`G ⊔ R → G`. Take `R` without edges, or a star. ∎

So the extremal graphs are about `3χ` vertices and `(5/2)χ²` edges large, and beyond these numbers no count of vertices or of edges is
sufficient.

**24.11 Theorem (from the note, 5.5).** There is `C` such that for all large `n` some critical graph with `χ(G) = n + 1` and at most `C n` vertices is
nonpersistent, even in the pinned sense of Section 13.

*Proof.* The graph in 13.3 is a subgraph of `F[K_q]` with a fixed graph `F` and `q = ⌊n/5⌋ + 1 ≤ n`. So it has at most `|V(F)| n` vertices. ∎

For nonpersistence alone 24.10 is stronger.

**24.12 The gap.** Let `e(k)` be the largest number such that all graphs with `χ(G) = k` and at most `e(k)` edges are persistent, and define
`v(k)` in the same way for vertices. By 24.10 these numbers exist for
all `k ≥ 9`. For large `k`

`k + √(k / (17⌈log₂ k⌉)) - 1 ≤ v(k) ≤ (3 + o(1)) k` and `k²/2 + c k^{3/2} / √(log k) ≤ e(k) ≤ (5/2 + o(1)) k²`

with a constant `c > 0`. So the bound for `e` has the right order, and the factor is between `1/2` and `5/2`. The excess over the trivial bounds `k` and
`k(k-1)/2` is not known. See [`Conjectures/EdgeCount.lean`](../HedetniemiCompatible/Conjectures/EdgeCount.lean).

*Remark (not formalized).* The upper bound `w(w + n)L` in 24.4 has two factors. The fractional chromatic number of the graph on all pairs
`(f, S)` is at most `w`, by (a) and (c). The factor `(w + n)L` is lost in the greedy step. If it could be replaced by a constant, the excess
could be linear in `k`. On the other side, the graphs in 24.10 need two vertices `s_{ij}`, `t_{ij}` for each class `(i, b)` of the wide colouring, up to lower
order terms. To get excess `o(k)` in this way, vertices would have to work for many values of `i` at the same time. The
cliques `{t_{ij} : j ∈ J}` do not allow this: `K_{k+1} × K_k` has only one `k`-colouring up to a permutation of the colours, the one from the second factor.
So the colours near the class `(i, b)` are determined, and for `k ≥ 2` a vertex which belongs to the cliques of `i` and of `i'` would need two
different colours at some vertex of `G` which is near a class of `i` and a class of `i'`.

**24.13 Theorem, few missing edges (not found).** If `m` pairs of vertices of `G` are not adjacent, `|V(G)| ≤ 2^L` and `10m²L ≤ |V(G)|`, then `G`
is persistent.

*Proof.* Let `W` be the set of the vertices with a nonneighbour, so `|W| ≤ 2m`. The other vertices form a clique `Q` which is completely joined to `W`, and
`χ(G[W]) ≤ |W|`. So `|W| · 2|W| · L ≤ 8m²L ≤ |V(G)| - 2m ≤ |Q|`. Use 24.4 for `G[W] ∨ K_{|Q|} → G`, and 2.4. ∎

**24.14 Theorem, many edges (a direct consequence of Turán 1941).** If `χ(G) = n + 1` and `G` has more edges than the Turán graph
`T_n(N)`, `N = |V(G)|`, then `G` is persistent. In particular `2n |E(G)| > (n-1) N^2` is sufficient.

*Proof.* By Turán's theorem `G` contains `K_{n+1}`. ∎

**24.15 Remark (not formalized).** Brouwer (1981) showed that a `K_{n+1}`-free graph with `N ≥ 2n + 1` vertices and at least
`|E(T_n(N))| - ⌊N/n⌋ + 2` edges is `n`-colourable. So this number of edges is sufficient too. For fixed `n` for which there is a nonpersistent `F` with
`χ(F) = n + 1`, the term `⌊N/n⌋` has the right order: the disjoint union of `F` and `T_n(N - |V(F)|)` is nonpersistent, has
chromatic number `n + 1`, and has at least `|E(T_n(N))| - |V(F)| N` edges.

## 25. Other graph parameters

We compare persistence with parameters which were not used above. The results are formalized in
[`Parameters.lean`](../HedetniemiCompatible/Parameters.lean), except where we say otherwise. We did not find them in the literature.

| Parameter | Sufficient | Not sufficient |
|---|---|---|
| minimum degree `δ`, with `N = \|V(G)\|` | `δ > (3n-4)/(3n-1) N`, `n = χ - 1` (25.1) | `δ ≥ (1 - 1/(χ - 2√χ - O(1))) N` (25.2) |
| surface with Heawood number `h` | `χ ≥ h - c √(h / log h)` (25.4) | `χ ≥ h/√15 - o(h)` (25.5) |
| maximum degree `Δ`, large | `χ ≥ Δ - c √(Δ / log Δ)` (25.6) | `χ ≥ Δ/3 - o(Δ)` (24.10) |
| fractional, circular, local chromatic number | | equal to `χ` (25.9) |
| vertex-transitivity | | (25.9) |
| degeneracy | | equal to `χ - 1`, the least value (25.10) |
| tree-width | open for `χ - 1` and `χ` | `χ + 1` (25.11) |

**25.1 Theorem, minimum degree (a direct consequence of Andrásfai–Erdős–Sós 1974).** Let `χ(G) = n + 1` and `N = |V(G)|`. If
`δ(G) > (3n - 4)/(3n - 1) · N`, then `G` is persistent.

*Proof.* A `K_{n+1}`-free graph with this minimum degree is `n`-colourable. So `G` contains `K_{n+1}`. ∎

**25.2 Remark (not formalized).** Put `ρ(G) = N/(N - δ(G))`. So `ρ > χ - 4/3` is sufficient. On the other hand, for each `χ ≥ 8` there are
nonpersistent graphs with `ρ ≥ χ - 2√χ - C`. *Proof.* Let `G = H(n, k, c) ∨ K_j` as in 24.10, with `c = n + k + 1`. Replace each vertex by an independent set. The new
graph maps to `G` and contains it, so it is nonpersistent with the same chromatic number, by 2.4. Take sets of size `x` for the vertices `z_a`, of
size `nx` for the cone vertices, and of size `1` for the others. The number of vertices which are not adjacent to a given vertex is at most
`nx + |V(G)|`, and `N ≥ cx + jnx`. For `x → ∞` we get `ρ → j + c/n > χ - n - k - 1`. We may take `n` and `k` close to `√χ`. ∎

**25.3 Theorem, sparse subgraphs.** Let `χ(G) = n + 1 ≤ 2^L`. Suppose that `2|E(G[U])| ≤ a|U| + b` for each set `U` with more than `n` vertices. If
`b < (n - a)(n + p + 2)` and `15p²L + 2p ≤ n + 1`, then `G` is persistent.

*Proof.* There is a set `U` with `χ(G[U]) = n + 1` such that each vertex of `G[U]` has degree at least `n` (see 24.3). So `n|U| ≤ a|U| + b`, and
`|U| ≤ n + 1 + p`. Now use 24.5 for `G[U]`, and 2.4. ∎

**25.4 Theorem, graphs on surfaces.** Let `h` be the Heawood number of a surface, that is, the largest chromatic number which Heawood's bound allows. Let `G`
be a graph on this surface, `χ(G) = h - q ≤ 2^L`. If `60(q + 1)²L + 4(q + 1) ≤ χ(G)`, then `G` is persistent.

So for some constant `c > 0`, all graphs on the surface with `χ(G) ≥ h - c √(h / log h)` are persistent, if `h` is large. For `q = 0` this is clear: if the surface is not the
sphere, a graph with `χ(G) = h` contains `K_h` (Dirac 1952, Albertson–Hutchinson 1979).

*Proof.* Let `g` be the Euler genus. By Euler's formula a graph with `N ≥ 3` vertices on the surface has at most `3N + 3g - 6` edges. By the definition of
`h` we have `6g < (h - 2)(h - 3)`. Use 25.3 with `a = 6`, `b = 6g - 12` and `p = 2q + 2`. With `n = h - q - 1` we have
`b < (h - 6)(h + 1)` and `(n - 6)(n + p + 2) = (h - q - 7)(h + q + 3) ≥ (h - 6)(h + 1)`, since `h ≥ q² + 10q + 15`. ∎

In Lean the surface is replaced by the inequality for the numbers of edges, which is the only property that we use. (Surfaces are not in Mathlib.)

**25.5 Remark (not formalized).** A connected graph with `N` vertices and `E` edges is on a surface with Euler genus at most `E - N + 1`. So the graphs in
24.10 are on surfaces with `g ≤ (5/2 + o(1))χ²`, and `h = (√6 + o(1))√g ≤ (√15 + o(1))χ`.

**25.6 Theorem, maximum degree (from Molloy–Reed 2014; not formalized).** There is `Δ₀` such that the following holds for all `G` with maximum degree
`Δ ≥ Δ₀`. If `χ(G) = k` and `17(Δ + 1 - k)²⌈log₂ k⌉ ≤ k`, then `G` is persistent.

*Proof.* Let `r` be the largest integer with `(r + 1)(r + 2) ≤ Δ`. Molloy and Reed proved: if `Δ` is large, `c ≥ Δ - r + 1` and `χ(G) > c`, then there is a vertex
`v` such that `v` and its neighbours induce a graph which is not `c`-colourable. Apply this with `c = k - 1`. The condition holds for large `Δ`, since
`Δ + 1 - k ≤ √k/4`. So there is a set `U` with `χ(G[U]) = k` and `|U| ≤ Δ + 1`. Now use 24.5 for `G[U]`, and 2.4. ∎

**25.7 Theorem (vertex-transitive graphs with the same odd girth).** Let `F` be a graph on a finite set `X`. Let `C(F)` be the graph on `(ℤ/2)^X` in which `f` and
`f + e_u + e_v` are adjacent for all edges `uv` of `F`. Then `C(F)` is a Cayley graph, it contains `F`, and it has the same odd girth as `F`.

*Proof* ([GraphCity](../graph_city/GraphCity/Families/PairCayley.lean)). The map `x ↦ e_x` embeds `F`. A closed walk of odd length `l` in `C(F)` gives edges `u_1v_1, …, u_lv_l` of `F` with
`Σ(e_{u_i} + e_{v_i}) = 0`. So each vertex is in an even number of these edges, with multiplicity. Start at `u_1` and follow unused edges. We can stop only at `u_1`.
So we get a closed walk in `F`, and the edges which are left have the same property. In this way all edges are divided into closed walks of `F`. One of them has odd length, at
most `l`. ∎

**25.8 Lemma (known).** Let `C` be a Cayley graph of a finite group `Γ`, and `α = α(C)`.
1. (Albertson–Collins 1985) If `F → C` and each independent set in `F` has less than `|V(F)|/r` vertices, then `α < |Γ|/r`.
2. `χ(C[K_{αm}]) = |Γ|m`, for each `m ≥ 1`.
3. Each fractional colouring of a graph `G` has total weight at least `|V(G)|/α(G)`.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/Fractional.lean)). 1. Let `J` be independent in `C`. For each `t ∈ Γ` the `x` with `φ(x) + t ∈ J` form an independent set of `F`. Sum over `t`.
2. Each colour is used at most `α` times, so at least `|Γ|αm/α` colours are needed. Let `A` be independent with `α` elements. Identify the vertices of `K_{αm}` with
`A × [m]`, and give `(x, (a, s))` the colour `(-a + x, s)`. If `(y, (b, s))` has the same colour, then `x = a + z` and `y = b + z` for some `z`. So `x`, `y` are not adjacent, and
`x = y` only if `a = b`. 3. Count the pairs `v ∈ I` by weight. ∎

**25.9 Theorem (vertex-transitive nonpersistent graphs).** There are nonpersistent Cayley graphs `G` with arbitrarily large chromatic number for which
`χ(G) = |V(G)|/α(G)`.

*Proof.* Take a graph `F` without cycles of length at most 5 in which each independent set has less than `1/5` of the vertices (Erdős 1959). By 25.7 and 25.8 `C = C(F)` has no closed walk of
length 5, and `5α < |Γ|`. Let `G = C[K_{αm}]`. So `χ(G) = |Γ|m = |V(G)|/α(G)`. For large `m` we have `|Γ|m - 1 ≥ 4αm + 2|Γ| + 2`. So `G` is nonpersistent by 13.1. ∎

The fractional chromatic number `χ_f`, the circular chromatic number `χ_c` and the local chromatic number `ψ` satisfy `|V(G)|/α(G) ≤ χ_f ≤ χ_c ≤ χ` and `χ_f ≤ ψ ≤ χ` (for `ψ` see
Körner–Pilotto–Simonyi 2005). So all of them are equal to `χ` for these graphs. Lean contains the statement for `χ_f`. For comparison: if
`χ_f(G)` and `χ_f(H)` are both larger than `n`, then `χ(G × H) > n` (Zhu 2011). So if `χ(G × H) < min(χ(G), χ(H))` for a graph `G` in 25.9, then
`χ_f(H) ≤ χ(G × H) < χ(H)`. A stronger example is in 26.7.

**25.10 Theorem, degeneracy.** Let `H` be a finite graph which is not `n`-colourable. Then there is a finite `n`-degenerate graph `G → H` which is not `n`-colourable. So if there is
a nonpersistent graph with chromatic number `n + 1`, there is also an `n`-degenerate one.

A graph is `n`-degenerate if each subgraph has a vertex of degree at most `n`. Every graph with chromatic number `n + 1` has degeneracy at least `n`. All subgraphs of `n`-degenerate graphs have average degree
less than `2n`, and arboricity at most `n`.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/Degenerate.lean)). Let `π : G → H` be given, with `G` `n`-degenerate. For each vertex `h` of `H` and each set `S` of at most `n` vertices of `G` with
`π(S) ⊆ N(h)` add a new vertex above `h` with the neighbourhood `S`. The new graph is `n`-degenerate.

For an `n`-colouring of `G` let `L(h)` be the set of the colours above `h`, and `M(h)` the union of the `L(h')` with `h' ~ h`. If each `L(h)` had a colour `c(h) ∉ M(h)`, then `c` would be a
proper `n`-colouring of `H`. So `L(h) ⊆ M(h)` for some `h`. Choose `S` above `N(h)` with each colour of `M(h)` once. In each extension of the colouring the new vertex for `S` and `h` has a colour
which is not in `M(h)`. So `|L(h)|` increases. Hence the minimum of `Σ|L(h)|` over all `n`-colourings increases in each step. It is at most `n|V(H)|`. So after at most `n|V(H)| + 1`
steps, starting with the empty graph, there is no `n`-colouring. The last statement follows from 2.4. ∎

**25.11 Theorem, tree-width.** For each `χ ≥ 8` there is a nonpersistent graph with chromatic number `χ` and tree-width at most `χ + 1`.

The tree-width of a graph is always at least `χ - 1`. Mathlib has no tree-width. In Lean we use the equivalent definition by elimination orders: there are an order of the
vertices and a chordal supergraph such that each vertex has at most `w` later neighbours, and these form a clique.

*Proof* ([GraphCity](../graph_city/GraphCity/Constructions/WideFactorWidth.lean)). Take `G = H(n, 2, c) ∨ K_p` as in 24.10, with `n = ⌈χ/2⌉`, `c = n + 3` and `p = χ - c - 1`. We use an elimination order. First
eliminate the `s_{ij}`. The neighbours are `r`, `t_{ij}`, the cone vertices and the `z_a` with `a ∉ {i, j}`. These are `c + p = χ - 1` vertices. Then eliminate the `t_{ij}`, for each `i` in the order of `j ∈ J`. Now
`t_{ij}` can have edges to `r`, the cone vertices, the later `t_{ij'}` and all `z_a`. But the first one is not adjacent to `z_a` for `a = min J`: the edges added by `s_{ij}`
do not go to `z_j`. So there are at most `c + p + 2 = χ + 1` neighbours. The remaining `χ` vertices are eliminated in any order. ∎

So the largest clique minor has at most `χ + 2` vertices in these graphs. We do not know whether tree-width `χ - 1` or `χ` is sufficient, see
[`Conjectures/Treewidth.lean`](../HedetniemiCompatible/Conjectures/Treewidth.lean).

## 26. Standard measures of expansion

The condition in 11.1 is not one of the usual measures of expansion. Here we compare persistence with the usual ones. The results are formalized in
[`ExpansionMeasures.lean`](../HedetniemiCompatible/ExpansionMeasures.lean), except where we say otherwise. We did not find them in the literature.

Let `G` have `N` vertices, no isolated vertices, and `χ = χ(G)`. The random walk on `G` goes from a vertex to a random neighbour. Its eigenvalues are those of the normalised
adjacency matrix `D^{-1/2} A D^{-1/2}`. Let `1 = λ₁ ≥ λ₂ ≥ … ≥ λ_N` be these eigenvalues. For a `d`-regular graph they are the eigenvalues of `A`, divided by `d`. The conductance is the
minimum of `e(S, V∖S)/vol(S)` over the sets with `0 < vol(S) ≤ vol(V)/2`, where `vol` is the sum of the degrees. `N_G(A)` is the set of all vertices with a neighbour in `A`.

| Measure | Sufficient | Not sufficient, for each large `χ` and each `ε > 0` |
|---|---|---|
| all `\|λ_i\|`, `i ≥ 2` | `≤ 1/(χ - 2)` (26.3) | `≤ 1/(χ - 2) + ε` (26.6) |
| second eigenvalue `λ₂` (spectral gap `1 - λ₂`) | `≤ 0` (26.8) | `≤ ε` (26.6) |
| conductance | | `≥ (1 - ε)/2` (26.6) |
| vertex expansion | `\|N_G(A)\| ≥ (1 - 1/(χ-1)) N` if `\|A\| ≥ N/(χ-1)` (26.2) | the same with an error `εN` in both places (26.6) |
| `(p, β)`-bijumbled | `(χ - 1) β ≤ p N` (26.4) | |
| least eigenvalue | | Hoffman's bound, for suitable weights on the edges, is equal to `χ` (26.7; for arbitrarily large `χ`) |

So a bound for both ends of the spectrum is needed, and for large `χ` the constant `1/(χ - 2)` is exact. By Hoffman's bound we always have `|λ_N| ≥ 1/(χ - 1)`.

**26.1 Theorem, expansion at the exact threshold.** Let `χ(G) = n + 1`, `n ≥ 1`. Let `μ` be a probability weight with `μ(v) > 0` for all `v`. Suppose that there are no sets `A`, `B` without edges between them such that
`μ(A) ≥ 1/n` and `μ(B) > 1/n`. Then `G` is persistent.

In 11.1 also the pairs with `μ(A) = μ(B) = 1/n` had to be joined. On the other hand, there `μ` may be zero at some vertices. Here this is not possible: let `G` be nonpersistent and contain `K_n` (13.3), and
let `μ` be uniform on `K_n`.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/TouchingSharp.lean)). We colour `K_n^G`. If some colour class of `f : V(G) → [n]` has weight more than `1/n`, give `f` this colour. Otherwise all
classes have weight exactly `1/n`. Call `f` balanced in this case. Let `f ~ g` in `K_n^G`. Then there is no edge between `f⁻¹(c)` and `g⁻¹(c)`, for each `c`. So if one of `f`, `g` is balanced, then the other one is
too, and if neither is, they have different colours. Let `f` be balanced. The set `B` of the vertices without neighbours in `f⁻¹(c)` has weight at most `1/n`. It contains `g⁻¹(c)`, which has weight `1/n`. As `μ > 0`, we have
`g⁻¹(c) = B`. So `g` is determined by `f`, and the balanced maps induce a matching. It can be coloured with two colours. (For `n = 1` there is only one map.) ∎

**26.2 Corollary, vertex expansion.** Let `χ(G) = n + 1`. Then `G` is persistent if one of the following is true.
1. `|N_G(A)| ≥ (1 - 1/n) N` for each set `A` with at least `N/n` vertices.
2. `|N_G(A)| ≥ (n - 1)|A|` for each set `A` with exactly `⌈N/n⌉` vertices.

*Proof.* 1. If there is no edge between `A` and `B` and `|A| ≥ N/n`, then `|B| ≤ N - |N_G(A)| ≤ N/n`. Use 26.1 with uniform `μ`. 2. Let `|A| ≥ N/n`, and take `A' ⊆ A` with `⌈N/n⌉` vertices. Then
`|N_G(A)| ≥ (n - 1)|A'| ≥ (n - 1)N/n`. Use 1. ∎

**26.3 Theorem, spectral gap.** Let `χ(G) ≥ 3`. If `|λ_i| ≤ 1/(χ(G) - 2)` for all `i ≥ 2`, then `G` is persistent. In particular this holds if `G` is `d`-regular and all eigenvalues of `A`, except one
copy of `d`, have absolute value at most `d/(χ(G) - 2)`.

More generally, we may take any symmetric matrix `W` with `W(u, v) = 0` for non-adjacent `u`, `v` and with positive row sums, in place of `A`.

This improves 11.2: the graph need not be regular, and equality is allowed.

*Proof.* Let `n = χ(G) - 1`, `λ = 1/(n - 1)` and `μ = vol/vol(V)`. By the expander mixing lemma for the normalised matrix ([GraphCity](../graph_city/GraphCity/Spectral/WalkMixing.lean); see Chung 1997) sets `A`, `B` with weights `α`, `β` and no edge
between them satisfy `αβ ≤ λ √(α(1-α)β(1-β))`. So `α/(1-α) · β/(1-β) ≤ 1/(n-1)²`. If `α ≥ 1/n`, then `α/(1-α) ≥ 1/(n-1)`, so `β/(1-β) ≤ 1/(n-1)` and `β ≤ 1/n`. Use 26.1. ∎

**26.4 Corollary, bijumbled graphs** (Thomason 1987; see Krivelevich–Sudakov 2006). Let `χ(G) = n + 1` and `p > 0`. Suppose that `|e(A, B) - p|A||B|| ≤ β √(|A||B|)` for all sets `A`, `B` of vertices. If `nβ ≤ pN`, then `G` is persistent.

*Proof.* If `e(A, B) = 0`, then `p √(|A||B|) ≤ β ≤ pN/n`. So `|A| ≥ N/n` and `|B| > N/n` is impossible. Use 26.1. ∎

**26.5 Theorem, blowups around a clique.** Let `H` be a connected graph with an `n`-clique, `n ≥ 2`, and `ε > 0`. There is a graph `G`, which is a blowup of `H` by independent sets, such that
1. each `λ_i`, `i ≥ 2`, is within `ε` of `0` or of `-1/(n - 1)`;
2. any two sets with at least `(1/n + ε)N` vertices are joined by an edge.

*Proof* ([GraphCity](../graph_city/GraphCity/Spectral/CliqueBlowup.lean)). Let `K` be the clique and `q ∈ K`. Let `t(x) = 0` for `x ∈ K`, and otherwise let `t(x)` be the distance to `q`. So each `x ∉ K` has a neighbour with a smaller
value. Replace `x` by an independent set of size `M^{T - t(x)}`, where `T = max t` and `M` is large.

1. An eigenvector for an eigenvalue `θ ≠ 0` is constant on the classes. So it gives a function `g ≠ 0` on `H` with `Σ_{y ~ x} δ^{t(y)} g(y) = θ D(x) g(x)` and `Σ_x δ^{t(x)} D(x) g(x) = 0`, where `δ = 1/M` and
`D(x) = Σ_{y ~ x} δ^{t(y)}`. Suppose that for a sequence `δ → 0` there are such `θ` with `|θ| > ε` and `|θ + 1/(n-1)| > ε`. We may assume that `max|g| = 1`, and that `g` and `θ` converge. In the limit we have
`Σ_{y ∈ K, y ≠ x} g(y) = θ(n - 1)g(x)` for `x ∈ K`, and `Σ_{x ∈ K} g(x) = 0`. So `(θ + 1/(n-1)) g(x) = 0`, and `g = 0` on `K`. For `x ∉ K` almost all the weight of the neighbours is on those with
the smallest value of `t`, which is less than `t(x)`. By induction on `t(x)` we get `g(x) = 0`. This contradicts `max|g| = 1`.

2. At most `|H|M^{T-1}` vertices are not above `K`, and `N ≥ nM^T`. So for large `M` such a set has vertices above two different vertices of `K`. Hence two such sets have vertices above different vertices of `K`, which are adjacent. ∎

**26.6 Theorem, the bounds are sharp.** For all large `χ` and all `ε > 0` there is a nonpersistent graph `G` with `χ(G) = χ` such that
1. each `λ_i`, `i ≥ 2`, is within `ε` of `0` or of `-1/(χ - 2)`; so `|λ_i| ≤ 1/(χ - 2) + ε`, and `λ₂ ≤ ε`;
2. the conductance is at least `(1 - ε)/2`;
3. any two sets with at least `(1/(χ - 1) + ε)N` vertices are joined by an edge; so `|N_G(A)| > (1 - 1/(χ - 1) - ε)N` for each such set `A`.

*Proof.* Let `n = χ - 1`. By 13.3 there is a nonpersistent critical graph `H` with `χ(H) = n + 1` which contains `K_n`. Critical graphs are connected. Take `G` from 26.5. The projection `G → H` and an embedding `H → G` show that `χ(G) = χ(H)`, and
that `G` is nonpersistent, by 2.4. This gives 1 and 3. For 2, let `S` have the weight `σ ≤ 1/2`. By the one-sided mixing lemma `e(S, V∖S) ≥ (1 - λ₂)(1 - σ) vol(S) ≥ (1 - ε)/2 · vol(S)`. This is the easy
part of Cheeger's inequality. ∎

These graphs are not regular. We do not know whether `d/(χ - 2)` is the exact constant for regular graphs.

**26.7 Theorem, the least eigenvalue is not sufficient.** There are vertex-transitive nonpersistent graphs `G` with arbitrarily large `χ(G)` which have a symmetric nonnegative weight on the edges with all row sums equal to
`χ(G) - 1` and least eigenvalue `-1`.

So Hoffman's bound `1 - λ_max/λ_min` for this weighted adjacency matrix is equal to `χ(G)`. This is the largest possible value.

*Proof* ([GraphCity](../graph_city/GraphCity/Spectral/HoffmanTight.lean)). Let `r = 5` and `η = 1/(r - 1)`. *First step:* for some `m`, `D` there are `s_1, …, s_D ∈ Γ = (ℤ/2)^m` such that no five of them, with repetitions, have sum `0`, and such that
`Σ_k ψ(s_k) ≥ -ηD` for each character `ψ` of `Γ`. We take them at random (compare Alon–Roichman 1994). Among five indices one occurs an odd number of times, so the sum is `0` with probability `2^{-m}`. By the exponential
moment method and `cosh η ≤ e^{η²/2}`, the second condition fails for a given `ψ ≠ 1` with probability at most `e^{-η²D/2}`. Take `D = Cm` with `Cη² ≥ 4` and `m` large. Then `D⁵ 2^{-m} + 2^m e^{-η²D/2} < 1`.

*Second step:* let `F` be the graph on `Γ × [r]` in which `(a, i)` and `(a + s_k, j)` are adjacent for `i ≠ j` and all `k`. It has no closed walk of length 5. Let `G = F[K_q]`. The colours `(i, x) ∈ [r] × [q]` show `χ(G) ≤ rq`. Give the edges of the cliques `K_q` weight 1, and the edges
between `(a, i)` and `(a + s_k, j)` weight `1/D` for each `k`. The row sums are `(q - 1) + (r - 1)q = rq - 1`. For a function `f` on `V(G)` let `F_i(a)` be the sum of `f` over the clique of `(a, i)`, and let `Y_i(ψ) = Σ_a ψ(a)F_i(a)`. By Parseval's identity

`|Γ| · (Σ f² + Σ w(u, v)f(u)f(v)) = Σ_ψ (Σ_i Y_i(ψ)² + c_ψ Σ_{i ≠ j} Y_i(ψ)Y_j(ψ))`, where `c_ψ = (1/D) Σ_k ψ(s_k) ∈ [-1/(r-1), 1]`.

The sum over `i ≠ j` is at least `-Σ Y_i²` and at most `(r - 1) Σ Y_i²`. So all terms on the right are nonnegative, and the least eigenvalue is at least `-1`. By Hoffman's bound `χ(G) = rq`. For `q ≥ 2|V(F)| + 3` we have
`rq - 1 ≥ 4q + 2|V(F)| + 2`, and `G` is nonpersistent by 13.1. ∎

Let `χ_vec` be the vector chromatic number of Karger, Motwani and Sudan, and let `ϑ̄` be Lovász's function `ϑ` of the complement. We have `χ_vec ≤ ϑ̄ ≤ χ_f ≤ χ_c ≤ χ`. In 26.7 all of them are equal to `χ`. This is stronger than 25.9. In Lean we
prove it for `χ_vec`. For comparison: `ϑ̄(G × H) = min(ϑ̄(G), ϑ̄(H))` (Godsil–Roberson–Šámal–Severini 2016), and the same holds for `χ_vec`
(Godsil–Roberson–Rooney–Šámal–Varvitsiotis 2020). So if `χ(G × H) < min(χ(G), χ(H))` for such a graph `G`, then
`ϑ̄(H) ≤ χ(G × H) < χ(H)`.

**26.8 Remark (not formalized).** If `λ₂ ≤ 0`, then `G` is persistent: by a theorem of Smith (1970) a graph without isolated vertices whose adjacency matrix has only one positive eigenvalue is complete multipartite. So it contains
`K_χ`. (The matrices `A` and `D^{-1/2}AD^{-1/2}` have the same number of positive eigenvalues.) By 26.6 no bound `ε > 0` is sufficient.

## 27. Results from the notes in `elazarg/fresh`

This section formalizes what is new for us in two notes from the repository [`elazarg/fresh`](https://github.com/elazarg/fresh), commit `cdb07b9`: `algebra/hedetniemi/NOTES.md` ("N") and
`algebra/hedetniemi/CLASSIFICATION.md` ("C"). They were written by a language model. We have checked the proofs, and several statements here are stronger than in the notes. Where the notes
only repeat known facts or theorems of the sections above, we do not repeat them: the test with `K_n^G`, products and monotonicity, `χ ≤ 4`, Turzík's condition, weights (11.1), the spectral bound,
joins of graphs with `χ ≤ 3`, and `K(m, 2)` (Section 18).

We do not formalize the computer search in Section 8 of N, and the algorithms and their implementation in Sections 2 and 6 of C.

| | Statement | Lean | Changes |
|---|---|---|---|
| 27.1 | Reduction to lists on `G - T` (N 3) | [`Lists.lean`](../HedetniemiCompatible/Lists.lean) | any frozen set `T`; condition with degrees |
| 27.2 | Joins with a partial selector (N 2) | [`Joins.lean`](../HedetniemiCompatible/Joins.lean) | selectors at any level instead of `χ = 4` |
| 27.3 | Walks of length 5 and 7, local obstruction (N 5, 6) | [`Obstructions.lean`](../HedetniemiCompatible/Obstructions.lean) | |
| 27.4 | Replacing vertices by sets, large girth (N 4) | [`Obstructions.lean`](../HedetniemiCompatible/Obstructions.lean) | |
| 27.5 | Persistent graphs without persistent critical subgraphs (N 1) | [`CriticalSubgraphs.lean`](../HedetniemiCompatible/CriticalSubgraphs.lean) | every nonpersistent graph gives an example |
| 27.6 | Random graphs of large girth (N 4) | [`RandomGraphs.lean`](../HedetniemiCompatible/RandomGraphs.lean) | explicit constants |
| 27.7 | Criterion with `q` linear orders (C 2) | [`Classification.lean`](../HedetniemiCompatible/Classification.lean) | |
| 27.8 | Criterion with trees (C 1) | [`Classification.lean`](../HedetniemiCompatible/Classification.lean) | the tree need not be reduced |
| 27.9 | Partners with at most `b^n` vertices, `b < q` (C 3) | [`Classification.lean`](../HedetniemiCompatible/Classification.lean) | smaller `b` |
| 27.10 | Subgraphs of `K(m, 2)` (C 5) | [`KneserDeletions.lean`](../HedetniemiCompatible/KneserDeletions.lean) | no case check for small `m`; touching family |
| 27.11 | Small tests do not detect persistence (C 4) | [`Classification.lean`](../HedetniemiCompatible/Classification.lean) | any `X` with `χ(X) ≥ 5`; not connected or regular |

In this section `χ(G) = n + 1` or `χ(G) = q + 1`. We say that `G` is *persistent at `q`* if `χ(G × H) > q` for all finite `H` with `χ(H) > q`. By 2.2 `G` is persistent iff it is persistent at
`χ(G) - 1`. The advantage of this notion is that it passes from `G` to `G'` if `G → G'`, without a condition on `χ(G')`.

**27.1 Reduction to lists.** Let `χ(G) = n + 1` and let `T` be frozen (Section 7), for example the set of all vertices in `n`-cliques.
1. `G` is persistent iff for every `d : T → [n]` the maps `f` which extend `d`, and for which no edge that meets `T` is monochromatic, induce an `n`-colourable subgraph of `K_n^G`.
2. For a proper colouring `d` of `G[T]` let `L_d(x)` be the set of the colours which `d` does not use on the neighbours of `x` in `T`. Then `G` is persistent if for each `d` each component `C` of `G - T` satisfies one of the
   following: `C` is bipartite; all `L_d(x)`, `x ∈ C`, have at most two elements; their union has at most three elements; `|L_d(x)| ≥ deg_C(x)` for all `x ∈ C`; or `C` has a family of pairwise touching sets such that each map with values in
   the lists is constant on one of them.

*Proof.* 1. `G` is persistent iff there is no proper `n`-colouring `φ` of any `G × H` with `H` connected and `χ(H) > n`. In such a colouring the vertices over `T` have fixed colours `d`. So all maps `φ(·, h)` are in the set for `d`, and
they give a homomorphism from `H` to the subgraph which it induces. 2. `d` is a proper colouring, and `φ(x, h) ∈ L_d(x)` for all `h`. As `χ(G) > n`, `G - T` has no proper colouring from the lists `L_d`, so there is a component `C` which has
none. But each of the conditions gives such a colouring of `C` from `φ`. If `C` is bipartite, use the values over the two ends of an edge of `H`. If the lists have at most two elements, take a closed walk of odd length in `H`, and for each `x` the more frequent colour of `φ(x, ·)` on it. If two adjacent vertices
had the same colour, then it would occur over both ends of some step of the walk. If there are at most three colours, use 3.1. For the condition with degrees use the lifting theorem behind 10.1. The last condition is as in 6.2. ∎

**27.2 Joins.** A *partial selector* for `H` at level `b` chooses for some maps `f : V(H) → [N]` a value of `f`, such that co-proper maps never get the same value, and such that of two co-proper maps with at most `b` values in total one gets a
value. If `G` has a selector (Section 15) at level `a` and `H` has a partial selector at level `b`, then `G ∨ H` has a selector at level `a + b + 1`. So `G ∨ H` is persistent if this holds for `a = χ(G) - 1` and `b = χ(H) - 1`.

Robust graphs (6.3) and graphs with a touching family (6.2) have partial selectors. Graphs with `χ = 4` have selectors (Section 16). So `G ∨ H` is persistent if `χ(G) = 4` and `H` satisfies the condition of 11.1, for example.

*Proof.* Let `F` be a map on `V(G) ∪ V(H)`. If `F(x) = F(y) = c` for some `x ∈ V(G)`, `y ∈ V(H)`, then choose `c`. Otherwise choose the value for `F|H`, if there is one, and the value of the selector for `F|G` if not. Let `F`, `F'` be
co-proper. If `F` gets a common value `c`, then `F'` does not have the value `c`, since every vertex of `G` is adjacent to `y`, and every vertex of `H` to `x`. So `F'` does not get `c`. In the other case the two maps have
no common values, on `G` and `H`. If one gets its value from `G` and one from `H`, then the values are different, as `F(x) ≠ F'(y)`. If both get it from `H`, use the partial selector. If both get it from `G`, then `F|H` and `F'|H` have together at least `b + 1` values. None of them
occurs in `F|G` or `F'|G`. So these two maps have at most `a` values, and the selector gives different ones. ∎

**27.3 Walks and local obstructions.** Let `G` be persistent with `χ(G) = n + 1`.
1. If `n ≥ 5`, then in every colouring with at most `⌊n²/4⌋` colours the ends of some walk of length 5 have the same colour.
2. If `n ≥ 4`, then in every colouring with at most `n + 1` colours the ends of some walk of length 7 have the same colour.
3. Let the vertices be divided into `p` classes. For the class `i` let `D_i` be the set of the ends of walks of length 2 which begin in it. Then it is not possible that each `G[D_i]` has a proper colouring with `b_i` colours, of which at most `a_i`
   occur on vertices with a neighbour outside `D_i`, and `a_i + max(b_i, p - 1) + 2 ≤ n` for all `i`.

For all `n ≥ 5` and odd `ℓ` there are nonpersistent graphs with `χ = n` which have a colouring with `n` colours such that no walk of length `ℓ` has ends of the same colour. So we cannot use longer walks in place of 5 and 7 to get a condition which is also sufficient.

Part 1 contains the theorem of Wrochna (arXiv:2012.13558), with `mq` colours, where `m ≥ q + 1` and `m + q + 1 ≤ n`. Part 2 improves 5.1, where the length depends on the number of colours. Part 3 is a variant of the argument of Shitov, see Zhu 2025, Theorem 3.6.

*Proof* ([walks](../graph_city/GraphCity/Coloring/WideWalks.lean), [local](../graph_city/GraphCity/Coloring/LocalObstruction.lean)). Let `Ψ` be a proper `n`-colouring of `K_n^G`. We can assume that `Ψ(f)` is a value of `f`. We say that it *wins* on `f`. Let `N(Y)` be the set of the vertices with a neighbour in `Y`.

*Unique winners.* Let `N(Y)` be independent and let `t` be a colour. Then at most one colour `b` wins on some `f` without the value `t` and with `f⁻¹(b) ⊆ Y`. For let `g_b` be `t` on `N(Y)` and `b` elsewhere. Then `f` and `g_b` are co-proper, so `t` wins on
`g_b`. But `g_b` and `g_{b'}` are co-proper for `b ≠ b'`.

*1.* Let `S_1, …, S_m` be the classes, `m = pr` with `p + r = n`. Then `N(N(S_i))` is independent. Let `B_i(t)` be the unique winner for `Y = N(S_i)`. For a random `p`-set `P` of colours the expected number of pairs `(i, t)` with `t, B_i(t) ∈ P` is `mp(p-1)/(n-1)`. This is
more than `m` and more than `p(p - 1)`. So for some `P` there are `p` indices `i`, and for each a pair `(i, t_i)`, such that the `t_i` are not all equal. Divide the classes into `p` groups of `r`, with one of these indices in each. By Hall's theorem the groups can be named by the elements of `P` such that the group
of `i` is not named `t_i`. This is a map `f : V → P`. Let `a` win on `f`, let `X` be the union of the group `a`, and `t = t_i` for its index. Let `g` be `a` outside `N(X)`. On `N(X)` let `g` have the `r` colours outside `P`, one on `N(S_j)` for each `j` in the group, and not `B_j(t)`.
This is possible by Hall's theorem, as `B_i(t) ∈ P`. Now `f` and `g` are co-proper, so the winner on `g` is `B_j(t)` for some `j`, a contradiction.

*2.* It is enough to consider `n = 4` and five colours, as for larger `n` we can use 1. Now `N(N(N(S_i)))` is independent. Divide the classes into two pairs and one single class, and give them different colours. Let `a` win, and let `t` be the unused colour. If the block `X` of `a` is a single class, let `h_b` be `b` on `N(N(X))`
and `t` elsewhere, for the two other colours `b`. By the map which is `t` on `N(X)` and `a` elsewhere, `b` wins on `h_b` for both `b`, against uniqueness. So a pair always wins. For a given pair and winner the colour `t` is unique. This contradicts the number of possible assignments of colours.

*3.* Let `f` have different values on the classes, let `a` win, and let `i` be its class. Take a set `P ∌ a` of `max(b_i, p - 1)` colours which contains the colours of the other classes, and colour `G[D_i]` by elements of `P`. For each `t ≠ a` not used on the boundary of `D_i` let `g_t` be this colouring on `D_i` and `t` elsewhere.
These maps are pairwise co-proper, so they have different winners. If `t ∈ P`, the winner is in `P`. If `t ∉ P`, then `f` does not have the value `t`, so `t` does not win, and again the winner is in `P`. But there are at least `n - 1 - a_i > |P|` colours `t`. ∎

**27.4 Replacing vertices by sets.** Let `X` be a graph. Suppose that `G` has nonempty sets `B_x`, `x ∈ V(X)`, such that for each edge `xy` of `X` any sets `S ⊆ B_x`, `T ⊆ B_y` with `|S| ≥ |B_x|/q` and `|T| ≥ |B_y|/q` are joined by an edge.
1. If `X` is persistent and `χ(X) = χ(G) = q + 1`, then `G` is persistent.
2. For each finite `X` and each `g` there is a finite graph `G` without cycles of length at most `g` such that `χ(G × H) = χ(X × H)` for all `H`. So `χ(G) = χ(X)`, and `G` is persistent iff `X` is.
3. So for each `n ≥ 5` there are nonpersistent graphs with chromatic number `n` and arbitrarily large girth.

*Proof* ([GraphCity](../graph_city/GraphCity/Extremal/SparseReplacement.lean)). 1. Let `φ : G × H → K_q`, and let `ψ(x, h)` be a most frequent value of `φ(·, h)` on `B_x`. It occurs at least `|B_x|/q` times. If `xy` and `hh'` are edges, then there is an edge between a vertex `a ∈ B_x` with `φ(a, h) = ψ(x, h)` and a vertex `b ∈ B_y` with
`φ(b, h') = ψ(y, h')`. So `ψ` is a proper colouring of `X × H`. 2. Replace the vertices of `X` by large sets, take random sparse bipartite graphs for the edges, and delete a vertex from each short cycle. Use this with `q = |X|`. For the existence of a homomorphism `G → K` in place of products this is the sparse incomparability lemma of Nešetřil and Rödl (1989). ∎

**27.5 Persistent graphs without a persistent critical subgraph.** If a subgraph with the same chromatic number is persistent, then `G` is persistent. The converse is false: for each `n ≥ 5` there is a finite connected persistent graph with `χ = n` all of whose `n`-critical subgraphs are nonpersistent.

*Proof.* Let `A` be nonpersistent, `χ(A) = n + 1`, and let `B = K_n^A × K_{n+1}`. Then `χ(B) = n + 1`: if `B` had a colouring with `n` colours, then each `f ∈ K_n^A` would have a colour which occurs twice over it, and these colours are a proper colouring of `K_n^A`. And `B` is nonpersistent, as `A × B` is `n`-colourable. But `A ⊔ B` is persistent: suppose that `A × H` and `B × H`
are `n`-colourable, but `H` is not. We may assume that `χ(H) = n + 1`. Then `H → K_n^A` and `H → K_{n+1}`, so `H → B`. So `H → B × H`, and `H` is `n`-colourable, a contradiction. A critical graph is connected, so a critical subgraph of `A ⊔ B` is a subgraph of `A` or `B`, and it is nonpersistent. Finally make `A ⊔ B` connected by adding edges which are bridges. This does not
change the critical subgraphs, as they have no bridges ([GraphCity](../graph_city/GraphCity/Coloring/Bridge.lean)), and the graph stays persistent. ∎

**27.6 Random graphs.** Let `G = G(N, D/N)` be the binomial random graph, `N → ∞`.
1. Let `k ≥ 2` and `D ≥ 64k⁵`. Condition on `χ(G) = k` and on having no cycles of length at most `g`. Then `G` is persistent with probability tending to 1.
2. Let `D ≥ 72q²`. Condition on having no cycles of length at most `g`. Then `G` is persistent at `q` with probability tending to 1.

So nonpersistent graphs of large girth, which exist by 27.4, are rare for these measures.

*Proof* ([1](../graph_city/GraphCity/Random/PartiteColoring.lean), [2](../graph_city/GraphCity/Random/JoinedSets.lean)). 1. We show that with high probability `G` is a replacement of `K_k` with parameter `q = k - 1`, and use 27.4. Let `p = D/N`, and let `M(π)` be the number of pairs of vertices with the same colour in `π`. Let `π₀` have classes of almost equal size, and `M₀ = M(π₀)`. By convexity
`M(π) + k ≥ M₀`, and `M(π) + k ≥ M₀ + N²/(8k²)` if some class has at most `N/(2k)` elements. Suppose that `π` is proper, but its classes are not a replacement. Then there is a small class, or there are two sets of size at least `N/(2kq)` in different classes which are not joined. In both cases there are at least `M₀ - k + δN²` pairs which are not edges, where `δ = 1/(8k⁴)`.
There are at most `k^N 4^N` choices. So the probability is at most `(1-p)^{M₀} 2^k (4k)^N e^{-δDN}`. On the other hand, by the inequality of Harris (1960) `π₀` is proper and there are no short cycles with probability at least `c(1-p)^{M₀}`, where `c > 0` does not depend on `N`. The quotient is at most `2^k 2^{-N}/c`.

2. Two sets of at least `N/q` vertices contain disjoint sets with at least `N/(3q)` vertices. These are not joined with probability at most `e^{-DN/(9q²)} ≤ e^{-8N}`, and there are `4^N` pairs. By Harris' inequality there are no short cycles with probability at least `c > 0`. If all such sets are joined, then `G × H → K_q` gives `H → K_q`, by a most frequent colour for each `h`. ∎

**27.7 Criterion with orders.** For a set `A` of vertices let `A°` be the set of vertices without a neighbour in `A`. Call `A` closed if `A°° = A`. Consider tuples `A = (A_1, …, A_q)` of closed sets which cover `V(G)`, ordered by inclusion of all `A_i`. Call a minimal such tuple *live* if `A° = (A_1°, …, A_q°)` also covers `V(G)`. Let `P` be the set of all live `A` and their opposites `A°`. Let `χ(G) = q + 1`.

`G` is persistent iff `P` has `q` linear extensions such that for each live `A` we have `A° < A` in at least one of them.

A closed cover is minimal iff each `A_i` is the closure of `A_i ∖ ⋃_{j≠i} A_j`. If the bipartite double cover of `G` has no induced matching with more than `b` edges, then there are at most `Σ_{j≤b} C(N, j)` closed sets, and `|P| ≤ 2(Σ_{j≤b} C(N, j))^q`. For fixed `b` and `q` this is a polynomial in the number `N` of vertices.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/CoverOrder.lean)). Suppose that there are such orders, and let `φ` be a colouring of `G × H` with `q` colours. For `h ∈ V(H)` let `B(h)` be the tuple of the closures of the colour classes of `φ(·, h)`. If `hh'` is an edge, then `B(h) ≤ B(h')°`. Choose a minimal cover `A(h) ≤ B(h)`. Then `A(h) ≤ A(h')°`, so `A(h)` is live. Colour `h` by an order in which
`A(h)° < A(h)`. If `h` and `h'` had the same colour, then in this order `A(h)° < A(h) ≤ A(h')° < A(h') ≤ A(h)°`.

Now let `G` be persistent. Join live covers `A`, `B` if `A ≤ B°`. This is symmetric, and there are no loops, as `G` is not `q`-colourable. The product of `G` and this graph `J` has a proper colouring: colour `(v, A)` with some `i` such that `v ∈ A_i`. So `J` has a colouring with `q` colours. For a colour `c` let `U` be the set of all tuples in `P` which are above a cover of colour `c`. If `A` has colour `c`, then
`A ∈ U` and `A° ∉ U`. Take a linear extension in which the elements of `U` come last. ∎

**27.8 Criterion with trees.** Let `χ(G) = q + 1`. Then `G` is persistent iff it arises as follows. Take a finite rooted tree in which each inner node has `q` children, numbered from 1 to `q`. Write a vertex at every inner node, and give each leaf one of `q` marks. A path to a leaf records `(x, i)` if it takes branch `i` at a node with the name `x`. For any two leaves with the same mark, also for a leaf and itself, choose `(x, i)` from the first and `(y, i)` from the
second path, and insert the edge `xy`. Finally add any other edges.

In a persistent graph we can prescribe the tree, for example such that each path contains all vertices.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/QueryTree.lean)). Let `φ` be a colouring of `G × H` with `q` colours. For `h ∈ V(H)` walk down the tree, and take branch `φ(x, h)` at a node named `x`. Give `h` the mark of the leaf. If `hh'` is an edge and the marks are equal, then for the edge `xy` we have `φ(x, h) = i = φ(y, h')`, a contradiction. For the other direction take a tree in which each path `P` contains all vertices, so that it is a
map `f_P : V → [q]`. Join `P` and `Q` if `f_P` and `f_Q` are co-proper. The product of `G` and this graph is `q`-colourable, and there are no loops. So this graph has a colouring with `q` colours. These are the marks. ∎

The number of the possible trees is not bounded by the theorem in a useful way: the tree in the proof has `q^N` leaves. So this is not a fast test.

**27.9 Small partners.** Let `G` be nonpersistent, `χ(G) = q + 1` and `|V(G)| = N`. Then there is a graph `H` with `χ(H) = q + 1`, `χ(G × H) ≤ q` and at most `b^N` vertices, where `b = q(1 - (q-1)/q^{q-1})^{1/(q(2q-1))} < q`.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/PartnerSize.lean)). First replace `G` by a smallest induced subgraph `G'` with `G → G'`. Then no homomorphism `G' → G'` misses a vertex. So each vertex has at least two neighbours. For otherwise we could map it to another vertex, or we could map a component with a single edge to another edge.

*Blocks.* A star block consists of `q` vertices with a common neighbour. A fold block is a vertex `v` with a nonempty set `Z ∌ v` of less than `q` vertices such that each neighbour of `v` has a neighbour in `Z`. Take as many disjoint blocks as possible, `s` say, let `W` be the set of their vertices, and `U` the set of the others. Each vertex has less than `q` neighbours in `U`. So at most `(q-1)|W|` vertices of `U` have a neighbour in `W`. For any other
`v ∈ U`, some neighbour `y` of `v` has no other neighbour in `U`, or there would be another fold block. But `y` has another neighbour, so `y` has a neighbour in `W`, and `y` determines `v`. So there are at most `(q-1)|W|` such `v`. Hence `N ≤ (2q-1)|W| ≤ (2q-1)qs`.

*Maps.* We call `f : V → [q]` bad for a star block if it has all `q` values on it, and bad for a fold block if it is constant on `Z` with a value different from `f(v)`. For each block at least a fraction `(q-1)/q^{q-1}` of the maps is bad. So at most `b^N` maps are not bad for any block. They induce a subgraph `J` of `K_q^G` which is not `q`-colourable: a map which is bad for a star block is isolated in `K_q^G`. For other maps, change `f(v)` to the value on `Z` for each fold
block for which `f` is constant on `Z`. As each neighbour of `v` has a neighbour in `Z`, the neighbours of `f` are neighbours of the new map. So we have a homomorphism to `J`. Let `H` be a subgraph of `J` with `χ(H) = q + 1`. ∎

**27.10 Subgraphs of `K(m, 2)`.** Let `m ≥ 5`. The vertices of `K(m, 2)` are the pairs of `m` points. Delete a set `D` of vertices, which we see as a graph on the `m` points. The following are equivalent.
1. `D` is a disjoint union of paths and cycles of length at least 5. In other words, it has maximum degree at most 2 and no cycles of length 3 or 4.
2. The remaining graph has chromatic number `m - 2`.
3. It has chromatic number `m - 2` and is persistent.

So all induced subgraphs of `K(m, 2)` with the same chromatic number are persistent, for example the stable Kneser graphs `SG(m, 2)`. They have touching families, so also their joins with the graphs in 27.2 are persistent.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/KneserDeletion.lean)). Let `F` be the complement of `D`. *2 ⇒ 1.* Let `R` be a set of `r` points. With `m - r` colours we can colour all edges of `F` which are not inside `R`, by a point outside `R`. If `D` contains a triangle, take it as `R`. If a point `v` has neighbours `a`, `b`, `c` in `D`, take `R = {v, a, b, c}`. All edges of `F` inside `R` are in the triangle `abc`, so one more colour is enough. If `D` contains a cycle `abcd`, take
a fifth point `e` and `R = {a, b, c, d, e}`. The edges of `F` inside `R` are in the triangles `ace` and `bde`. In each case we need only `m - 3` colours.

*1 ⇒ 3.* Call a set `X ⊆ E(F)` good if it contains two disjoint edges and a third edge, but is not a path `abcd` such that two of `ac`, `ad`, `bd` are in `F`. *Two good sets `A`, `B` contain disjoint edges `e ∈ A`, `e' ∈ B`:* suppose not, and let `ab, cd ∈ A` be disjoint. Then the edges of `B` are among `ac`, `ad`, `bc`, `bd`, and we can assume that `ac, bd ∈ B`. So the edges of `A` are among `ab`, `cd`, `ad`, `bc`. As `ad` and `bc` are disjoint, the third edge is `ad` in both sets, or
`bc` in both. In the first case `A` is the path `badc`, and `bd`, `ac` are in `F`, a contradiction. The second case is similar.

*In each colouring of `E(F)` with at most `m - 3` colours there is a good class:* suppose not. Take the centres of all classes which are stars, and let `R` be the set of all other points, `r = |R|`. The edges of `F` inside `R` have `t ≤ r - 3` colours, and each class is contained in a pair of edges, a triangle, or a path as above. We count the ordered pairs `(x, y)` in `R` with `xy ∈ F`. There are at most `6t` of them, and `r(r-1)` minus the sum of the `D`-degrees in `R`.
* If there is a path class inside `R`, then `D` has at most one edge between its four vertices, so the sum of the `D`-degrees is at most `2 + 4(r - 4)`. We get `r² - 11r + 32 ≤ 0`, which is impossible.
* If there is a triangle class inside `R`, then the sum is at most `4(r - 3)`. We get `(r - 5)(r - 6) ≤ 0`, so there is equality in all estimates. All classes are triangles, so all `F`-degrees in `R` are even, and the points outside the first triangle have two `D`-neighbours, both in this triangle. If `r = 6`, such a point has `F`-degree 3. If `r = 5`, let `u`, `w` be these two points. A `D`-neighbour of `u` has even `D`-degree, so it is also a neighbour of `w`. So `D` contains a cycle of length 4.
* Otherwise `r(r - 1) - 2r ≤ 4(r - 3)`, so `r = 3` or `r = 4`. Then `D` contains a triangle, or a cycle of length 4 on `R`.

So the good sets are a touching family for all colourings with `m - 3` colours. By 6.2 the graph is persistent at `m - 3`. ∎

**27.11 Small tests do not detect persistence.** Let `X` be a persistent graph with `χ(X) ≥ 5`, for example `K_k` with `k ≥ 5`. For all `t` and `g` there are a persistent graph `G₁` and a nonpersistent graph `G₂` with the following properties.
* `χ(G₁) = χ(G₂) = χ(X)`, and there are no cycles of length at most `g`.
* They have the same number of vertices, the same number of edges, and the same degree sequence.
* Every graph `F` with at most `t` vertices has the same number of homomorphisms to `G₁` and `G₂`. It has the same number of copies in them, also as an induced subgraph.
* For all these `F` we have `G₁ → F` iff `G₂ → F`, and `χ(G₁ × F) = χ(G₂ × F) = min(χ(X), χ(F))`.

In particular, there is no bound for the size of `H` in 27.9 which only depends on `χ(G)`.

*Proof* ([GraphCity](../graph_city/GraphCity/Coloring/BoundedTests.lean)). Let `χ(X) = q + 1`. *Step 1.* For each `s > q` there is a graph `A` with `χ(A) = s` which is not persistent at `q`. Take a graph with an `s`-colouring in which no walk of length `4s + 1` has ends of the same colour (Simonyi–Tardos, Gyárfás–Jensen–Stiebitz, see 5.1), and use the theorem of Tardif from 5.1. It needs `s ≤ 2^s`, but no relation between `s` and `q ≥ 4`.

*Step 2.* If `Z × A → K` and `χ(A) > |K|^{|Z|}`, then `Z → K`. For colour each vertex of `A` by its map `Z → K`. Then two adjacent vertices have the same map, and it is a homomorphism. Let `χ(A)` be very large, and `X' = X × A`. Apply this to `Z = X` and to `Z = X × F`. So `χ(X') = χ(X)`, and for all `F` with at most `t` vertices we have `X' → F` iff `X → F`, and `χ(X' × F) = χ(X × F)`. But `X' → A`, so `X'` is not persistent at `q`.

*Step 3.* By 27.4, with parameter `|X| + t`, there are `Y₁` and `Y₂` without cycles of length at most `max(g, t)` which behave like `X` and `X'` in all these tests.

*Step 4.* Let `G₁ = Y₁ ⊔ Y₁ ⊔ (Y₂ × K_2)` and `G₂ = Y₂ ⊔ Y₂ ⊔ (Y₁ × K_2)`. As `Y₂ × K_2` is bipartite, `G₁` and `Y₁` have homomorphisms to each other, and also `G₂` and `Y₂`. So all properties above remain true. The graphs `Y_i × K_2` have no short cycles: the projection of a short cycle to `Y_i` has at most `g` vertices, so it is in a forest. The double cover of a forest consists of two copies of it.

The number of homomorphisms `hom(F, G)` is multiplicative over the components of `F`. So let `F` be connected with at most `t` vertices. The image of `F` in `Y₁` or `Y₂` is in a forest. So if `F` is not bipartite, then `hom(F, G₁) = hom(F, G₂) = 0`. If `F` is bipartite, then `hom(F, K_2) = 2`, and
`hom(F, G₁) = 2 hom(F, Y₁) + hom(F, Y₂) · 2 = hom(F, G₂)`. The numbers of copies and induced copies are determined by the numbers of homomorphisms from graphs with at most `t` vertices (Lovász 1967, [GraphCity](../graph_city/GraphCity/Combinatorics/HomCounts.lean)). ∎

In the notes `G₁` and `G₂` are connected, and regular of the same degree. This is proved there with lifts, and Step 4 replaces it. We did not formalize this stronger form.

## 28. Known, not formalized

* arXiv:1810.00648, Theorem 1.12: if `χ(G) = n + 2` and `G` contains the double Mycielskian
  `M(M(K_n))`, `n ≥ 2`, then `G` is persistent.
* Duffus–Sands–Woodrow 1985, Welzl 1984 (two-sided): if `G`, `H` are connected, `(n+1)`-chromatic
  and both contain an `n`-clique, then `χ(G × H) = n + 1`.

* Sauer–Zhu 1992: graphs built from copies of `K_n` by Hajós sums, adding vertices and edges, and at
  most one contraction of two non-adjacent vertices are persistent.
* Tardif (see Zhu 2025): if `χ(Γ_5(F)) ≤ m` and `n ≥ max(m + q + 1, 3q + 2)`, then `K_n^{F[K_q]}` is not
  `n`-colourable. So if `G` is persistent, `χ(G) ≥ 5` and `G → F[K_q]`, where `F` has odd girth at
  least 7, then `χ(G) ≤ max(|F| + q + 1, 3q + 2)`. Theorem 13.1 is a weaker bound which survives
  pinning.
* Raanes (arXiv:2608.07818, a preprint of August 2026 which we did not check): for every `n` there are graphs with chromatic numbers
  larger than `n` whose product has chromatic number at most 4. The preprint gives no numbers of vertices, so it does not
  change the bounds in 24.12.

## 29. Open here

Conjectures with a Lean statement and partial results are in
[`HedetniemiCompatible/Conjectures/`](../HedetniemiCompatible/Conjectures/README.md): cones and joins,
Kneser graphs with fixed `k`, independence number two, pinning, the number of vertices and edges, and
tree-width. For expansion see the question after 26.6.

The sufficient conditions and those of Sections 5 and 27.3 do not meet. 27.7 and 27.8 characterize the
persistent graphs by finite objects, but these can be very large. We do not know a characterization
which can be checked fast. By 27.11 it cannot be based on small subgraphs and small partners.

## 30. Short criteria

These results hold for all values of `χ(G)` and have short proofs. They are formalized in
[`ThreeSets.lean`](../HedetniemiCompatible/ThreeSets.lean) and [`ShortCriteria.lean`](../HedetniemiCompatible/ShortCriteria.lean), except where we
say otherwise. Two web searches (December 2026) did not find them. For 30.2–30.6 this says little, as they follow quickly from known theorems.

**30.1 Theorem, three-set condition.** Suppose that any two sets of three vertices of `G`, possibly overlapping, are joined by an edge. Then `G` is persistent. The
joins of `G` with graphs which have selectors at level `χ - 1` are persistent too.

With `A = B` the condition gives `α(G) ≤ 2`. In terms of the complement: if `F` contains no triangle and no `K_{3,3}`, then the complement of `F` is persistent. So
Conjecture 4 holds for the complements of all graphs of girth at least 5 and of all triangle-free planar graphs. There is no condition on `|V(G)|`.

*Proof.* Let `χ(G) = n + 1` and `N = |V(G)|`. By 6.2 we need pairwise touching sets such that each `f : V → [n]` is constant on one of them. If `N > 2n`, take all sets of three
vertices. Let `N ≤ 2n`. Add `2n - N` vertices to the complement of `G`, and join them to everything. This graph `F'` has `2n` vertices. A perfect matching of `F'`
would give an `n`-colouring of `G`, with one colour for each matching edge. So by Tutte's theorem (1947) there is a set `u` such that `F' - u` has more than `|u|` odd components.
All new vertices are in `u`: otherwise `F' - u` is connected, so `u = ∅`, and `F'` is one component of even order.

Let `U` be the set of the other vertices. If `x`, `y ∈ U` are in different components of `F' - u`, then each `z ∈ U` is adjacent in `G` to `x` or `y`. Call such a pair *dominating*.
A dominating pair touches every nonempty subset of `U`. So the sets of three vertices in `U` and the dominating pairs touch each other.

Suppose that `f` is constant on none of them. Then each class of `f` on `U` has at most two elements, and they are in the same component. An odd component is a union of
classes, so it contains a class with one element. Hence there are more than `|u|` classes with one element, and `2n ≥ |U| + (|u| + 1) = 2n + 1`, a contradiction. For joins see 27.2. ∎

**30.2 Vertex-transitive graphs.** Let `G` be vertex-transitive with `ω(G) ≥ χ(G) - 1`. Then `G` is persistent. More generally, let `Q` be a clique with
`χ(G) - 1` vertices such that each vertex of `G` is the image of a vertex of `Q` under an endomorphism.

*Proof.* The images of `Q` are cliques of the same size. So each vertex is in a `(χ(G) - 1)`-clique, and we can use 4.2 with `T = V`. ∎

Neither condition is sufficient alone: see 25.9 for vertex-transitivity and 13.3 for `ω(G) = χ(G) - 1`.

**30.3 Circular cliques.** Let `p ≥ 2q ≥ 2`. The circular clique `K_{p/q}` has the vertices `ℤ/p`, and `x`, `x + d` are adjacent for `q ≤ d ≤ p - q`. Its chromatic number is `⌈p/q⌉`.
1. All `K_{p/q}` are persistent.
2. If `K_{p/q} → G` and `p/q > χ(G) - 1`, then `G` is persistent.

For `q = 1` part 2 is the case `ω(G) = χ(G)`. If `K_{p/q} → G`, then `p/q ≤ χ(G)`. So it is sufficient that the circular clique number is larger than `χ(G) - 1`. In particular
all circular-perfect graphs are persistent (not formalized): their circular clique number is equal to the circular chromatic number `χ_c`, and `χ = ⌈χ_c⌉`.

*Proof.* Let `nq < p`. The vertices `x, x + q, …, x + (n-1)q` form a clique, so each vertex is in an `n`-clique. `K_{p/q}` is not `n`-colourable: for `nq ≤ t ≤ p` the vertices
`x + q, …, x + (n-1)q` and `x + t` also form a clique. So in an `n`-colouring `x` and `x + t` have the same colour. For `t = p - 1` this says that `x` and `x - 1` have the same colour. So
the colouring is constant, a contradiction. By the proof of 4.2 with `T = V`, `K_{p/q}` is persistent at `n`. This property passes to `G`, and with `n = χ(G) - 1` we get 2. For 1
let `n = ⌈p/q⌉ - 1`; the map `x ↦ ⌊x/q⌋` is a colouring with `n + 1` colours. ∎

**30.4 Line graphs.** Let `H` be a simple graph with maximum degree `Δ`. If each edge `xy` of `H` has an end of degree `Δ` or satisfies `deg x + deg y ≤ Δ + 2`, then the line graph `L(H)` is
persistent. In particular the line graphs of all regular graphs are persistent.

*Proof.* By Vizing's theorem (1964) `χ(L(H)) ≤ Δ + 1`. The edges at a vertex of degree `Δ` form a `Δ`-clique in `L(H)`. If `χ(L(H)) ≤ Δ`, we are done. Let `χ(L(H)) = Δ + 1`. The degree of `xy` in
`L(H)` is `deg x + deg y - 2`. If it is at least `Δ + 1`, then `xy` has an end of degree `Δ`, so it is in a `Δ`-clique. Use 10.2. ∎

In Lean the bound `χ(L(H)) ≤ Δ + 1` is a hypothesis, as Vizing's theorem is not in Mathlib. We do not know whether all line graphs are persistent.

**30.5 Products and disjoint unions.** Let `χ(G) = χ(G') = n + 1`.
1. `G × G'` is persistent with chromatic number `n + 1` iff `G` and `G'` are both persistent.
2. The disjoint union `G ⊔ G'` is persistent iff `K_n^G × K_n^{G'}` is `n`-colourable.

So the union of two nonpersistent graphs is persistent iff `K_n^G` and `K_n^{G'}` are themselves a counterexample to Hedetniemi's conjecture. The example in 27.5 is of this kind.

*Proof.* 1. In terms of persistence at `n`: if `G × G'` is persistent, so are `G` and `G'`, by the projections. The converse is the proof of 2.3. 2. `(G ⊔ G') × H` is `n`-colourable iff `G × H` and
`G' × H` are, that is, iff `H` maps to `K_n^G` and to `K_n^{G'}`, that is, iff `H → K_n^G × K_n^{G'}`. ∎

**30.6 Conditions on subgraphs.** Let `F` be a finite graph.
1. If `F` contains a cycle, then for each `n ≥ 5` there is a nonpersistent graph with chromatic number `n` which does not contain `F`.
2. For all large `n`, if `χ(F) ≤ n`, then there is a nonpersistent graph with chromatic number `n + 1` which contains `F` as an induced subgraph.

So excluding a graph `F` can be sufficient for persistence only if `F` is a forest. For large `χ`, containing `F` is sufficient only if `χ(F) ≥ χ(G)`.

*Proof.* 1. Take a nonpersistent graph whose girth is larger than the length of a cycle of `F` (27.4). 2. Let `A` be nonpersistent with `χ(A) = n + 1` and `K_n ⊆ A` (13.3). Then `F → K_n → A`. So `A ⊔ F` and `A` have
homomorphisms to each other, and `A ⊔ F` is nonpersistent with the same chromatic number, by 2.4. ∎

## References

* M. O. Albertson, K. L. Collins, *Homomorphisms of 3-chromatic graphs*, Discrete Math. 54 (1985) 127–132.
* M. O. Albertson, J. P. Hutchinson, *The three excluded cases of Dirac's map-color theorem*, Ann. New York Acad. Sci. 319 (1979)
  7–17.
* N. Alon, Y. Roichman, *Random Cayley graphs and expanders*, Random Structures Algorithms 5 (1994) 271–284.
* B. Andrásfai, P. Erdős, V. T. Sós, *On the connection between chromatic number, maximal clique and minimal degree of a graph*,
  Discrete Math. 8 (1974) 205–218.
* A. E. Brouwer, *Some lotto numbers from an extension of Turán's theorem*, Math. Centr. report ZW152, Amsterdam (1981);
  quoted from D. Korándi, A. Roberts, A. Scott, *Exact stability for Turán's theorem*, Adv. Comb. 2021:9, Theorem 1.1.
* S. A. Burr, P. Erdős, L. Lovász, *On graphs of Ramsey type*, Ars Combin. 1 (1976) 167–190.
* I. Broere, M. D. V. Matsoha, *Applications of Hajós-type constructions to the Hedetniemi
  conjecture*, J. Graph Theory 85 (2017) 585–594.
* F. R. K. Chung, *Spectral graph theory*, CBMS Regional Conf. Ser. in Math. 92 (1997).
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London Math. Soc. 27 (1952)
  85–92.
* G. A. Dirac, *Map colour theorems*, Canad. J. Math. 4 (1952) 480–490.
* D. Duffus, B. Sands, R. E. Woodrow, *On the chromatic number of the product of graphs*,
  J. Graph Theory 9 (1985) 487–495.
* M. El-Zahar, N. W. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.
* O. V. Borodin, *Criterion of chromaticity of a degree prescription*, IV All-Union Conf. on
  Theoretical Cybernetics, Novosibirsk (1977) 127–128.
* P. Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959) 34–38.
* P. Erdős, A. Hajnal, *On chromatic number of infinite graphs*, Theory of Graphs (Proc. Colloq., Tihany,
  1966), Academic Press (1968) 83–98.
* P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Congr. Numer. 26 (1980) 125–157.
* R. Fukasaku, M. Furuya, A. Higashitani, *An algebraic reduction of Hedetniemi's conjecture*,
  arXiv:1911.09799 (2019).
* T. Gallai, *Kritische Graphen II*, Publ. Math. Inst. Hungar. Acad. Sci. 8 (1963) 373–395.
* C. Godsil, D. E. Roberson, R. Šámal, S. Severini, *Sabidussi versus Hedetniemi for three variations of the chromatic number*,
  Combinatorica 36 (2016) 395–415; arXiv:1305.5545.
* C. Godsil, D. E. Roberson, B. Rooney, R. Šámal, A. Varvitsiotis, *Vector coloring the categorical product of graphs*, Math.
  Program. 182 (2020) 275–314; arXiv:1801.08243.
* G. Hajós, *Über eine Konstruktion nicht n-färbbarer Graphen*, Wiss. Z. Martin-Luther-Univ.
  Halle-Wittenberg 10 (1961) 116–117.
* C. C. Harner, R. C. Entringer, *Arc colorings of digraphs*, J. Combin. Theory Ser. B 13 (1972)
  219–225.
* A. Gyárfás, T. Jensen, M. Stiebitz, *On graphs with strongly independent color-classes*, J. Graph Theory 46 (2004)
  1–14.
* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proc. Cambridge Philos. Soc. 56
  (1960) 13–20.
* A. J. Hoffman, *On eigenvalues and colorings of graphs*, Graph Theory and its Applications (1970) 79–91.
* D. Karger, R. Motwani, M. Sudan, *Approximate graph coloring by semidefinite programming*, J. ACM 45 (1998) 246–265.
* W. H. Kautz, R. C. Singleton, *Nonrandom binary superimposed codes*, IEEE Trans. Inform. Theory 10 (1964)
  363–377.
* J. Körner, C. Pilotto, G. Simonyi, *Local chromatic number and Sperner capacity*, J. Combin. Theory Ser. B 95 (2005)
  101–117.
* D. Kőnig, *Gráfok és mátrixok*, Mat. Fiz. Lapok 38 (1931) 116–119.
* M. Krivelevich, B. Sudakov, *Pseudo-random graphs*, More Sets, Graphs and Numbers (2006) 199–262; arXiv:math/0503745.
* L. Lovász, *Operations with structures*, Acta Math. Acad. Sci. Hungar. 18 (1967) 321–328.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979) 1–7.
* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25 (1978)
  319–324.
* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004) 163–170.
* M. Molloy, B. Reed, *Colouring graphs when the number of colours is almost the maximum degree*, J. Combin. Theory Ser. B 109
  (2014) 134–195; quoted from É. Bamas, L. Esperet, arXiv:1809.08140, Theorem 4.1.
* J. Nešetřil, V. Rödl, *Chromatically optimal rigid graphs*, J. Combin. Theory Ser. B 46 (1989) 133–141.
* Notes `algebra/hedetniemi/NOTES.md` and `algebra/hedetniemi/CLASSIFICATION.md` in https://github.com/elazarg/fresh, commit
  `cdb07b9`, written by a language model.
* S. Raanes, *Counterexamples to the weak Hedetniemi Conjecture*, arXiv:2608.07818 (2026).
* N. W. Sauer, X. Zhu, *An approach to Hedetniemi's conjecture*, J. Graph Theory 16 (1992) 423–436.
* A. Schrijver, *Vertex-critical subgraphs of Kneser-graphs*, Nieuw Arch. Wisk. 26 (1978) 454–461.
* Y. Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. 190 (2019) 663–667.
* G. Simonyi, G. Tardos, *Local chromatic number, Ky Fan's theorem, and circular colorings*, Combinatorica 26 (2006)
  587–626.
* J. H. Smith, *Some properties of the spectrum of a graph*, Combinatorial Structures and their Applications (1970) 403–406.
* A. Thomason, *Pseudo-random graphs*, Ann. Discrete Math. 33 (1987) 307–331.
* C. Tardif, M. Wrochna, *Hedetniemi's conjecture and strongly multiplicative graphs*, SIAM J.
  Discrete Math. 33 (2019) 2218–2250, arXiv:1808.04778.
* C. Tardif, *The chromatic number of the product of 5-chromatic graphs can be 4*,
  Combinatorica 43 (2023) 1067–1073.
* M. Wrochna, *Smaller counterexamples to Hedetniemi's conjecture*, arXiv:2012.13558 (2020).
* W. T. Tutte, *The factorization of linear graphs*, J. London Math. Soc. 22 (1947) 107–111.
* V. G. Vizing, *On an estimate of the chromatic class of a p-graph*, Diskret. Analiz 3 (1964) 25–30.
* X. Zhu, *The fractional version of Hedetniemi's conjecture is true*, European J. Combin. 32 (2011) 1168–1175.
* X. Zhu, *A survey on Hedetniemi's conjecture*, arXiv:2502.16078 (2025).
* P. Turán, *Egy gráfelméleti szélsőértékfeladatról*, Mat. Fiz. Lapok 48 (1941) 436–452.
* D. Turzík, *A note on chromatic number of direct product of graphs*,
  Comment. Math. Univ. Carolin. 24 (1983) 461–463.
* S. Shukla, *Neighborhood complexes, homotopy test graphs and a contribution to a conjecture of Hedetniemi*,
  arXiv:1810.00648 (2018).
