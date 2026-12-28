# Theorems and human proofs

Graphs are simple; `G × H` is the categorical product; `n` is a number of colours.
"Known" means the statement is in the cited literature. "Not found" means a short search
(December 2026) did not turn it up: Zhu's 2025 survey, Turzík 1983, Broere–Matsoha 2017,
arXiv:1810.00648 and arXiv:1911.09799. We could not read Zhu's 1998 survey, Sauer's 2001 survey or
Sauer–Zhu 1992. So "not found" is weaker than a claim of novelty.

## 1. Definitions

* `G` is **compatible** if `χ(G × H) = min(χ(G), χ(H))` for every finite `H`.
* `G` is **weakly compatible** if `χ(G × H) = χ(G)` for every finite `H` with `χ(H) ≥ χ(G)`.

The two are equivalent for finite `G`, by 2.2 (3 ⇒ 1). Sauer and Zhu call this property *persistent*.

## 2. Characterizations

Let `G` be finite, `χ(G) = n + 1`. Let `K_n^G` have all maps `V(G) → [n]` as vertices, with
`f ~ g` iff `f(u) ≠ g(v)` for every edge `uv` of `G`.

**2.1 (known, El-Zahar–Sauer 1985).** `G × H` is `n`-colourable iff `H → K_n^G`.

**2.2 (not found; likely folklore).** The following are equivalent.
1. `G` is compatible.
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

**2.3 (closure under products).** If `G` and `G'` are compatible, so is `G × G'`.

*Proof.* `χ((G × G') × H) = χ(G × (G' × H)) = min(χ(G), min(χ(G'), χ(H))) = min(χ(G × G'), χ(H))`.
Here `G' × H` is finite when `G'` is. ∎

**2.4 (monotonicity).** If `G → G'`, `χ(G) = χ(G')` and `G` is compatible, then `G'` is compatible.
So it is enough to find a compatible subgraph of the same chromatic number.

## 3. Chromatic number at most four

**3.1 (known, El-Zahar–Sauer 1985).** If `χ(G) ≤ 4`, then `G` is compatible.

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

Then `G` is compatible.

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

**5.2.** So a compatible graph with `χ(G) ≥ 5` has no such colouring for any `k ≥ 1`.

**5.3 (not found in this form).** A compatible graph with `χ(G) ≥ 5` and `N` vertices has an odd
closed walk of length `4⌈log₂ N⌉ + 1`. So its odd girth is at most `4⌈log₂ N⌉ + 1`.

*Proof.* Give each vertex its own colour and take `k = ⌈log₂ N⌉`. If there is no closed walk of
length `4k + 1`, this colouring is wide at `4k + 1`, contradicting 5.2. ∎

## 6. Turzík's condition and robust graphs

**6.1 (known, Turzík 1983).** If any two disjoint edges of `G` are joined by an edge, then `G` is
compatible.

**6.2 (small extension).** Call two vertex sets *touching* if an edge of `G` joins them. Let `D` be a
family of sets, pairwise touching and each touching itself, such that every map `V(G) → [n]` is
constant on some member of `D`. Then `K_n^G` is `n`-colourable. So `G` is compatible if
`χ(G) = n + 1`.

*Proof.* Colour `f` by its value `c(f)` on a member `D_f` where it is constant. If `f ~ g`, take an
edge `ab` with `a ∈ D_f`, `b ∈ D_g`. Then `c(f) = f(a) ≠ g(b) = c(g)`. ∎

Turzík's theorem is the case where `D` is the set of edges. The edges of any graph `F` on `V(G)` with
`χ(F) > n` also suffice, if they pairwise touch in `G`.

**6.3 Definition.** A colour `c` is *safe* for `f : V(G) → [n]` if every vertex of `G` has a
neighbour coloured `c`. Then no `g ~ f` uses `c`. `G` is *`m`-robust* if for any `f ~ g` using at
most `m` colours together, `f` or `g` has a safe colour.

**6.4 Theorem (not found).**
1. An `n`-robust graph with `χ(G) = n + 1` is compatible.
2. If `G` is `a`-robust and `H` is `b`-robust (both nonempty), the join `G ∨ H` is
   `(a+b+1)`-robust. So "`(χ-1)`-robust" is closed under joins.
3. Nonempty graphs are 0-robust, graphs with an edge are 1-robust, and connected non-bipartite
   graphs are 2-robust.

Hence every join of connected graphs with `χ ≤ 3` is compatible. Example: `K_j ∨ C_5 ∨ C_5`, which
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
proper. If `χ(G) = n + 1`, this means that no such `φ` exists, so `G` is compatible.

**8.1 Examples.** Bipartite graphs (any `n`); connected graphs for `n ≤ 3` (by 3.1); graphs that are
not `n`-colourable but for which `K_n^G` is (Section 6).

**8.2 Theorem (not found).** Let `T` be frozen for `n`. Suppose that for each component `C` of
`G - T` there are `j ≥ 0` and `Q ⊆ T`, completely joined to `C`, such that `χ(G[Q]) ≥ j` and `C` is
`(n - j)`-sectional. Then `G` is `n`-sectional.

*Proof.* The proof of 4.2, with 3 replaced by `n - j`: at least `j` colours appear on `Q`, so `C × H`
uses at most `n - j` colours. Sections over the components extend by any values on `T`. ∎

**8.3 Corollary (strengthened main theorem).** In 4.2, `T` may also contain hubs of odd wheels, i.e.
members of `(n-3)`-cliques whose common neighbourhood is not bipartite.

**8.4 Corollary (not found).** If `χ(R) = 4`, then `R ∨ K_j` is compatible for every `j`.

*Proof.* `n = j + 3`, and `R` is not bipartite. So `K_j` is frozen by 7.1. Apply 8.3 with
`T = Q = K_j`. ∎

**8.5 Corollary (not found).** If `G` has a clique `Q` of size `χ(G) - 4` whose common neighbourhood
is not 3-colourable, then `G` is compatible.

*Proof.* The common neighbourhood `R` has `χ(R) = 4` and `R ∨ K_{|Q|} → G`. Use 8.4 and 2.4. ∎

This contains both `χ(G) = 4` (`Q = ∅`) and `ω(G) = χ(G) ≥ 4`. Example: let `R` be the Grötzsch
graph, which is triangle-free with `χ = 4`. The cone `R ∨ K_1` has `χ = 5` and no 4-clique, so no
theorem based on `(χ-1)`-cliques applies.

## 9. Application: small graphs

**9.1 (not found; not formalized).** If `|V(G)| ≤ χ(G) + 3`, then `G` is compatible.

*Proof.* Let `k = χ(G)`. We may assume `k ≥ 5`. By Fukasaku–Furuya–Higashitani (arXiv:1911.09799,
Lemma 3.4), a `k`-critical subgraph of `G` is `K_k`, `K_{k-3} ∨ C_5`, or `K_{k-4} ∨ A` with `A`
4-critical on 7 vertices. In the first two every vertex lies in a `(k-1)`-clique. The third is
8.4. Use 2.4. ∎

Theorem 3.2 of that paper says that, for `k ≥ 6`, all `G`, `H` with `min(χ(G), χ(H)) = k`,
`|V(G)| ≤ k + 3` and `|V(H)| ≤ k + 4` satisfy `χ(G × H) = k` iff
`χ((K_{k-4} ∨ H₀) × (K_{k-6} ∨ C_5 ∨ C_5)) = k`, where `H₀` is a certain 4-critical graph. By 8.4 this
equality holds; 6.4 gives a second proof using the other factor. We do not know whether it was
settled elsewhere.

## 10. Skeletons and components of low degree

The results of Sections 10–14 marked [note] come from the note *Hedetniemi compatible graphs*, an
earlier session of this project. The note calls them "derived here". We did not search the literature
for them separately.

Let `χ(G) = n + 1`. A **skeleton** is a vertex set obtained from the set of all vertices in
`n`-cliques by repeatedly adding a vertex `v` whose neighbours in the current set `W` show at least
`n - 1` colours in every proper `n`-colouring of `G[W]`. By 4.1 and 7.2 skeletons are frozen.

**10.1 Skeleton theorem [note, 3.4].** Let `W` be a skeleton of `G`. If every component of `G - W` is
bipartite, or has only vertices of degree at most `n` in `G`, then `G` is compatible.

The Lean version `compatible_of_frozen_components` is more general. `W` may be any frozen set, and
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
`χ(G) - 1`, then `G` is compatible.

## 11. Expansion

**11.1 Expansion theorem [note, 3.7].** Let `χ(G) = n + 1`, `n ≥ 1`. Suppose there is a probability
weight `μ` on `V(G)` such that any two sets of weight at least `1/n`, possibly overlapping, are joined
by an edge. Then `G` is compatible.

*Proof.* Apply 6.2 to the sets of weight at least `1/n`: every `f : V(G) → [n]` is constant on one of
them, by averaging. ∎

**11.2 Spectral condition [note, 3.8].** Let `G` be `d`-regular and let all eigenvalues except one
copy of `d` have absolute value at most `λ`, where `λ > 0`. If `χ(G) < 2 + d/λ`, then `G` is
compatible.

*Proof.* Let `A`, `B` have densities `α ≤ β` and no edge between them. The expander mixing lemma
gives `d αβ ≤ λ √(α(1-α)β(1-β))`, so `α ≤ λ/(d+λ) < 1/n`. Use 11.1 with uniform `μ`. ∎

**11.3 Compatible graphs of large girth [note, 3.9].** For all `k ≥ 2` and `g` there is a compatible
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
property that an `n`-chromatic `G` is compatible iff some `B ∈ 𝓑` maps to `G`.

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

**12.2 [note, 4.5].** For each `r ≥ 3`, `K(2k + r, k)` is incompatible for all large `k`. So is every
finite graph with chromatic number at least 5 which maps to it.

*Proof.* Take `d = 4j + 1` and `2N = 2^j ≥ 4w²`, and use 5.2. ∎

The general form applies to Schrijver graphs, whose chromatic number is also `r + 2` (Schrijver 1978;
known, not formalized).

**12.3 [note, 4.6].** `K(2k + 3, k)`, with chromatic number 5, is incompatible for all `k ≥ 32767`.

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
`(n + 1)`-critical and incompatible.

*Proof.* Let `xy ∈ E(F)`, `ab ∈ E(R)` be the edges used, with `x = a`. Let `φ` be an `n`-colouring of
`R - ab`. Then `φ(a) = φ(b) = α`, as `R` is not `n`-colourable. Extend each map `h` with `h(x) = α` by
`φ` on `R`. This preserves adjacency. For the new edge `yb`, `h(y) ≠ h'(x) = α = φ(b)`. So an
`n`-colouring of `K_n^S` for the sum `S` would colour the pinned graph of `F`. Criticality of Hajós
sums is known (Hajós 1961). ∎

*Correction.* The note does not state `n ≥ 2`. For `n = 1` the sum of two copies of `K_2` has an
isolated vertex, so it is not critical.

**13.3 [note, 5.5].** For all large `n`:
1. some `(n + 1)`-critical graph is pinned-incompatible at a vertex;
2. some `(n + 1)`-critical incompatible graph has clique number `n`;
3. for every `(n + 1)`-critical `R` and every edge `ab`, some `(n + 1)`-critical incompatible graph
   contains `R - ab`.

*Proof.* 1. The construction of 11.3, with `k = 6`, gives `F` with girth greater than 5 and
independence number less than `|F|/5`. Let `q = ⌊n/5⌋ + 1`. An `n`-colouring of `F[K_q]` would give `q|F| ≤ n α(F) < q|F|`. So
`F[K_q]` has an `(n + 1)`-critical subgraph, and it inherits pinned incompatibility from 13.1.
3 is 13.2. 2 is 3 with `R = K_{n+1}`: an incompatible graph contains no `K_{n+1}`. ∎

## 14. Conditions that are not sufficient, and cones

**14.1 [note, 6.1].** None of the following implies compatibility.
* `G` is critical and `ω(G) = χ(G) - 1`, by 13.3.
* `χ(G) = n`, for any fixed `n ≥ 5`, and odd girth larger than any prescribed bound: take the Kneser
  graphs of 12.2, whose colourings of 12.1 exclude short odd closed walks.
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

## 15. Known, not formalized

* arXiv:1810.00648, Theorem 1.12: if `χ(G) = n + 2` and `G` contains the double Mycielskian
  `M(M(K_n))`, `n ≥ 2`, then `G` is compatible.
* Duffus–Sands–Woodrow 1985, Welzl 1984 (two-sided): if `G`, `H` are connected, `(n+1)`-chromatic
  and both contain an `n`-clique, then `χ(G × H) = n + 1`.

* Sauer–Zhu 1992: graphs built from copies of `K_n` by Hajós sums, adding vertices and edges, and at
  most one contraction of two non-adjacent vertices are compatible.
* Wrochna (arXiv:2012.13558): if `m ≥ q + 1`, `n ≥ m + q + 1` and the graph `Γ_5(G)` (vertices joined
  by walks of length 5) is `mq`-colourable, then `K_n^G` is not `n`-colourable. So for compatible `G`,
  `χ(Γ_5(G)) > mq` whenever `m ≥ q + 1` and `m + q ≤ χ(G) - 2`.
* Tardif (see Zhu 2025): if `χ(Γ_5(F)) ≤ m` and `n ≥ max(m + q + 1, 3q + 2)`, then `K_n^{F[K_q]}` is not
  `n`-colourable. So if `G` is compatible, `χ(G) ≥ 5` and `G → F[K_q]`, where `F` has odd girth at
  least 7, then `χ(G) ≤ max(|F| + q + 1, 3q + 2)`. Theorem 13.1 is a weaker bound which survives
  pinning.

## 16. Open here

* Is the join of a compatible graph with `K_1` compatible? By 8.4 it is when `χ = 4`, by 6.4 when
  the graph is `(χ-1)`-robust, and by 14.2 when it satisfies the hypothesis of 10.1 or 11.1.
* Does 13.3 hold for every `n ≥ 4`? This is Conjecture 5 of the note. Its other conjectures concern
  random graphs, Kneser graphs with fixed `k`, graphs with `α(G) ≤ 2`, and a generation procedure
  for the incompatible 5-chromatic graphs. We did not work on them.
* Is `R ∨ S` compatible when `χ(R) = 4` and `S` is a `(χ-1)`-robust graph that is not complete, for
  example `C_5`?
* The sufficient conditions and those of Section 5 do not meet: we have no structural
  characterization.

## References

* S. A. Burr, P. Erdős, L. Lovász, *On graphs of Ramsey type*, Ars Combin. 1 (1976) 167–190.
* I. Broere, M. D. V. Matsoha, *Applications of Hajós-type constructions to the Hedetniemi
  conjecture*, J. Graph Theory 85 (2017) 585–594.
* D. Duffus, B. Sands, R. E. Woodrow, *On the chromatic number of the product of graphs*,
  J. Graph Theory 9 (1985) 487–495.
* M. El-Zahar, N. W. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.
* O. V. Borodin, *Criterion of chromaticity of a degree prescription*, IV All-Union Conf. on
  Theoretical Cybernetics, Novosibirsk (1977) 127–128.
* P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Congr. Numer. 26 (1980) 125–157.
* R. Fukasaku, M. Furuya, A. Higashitani, *An algebraic reduction of Hedetniemi's conjecture*,
  arXiv:1911.09799 (2019).
* G. Hajós, *Über eine Konstruktion nicht n-färbbarer Graphen*, Wiss. Z. Martin-Luther-Univ.
  Halle-Wittenberg 10 (1961) 116–117.
* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25 (1978)
  319–324.
* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004) 163–170.
* N. W. Sauer, X. Zhu, *An approach to Hedetniemi's conjecture*, J. Graph Theory 16 (1992) 423–436.
* A. Schrijver, *Vertex-critical subgraphs of Kneser-graphs*, Nieuw Arch. Wisk. 26 (1978) 454–461.
* Y. Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. 190 (2019) 663–667.
* C. Tardif, *The chromatic number of the product of 5-chromatic graphs can be 4*,
  Combinatorica 43 (2023) 1067–1073.
* M. Wrochna, *Smaller counterexamples to Hedetniemi's conjecture*, arXiv:2012.13558 (2020).
* X. Zhu, *A survey on Hedetniemi's conjecture*, arXiv:2502.16078 (2025).
* D. Turzík, *A note on chromatic number of direct product of graphs*,
  Comment. Math. Univ. Carolin. 24 (1983) 461–463.
* S. Shukla, *Neighborhood complexes, homotopy test graphs and a contribution to a conjecture of Hedetniemi*,
  arXiv:1810.00648 (2018).
