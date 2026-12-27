# Theorems and human proofs

Graphs are simple; `G × H` is the categorical product; `n` is a number of colours.
"Known" means the statement is in the cited literature. "Not found" means a short search
(December 2026) did not turn it up: Zhu's 2025 survey, Turzík 1983, Broere–Matsoha 2017,
arXiv:1810.00648 and arXiv:1911.09799. We could not read Zhu's 1998 survey, Sauer's 2001 survey or
Sauer–Zhu 1992. So "not found" is weaker than a claim of novelty.

## 1. Definitions

* `G` is **compatible** if `χ(G × H) = min(χ(G), χ(H))` for every finite `H`.
* `G` is **weakly compatible** if `χ(G × H) = χ(G)` for every finite `H` with `χ(H) > χ(G)`.

Compatible implies weakly compatible. We do not know whether the converse holds.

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

**2.3.** `G` is weakly compatible iff `χ(K_n^G) ≤ n + 1`.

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

**5.4 (adapts Theorem 5.1 of Zhu's survey).** 5.2 and 5.3 hold for *weakly* compatible graphs with
`χ(G) ≥ 9`.

*Proof.* Let `n = χ(G) - 1 ≥ 8` and suppose `K_n^G` has an `(n+1)`-colouring. Take disjoint 4-sets
`A, B ⊂ [n]`. Maps into disjoint palettes are adjacent, so maps into `A`, maps into `B`, and the
other `n - 8` constant maps use disjoint sets of colours. By 5.1 for four colours, `A` and `B` need
at least 5 colours each. In total this is `5 + 5 + (n - 8) = n + 2` colours, a contradiction. ∎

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

## 10. Known, not formalized

* arXiv:1810.00648, Theorem 1.12: if `χ(G) = n + 2` and `G` contains the double Mycielskian
  `M(M(K_n))`, `n ≥ 2`, then `G` is compatible.
* Duffus–Sands–Woodrow 1985, Welzl 1984 (two-sided): if `G`, `H` are connected, `(n+1)`-chromatic
  and both contain an `n`-clique, then `χ(G × H) = n + 1`.

## 11. Open here

* Is every weakly compatible graph compatible?
* Do weakly compatible graphs with `5 ≤ χ(G) ≤ 8` satisfy 5.2?
* Is the join of a compatible graph with `K_1` compatible? By 8.4 it is when `χ = 4`, and by 6.4
  when the graph is `(χ-1)`-robust.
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
* R. Fukasaku, M. Furuya, A. Higashitani, *An algebraic reduction of Hedetniemi's conjecture*,
  arXiv:1911.09799 (2019).
* Y. Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. 190 (2019) 663–667.
* C. Tardif, *The chromatic number of the product of 5-chromatic graphs can be 4*,
  Combinatorica 43 (2023) 1067–1073.
* X. Zhu, *A survey on Hedetniemi's conjecture*, arXiv:2502.16078 (2025).
* D. Turzík, *A note on chromatic number of direct product of graphs*,
  Comment. Math. Univ. Carolin. 24 (1983) 461–463.
* S. Shukla, *Neighborhood complexes, homotopy test graphs and a contribution to a conjecture of Hedetniemi*,
  arXiv:1810.00648 (2018).
