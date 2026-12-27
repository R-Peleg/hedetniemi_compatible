# Theorems and human proofs

Graphs are simple; `G × H` is the categorical product; `n` is a number of colours.
"Known" means the statement is in the cited literature. "Not found" means a short search
(December 2026, mainly Zhu's 2025 survey and its references) did not turn it up. That is weaker
than a claim of novelty.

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
* (not found) The vertices in no `(χ(G)-1)`-clique induce a bipartite graph.
* (not found) Joins `R ∨ K`, where `χ(R) = 4`, `R` contains a triangle, and every vertex of `K` lies
  in a `χ(K)`-clique.
* (pairwise, not found) If `H` is connected and the part of `G` outside its `n`-cliques maps to `H`,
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

## 6. Open here

* Is every weakly compatible graph compatible?
* Do weakly compatible graphs with `5 ≤ χ(G) ≤ 8` satisfy 5.2?
* Is the join of a compatible graph with `K_1` compatible?
* The conditions of Sections 4 and 5 do not meet: we have no characterization by structure.

## References

* S. A. Burr, P. Erdős, L. Lovász, *On graphs of Ramsey type*, Ars Combin. 1 (1976) 167–190.
* D. Duffus, B. Sands, R. E. Woodrow, *On the chromatic number of the product of graphs*,
  J. Graph Theory 9 (1985) 487–495.
* M. El-Zahar, N. W. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.
* Y. Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. 190 (2019) 663–667.
* C. Tardif, *The chromatic number of the product of 5-chromatic graphs can be 4*,
  Combinatorica 43 (2023) 1067–1073.
* X. Zhu, *A survey on Hedetniemi's conjecture*, arXiv:2502.16078 (2025).
