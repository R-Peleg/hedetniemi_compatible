/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorSharedHub
import HedetniemiCompatible.Threshold

/-!
# Cones over graphs in which four vertices of an odd cycle have a common neighbour

Let `χ(G) = m + 5`. Suppose that `G` contains a clique `Q` of size `m` completely joined to a
connected non-bipartite subgraph on a set `U`, such that any four vertices of `U` have a common
neighbour adjacent to all of `Q` (`GraphCity.Selector.HasSharedHub`). For `χ(G) = 5` this means that
any four vertices of `U` have a common neighbour. An odd wheel is the special case where this is
always the same vertex, but there are such graphs without odd wheels.

* `compatible_join_top_iff_of_hasSharedHub`: `G ∨ K_j` is compatible iff `χ(K_{m + 4} ^ G) ≤ m + 4 +
  j`.
* `Compatible.join_top_of_hasSharedHub`, `Compatible.join_robust_of_hasSharedHub`: if `G` is
  compatible, so are its iterated cones and its joins with robust graphs.
* `Compatible.not_hasSharedHub_of_hom`: let `G` be any compatible graph with `χ(G) = m + 5`. Suppose
  `G ∨ K_j` is not compatible, and `H` shows this: `H` is not `N`-colourable with `N = m + 4 + j`,
  but there is a homomorphism `G ∨ K_j → K_N ^ H`. Then the common neighbourhood in `K_N ^ H` of the
  images of the cone vertices contains an image of `G`, but it has no shared `m`-hub. In particular,
  if `χ(G) = 5`, then this neighbourhood contains no odd wheel.

We did not find these statements in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join
  GraphCity.Selector

universe u

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {m n b j : ℕ} {E : Type*}

/-- **The exact number of cone vertices for graphs with a shared hub.** -/
theorem compatible_join_top_iff_of_hasSharedHub [Finite V]
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) ↔
      (colorGraph (m + 4) G).Colorable (m + 4 + j) :=
  ⟨Compatible.colorGraph_colorable_add hG, fun h ↦ compatible_join_top_of_hasSelector hG
    (hhub.hasSelector (chromaticNumber_eq_succ_iff.1 hG).2 h) (by simp)⟩

/-- A compatible graph with a shared hub has a selector. -/
theorem Compatible.hasSelector_of_hasSharedHub [Finite V] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m) :
    HasSelector G (m + 4) E := by
  have h1 : HasSelector G (m + 4) (Fin 0) := hhub.hasSelector (chromaticNumber_eq_succ_iff.1 hG).2
    ((compatible_iff_colorGraph hG).1 h)
  exact h1.map ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Compatibility passes to all iterated cones, for graphs with a shared hub. -/
theorem Compatible.join_top_of_hasSharedHub [Finite V] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m) (j : ℕ) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) :=
  compatible_join_top_of_hasSelector (E := Empty) hG (h.hasSelector_of_hasSharedHub hG hhub)
    (by simp)

/-- Compatibility passes to joins with robust graphs, for graphs with a shared hub. -/
theorem Compatible.join_robust_of_hasSharedHub [Finite V] [Nonempty W] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) : Compatible (join G H) :=
  compatible_join_of_hasSelector (E := Empty) hG (h.hasSelector_of_hasSharedHub hG hhub) hH hr

/-- If a graph `D` maps to the common neighbourhood of the images of the cone vertices, then a
homomorphism from `G ∨ K_j` extends to the iterated cone over the disjoint union of `G` and `D`. -/
def joinSumHom {V' V'' : Type*} {D : SimpleGraph V'} {K : SimpleGraph V''}
    (φ : join G (⊤ : SimpleGraph (Fin j)) →g K) (δ : D →g K)
    (hδ : ∀ d i, K.Adj (δ d) (φ (.inr i))) : join (G ⊕g D) (⊤ : SimpleGraph (Fin j)) →g K where
  toFun := Sum.elim (Sum.elim (fun v ↦ φ (.inl v)) δ) fun i ↦ φ (.inr i)
  map_rel' := by
    rintro ((u | u) | i) ((v | v) | i') huv
    · have h : (G ⊕g D).Adj (.inl u) (.inl v) := join_adj_inl.1 huv
      have h : G.Adj u v := h
      exact φ.map_adj (join_adj_inl.2 h)
    · have h : (G ⊕g D).Adj (.inl u) (.inr v) := join_adj_inl.1 huv
      simp at h
    · exact φ.map_adj join_adj_inl_inr
    · have h : (G ⊕g D).Adj (.inr u) (.inl v) := join_adj_inl.1 huv
      simp at h
    · have h : (G ⊕g D).Adj (.inr u) (.inr v) := join_adj_inl.1 huv
      have h : D.Adj u v := h
      exact δ.map_adj h
    · exact hδ u i'
    · exact φ.map_adj join_adj_inr_inl
    · exact (hδ v i).symm
    · have h : i ≠ i' := join_adj_inr.1 huv
      exact φ.map_adj (join_adj_inr.2 h)

/-- **Where a counterexample has to live.** Let `G` be compatible with `χ(G) = m + 5`, and let `H`
be a finite graph which is not `N`-colourable, `N = m + 4 + j`. If `φ : G ∨ K_j → K_N ^ H` is a
homomorphism, then the common neighbourhood of the images of the cone vertices has no shared
`m`-hub. -/
theorem Compatible.not_hasSharedHub_of_hom [Finite V] [Finite W] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hH : ¬ H.Colorable (m + 4 + j))
    (φ : join G (⊤ : SimpleGraph (Fin j)) →g colorGraph (m + 4 + j) H) :
    ¬ HasSharedHub ((colorGraph (m + 4 + j) H).induce
      {y | ∀ i, (colorGraph (m + 4 + j) H).Adj y (φ (.inr i))}) m := by
  intro hD
  have h1 := (hasSelector_sum_of_hasSharedHub (j := 0) (chromaticNumber_eq_succ_iff.1 hG).2
    ((compatible_iff_colorGraph hG).1 h) hD).map (E' := Empty)
      ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have h2 := h1.join_complete j
  have := isEmpty_hom_iff.2 h2.not_colorable
  let θ := joinSumHom φ (Embedding.induce
    {y | ∀ i, (colorGraph (m + 4 + j) H).Adj y (φ (.inr i))}).toHom fun d i ↦ d.2 i
  refine hH (h2.colorGraph_colorable.of_hom ⟨fun x y ↦ θ y x, fun {x x'} hx ↦ ?_⟩)
  exact adj_iff_coproper.2 fun y y' hy ↦ (θ.map_adj hy).2 hx

end HedetniemiCompatible
