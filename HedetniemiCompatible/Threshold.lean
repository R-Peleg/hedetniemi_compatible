/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.ConeCode
import GraphCity.Coloring.SelectorHub
import HedetniemiCompatible.Selector

/-!
# How many cone vertices make a graph compatible?

Let `χ(G) = n + 1`.

* `Compatible.colorGraph_colorable_add`: if `G ∨ K_j` is compatible, then `χ(K_n ^ G) ≤ n + j`.
* `colorGraph_colorable_add_iff`: `χ(K_n ^ G) ≤ n + j` means that `χ(G × H) = χ(G)` for all finite
  `H` with `χ(H) ≥ χ(G) + j`.
* `compatible_join_top_iff_of_hasHub`: the converse of the first statement holds if `G` contains a
  clique of size `n - 3` completely joined to a connected non-bipartite subgraph, for example a
  clique of size `n`, or, if `χ(G) = 5`, an odd wheel. For such graphs `χ(K_n ^ G) - n` is the exact
  number of cone vertices needed. In particular it is finite, and all larger cones are compatible
  too.
* `Compatible.join_top_of_hasHub`, `Compatible.join_robust_of_hasHub`: for these graphs
  compatibility passes to cones, and to joins with robust graphs.

We did not find these statements in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join
  GraphCity.Selector

universe u

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {m n b j : ℕ} {E : Type*}

/-- `K_n ^ G → K_{n + j} ^ (G ∨ K_j)`: colour `K_j` with new colours. -/
def colorGraphJoin (G : SimpleGraph V) (n j : ℕ) :
    colorGraph n G →g colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j))) where
  toFun f := Sum.elim (fun v ↦ Fin.castAdd j (f v)) (Fin.natAdd n)
  map_rel' {f g} hfg := by
    have hne : ∀ (a : Fin n) (i : Fin j), Fin.castAdd j a ≠ Fin.natAdd n i := by
      intro a i h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    refine ⟨fun he ↦ hfg.1 (funext fun v ↦ Fin.castAdd_injective n j (congrFun he (.inl v))), ?_⟩
    rintro (u | i) (v | i') huv
    · exact fun he ↦ hfg.2 (join_adj_inl.1 huv) (Fin.castAdd_injective n j he)
    · exact hne _ _
    · exact (hne _ _).symm
    · exact fun he ↦ join_adj_inr.1 huv (Fin.natAdd_injective j n he)

/-- If the iterated cone `G ∨ K_j` is compatible and `χ(G) = n + 1`, then `χ(K_n ^ G) ≤ n + j`. -/
theorem Compatible.colorGraph_colorable_add [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : Compatible (join G (⊤ : SimpleGraph (Fin j)))) : (colorGraph n G).Colorable (n + j) := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact (chromaticNumber_eq_succ_iff.1 hG).2 (.of_isEmpty n)
  exact ((compatible_iff_colorGraph (chromaticNumber_join_top hG j)).1 h).of_hom
    (colorGraphJoin G n j)

/-- `χ(K_n ^ G) ≤ n + j` iff `χ(G × H) = χ(G)` for all finite `H` with `χ(H) ≥ χ(G) + j`. -/
theorem colorGraph_colorable_add_iff [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    (colorGraph n G).Colorable (n + j) ↔ ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      G.chromaticNumber + j ≤ H.chromaticNumber →
        (product G H).chromaticNumber = G.chromaticNumber := by
  obtain ⟨hG1, hG0⟩ := chromaticNumber_eq_succ_iff.1 hG
  constructor
  · intro h W _ H hH
    rw [hG, chromaticNumber_eq_succ_iff]
    refine ⟨hG1.of_hom (fst G H), fun hGH ↦ ?_⟩
    obtain ⟨ψ⟩ := (product_colorable_iff hG0).1 hGH
    have h1 := hH.trans (h.of_hom ψ).chromaticNumber_le
    rw [hG] at h1
    have h1 : n + 1 + j ≤ n + j := by exact_mod_cast h1
    omega
  · intro h
    by_contra hne
    have h1 := h _ (colorGraph n G) (by
      by_contra hlt
      rw [hG, not_le] at hlt
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
      rw [← hk] at hlt
      have hlt : k < n + 1 + j := by exact_mod_cast hlt
      exact hne ((colorable_of_chromaticNumber_ne_top (by rw [← hk]; simp)).mono (by
        rw [← hk]; simpa using by omega)))
    rw [hG] at h1
    exact (chromaticNumber_eq_succ_iff.1 h1).2 (product_colorGraph_colorable n G)

/-- **The exact number of cone vertices.** Let `χ(G) = m + 4`, and suppose `G` contains a clique of
size `m` completely joined to a connected non-bipartite subgraph. Then `G ∨ K_j` is compatible iff
`χ(K_{m + 3} ^ G) ≤ m + 3 + j`. -/
theorem compatible_join_top_iff_of_hasHub [Finite V] (hG : G.chromaticNumber = (m + 3 + 1 : ℕ))
    (hhub : HasHub G m) : Compatible (join G (⊤ : SimpleGraph (Fin j))) ↔
      (colorGraph (m + 3) G).Colorable (m + 3 + j) :=
  ⟨Compatible.colorGraph_colorable_add hG, fun h ↦ compatible_join_top_of_hasSelector hG
    (hhub.hasSelector (chromaticNumber_eq_succ_iff.1 hG).2 h) (by simp)⟩

/-- The same without exponential graphs: `G ∨ K_j` is compatible iff `χ(G × H) = χ(G)` for all
finite `H` with `χ(H) ≥ χ(G) + j`. -/
theorem compatible_join_top_iff_product_of_hasHub [Finite V]
    (hG : G.chromaticNumber = (m + 3 + 1 : ℕ)) (hhub : HasHub G m) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) ↔ ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      G.chromaticNumber + j ≤ H.chromaticNumber →
        (product G H).chromaticNumber = G.chromaticNumber :=
  (compatible_join_top_iff_of_hasHub hG hhub).trans (colorGraph_colorable_add_iff hG)

/-- Graphs with such a subgraph have compatible iterated cones. A linear number of cone vertices is
enough. -/
theorem compatible_join_top_of_hasHub [Fintype V] (hG : G.chromaticNumber = (m + 3 + 1 : ℕ))
    (hhub : HasHub G m) (hj : (Fintype.card V - 1) * (m + 3) ≤ m + 3 + j) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) := by
  classical
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty _)
  have h1 := ConeCode.colorGraph_colorable_of_monochromatic
    (ConeCode.meetsMonochromatic_erase hG0 (Classical.arbitrary V))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  exact (compatible_join_top_iff_of_hasHub hG hhub).2 (h1.mono hj)

/-- If a compatible graph with `χ(G) = m + 4` contains a clique of size `m` completely joined to a
connected non-bipartite subgraph, then it has a selector. -/
theorem Compatible.hasSelector_of_hasHub [Finite V] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 3 + 1 : ℕ)) (hhub : HasHub G m) : HasSelector G (m + 3) E := by
  have h1 : HasSelector G (m + 3) (Fin 0) := hhub.hasSelector (chromaticNumber_eq_succ_iff.1 hG).2
    ((compatible_iff_colorGraph hG).1 h)
  exact h1.map ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Compatibility passes to all iterated cones, for graphs with such a subgraph. -/
theorem Compatible.join_top_of_hasHub [Finite V] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 3 + 1 : ℕ)) (hhub : HasHub G m) (j : ℕ) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) :=
  compatible_join_top_of_hasSelector (E := Empty) hG (h.hasSelector_of_hasHub hG hhub) (by simp)

/-- Compatibility passes to joins with robust graphs, for graphs with such a subgraph. -/
theorem Compatible.join_robust_of_hasHub [Finite V] [Nonempty W] (h : Compatible G)
    (hG : G.chromaticNumber = (m + 3 + 1 : ℕ)) (hhub : HasHub G m)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) : Compatible (join G H) :=
  compatible_join_of_hasSelector (E := Empty) hG (h.hasSelector_of_hasHub hG hhub) hH hr

end HedetniemiCompatible
