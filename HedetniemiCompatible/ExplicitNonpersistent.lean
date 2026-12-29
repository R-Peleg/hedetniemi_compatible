/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Constructions.WideFactor
import GraphCity.Families.StableKneser
import HedetniemiCompatible.Sufficient
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numbers of vertices and edges which are not sufficient

A general construction of nonpersistent graphs with few vertices and edges. The graphs are iterated
cones over the graphs `factor n k c` of M. Wrochna, *Smaller counterexamples to Hedetniemi's
conjecture*, arXiv:2012.13558.

* `not_persistent_join_factor`: let `k + 1 ≤ n`, `n + k + 1 ≤ c` and `c + 1 + j ≤ n k`. Then
  `factor n k c ∨ K_j` is nonpersistent. Its chromatic number is `c + 1 + j`, and it has only
  `2 n (k + 1)` more vertices than that.
* `exists_not_persistent_explicit`: for each `χ ≥ 9` there is a nonpersistent graph with at most
  `χ + 2 (√χ + 2) ^ 2` vertices and at most `(5 χ ^ 2 + 22 χ (√χ + 2)) / 2` edges. These are about
  `3 χ` vertices and `(5 / 2) χ ^ 2` edges.
* `not_persistent_sum`: if `G` is nonpersistent and `R → G`, then the disjoint union of `G` and `R`
  is nonpersistent.
* `exists_not_persistent_card_eq`, `exists_not_persistent_card_edgeFinset_eq`: so for each `χ ≥ 9`
  *every* number of vertices and *every* number of edges from these bounds on occurs for a
  nonpersistent graph with chromatic number `χ`.

The second factor in the counterexample is a stable Kneser graph with chromatic number `n k`.
Joining cones is the point where we use that this number is much larger than `c + 1`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Join GraphCity.WideFactor

variable {n k c j : ℕ}

theorem chromaticNumber_join_factor (hnc : n + k + 1 ≤ c) (hk : k + 1 ≤ n) (j : ℕ) :
    (join (factor n k c) (⊤ : SimpleGraph (Fin j))).chromaticNumber = (c + j + 1 : ℕ) := by
  rw [chromaticNumber_join, chromaticNumber_factor hnc hk, chromaticNumber_top, Fintype.card_fin]
  norm_cast
  omega

/-- **Explicit nonpersistent graphs.** -/
theorem not_persistent_join_factor (hnc : n + k + 1 ≤ c) (hk : k + 1 ≤ n)
    (hj : c + 1 + j ≤ n * k) :
    ¬ Persistent (join (factor n k c) (⊤ : SimpleGraph (Fin j))) := by
  intro h
  obtain ⟨V, _, G, hG, γ, hγ⟩ :=
    Kneser.exists_isWide_not_colorable (n * k) 5 (by omega) (by norm_num)
  have h1 := (persistent_iff_colorable (chromaticNumber_join_factor hnc hk j)).1 h V G (by
    have h2 := product_join_top_colorable (product_factor_colorable (c := c)
      (γ := finProdFinEquiv.symm ∘ γ)
      (fun v w p hp he ↦ hγ p hp (finProdFinEquiv.symm.injective he)) hnc hk) j
    exact h2.of_hom (Categorical.comm _ _).toHom)
  exact hG (h1.mono (by omega))

/-- For `2 m + 3 ≤ χ ≤ m (m + 1)` there is a nonpersistent graph with `χ + 2 (m + 1) ^ 2`
vertices. -/
theorem exists_not_persistent_of_le {m χ : ℕ} (h1 : 2 * m + 3 ≤ χ) (h2 : χ ≤ (m + 1) * m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.chromaticNumber = χ ∧ ¬ Persistent G ∧ Fintype.card V = χ + 2 * (m + 1) ^ 2 ∧
      2 * G.edgeFinset.card ≤ χ ^ 2 + 4 * χ * (m + 1) ^ 2 + 2 * (m + 1) ^ 3 := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, χ = 2 * m + 2 + j + 1 := ⟨χ - (2 * m + 3), by omega⟩
  refine ⟨Vert (m + 1) m (2 * m + 2) ⊕ Fin j, inferInstance,
    join (factor (m + 1) m (2 * m + 2)) ⊤, inferInstance,
    chromaticNumber_join_factor (by omega) le_rfl j,
    not_persistent_join_factor (by omega) le_rfl (by omega), ?_, ?_⟩
  · rw [Fintype.card_sum, card_vert, Fintype.card_fin]
    ring
  · have h3 := card_edgeFinset_join_top_le (factor (m + 1) m (2 * m + 2)) j
    have h4 := card_edgeFinset_factor_le (n := m + 1) (k := m) (c := 2 * m + 2)
    rw [card_vert] at h3
    have h5 : 2 * j.choose 2 ≤ j * j := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h6 : 2 * (2 * m + 2).choose 2 ≤ (2 * m + 2) * (2 * m + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_le _ _
    refine (Nat.mul_le_mul_left 2 (h3.trans (Nat.add_le_add_right
      (Nat.add_le_add_right h4 _) _))).trans ?_
    nlinarith

/-- **Numbers of vertices and edges which are not sufficient.** For each `χ ≥ 9` there is a
nonpersistent graph with at most `χ + 2 (√χ + 2) ^ 2` vertices and at most
`(5 χ ^ 2 + 22 χ (√χ + 2)) / 2` edges. -/
theorem exists_not_persistent_explicit {χ : ℕ} (h : 9 ≤ χ) : ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.chromaticNumber = χ ∧ ¬ Persistent G ∧
      Fintype.card V ≤ χ + 2 * (Nat.sqrt χ + 2) ^ 2 ∧
      2 * G.edgeFinset.card ≤ 5 * χ ^ 2 + 22 * χ * (Nat.sqrt χ + 2) := by
  have h1 := Nat.sqrt_le' χ
  have h3 := Nat.lt_succ_sqrt' χ
  set s := Nat.sqrt χ
  rw [Nat.succ_eq_add_one] at h3
  have hs : 3 ≤ s := by nlinarith
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m, m ≤ s + 1 ∧ 2 * m + 3 ≤ χ ∧ χ ≤ (m + 1) * m := by
    rcases Nat.lt_or_ge χ 11 with h11 | h11
    · exact ⟨3, by omega, by omega, by omega⟩
    · refine ⟨s + 1, le_rfl, ?_, by nlinarith⟩
      rcases Nat.lt_or_ge s 4 with h8 | h8
      · omega
      · nlinarith
  obtain ⟨V, _, G, _, h4, h5, h6, h7⟩ := exists_not_persistent_of_le hm1 hm2
  have h8 : (m + 1) ^ 2 ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h9 : (m + 1) ^ 3 ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine ⟨V, inferInstance, G, inferInstance, h4, h5, by omega, h7.trans ?_⟩
  have a1 : (s + 2) ^ 2 ≤ χ + 4 * (s + 1) := by nlinarith
  have a2 : 4 * (s + 1) ≤ 2 * χ := by nlinarith
  calc χ ^ 2 + 4 * χ * (m + 1) ^ 2 + 2 * (m + 1) ^ 3
      ≤ χ ^ 2 + 4 * χ * (χ + 4 * (s + 1)) + 2 * ((s + 2) * (3 * χ)) := by
        refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h8.trans a1)) _)
          (Nat.mul_le_mul_left _ (h9.trans ?_))
        calc (s + 2) ^ 3 = (s + 2) * (s + 2) ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by nlinarith

section padding

universe u

variable {V W : Type u} {G : SimpleGraph V} {R : SimpleGraph W}

theorem chromaticNumber_sum_of_hom (f : R →g G) :
    (G ⊕g R).chromaticNumber = G.chromaticNumber := by
  rw [chromaticNumber_sum]
  exact max_eq_left (chromaticNumber_mono_of_hom f)

/-- **Padding.** If `G` is nonpersistent and `R → G`, the disjoint union of `G` and `R` is
nonpersistent. -/
theorem not_persistent_sum (hG : ¬ Persistent G) (f : R →g G) : ¬ Persistent (G ⊕g R) := by
  intro h
  refine hG (h.of_hom ⟨Sum.elim id f, ?_⟩ (chromaticNumber_sum_of_hom f).ge)
  rintro (v | v) (w | w) hvw
  · exact sum_adj_inl.1 hvw
  · exact (not_adj_sum_inl_inr _ _ hvw).elim
  · exact (not_adj_sum_inl_inr _ _ hvw.symm).elim
  · exact f.map_rel (sum_adj_inr.1 hvw)

theorem exists_adj_of_not_persistent (hG : ¬ Persistent G) : ∃ v w, G.Adj v w := by
  by_contra h
  push Not at h
  refine hG (persistent_of_chromaticNumber_le_four ?_)
  have h1 : G.Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {v w} hvw ↦ (h v w hvw).elim⟩
  exact (h1.mono (by norm_num : 1 ≤ 4)).chromaticNumber_le

end padding

/-- **All larger numbers of vertices.** For `χ ≥ 9` and `N ≥ χ + 2 (√χ + 2) ^ 2` there is a
nonpersistent graph with chromatic number `χ` and exactly `N` vertices. -/
theorem exists_not_persistent_card_eq {χ N : ℕ} (h : 9 ≤ χ)
    (hN : χ + 2 * (Nat.sqrt χ + 2) ^ 2 ≤ N) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.chromaticNumber = χ ∧ ¬ Persistent G ∧ Fintype.card V = N := by
  obtain ⟨V, _, G, _, h1, h2, h3, -⟩ := exists_not_persistent_explicit h
  obtain ⟨v, -⟩ := exists_adj_of_not_persistent h2
  let f : (⊥ : SimpleGraph (Fin (N - Fintype.card V))) →g G := ⟨fun _ ↦ v, fun h ↦ h.elim⟩
  refine ⟨V ⊕ Fin (N - Fintype.card V), inferInstance, G ⊕g ⊥,
    (chromaticNumber_sum_of_hom f).trans h1, not_persistent_sum h2 f, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- **All larger numbers of edges.** For `χ ≥ 9` and `2 E ≥ 5 χ ^ 2 + 22 χ (√χ + 2)` there is a
nonpersistent graph with chromatic number `χ` and exactly `E` edges. -/
theorem exists_not_persistent_card_edgeFinset_eq {χ E : ℕ} (h : 9 ≤ χ)
    (hE : 5 * χ ^ 2 + 22 * χ * (Nat.sqrt χ + 2) ≤ 2 * E) : ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.chromaticNumber = χ ∧ ¬ Persistent G ∧ G.edgeFinset.card = E := by
  classical
  obtain ⟨V, _, G, _, h1, h2, -, h3⟩ := exists_not_persistent_explicit h
  obtain ⟨v, w, hvw⟩ := exists_adj_of_not_persistent h2
  let R := completeBipartiteGraph (Fin 1) (Fin (E - G.edgeFinset.card))
  let f : R →g G := ⟨Sum.elim (fun _ ↦ v) (fun _ ↦ w), by
    rintro (a | a) (b | b) hab
    · simp [R] at hab
    · exact hvw
    · exact hvw.symm
    · simp [R] at hab⟩
  refine ⟨_, inferInstance, G ⊕g R, inferInstance, (chromaticNumber_sum_of_hom f).trans h1,
    not_persistent_sum h2 f, ?_⟩
  have h4 : R.edgeFinset.card = E - G.edgeFinset.card := by
    have h5 := encard_edgeSet_completeBipartiteGraph (W₁ := Fin 1)
      (W₂ := Fin (E - G.edgeFinset.card))
    rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.cast_one,
      one_mul] at h5
    exact Nat.cast_injective h5
  rw [edgeFinset_card, Fintype.card_congr edgeSetSumEquiv, Fintype.card_sum, ← edgeFinset_card,
    ← edgeFinset_card, h4]
  omega

end HedetniemiCompatible
