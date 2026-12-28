/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorFour
import GraphCity.Families.KneserConnected
import GraphCity.Families.KneserPairs
import GraphCity.Families.KneserSeparation
import HedetniemiCompatible.Cone
import HedetniemiCompatible.Kneser
import HedetniemiCompatible.Selector
import HedetniemiCompatible.SmallChromatic

/-!
# Cone vertices can repair incompatibility

Let `G` be a connected graph of chromatic number `5` in which no independent set separates two odd
cycles. Then the join of `G` with a complete graph on at least `4 ^ |V(G)|` vertices is compatible
(`compatible_join_top_of_unseparated`), although `G` itself need not be.

For example, this applies to the Kneser graphs `K(2 k + 3, k)`, which are incompatible for
`k ≥ 32767`. So compatibility of the cone `G ∨ K_1` does not imply compatibility of `G`
(`exists_compatible_cone_not_compatible`), and adding all possible edges to a new vertex can remove
a counterexample to Hedetniemi's conjecture.

The other family here: `K(m, 2)`, the complement of the line graph of `K_m`, is compatible for every
`m` (`compatible_kneser_two`).

We did not find these statements in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Join GraphCity.Kneser GraphCity.Selector

universe u

/-- **Repair by cones.** Let `G` be finite and connected with `χ(G) = 5`, such that no independent
set separates two odd cycles. Then `G ∨ K_j` is compatible for `j ≥ 4 ^ |V(G)|`. -/
theorem compatible_join_top_of_unseparated {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hχ : G.chromaticNumber = 5) (hsep : Unseparated G) {j : ℕ}
    (hj : 4 ^ Fintype.card V ≤ j) : Compatible (join G (⊤ : SimpleGraph (Fin j))) := by
  classical
  have hχ : G.chromaticNumber = (4 + 1 : ℕ) := by rw [hχ]; rfl
  exact compatible_join_top_of_hasSelector hχ
    (hasSelector_four hG (chromaticNumber_eq_succ_iff.1 hχ).2 hsep) (by simpa using hj)

/-- No independent set separates two odd cycles of `K(m, k)`, if `m ≥ 2 k + 2`. -/
theorem unseparated_kneser {m k : ℕ} (hk : 0 < k) (hm : 2 * k + 2 ≤ m) :
    Unseparated (kneser m k) := fun I A B hcov hdis hI hAB ↦ by
  rw [BigFamily.bip_iff, BigFamily.bip_iff]
  exact colorable_two_or_of_separation hk hm hcov hdis hI hAB

/-- `K(2 k + 3, k) ∨ K_j` is compatible for all large `j`. -/
theorem compatible_kneser_three_join_top {k j : ℕ} (hk : 0 < k)
    (hj : 4 ^ (2 * k + 3).choose k ≤ j) :
    Compatible (join (kneser (2 * k + 3) k) (⊤ : SimpleGraph (Fin j))) := by
  refine compatible_join_top_of_unseparated (connected_kneser hk (by omega))
    (chromaticNumber_kneser_add hk) (unseparated_kneser hk (by omega)) ?_
  rwa [Fintype.card_finset_len, Fintype.card_fin]

/-- `G ∨ K_{j + 1}` is a cone over `G ∨ K_j`. -/
theorem compatible_join_top_succ_iff {V : Type u} {G : SimpleGraph V} {j : ℕ} :
    Compatible (join G (⊤ : SimpleGraph (Fin (j + 1)))) ↔
      Compatible (cone (join G (⊤ : SimpleGraph (Fin j)))) := by
  classical
  refine compatible_congr ⟨Sum.elim (fun v ↦ .inl (.inl v))
    (Fin.lastCases (.inr PUnit.unit) fun i ↦ .inl (.inr i)), ?_⟩
    ⟨Sum.elim (Sum.elim .inl fun i ↦ .inr i.castSucc) fun _ ↦ .inr (Fin.last j), ?_⟩
  · rintro (v | i) (w | i') h
    · exact join_adj_inl.2 (join_adj_inl.2 (join_adj_inl.1 h))
    · induction i' using Fin.lastCases <;> simp
    · induction i using Fin.lastCases <;> simp
    · have h : i ≠ i' := join_adj_inr.1 h
      induction i using Fin.lastCases with
      | last =>
        induction i' using Fin.lastCases with
        | last => exact absurd rfl h
        | cast i' => simp
      | cast i =>
        induction i' using Fin.lastCases with
        | last => simp
        | cast i' =>
          have : i ≠ i' := fun he ↦ h (by rw [he])
          simpa using this
  · rintro ((v | i) | z) ((w | i') | z') h
    · exact join_adj_inl.2 (join_adj_inl.1 (join_adj_inl.1 h))
    · exact join_adj_inl_inr
    · exact join_adj_inl_inr
    · exact join_adj_inr_inl
    · exact join_adj_inr.2 fun he ↦ join_adj_inr.1 (join_adj_inl.1 h) (Fin.castSucc_injective _ he)
    · exact join_adj_inr.2 (Fin.castSucc_lt_last _).ne
    · exact join_adj_inr_inl
    · exact join_adj_inr.2 (Fin.castSucc_lt_last _).ne'
    · exact absurd (join_adj_inr.1 h) (by simp)

theorem compatible_join_top_zero_iff {V : Type u} {G : SimpleGraph V} :
    Compatible (join G (⊤ : SimpleGraph (Fin 0))) ↔ Compatible G := by
  refine compatible_congr ⟨Sum.elim id fun i ↦ i.elim0, ?_⟩ ⟨Sum.inl, join_adj_inl.2⟩
  rintro (v | i) (w | i') h
  · exact join_adj_inl.1 h
  · exact i'.elim0
  · exact i.elim0
  · exact i.elim0

/-- If a graph is incompatible and has a compatible iterated cone, then some iterated cone is
incompatible while the next one is compatible. -/
theorem exists_join_top_not_compatible {V : Type u} {G : SimpleGraph V} (hG : ¬ Compatible G)
    {j : ℕ} (hj : Compatible (join G (⊤ : SimpleGraph (Fin j)))) :
    ∃ i, ¬ Compatible (join G (⊤ : SimpleGraph (Fin i))) ∧
      Compatible (cone (join G (⊤ : SimpleGraph (Fin i)))) := by
  classical
  induction j with
  | zero => exact absurd (compatible_join_top_zero_iff.1 hj) hG
  | succ j ih =>
    by_cases h : Compatible (join G (⊤ : SimpleGraph (Fin j)))
    · exact ih h
    · exact ⟨j, h, compatible_join_top_succ_iff.1 hj⟩

/-- **The cone over an incompatible graph can be compatible.** -/
theorem exists_compatible_cone_not_compatible :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), ¬ Compatible G ∧ Compatible (cone G) := by
  obtain ⟨i, h1, h2⟩ := exists_join_top_not_compatible (not_compatible_kneser_three le_rfl).2
    (compatible_kneser_three_join_top (by norm_num) le_rfl)
  exact ⟨_, inferInstance, _, h1, h2⟩

/-- **Kneser graphs of pairs are compatible.** The graph `K(m, 2)` is the complement of the line
graph of `K_m`; it has chromatic number `m - 2` for `m ≥ 4`. -/
theorem compatible_kneser_two (m : ℕ) : Compatible (kneser m 2) := by
  rcases Nat.lt_or_ge m 4 with hm | hm
  · -- there are no disjoint pairs
    refine compatible_of_chromaticNumber_le_four ?_
    have h : (kneser m 2).Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {A B} hAB ↦ by
      have h1 := Finset.card_union_of_disjoint hAB.2
      have h2 := Finset.card_le_univ (A.1 ∪ B.1)
      rw [h1, A.2, B.2, Fintype.card_fin] at h2
      omega⟩
    exact (h.mono (by norm_num : 1 ≤ 4)).chromaticNumber_le
  · refine compatible_of_hasSelector (n := m - 3) ?_ (hasSelector_kneser_two (by omega) Empty)
    rw [chromaticNumber_kneser (by norm_num) (by omega)]
    congr 1
    omega

/-- The joins of `K(m, 2)`, `m ≥ 4`, with a robust graph are compatible, for example with a complete
graph. -/
theorem compatible_kneser_two_join {m b : ℕ} (hm : 4 ≤ m) {W : Type} [Nonempty W]
    {H : SimpleGraph W} (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) :
    Compatible (join (kneser m 2) H) := by
  refine compatible_join_of_hasSelector (n := m - 3) ?_
    (hasSelector_kneser_two (by omega) Empty) hH hr
  rw [chromaticNumber_kneser (by norm_num) (by omega)]
  congr 1
  omega

end HedetniemiCompatible
