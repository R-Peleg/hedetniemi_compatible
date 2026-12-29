/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Repair

/-!
# Conjecture: Kneser graphs with fixed `k` and large `m` are persistent

**Status: open.** This is Conjecture 3 of the note *Hedetniemi compatible graphs*.

* `KneserConjecture`: for each `k` there is `m₀` such that `K(m, k)` is persistent for `m ≥ m₀`.

Partial results:

* it holds for `k ≤ 2`, with `m₀ = 0` (`kneserConjecture_one`, `kneserConjecture_two`);
* if `K(m, k)` is persistent, then so is `K(t, k) ∨ K_{m - t}` for `2 k ≤ t ≤ m`
  (`persistent_kneser_join_top`). So the conjecture implies that every `K(t, k)`, `t ≥ 2 k`, has
  persistent iterated cones (`KneserConjecture.exists_join_top`). For `t = 2 k + 3` we can prove
  this consequence: `persistent_kneser_three_join_top`.

For `k ≥ 3` the proof for `k = 2` breaks down. It uses that a class of an `(m - 3)`-colouring of
`K(m, 2)` which is not a star is small, and that two larger ones are joined by an edge.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity GraphCity.Join GraphCity.Kneser

/-- **Conjecture (open).** For fixed `k` and large `m`, the Kneser graph `K(m, k)` is persistent. -/
def KneserConjecture : Prop := ∀ k : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, Persistent (kneser m k)

/-- The case `k = 1`: complete graphs. -/
theorem kneserConjecture_one (m : ℕ) : Persistent (kneser m 1) := by
  classical
  have hcl : (kneser m 1).IsClique (Finset.univ : Finset {A : Finset (Fin m) // A.card = 1}) := by
    intro A _ B _ hAB
    refine ⟨hAB, ?_⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 A.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 B.2
    rw [ha, hb, Finset.disjoint_singleton]
    rintro rfl
    exact hAB (Subtype.ext (ha.trans hb.symm))
  exact persistent_of_isClique hcl
    (by rw [Finset.card_univ]; exact (kneser m 1).colorable_of_fintype.chromaticNumber_le)

/-- The case `k = 2`. -/
theorem kneserConjecture_two (m : ℕ) : Persistent (kneser m 2) := persistent_kneser_two m

/-- Sets inside `[t]` are vertices of `K(t, k)`; the other sets are sent to their largest element.
-/
theorem exists_hom_kneser_join {m t k : ℕ} (hk : 0 < k) (htm : t ≤ m) :
    Nonempty (kneser m k →g join (kneser t k) (⊤ : SimpleGraph (Fin (m - t)))) := by
  classical
  have hne : ∀ A : {A : Finset (Fin m) // A.card = k}, A.1.Nonempty := fun A ↦
    Finset.card_pos.1 (by rw [A.2]; exact hk)
  let mx : {A : Finset (Fin m) // A.card = k} → Fin m := fun A ↦ A.1.max' (hne A)
  let r : {A : Finset (Fin m) // A.card = k} → Finset (Fin t) := fun A ↦
    Finset.univ.filter fun i ↦ Fin.castLE htm i ∈ A.1
  have hr : ∀ A, (mx A).1 < t → (r A).card = k := by
    intro A hA
    rw [← A.2, ← Finset.card_image_of_injective (r A) (Fin.castLE_injective htm)]
    congr 1
    ext i
    simp only [r, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      have h1 := Fin.le_def.1 (Finset.le_max' _ _ hi)
      exact ⟨⟨i.1, h1.trans_lt hA⟩, hi, rfl⟩
  have hd : ∀ A B, Disjoint A.1 B.1 → Disjoint (r A) (r B) := by
    intro A B hAB
    rw [Finset.disjoint_left] at hAB ⊢
    intro i hi hi'
    exact hAB (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2
  refine ⟨⟨fun A ↦ if hA : (mx A).1 < t then .inl ⟨r A, hr A hA⟩ else
    .inr ⟨(mx A).1 - t, by have := (mx A).2; omega⟩, fun {A B} hAB ↦ ?_⟩⟩
  by_cases hA : (mx A).1 < t <;> by_cases hB : (mx B).1 < t <;>
    simp only [hA, hB, dite_true, dite_false]
  · exact join_adj_inl.2 (kneser_adj_of_disjoint hk (hd A B hAB.2))
  · exact join_adj_inl_inr
  · exact join_adj_inr_inl
  · refine join_adj_inr.2 fun he ↦ ?_
    have he : (mx A).1 - t = (mx B).1 - t := congrArg Fin.val he
    have he : mx A = mx B := Fin.ext (by omega)
    have h1 : mx A ∈ A.1 := Finset.max'_mem _ (hne A)
    have h2 : mx B ∈ B.1 := Finset.max'_mem _ (hne B)
    exact Finset.disjoint_left.1 hAB.2 h1 (he ▸ h2)

/-- If `K(m, k)` is persistent, then so is `K(t, k) ∨ K_{m - t}` for `2 k ≤ t ≤ m`. -/
theorem persistent_kneser_join_top {m t k : ℕ} (hk : 0 < k) (ht : 2 * k ≤ t) (htm : t ≤ m)
    (h : Persistent (kneser m k)) :
    Persistent (join (kneser t k) (⊤ : SimpleGraph (Fin (m - t)))) := by
  obtain ⟨f⟩ := exists_hom_kneser_join hk htm
  refine h.of_hom f ?_
  rw [chromaticNumber_join, chromaticNumber_top, Fintype.card_fin, chromaticNumber_kneser hk ht,
    chromaticNumber_kneser hk (ht.trans htm)]
  exact_mod_cast (by omega : t - 2 * k + 2 + (m - t) ≤ m - 2 * k + 2)

/-- The conjecture implies that all Kneser graphs have persistent iterated cones. -/
theorem KneserConjecture.exists_join_top (h : KneserConjecture) {t k : ℕ} (hk : 0 < k)
    (ht : 2 * k ≤ t) : ∃ j₀ : ℕ, ∀ j ≥ j₀,
      Persistent (join (kneser t k) (⊤ : SimpleGraph (Fin j))) := by
  obtain ⟨m₀, hm⟩ := h k
  refine ⟨m₀, fun j hj ↦ ?_⟩
  have := persistent_kneser_join_top hk ht (Nat.le_add_right t j) (hm (t + j) (by omega))
  rwa [Nat.add_sub_cancel_left] at this

end HedetniemiCompatible.Conjectures
