/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.KneserDeletion
import GraphCity.Families.StableKneser
import HedetniemiCompatible.RandomGraphs
import HedetniemiCompatible.Selector

/-!
# Subgraphs of the Kneser graph `K(m, 2)`

`K(m, 2)` is persistent with chromatic number `m - 2` (Section 18 of `docs/theorems.md`). We
determine all persistent induced subgraphs with the same chromatic number: all of them are.

* `persistent_induce_kneser`: if `m ≥ 5` and an induced subgraph of `K(m, 2)` has chromatic number
  `m - 2`, then it is persistent.
* `tfae_kneser_deletion`: let `D` be the set of deleted vertices, seen as a graph on `m` points. The
  subgraph is persistent with chromatic number `m - 2` iff `D` has maximum degree at most `2` and no
  cycle of length `3` or `4`.
* `persistent_stableKneser_two`: the stable Kneser graph `SG(m, 2)` is persistent. Here `D` is a
  path with `m` vertices, because `stableKneser` excludes pairs of consecutive numbers. If `m` and
  `1` are excluded too, then `D` is a cycle, and the graph is persistent for the same reason.
* `hasTouchingFamily_disjointness`: these graphs also have a selector, and their joins are
  persistent.

The first two are from the notes at https://github.com/elazarg/fresh,
`algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`, Section 5, which were written by a
language model. The human-readable proof is in `docs/theorems.md`, Section 27.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.KneserDeletion GraphCity.ThinComplement GraphCity.Kneser

variable {V : Type*} {F : SimpleGraph V} {m : ℕ}

/-- **Deletions from `K(m, 2)`.** Here `F` is the graph of the remaining pairs. -/
theorem tfae_kneser_deletion [Fintype V] (hV : 5 ≤ Fintype.card V) : List.TFAE [Thin Fᶜ,
    (disjointness F).chromaticNumber = (Fintype.card V - 2 : ℕ),
    (disjointness F).chromaticNumber = (Fintype.card V - 2 : ℕ) ∧ Persistent (disjointness F)] := by
  have h1 := KneserDeletion.tfae_kneser_deletion (F := F) hV
  have h2 : (Fintype.card V - 2 : ℕ) = Fintype.card V - 3 + 1 := by omega
  tfae_have 1 ↔ 2 := h1.out 0 1
  tfae_have 2 → 3 := fun h ↦ by
    have h3 := h1.out 1 2
    exact ⟨h, (persistent_iff_persistentAt (by rw [h, h2])).2 (h3.1 h).2⟩
  tfae_have 3 → 2 := fun h ↦ h.1
  tfae_finish

/-- The good sets of edges are a touching family. -/
theorem hasTouchingFamily_disjointness [Fintype V] (hD : Thin Fᶜ) {n : ℕ}
    (hn : n + 3 ≤ Fintype.card V) : HasTouchingFamily (disjointness F) n :=
  ⟨{X | Good F (Subtype.val '' X)}, fun _ hX _ hY ↦ touch_good_classes hX hY,
    fun _ f S hf hS ↦ exists_good_class hD f S hf (by omega)⟩

/-- **Induced subgraphs of `K(m, 2)` with the same chromatic number are persistent.** -/
theorem persistent_induce_kneser (hm : 5 ≤ m) (S : Set {A : Finset (Fin m) // A.card = 2})
    (hS : ((kneser m 2).induce S).chromaticNumber = (m - 2 : ℕ)) :
    Persistent ((kneser m 2).induce S) := by
  classical
  let F : SimpleGraph (Fin m) :=
    { Adj := fun x y ↦ x ≠ y ∧ ∃ A ∈ S, A.1 = {x, y}
      symm := ⟨fun x y ⟨h, A, hA, he⟩ ↦ ⟨h.symm, A, hA, by rw [he, Finset.pair_comm]⟩⟩
      loopless := ⟨fun x h ↦ h.1 rfl⟩ }
  have hex : ∀ A : S, ∃ e : F.edgeSet, ∀ x, x ∈ e.1 ↔ x ∈ A.1.1 := by
    rintro ⟨⟨A, hA2⟩, hA⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hA2
    exact ⟨⟨s(x, y), hxy, _, hA, rfl⟩, fun z ↦ by simp⟩
  have hex' : ∀ e : F.edgeSet, ∃ A : S, ∀ x, x ∈ e.1 ↔ x ∈ A.1.1 := by
    rintro ⟨e, he⟩
    induction e with
    | h x y =>
      obtain ⟨-, A, hA, h⟩ := he
      exact ⟨⟨A, hA⟩, fun z ↦ by simp [h]⟩
  choose φ hφ using hex
  choose ψ hψ using hex'
  let f : (kneser m 2).induce S →g disjointness F := ⟨φ, fun {A B} h v hv hv' ↦
    Finset.disjoint_left.1 h.2 ((hφ A v).1 hv) ((hφ B v).1 hv')⟩
  let g : disjointness F →g (kneser m 2).induce S := ⟨ψ, fun {A B} h ↦
    kneser_adj_of_disjoint two_pos <| Finset.disjoint_left.2 fun v hv hv' ↦
      h v ((hψ A v).2 hv) ((hψ B v).2 hv')⟩
  have h1 : (disjointness F).chromaticNumber = (m - 2 : ℕ) :=
    (chromaticNumber_mono_of_hom g).trans hS.le |>.antisymm
      (hS.symm.le.trans (chromaticNumber_mono_of_hom f))
  have h2 := (tfae_kneser_deletion (F := F) (by simpa using hm)).out 1 2
  rw [Fintype.card_fin] at h2
  exact (h2.1 h1).2.of_hom g (by rw [hS, h1])

/-- **The stable Kneser graph `SG(m, 2)` is persistent.** -/
theorem persistent_stableKneser_two (hm : 5 ≤ m) : Persistent (stableKneser m 2) := by
  let S : Set {A : Finset (Fin m) // A.card = 2} := {A | IsStable A.1}
  let f : stableKneser m 2 →g (kneser m 2).induce S := ⟨fun A ↦ ⟨⟨A.1, A.2.1⟩, A.2.2⟩, fun h ↦ h⟩
  let g : (kneser m 2).induce S →g stableKneser m 2 := ⟨fun A ↦ ⟨A.1.1, A.1.2, A.2⟩, fun h ↦ h⟩
  have h1 : ¬ (stableKneser m 2).Colorable (m - 3) :=
    not_colorable_stableKneser two_pos (by omega)
  have h2 : m - 2 = m - 3 + 1 := by omega
  have h3 : (stableKneser m 2).chromaticNumber = (m - 2 : ℕ) := by
    rw [h2]
    refine chromaticNumber_eq_succ_iff.2 ⟨?_, h1⟩
    rw [← h2]
    exact ((kneser_colorable (m := m) (k := 2) two_pos (by omega)).mono (by omega)).of_hom
      (toKneser m 2)
  have h4 : ((kneser m 2).induce S).chromaticNumber = (m - 2 : ℕ) :=
    h3 ▸ le_antisymm (chromaticNumber_mono_of_hom g) (chromaticNumber_mono_of_hom f)
  exact (persistent_induce_kneser hm S h4).of_hom g (by rw [h3, h4])

end HedetniemiCompatible
