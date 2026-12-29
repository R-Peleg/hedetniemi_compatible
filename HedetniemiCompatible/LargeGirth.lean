/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Expansion
import GraphCity.Extremal.SparseExpander
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Persistent graphs of large girth

* `exists_persistent_large_girth`: for all `n ≥ 2` and `g` there is a finite persistent graph with
  chromatic number `n` and no cycle of length at most `g`.
* `no_finite_basis`: so for `n ≥ 3` there is no finite set of `n`-chromatic graphs such that an
  `n`-chromatic graph is persistent iff one of them maps to it.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity

universe u

/-- There are persistent graphs of any chromatic number `n ≥ 2` and arbitrarily large girth. -/
theorem exists_persistent_large_girth {n : ℕ} (hn : 2 ≤ n) (g : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Persistent G ∧ G.chromaticNumber = n ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length := by
  obtain ⟨V, _, G, _, hcol, hg, h⟩ := SparseExpander.exists_sparse_expander.{u} hn g
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hE : Expanding G m := expanding_of_card (by omega) h
  have hχ : G.chromaticNumber = (m + 1 : ℕ) :=
    chromaticNumber_eq_succ_iff.2 ⟨hcol, hE.not_colorable (by omega)⟩
  exact ⟨V, inferInstance, G, hE.persistent (by omega) hχ, hχ, hg⟩

/-- **No finite basis.** Let `n ≥ 3`. For any finite family of finite `n`-chromatic graphs there is
a finite persistent `n`-chromatic graph to which no member of the family maps. -/
theorem no_finite_basis {n : ℕ} (hn : 3 ≤ n) {ι : Type*} [Finite ι] (B : ι → Type u)
    [∀ i, Finite (B i)] (K : ∀ i, SimpleGraph (B i)) (hK : ∀ i, (K i).chromaticNumber = n) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Persistent G ∧ G.chromaticNumber = n ∧
      ∀ i, IsEmpty (K i →g G) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨V, _, G, hG, hχ, hg⟩ := exists_persistent_large_girth.{u} (n := n) (by omega)
    (∑ i, Nat.card (B i))
  refine ⟨V, inferInstance, G, hG, hχ, fun i ↦ ⟨fun f ↦ ?_⟩⟩
  let s := Set.range f
  have hac : (G.induce s).IsAcyclic := by
    intro x p hp
    have h1 := hg _ (p.map (Embedding.induce s).toHom) (hp.map Subtype.val_injective)
    rw [Walk.length_map] at h1
    have h2 : p.length ≤ Fintype.card s := by
      have h3 := hp.support_nodup.length_le_card
      rwa [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at h3
    have h4 : Fintype.card s ≤ Nat.card (B i) := by
      rw [← Nat.card_eq_fintype_card]
      exact Finite.card_range_le f
    have h5 := Finset.single_le_sum (f := fun i ↦ Nat.card (B i)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    change Nat.card (B i) ≤ ∑ i, Nat.card (B i) at h5
    omega
  have h2 : (K i).Colorable 2 :=
    hac.colorable_two.of_hom (⟨fun v ↦ ⟨f v, v, rfl⟩, fun h ↦ f.map_adj h⟩ : K i →g G.induce s)
  have h3 := h2.chromaticNumber_le
  rw [hK i] at h3
  have : n ≤ 2 := by exact_mod_cast h3
  omega

end HedetniemiCompatible
