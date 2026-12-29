/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.ExpansionMeasures
import HedetniemiCompatible.ExplicitNonpersistent
import HedetniemiCompatible.Obstructions
import GraphCity.Coloring.Bridge

/-!
# Persistent graphs without persistent critical subgraphs

If a subgraph of `G` with the same chromatic number is persistent, then `G` is persistent. The
converse is false in a strong sense.

* `persistent_sum_partner`: let `A` be nonpersistent with `χ(A) = n + 1`, and let `B` be the product
  of `K_n ^ A` and `K_{n + 1}`. Then `B` is nonpersistent and `χ(B) = n + 1`, but the disjoint union
  of `A` and `B` is persistent.
* `exists_connected_persistent_critical`: for all `n ≥ 5` there is a finite connected persistent
  graph with chromatic number `n` such that all its `n`-critical subgraphs are nonpersistent.

So persistence need not come from a critical subgraph. The construction is from Section 1 of the
notes https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`, which were
written by a language model. A human-readable proof is in `docs/theorems.md`, Section 27.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.HajosSum

universe u

variable {V : Type u} [Finite V] {A : SimpleGraph V} {n : ℕ}

/-- The graph `K_n ^ A × K_{n + 1}`. It is the largest partner of `A` which refutes persistence
and is `(n + 1)`-colourable. -/
def partner (A : SimpleGraph V) (n : ℕ) : SimpleGraph ((V → Fin n) × Fin (n + 1)) :=
  product (colorGraph n A) (completeGraph (Fin (n + 1)))

omit [Finite V] in
theorem product_partner_colorable (A : SimpleGraph V) (n : ℕ) :
    (product A (partner A n)).Colorable n :=
  (product_colorGraph_colorable n A).of_hom (Categorical.map Hom.id (fst _ _))

/-- If `H × K_{n + 1}` is `n`-colourable, so is `H`: take a colour which is repeated over a vertex.
-/
theorem colorable_of_product_complete {W : Type*} {H : SimpleGraph W}
    (h : (product H (completeGraph (Fin (n + 1)))).Colorable n) : H.Colorable n := by
  obtain ⟨φ, hφ⟩ := Categorical.colorable_iff.1 h
  have key : ∀ w, ∃ i j, i ≠ j ∧ φ w i = φ w j := fun w ↦
    Fintype.exists_ne_map_eq_of_card_lt (φ w) (by simp)
  choose i j hij he using key
  refine ⟨Coloring.mk (fun w ↦ φ w (i w)) fun {w w'} hw h1 ↦ ?_⟩
  by_cases h2 : i w = i w'
  · exact hφ hw (w := j w) (w' := i w') (fun h3 ↦ hij w (h2.trans h3.symm)) ((he w).symm.trans h1)
  · exact hφ hw (w := i w) (w' := i w') h2 h1

theorem chromaticNumber_partner (hA : A.chromaticNumber = (n + 1 : ℕ)) (h : ¬ Persistent A) :
    (partner A n).chromaticNumber = (n + 1 : ℕ) := by
  refine chromaticNumber_eq_succ_iff.2 ⟨colorable_of_right ⟨Hom.id⟩, fun hB ↦ ?_⟩
  exact h ((persistent_iff_colorGraph hA).2 (colorable_of_product_complete hB))

/-- The partner is itself nonpersistent. -/
theorem not_persistent_partner (hA : A.chromaticNumber = (n + 1 : ℕ)) (h : ¬ Persistent A) :
    ¬ Persistent (partner A n) := fun hB ↦
  (chromaticNumber_eq_succ_iff.1 hA).2 ((persistent_iff_colorable (chromaticNumber_partner hA h)).1
    hB V A ((product_partner_colorable A n).of_hom (comm _ _).toHom))

/-- **Two nonpersistent graphs with a persistent union.** -/
theorem persistent_sum_partner (hA : A.chromaticNumber = (n + 1 : ℕ)) (h : ¬ Persistent A) :
    (A ⊕g partner A n).chromaticNumber = (n + 1 : ℕ) ∧ Persistent (A ⊕g partner A n) := by
  have hχ : (A ⊕g partner A n).chromaticNumber = (n + 1 : ℕ) := by
    rw [chromaticNumber_sum, hA, chromaticNumber_partner hA h, max_self]
  refine ⟨hχ, (persistent_iff_colorable hχ).2 fun W _ H hH ↦ ?_⟩
  by_contra hHn
  have := Fintype.ofFinite W
  obtain ⟨s, hs⟩ := Join.exists_induce_chromaticNumber_eq
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, H.colorable_of_fintype⟩) hHn
  obtain ⟨⟨c⟩, hs⟩ := chromaticNumber_eq_succ_iff.1 hs
  let ι : H.induce s →g H := (Embedding.induce s).toHom
  -- the partner `H[s]` maps to `K_n ^ A` and to `K_{n + 1}`
  obtain ⟨ψ⟩ := (product_colorable_iff (chromaticNumber_eq_succ_iff.1 hA).2).1
    (hH.of_hom (Categorical.map (Embedding.sumInl (H := partner A n)).toHom ι))
  exact hs (hH.of_hom (lift ((Embedding.sumInr (G := A)).toHom.comp (lift ψ c)) ι))

omit [Finite V] in
/-- A homomorphism from a connected graph to a disjoint union goes to one of the parts. -/
theorem nonempty_hom_of_sum {U W : Type*} {F : SimpleGraph U} {B : SimpleGraph W}
    (hF : F.Connected) (f : F →g A ⊕g B) : Nonempty (F →g A) ∨ Nonempty (F →g B) := by
  obtain ⟨x₀⟩ := hF.nonempty
  rcases hx₀ : f x₀ with a | b
  · left
    have h1 : ∀ x, ∃ a, f x = .inl a := by
      intro x
      rcases hx : f x with a' | b
      · exact ⟨a', rfl⟩
      · have := (hF.preconnected x₀ x).map f
        rw [hx₀, hx] at this
        exact absurd this (not_reachable_sum_inl_inr _ _)
    choose g hg using h1
    exact ⟨⟨g, fun {x y} hxy ↦ by simpa [hg] using f.map_adj hxy⟩⟩
  · right
    have h1 : ∀ x, ∃ b, f x = .inr b := by
      intro x
      rcases hx : f x with a | b'
      · have := (hF.preconnected x₀ x).map f
        rw [hx₀, hx] at this
        exact absurd this.symm (not_reachable_sum_inl_inr _ _)
      · exact ⟨b', rfl⟩
    choose g hg using h1
    exact ⟨⟨g, fun {x y} hxy ↦ by simpa [hg] using f.map_adj hxy⟩⟩

/-- **Persistent graphs without persistent critical subgraphs.** From any finite nonpersistent graph
with chromatic number `n + 1` we get a finite connected persistent graph with chromatic number
`n + 1` all of whose `(n + 1)`-critical subgraphs are nonpersistent. -/
theorem exists_connected_persistent_of_not_persistent (hA : A.chromaticNumber = (n + 1 : ℕ))
    (h : ¬ Persistent A) : ∃ (V' : Type u) (_ : Finite V') (G : SimpleGraph V'), G.Connected ∧
      Persistent G ∧ G.chromaticNumber = (n + 1 : ℕ) ∧
        ∀ (U : Type u) [Finite U] (F : SimpleGraph U), IsCritical F n →
          ∀ f : F →g G, Function.Injective f → ¬ Persistent F := by
  classical
  obtain ⟨hχ, hc⟩ := persistent_sum_partner hA h
  have hn : 4 ≤ n := by
    have := five_le_chromaticNumber_of_not_persistent h
    rw [hA] at this
    have : 5 ≤ n + 1 := by exact_mod_cast this
    omega
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact h persistent_of_isEmpty
  obtain ⟨G, hle, hG, hb⟩ := exists_connected_forall_isBridge (A ⊕g partner A n)
  let ι : A ⊕g partner A n →g G := Hom.ofLE hle
  have hGχ : G.chromaticNumber = (n + 1 : ℕ) := by
    obtain ⟨h1, h2⟩ := chromaticNumber_eq_succ_iff.1 hχ
    exact chromaticNumber_eq_succ_iff.2
      ⟨colorable_of_forall_isBridge (by omega) hle hb h1, fun h3 ↦ h2 (h3.of_hom ι)⟩
  refine ⟨_, inferInstance, G, hG, hc.of_hom ι (hGχ.trans hχ.symm).le, hGχ,
    fun U _ F hF f hf hFc ↦ ?_⟩
  -- the edges of a critical subgraph are not bridges
  have hedge : ∀ {x y}, F.Adj x y → (A ⊕g partner A n).Adj (f x) (f y) := by
    intro x y hxy
    by_contra hno
    refine not_isBridge_of_deleteEdges_colorable (by omega) hF.not_colorable (hF.delete hxy) ?_
    rw [isBridge_iff]
    have h1 := isBridge_iff.1 (hb (f.map_adj hxy) hno)
    refine fun h2 ↦ h1 (h2.map (⟨f, fun {a b} hab ↦ ?_⟩ :
      F.deleteEdges {s(x, y)} →g G.deleteEdges {s(f x, f y)}))
    obtain ⟨h3, h4⟩ := deleteEdges_adj.1 hab
    refine deleteEdges_adj.2 ⟨f.map_adj h3, fun h5 ↦ h4 ?_⟩
    exact Sym2.map.injective hf (by simpa using h5)
  have hFχ : F.chromaticNumber = (n + 1 : ℕ) := chromaticNumber_eq_succ_iff.2
    ⟨(chromaticNumber_eq_succ_iff.1 hGχ).1.of_hom f, hF.not_colorable⟩
  rcases nonempty_hom_of_sum (connected_of_isCritical hF) ⟨f, hedge⟩ with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · exact h (hFc.of_hom g (hA.trans hFχ.symm).le)
  · exact not_persistent_partner hA h
      (hFc.of_hom g ((chromaticNumber_partner hA h).trans hFχ.symm).le)

/-- For all `n ≥ 5` there is a finite connected persistent graph with chromatic number `n` such that
all its `n`-critical subgraphs are nonpersistent. -/
theorem exists_connected_persistent_critical {n : ℕ} (hn : 4 ≤ n) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ Persistent G ∧
      G.chromaticNumber = (n + 1 : ℕ) ∧ ∀ (U : Type) [Finite U] (F : SimpleGraph U),
        IsCritical F n → ∀ f : F →g G, Function.Injective f → ¬ Persistent F := by
  obtain ⟨V, _, A, hA, h, -⟩ := exists_not_persistent_isWide (ℓ := 1) (n := n + 1) (by omega) rfl
  exact exists_connected_persistent_of_not_persistent hA h

end HedetniemiCompatible
