/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Sufficient
import GraphCity.Constructions.HajosSum
import GraphCity.Extremal.SparseExpander
import GraphCity.Products.Pinned

/-!
# Nonpersistent graphs with large cliques

Let `n` be the number of colours, so that the graphs below have chromatic number `n + 1`.

* `not_persistent_hajosSum`: let `F` and `R` be `(n + 1)`-critical, and let `F` be
  pinned-incompatible at `x`. Then each Hajós sum of `F` and `R` which identifies `x` with a vertex
  of `R` is nonpersistent.
* `exists_critical_pinnedIncompatible`: for all large `n` there is an `(n + 1)`-critical graph which
  is pinned-incompatible at some vertex.
* `exists_critical_not_persistent_containing`: for all large `n`, and each `(n + 1)`-critical `R`
  with an edge `ab`, some `(n + 1)`-critical nonpersistent graph contains `R` minus `ab`.
* `exists_critical_not_persistent_clique`: for all large `n` some `(n + 1)`-critical nonpersistent
  graph has clique number `n`.

So `ω(G) = χ(G) - 1` is not sufficient for persistence, even for critical graphs. In
`persistent_of_bipartite_compl` and its extensions one has to control the vertices outside the
cliques.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Exponential GraphCity.HajosSum GraphCity.Pinned

universe u

section

variable {V U : Type*} {F : SimpleGraph V} {R : SimpleGraph U} {x y : V} {a b : U} {n : ℕ}

theorem IsCritical.colorable_succ {G : SimpleGraph V} (h : IsCritical G n) :
    G.Colorable (n + 1) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => exact .of_isEmpty _
  | inr hV =>
    obtain ⟨v⟩ := hV
    obtain ⟨w, hvw⟩ := h.exists_adj v
    obtain ⟨c⟩ := h.delete hvw
    refine ⟨Coloring.mk (fun u ↦ if u = v then Fin.last n else (c u).castSucc) fun {s t} hst ↦ ?_⟩
    by_cases hs : s = v <;> by_cases ht : t = v <;> simp only [hs, ht, if_true, if_false]
    · exact absurd (hs.trans ht.symm) hst.ne
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · refine fun he ↦ c.valid ?_ (Fin.castSucc_injective _ he)
      rw [deleteEdges_adj]
      refine ⟨hst, fun h' ↦ ?_⟩
      rcases Sym2.eq_iff.1 h' with ⟨h, -⟩ | ⟨-, h⟩
      · exact hs h
      · exact ht h

theorem IsCritical.chromaticNumber {V : Type u} {G : SimpleGraph V} (h : IsCritical G n) :
    G.chromaticNumber = (n + 1 : ℕ) :=
  chromaticNumber_eq_succ_iff.2 ⟨colorable_succ h, h.not_colorable⟩

/-- Pinned incompatibility of `F` passes to Hajós sums at the pinned vertex. -/
theorem not_colorable_colorGraph_hajosSum (hF : ¬ F.Colorable n)
    (hpin : PinnedIncompatible n F x) (hR : ¬ R.Colorable n)
    (hR' : (R.deleteEdges {s(a, b)}).Colorable n) (hxy : F.Adj x y) (hab : R.Adj a b) :
    ¬ (colorGraph n (hajosSum F R x y a b)).Colorable n := by
  rintro ⟨Ψ⟩
  obtain ⟨φ⟩ := hR'
  have hφ : φ a = φ b := eq_of_not_colorable hR φ
  have := isEmpty_hom_iff.2 (not_colorable_hajosSum (x := x) (y := y) hF hR hab)
  let ext : (V → Fin n) → V ⊕ {u : U // u ≠ a} → Fin n := fun f ↦ Sum.elim f fun u ↦ φ u
  refine hpin (φ a) ⟨fun f ↦ Ψ (ext f), fun f g hf hg hfg ↦ Ψ.valid (adj_iff_coproper.2 ?_)⟩
  have hcross : ∀ {f g : V → Fin n}, f x = φ a → g x = φ a → Pinned.Coprop F f g → ∀ v u,
      (hajosSum F R x y a b).Adj (.inl v) (.inr u) → f v ≠ φ u := by
    rintro f g hf hg hfg v u (⟨rfl, hau, hub⟩ | ⟨rfl, hub⟩)
    · rw [hf]
      refine φ.valid ?_
      rw [deleteEdges_adj]
      refine ⟨hau, fun h ↦ ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hub h
      · exact hab.ne h
    · rw [hub, ← hφ, ← hg]
      exact hfg hxy.symm
  rintro (v | u) (v' | u') h
  · exact hfg h.1
  · exact hcross hf hg hfg v u' h
  · exact (hcross hg hf hfg.symm v' u h.symm).symm
  · change φ u ≠ φ u'
    refine φ.valid ?_
    rw [deleteEdges_adj]
    refine ⟨h, fun h' ↦ ?_⟩
    rcases Sym2.eq_iff.1 h' with ⟨h, -⟩ | ⟨-, h⟩
    · exact u.2 h
    · exact u'.2 h

end

variable {V U : Type u} {F : SimpleGraph V} {R : SimpleGraph U} {x y : V} {a b : U} {n : ℕ}

/-- **Hajós sums at a pinned vertex are nonpersistent.** -/
theorem not_persistent_hajosSum [Finite V] [Finite U] (hn : 2 ≤ n) (hF : IsCritical F n)
    (hpin : PinnedIncompatible n F x) (hR : IsCritical R n) (hxy : F.Adj x y) (hab : R.Adj a b) :
    ¬ Persistent (hajosSum F R x y a b) := fun h ↦
  not_colorable_colorGraph_hajosSum hF.not_colorable hpin hR.not_colorable (hR.delete hab) hxy hab
    ((persistent_iff_colorGraph
      (IsCritical.chromaticNumber (hF.hajosSum hn hR hxy hab))).1 h)

/-- A graph without cycles of length at most `5` has no closed walk of length `5`. -/
theorem noFive_of_girth {X : Type*} {F : SimpleGraph X}
    (h : ∀ (x : X) (p : F.Walk x x), p.IsCycle → 5 < p.length) : NoFive F := by
  have h3 : ∀ a b c, F.Adj a b → F.Adj b c → ¬ F.Adj c a := by
    intro a b c hab hbc hca
    have := h a (.cons hab (.cons hbc (.cons hca .nil))) (by
      simp [Walk.isCycle_def, hab.ne, hab.ne', hbc.ne, hca.ne, hca.ne'])
    simp at this
  intro a b c d e hab hbc hcd hde hea
  have h1 : a ≠ c := fun he ↦ h3 c d e hcd hde (he ▸ hea)
  have h2 : a ≠ d := fun he ↦ h3 a b c hab hbc (he ▸ hcd)
  have h4 : b ≠ d := fun he ↦ h3 d e a hde hea (he ▸ hab)
  have h5 : b ≠ e := fun he ↦ h3 b c d hbc hcd (he ▸ hde)
  have h6 : c ≠ e := fun he ↦ h3 a b c hab hbc (he ▸ hea)
  have := h a (.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil))))) (by
    simp [Walk.isCycle_def, hab.ne, hab.ne', hbc.ne, hcd.ne, hde.ne, hea.ne, hea.ne', h1, h1.symm,
      h2, h2.symm, h4, h5, h6])
  simp at this

/-- For all large `n` there is an `(n + 1)`-critical graph with at most `C n` vertices which is
pinned-incompatible at some vertex. Here `C` does not depend on `n`. -/
theorem exists_critical_pinnedIncompatible_card_le : ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∃ (V : Type u)
    (_ : Finite V) (G : SimpleGraph V) (x : V), IsCritical G n ∧ PinnedIncompatible n G x ∧
      Nat.card V ≤ C * n := by
  obtain ⟨X, _, F, hX, -, hg, hE⟩ :=
    SparseExpander.exists_sparse_expander.{u} (k := 6) (by norm_num) 5
  have hF := noFive_of_girth hg
  refine ⟨Fintype.card X, 10 * Fintype.card X + 40, fun n hn ↦ ?_⟩
  let q := n / 5 + 1
  have hχ : ¬ (blowup F q).Colorable n := by
    intro h
    have h1 := card_mul_le_of_colorable_blowup (a := (Fintype.card X - 1) / 5) (fun I hI ↦ by
      by_contra hlt
      obtain ⟨a, ha, b, hb, hab⟩ := hE I I (by omega) (by omega)
      exact hI a ha b hb hab) h
    have h2 : 0 < Fintype.card X := Fintype.card_pos
    have h3 : 5 * ((Fintype.card X - 1) / 5) + 1 ≤ Fintype.card X := by omega
    have h4 : n + 1 ≤ 5 * q := by omega
    have h5 := Nat.mul_le_mul_left (Fintype.card X) h4
    have h6 := Nat.mul_le_mul_left n h3
    nlinarith
  obtain ⟨s, G, hG, hsub⟩ := exists_isCritical (by omega) hχ
  have hs : Nonempty s := by
    by_contra hs
    rw [not_nonempty_iff] at hs
    exact hG.not_colorable (.of_isEmpty n)
  obtain ⟨x⟩ := hs
  refine ⟨s, inferInstance, G, x, hG, PinnedIncompatible.of_hom
    (G' := blowup F q) ⟨Subtype.val, fun h ↦ hsub _ _ h⟩
    (pinnedIncompatible_blowup hF (by omega) x.1), ?_⟩
  calc Nat.card s ≤ Nat.card (X × Fin q) := Finite.card_subtype_le _
    _ = Fintype.card X * q := by simp
    _ ≤ Fintype.card X * n := Nat.mul_le_mul_left _ (by omega)

/-- For all large `n` there is an `(n + 1)`-critical graph which is pinned-incompatible at some
vertex. -/
theorem exists_critical_pinnedIncompatible : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (V : Type u) (_ : Finite V)
    (G : SimpleGraph V) (x : V), IsCritical G n ∧ PinnedIncompatible n G x := by
  obtain ⟨_, n₀, h⟩ := exists_critical_pinnedIncompatible_card_le.{u}
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨V, hV, G, x, h1, h2, -⟩ := h n hn
  exact ⟨V, hV, G, x, h1, h2⟩

/-- For all large `n`: every `(n + 1)`-critical graph minus an edge is contained in an
`(n + 1)`-critical nonpersistent graph. -/
theorem exists_critical_not_persistent_containing : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (U : Type u) [Finite U]
    (R : SimpleGraph U) (a b : U), IsCritical R n → R.Adj a b →
      ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), IsCritical G n ∧ ¬ Persistent G ∧
        ∃ f : R.deleteEdges {s(a, b)} →g G, Function.Injective f := by
  classical
  obtain ⟨n₀, h⟩ := exists_critical_pinnedIncompatible.{u}
  refine ⟨max n₀ 2, fun n hn U _ R a b hR hab ↦ ?_⟩
  obtain ⟨V, _, F, x, hF, hpin⟩ := h n ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨y, hxy⟩ := hF.exists_adj x
  have hx : ∀ u : {u // u ≠ a}, (R.deleteEdges {s(a, b)}).Adj a u →
      (hajosSum F R x y a b).Adj (.inl x) (.inr u) := by
    intro u hu
    rw [deleteEdges_adj] at hu
    exact Or.inl ⟨rfl, hu.1, fun hub ↦ hu.2 (by rw [hub]; rfl)⟩
  refine ⟨V ⊕ {u : U // u ≠ a}, inferInstance, hajosSum F R x y a b, hF.hajosSum hn2 hR hxy hab,
    not_persistent_hajosSum hn2 hF hpin hR hxy hab,
    ⟨fun u ↦ if h : u = a then .inl x else .inr ⟨u, h⟩, fun {u v} huv ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · by_cases hu : u = a <;> by_cases hv : v = a <;> simp only [hu, hv, dite_true, dite_false]
    · exact absurd (hu.trans hv.symm) huv.ne
    · exact hx ⟨v, hv⟩ (hu ▸ huv)
    · exact (hx ⟨u, hu⟩ (hv ▸ huv.symm)).symm
    · rw [deleteEdges_adj] at huv
      exact huv.1
  · change (if h : u = a then _ else _) = (if h : v = a then _ else _) at huv
    by_cases hu : u = a <;> by_cases hv : v = a <;>
      simp only [hu, hv, dite_true, dite_false] at huv
    · exact hu.trans hv.symm
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · simpa using huv

/-- Complete graphs are critical. -/
theorem isCritical_top (hn : 0 < n) :
    IsCritical (⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))) n := by
  classical
  refine ⟨fun h ↦ ?_, fun v ↦ ?_, fun v w hvw ↦ ?_⟩
  · have := h.chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_ulift, Fintype.card_fin] at this
    have : n + 1 ≤ n := by exact_mod_cast this
    omega
  · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨w, hw.symm⟩
  · -- colour by the vertices other than `v`, giving `v` the colour of `w`
    have h1 : (Fintype.card {u : ULift.{u} (Fin (n + 1)) // u ≠ v}) = n := by
      rw [Fintype.card_subtype_compl]
      simp
    have hc : ((⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))).deleteEdges {s(v, w)}).Coloring
        {u : ULift.{u} (Fin (n + 1)) // u ≠ v} :=
      Coloring.mk (fun u ↦ if h : u = v then ⟨w, hvw.ne'⟩ else ⟨u, h⟩) fun {s t} hst ↦ by
        rw [deleteEdges_adj] at hst
        by_cases hs : s = v <;> by_cases ht : t = v <;> simp only [hs, ht, dite_true, dite_false]
        · exact absurd (hs.trans ht.symm) hst.1.ne
        · intro he
          have : w = t := congrArg Subtype.val he
          exact hst.2 (by rw [hs, this]; rfl)
        · intro he
          have : s = w := congrArg Subtype.val he
          exact hst.2 (by rw [ht, this]; exact Sym2.eq_swap)
        · intro he
          exact hst.1.ne (congrArg Subtype.val he)
    have := hc.colorable
    rwa [h1] at this

/-- For all large `n` there is an `(n + 1)`-critical nonpersistent graph with clique number `n`. -/
theorem exists_critical_not_persistent_clique : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (V : Type u) (_ : Finite V)
    (G : SimpleGraph V), IsCritical G n ∧ G.chromaticNumber = (n + 1 : ℕ) ∧ ¬ Persistent G ∧
      (∃ Q : Finset V, G.IsNClique n Q) ∧ ∀ Q : Finset V, ¬ G.IsNClique (n + 1) Q := by
  classical
  obtain ⟨n₀, h⟩ := exists_critical_not_persistent_containing.{u}
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 0 < n := (le_max_right _ _).trans hn
  let a : ULift.{u} (Fin (n + 1)) := ⟨0⟩
  let b : ULift.{u} (Fin (n + 1)) := ⟨Fin.last n⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun z : ULift.{u} (Fin (n + 1)) ↦ (z.down : ℕ)) h
    simp [a, b] at this
    omega
  obtain ⟨V, _, G, hG, hinc, f, hf⟩ := h n ((le_max_left _ _).trans hn) _ _ a b (isCritical_top hn1)
    hab
  refine ⟨V, inferInstance, G, hG, IsCritical.chromaticNumber hG, hinc,
    ⟨(Finset.univ.erase a).map ⟨f, hf⟩, ?_, ?_⟩, fun Q hQ ↦ hinc ?_⟩
  · intro s hs t ht hst
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_erase] at hs ht
    obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hs
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := ht
    refine f.map_adj ?_
    rw [deleteEdges_adj]
    refine ⟨fun h ↦ hst (by rw [h]), fun h ↦ ?_⟩
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hs h
    · exact ht h
  · simp
  · refine persistent_of_isClique hQ.isClique ?_
    rw [IsCritical.chromaticNumber hG, hQ.card_eq]

end HedetniemiCompatible
