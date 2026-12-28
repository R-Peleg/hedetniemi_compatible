/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Incompatible
import HedetniemiCompatible.Rigidity

/-!
# Which Hajós sums are compatible?

Let `F` and `R` be graphs of chromatic number `n + 1`, let `xy` and `ab` be edges, and let `S` be
the Hajós sum in which `x` and `a` are identified. We assume that `R` is compatible and that `a` and
`b` are *frozen* in `R - ab` (see `Rigidity.lean`). This holds for `R = K_{n + 1}`.

* `compatible_hajosSum_of_frozen`: if `F` is compatible, then so is `S`.
* `compatible_hajosSum_iff`: more precisely, `S` is compatible iff `F` is not pinned-incompatible at
  `x`.
* `compatible_hajosSum_top_iff`: the case `R = K_{n + 1}`.
* `pinnedIncompatible_iff_of_frozen`: at a frozen vertex, for instance in an `n`-clique, pinned
  incompatibility is the same as incompatibility.
* `exists_pinned_iff_exists_clique`: for `n ≥ 2`, there is an `(n + 1)`-critical graph which is
  pinned-incompatible at some vertex iff there is an incompatible `(n + 1)`-critical graph with a
  clique of size `n`.

N. W. Sauer and X. Zhu, *An approach to Hedetniemi's conjecture*, J. Graph Theory 16 (1992) 423–436,
prove that graphs built from copies of `K_n` by Hajós sums and similar operations are compatible. We
did not find the statements for general `F` in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.HajosSum
  GraphCity.Pinned

universe u

variable {V U : Type u} {F : SimpleGraph V} {R : SimpleGraph U} {x y : V} {a b : U} {n : ℕ}

/-- If `F` is not pinned-incompatible at `x`, then a graph `H` is `n`-colourable as soon as `F × H`
has a proper `n`-colouring which is constant over `x`. -/
theorem colorable_of_not_pinned (h : ¬ PinnedIncompatible n F x) {W : Type u} {H : SimpleGraph W}
    {φ : V → W → Fin n} (hφ : IsProper F H φ) {β : Fin n} (hx : ∀ w, φ x w = β) :
    H.Colorable n := by
  classical
  simp only [PinnedIncompatible, not_forall, not_not] at h
  obtain ⟨α, Ψ, hΨ⟩ := h
  refine ⟨Coloring.mk (fun w ↦ Ψ fun v ↦ Equiv.swap α β (φ v w)) fun {w w'} hw ↦ ?_⟩
  refine hΨ (by rw [hx, Equiv.swap_apply_right]) (by rw [hx, Equiv.swap_apply_right]) ?_
  intro u v huv he
  exact hφ huv hw ((Equiv.swap α β).injective he)

/-- At a frozen vertex, pinned incompatibility is the same as incompatibility. -/
theorem pinnedIncompatible_iff_of_frozen [Finite V] (hn : 0 < n)
    (hF : F.chromaticNumber = (n + 1 : ℕ)) (hx : Frozen F n {x}) :
    PinnedIncompatible n F x ↔ ¬ Compatible F := by
  constructor
  · intro hpin hc
    have : NeZero n := ⟨hn.ne'⟩
    exact hpin.not_colorable (chromaticNumber_eq_succ_iff.1 hF).2
      ((compatible_iff_colorGraph hF).1 hc)
  · intro hc
    by_contra hpin
    refine hc ((compatible_iff_colorable hF).2 fun W _ H hFH ↦ ?_)
    by_contra hH
    rw [colorable_iff_forall_connectedComponent] at hH
    push Not at hH
    obtain ⟨D, hD⟩ := hH
    obtain ⟨φ₀, hφ₀⟩ := Categorical.colorable_iff.1 hFH
    let φ : V → D → Fin n := fun v w ↦ φ₀ v w.1
    have h3 : IsProper F D.toSimpleGraph φ := fun _ _ hx _ _ hw ↦ hφ₀ hx hw
    have h1 := hx D.toSimpleGraph φ D.connected_toSimpleGraph.preconnected hD h3 x rfl
    obtain ⟨w₀⟩ := D.connected_toSimpleGraph.nonempty
    exact hD (colorable_of_not_pinned hpin h3 fun w ↦ h1 w w₀)

/-- The Hajós sum of two `(n + 1)`-colourable graphs is `(n + 1)`-colourable, if `n ≥ 2`. -/
theorem colorable_hajosSum (hn : 2 ≤ n) (hF : F.Colorable (n + 1)) (hR : R.Colorable (n + 1))
    (hab : R.Adj a b) : (hajosSum F R x y a b).Colorable (n + 1) := by
  classical
  obtain ⟨f⟩ := hF
  obtain ⟨g⟩ := hR
  -- choose the colour of `b` different from those of `x` and `y`
  obtain ⟨β, hβ⟩ : ∃ β, β ∉ ({f x, f y} : Finset (Fin (n + 1))) := by
    by_contra hne
    push Not at hne
    have h1 := Finset.card_le_card (fun β _ ↦ hne β : Finset.univ ⊆ ({f x, f y} : Finset _))
    have h2 := Finset.card_le_two (a := f x) (b := f y)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hβ
  let σ := Equiv.swap (g a) (f x)
  have h1 : σ (g a) = f x := Equiv.swap_apply_left _ _
  have h2 : σ (g b) ≠ f x := fun h ↦ g.valid hab (σ.injective (h1.trans h.symm))
  let τ := σ.trans (Equiv.swap (σ (g b)) β)
  have h3 : τ (g a) = f x := by
    change Equiv.swap (σ (g b)) β (σ (g a)) = f x
    rw [h1, Equiv.swap_apply_of_ne_of_ne h2.symm (Ne.symm hβ.1)]
  have h4 : τ (g b) = β := Equiv.swap_apply_left _ _
  refine colorable_of_gluing le_rfl f (fun u ↦ τ (g u)) h3.symm ?_ ?_ ?_ ?_
  · exact fun v v' h ↦ f.valid h.1
  · exact fun u u' h he ↦ g.valid h (τ.injective he)
  · rintro u (⟨-, h, -⟩ | ⟨-, h⟩) hub he
    · exact g.valid h (τ.injective he)
    · exact hub h
  · intro u _ _ he
    exact hβ.2 (h4.symm.trans he.symm)

/-- **Compatible Hajós sums.** Let `F`, `R` have chromatic number `n + 1`, let `R` be compatible,
and let `a`, `b` be frozen in `R - ab`. If `F` is not pinned-incompatible at `x`, the Hajós sum of
`F` and `R` which identifies `x` and `a` is compatible. The graph `F` need not be compatible. -/
theorem compatible_hajosSum_of_not_pinned (hn : 2 ≤ n) (hF : F.chromaticNumber = (n + 1 : ℕ))
    (hR : R.chromaticNumber = (n + 1 : ℕ)) (hRc : Compatible R) (hab : R.Adj a b)
    (hfr : Frozen (R.deleteEdges {s(a, b)}) n {a, b}) (hpin : ¬ PinnedIncompatible n F x) :
    Compatible (hajosSum F R x y a b) := by
  classical
  obtain ⟨hF1, hF0⟩ := chromaticNumber_eq_succ_iff.1 hF
  obtain ⟨hR1, hR0⟩ := chromaticNumber_eq_succ_iff.1 hR
  have hS : (hajosSum F R x y a b).chromaticNumber = (n + 1 : ℕ) := chromaticNumber_eq_succ_iff.2
    ⟨colorable_hajosSum hn hF1 hR1 hab, not_colorable_hajosSum hF0 hR0 hab⟩
  refine (compatible_iff_colorable hS).2 fun W _ H hSH ↦ ?_
  by_contra hH
  rw [colorable_iff_forall_connectedComponent] at hH
  push Not at hH
  obtain ⟨D, hD⟩ := hH
  obtain ⟨φ₀, hφ₀⟩ := Categorical.colorable_iff.1 hSH
  let φ : V ⊕ {u : U // u ≠ a} → D → Fin n := fun v w ↦ φ₀ v w.1
  have hφ : IsProper (hajosSum F R x y a b) D.toSimpleGraph φ := fun _ _ hx _ _ hw ↦ hφ₀ hx hw
  -- the restriction to `R`
  let ρ : U → D → Fin n := fun u ↦ if h : u = a then φ (.inl x) else φ (.inr ⟨u, h⟩)
  have hρa : ρ a = φ (.inl x) := dif_pos rfl
  have hρ : ∀ u : {u : U // u ≠ a}, ρ u = φ (.inr u) := fun u ↦ dif_neg u.2
  have hx : ∀ u : {u : U // u ≠ a}, (R.deleteEdges {s(a, b)}).Adj a u →
      (hajosSum F R x y a b).Adj (.inl x) (.inr u) := by
    intro u hu
    rw [deleteEdges_adj] at hu
    exact Or.inl ⟨rfl, hu.1, fun hub ↦ hu.2 (by rw [hub]; rfl)⟩
  have hρp : IsProper (R.deleteEdges {s(a, b)}) D.toSimpleGraph ρ := by
    intro u v huv w w' hw
    by_cases hu : u = a <;> by_cases hv : v = a
    · exact absurd (hu.trans hv.symm) huv.ne
    · subst hu
      rw [hρa, hρ ⟨v, hv⟩]
      exact hφ (hx ⟨v, hv⟩ huv) hw
    · subst hv
      rw [hρa, hρ ⟨u, hu⟩]
      exact hφ (hx ⟨u, hu⟩ huv.symm).symm hw
    · rw [hρ ⟨u, hu⟩, hρ ⟨v, hv⟩]
      rw [deleteEdges_adj] at huv
      exact hφ (v := .inr ⟨u, hu⟩) (v' := .inr ⟨v, hv⟩) huv.1 hw
  have hconst := hfr D.toSimpleGraph ρ D.connected_toSimpleGraph.preconnected hD hρp
  obtain ⟨w₀⟩ := D.connected_toSimpleGraph.nonempty
  have ha : ∀ w, ρ a w = ρ a w₀ := fun w ↦ hconst a (Or.inl rfl) w w₀
  have hb : ∀ w, ρ b w = ρ b w₀ := fun w ↦ hconst b (Or.inr rfl) w w₀
  by_cases hαβ : ρ a w₀ = ρ b w₀
  · -- then `F × D` is properly coloured
    refine hD (colorable_of_not_pinned hpin (φ := fun v ↦ φ (.inl v)) ?_
      fun w ↦ (congrFun hρa w).symm.trans (ha w))
    have hxy : ∀ {w w'}, D.toSimpleGraph.Adj w w' → φ (.inl x) w ≠ φ (.inl y) w' := by
      intro w w' hw
      have h1 : (hajosSum F R x y a b).Adj (.inl y) (.inr ⟨b, hab.ne'⟩) := Or.inr ⟨rfl, rfl⟩
      have h2 := hφ h1 hw.symm
      rw [← hρ ⟨b, hab.ne'⟩, hb, ← hαβ, ← ha w, hρa] at h2
      exact h2.symm
    intro v v' hvv' w w' hw
    by_cases he : s(v, v') = s(x, y)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy hw
      · exact (hxy hw.symm).symm
    · exact hφ (v := .inl v) (v' := .inl v') ⟨hvv', he⟩ hw
  · -- then `R × D` is properly coloured
    refine hD ((compatible_iff_colorable hR).1 hRc D D.toSimpleGraph
      (Categorical.colorable_iff.2 ⟨ρ, fun u v huv w w' hw ↦ ?_⟩))
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ha, hb]
        exact hαβ
      · rw [ha, hb]
        exact Ne.symm hαβ
    · refine hρp ?_ hw
      rw [deleteEdges_adj]
      exact ⟨huv, he⟩

/-- If `F` is compatible, then so are its Hajós sums with a compatible graph `R` of the same
chromatic number, provided `a` and `b` are frozen in `R - ab`. -/
theorem compatible_hajosSum_of_frozen [Finite V] (hn : 2 ≤ n)
    (hF : F.chromaticNumber = (n + 1 : ℕ)) (hFc : Compatible F)
    (hR : R.chromaticNumber = (n + 1 : ℕ)) (hRc : Compatible R) (hab : R.Adj a b)
    (hfr : Frozen (R.deleteEdges {s(a, b)}) n {a, b}) : Compatible (hajosSum F R x y a b) := by
  refine compatible_hajosSum_of_not_pinned hn hF hR hRc hab hfr fun hpin ↦ ?_
  have : NeZero n := ⟨by omega⟩
  exact hpin.not_colorable (chromaticNumber_eq_succ_iff.1 hF).2
    ((compatible_iff_colorGraph hF).1 hFc)

/-- **Pinned incompatibility decides Hajós sums.** Let `F`, `R` have chromatic number `n + 1 ≥ 3`,
let `R` be compatible and `R - ab` be `n`-colourable, and let `a`, `b` be frozen in `R - ab`. The
Hajós sum of `F` and `R` which identifies `x` and `a` is compatible iff `F` is not
pinned-incompatible at `x`. -/
theorem compatible_hajosSum_iff [Finite V] [Finite U] (hn : 2 ≤ n)
    (hF : F.chromaticNumber = (n + 1 : ℕ)) (hR : R.chromaticNumber = (n + 1 : ℕ))
    (hRc : Compatible R) (hxy : F.Adj x y) (hab : R.Adj a b)
    (hR' : (R.deleteEdges {s(a, b)}).Colorable n)
    (hfr : Frozen (R.deleteEdges {s(a, b)}) n {a, b}) :
    Compatible (hajosSum F R x y a b) ↔ ¬ PinnedIncompatible n F x := by
  refine ⟨fun h hpin ↦ ?_, compatible_hajosSum_of_not_pinned hn hF hR hRc hab hfr⟩
  obtain ⟨hF1, hF0⟩ := chromaticNumber_eq_succ_iff.1 hF
  obtain ⟨hR1, hR0⟩ := chromaticNumber_eq_succ_iff.1 hR
  exact not_colorable_colorGraph_hajosSum hF0 hpin hR0 hR' hxy hab
    ((compatible_iff_colorGraph (chromaticNumber_eq_succ_iff.2
      ⟨colorable_hajosSum hn hF1 hR1 hab, not_colorable_hajosSum hF0 hR0 hab⟩)).1 h)

/-- In a complete graph on `n + 1` vertices minus an edge `ab`, the vertices `a` and `b` lie in
`n`-cliques, so they are frozen. -/
theorem frozen_top_deleteEdges {a b : ULift.{u} (Fin (n + 1))} (hab : a ≠ b) :
    Frozen ((⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))).deleteEdges {s(a, b)}) n {a, b} := by
  classical
  have key : ∀ c d : ULift.{u} (Fin (n + 1)), c ≠ d → s(c, d) = s(a, b) →
      c ∈ cliqueVertices ((⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))).deleteEdges {s(a, b)}) n := by
    intro c d hcd he
    refine ⟨Finset.univ.erase d, ⟨fun s hs t ht hst ↦ ?_, ?_⟩, by simp [hcd]⟩
    · rw [deleteEdges_adj]
      refine ⟨hst, fun h ↦ ?_⟩
      have h : s(s, t) = s(a, b) := h
      have hs : s ≠ d := by simpa using hs
      have ht : t ≠ d := by simpa using ht
      rcases Sym2.eq_iff.1 (h.trans he.symm) with ⟨-, h⟩ | ⟨h, -⟩
      · exact ht h
      · exact hs h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_ulift,
        Fintype.card_fin, Nat.add_sub_cancel]
  refine frozen_cliqueVertices.mono ?_
  rintro c (rfl | rfl)
  · exact key _ _ hab rfl
  · exact key _ _ hab.symm Sym2.eq_swap

/-- The Hajós sum of `F` with the complete graph `K_{n + 1}` at `x` is compatible iff `F` is not
pinned-incompatible at `x`. -/
theorem compatible_hajosSum_top_iff [Finite V] (hn : 2 ≤ n) (hF : F.chromaticNumber = (n + 1 : ℕ))
    (hxy : F.Adj x y) {a b : ULift.{u} (Fin (n + 1))} (hab : a ≠ b) :
    Compatible (hajosSum F (⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))) x y a b) ↔
      ¬ PinnedIncompatible n F x := by
  classical
  have hcr : IsCritical (⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))) n :=
    isCritical_top (by omega)
  have hχ := IsCritical.chromaticNumber hcr
  refine compatible_hajosSum_iff hn hF hχ ?_ hxy hab (hcr.delete hab) (frozen_top_deleteEdges hab)
  refine compatible_of_isClique (Q := Finset.univ) (fun s _ t _ hst ↦ hst) ?_
  rw [hχ, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]

/-- **Two forms of a conjecture.** For `n ≥ 2` there is an `(n + 1)`-critical graph which is
pinned-incompatible at some vertex iff there is an incompatible `(n + 1)`-critical graph containing
a clique of size `n`. -/
theorem exists_pinned_iff_exists_clique (hn : 2 ≤ n) :
    (∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V) (x : V),
      IsCritical G n ∧ PinnedIncompatible n G x) ↔
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
      IsCritical G n ∧ ¬ Compatible G ∧ ∃ Q : Finset V, G.IsNClique n Q := by
  classical
  constructor
  · rintro ⟨V, _, F, x, hF, hpin⟩
    obtain ⟨y, hxy⟩ := hF.exists_adj x
    have hcr : IsCritical (⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))) n :=
      isCritical_top (by omega)
    let a : ULift.{u} (Fin (n + 1)) := ⟨0⟩
    let b : ULift.{u} (Fin (n + 1)) := ⟨Fin.last n⟩
    have hab : a ≠ b := by
      intro h
      have := congrArg (fun z : ULift.{u} (Fin (n + 1)) ↦ (z.down : ℕ)) h
      simp [a, b] at this
      omega
    refine ⟨_, inferInstance, hajosSum F ⊤ x y a b, hF.hajosSum hn hcr hxy hab,
      not_compatible_hajosSum hn hF hpin hcr hxy hab,
      Finset.univ.map Function.Embedding.inr, fun s hs t ht hst ↦ ?_, ?_⟩
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hs ht
      obtain ⟨s, rfl⟩ := hs
      obtain ⟨t, rfl⟩ := ht
      exact fun h : s.1 = t.1 ↦ hst (congrArg _ (Subtype.ext h))
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_ulift,
        Fintype.card_fin, Fintype.card_subtype_eq, Nat.add_sub_cancel]
  · rintro ⟨V, _, G, hG, hc, Q, hQ⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hQ.card_eq]; omega : 0 < Q.card)
    refine ⟨V, inferInstance, G, x, hG,
      (pinnedIncompatible_iff_of_frozen (by omega) (IsCritical.chromaticNumber hG) ?_).2 hc⟩
    exact frozen_cliqueVertices.mono (Set.singleton_subset_iff.2 ⟨Q, hQ, hx⟩)

end HedetniemiCompatible
