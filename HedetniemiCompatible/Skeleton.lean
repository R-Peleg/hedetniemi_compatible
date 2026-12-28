/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Recursive
import GraphCity.Products.ListRigidity

/-!
# Components of low degree and the skeleton theorem

Let `χ(G) = n + 1`.

* `compatible_of_frozen_components`: let `T` be frozen for `n`. If each component of `G - T` either
  satisfies the condition of the recursive theorem, or only has vertices of degree at most `n` in
  `G`, then `G` is compatible.
* `compatible_of_skeleton` (**skeleton theorem**): the case where `T` is a *skeleton* and the
  components are bipartite or of low degree. A skeleton is obtained from the set of vertices in
  `n`-cliques by repeatedly adding vertices whose neighbours in the set show at least `n - 1`
  colours in every `n`-colouring.
* `compatible_of_degree`: if every vertex of degree at least `χ(G)` lies in an `n`-clique, then `G`
  is compatible.

The low degree case uses the theorem of Borodin and Erdős–Rubin–Taylor on list colourings with lists
as large as the degrees; see `GraphCity.Products.ListRigidity`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.ListColoring

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ} {T : Set V}

open Classical in
/-- The vertex set of a component of `G - T`, as a finite set of vertices of `G`. -/
noncomputable def componentFinset (C : (G.induce Tᶜ).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun x ↦ ∃ hx : x ∈ Tᶜ, (⟨x, hx⟩ : (Tᶜ : Set V)) ∈ C.supp

theorem mem_componentFinset {C : (G.induce Tᶜ).ConnectedComponent} {x : V} :
    x ∈ componentFinset C ↔ ∃ hx : x ∈ Tᶜ, (⟨x, hx⟩ : (Tᶜ : Set V)) ∈ C.supp := by
  simp [componentFinset]

/-- Components are connected in the sense of `ListColoring.Conn`. -/
theorem conn_componentFinset (C : (G.induce Tᶜ).ConnectedComponent) :
    Conn G (componentFinset C) := by
  constructor
  · obtain ⟨x, hx⟩ := C.nonempty_supp
    exact ⟨x, mem_componentFinset.2 ⟨x.2, hx⟩⟩
  · intro A hA ⟨a, ha⟩ hne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ componentFinset C, b ∉ A := by
      by_contra hno
      push Not at hno
      exact hne (hA.antisymm hno)
    obtain ⟨ha', haC⟩ := mem_componentFinset.1 (hA ha)
    obtain ⟨hb', hbC⟩ := mem_componentFinset.1 hb
    obtain ⟨p⟩ : (G.induce Tᶜ).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ :=
      ConnectedComponent.exact (haC.trans hbC.symm)
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart {x | x.1 ∈ A} ha hbA
    obtain ⟨hf, hfC⟩ := mem_componentFinset.1 (hA hd1)
    refine ⟨d.fst, hd1, d.snd, mem_componentFinset.2 ⟨d.snd.2, ?_⟩, hd2, d.adj⟩
    exact (ConnectedComponent.sound d.adj.symm.reachable).trans hfC

/-- Colouring a component of low degree, avoiding the colours of its neighbours in `T`. -/
theorem exists_coloring_of_low_degree (C : (G.induce Tᶜ).ConnectedComponent) [DecidableRel G.Adj]
    (hC : ∀ x ∈ componentFinset C, G.degree x ≤ n) {W : Type u} {H : SimpleGraph W}
    {φ : V → W → Fin n} (h1 : H.Preconnected) (h2 : ¬ H.Colorable n) (h3 : IsProper G H φ)
    (hTc : ∀ x ∈ T, ∀ w w', φ x w = φ x w') (w₀ : W) :
    ∃ c : V → Fin n, (∀ x ∈ componentFinset C, ∀ y ∈ componentFinset C, G.Adj x y → c x ≠ c y) ∧
      ∀ x ∈ componentFinset C, ∀ q ∈ T, G.Adj x q → c x ≠ φ q w₀ := by
  classical
  let S := componentFinset C
  let NT : V → Finset V := fun x ↦ (G.neighborFinset x).filter (· ∈ T)
  let L : V → Finset (Fin n) := fun x ↦ ((NT x).image (φ · w₀))ᶜ
  have hLmem : ∀ {x : V} {a : Fin n}, a ∈ L x ↔ ∀ q ∈ T, G.Adj x q → φ q w₀ ≠ a := by
    intro x a
    simp only [L, NT, Finset.mem_compl, Finset.mem_image, Finset.mem_filter, mem_neighborFinset,
      not_exists, not_and]
    exact ⟨fun h q hq hx ↦ h q ⟨hx, hq⟩, fun h q hq ↦ h q hq.2 hq.1⟩
  have hdeg : ∀ x ∈ S, (nb G S x).card ≤ (L x).card := by
    intro x hx
    have hd : Disjoint (nb G S x) (NT x) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨hyT, -⟩ := mem_componentFinset.1 (mem_nb.1 hy).1
      exact hyT (Finset.mem_filter.1 hy').2
    have hsub : nb G S x ∪ NT x ⊆ G.neighborFinset x := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · exact (G.mem_neighborFinset _ _).2 (mem_nb.1 h).2
      · exact (Finset.mem_filter.1 h).1
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, card_neighborFinset_eq_degree] at h4
    have h5 := hC x hx
    have h6 := Finset.card_image_le (s := NT x) (f := (φ · w₀))
    simp only [L, Finset.card_compl, Fintype.card_fin]
    omega
  have hf : IsProductListColoring G H S L φ := by
    refine ⟨fun x hx w ↦ hLmem.2 fun q hq hxq ↦ ?_, fun x _ y _ hxy w w' hw ↦ h3 hxy hw⟩
    obtain ⟨w', hw'⟩ := HedetniemiCompatible.exists_adj_of_not_colorable h1 (φ x w).pos h2 w
    rw [hTc q hq w₀ w']
    exact h3 hxq.symm hw'.symm
  obtain ⟨c, hc1, hc2⟩ := exists_listColoring_of_product (conn_componentFinset C) hdeg
    (fun x _ ↦ (Finset.card_le_univ _).trans (Fintype.card_fin n).le) h1 h2 hf
  exact ⟨c, hc2, fun x hx q hq hxq ↦ (hLmem.1 (hc1 x hx) q hq hxq).symm⟩

/-- **Frozen sets with small components.** Let `χ(G) = n + 1` and let `T` be frozen. If every
component of `G - T` satisfies the condition of the recursive theorem, or consists of vertices of
degree at most `n` in `G`, then `G` is compatible. -/
theorem compatible_of_frozen_components [DecidableRel G.Adj] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hT : Frozen G n T)
    (hC : ∀ C : (G.induce Tᶜ).ConnectedComponent, SectionalComponent G n T C ∨
      ∀ x ∈ componentFinset C, G.degree x ≤ n) : Compatible G := by
  classical
  refine (compatible_iff_colorable hG).2 fun W _ H hGH ↦ ?_
  by_contra hH
  rw [colorable_iff_forall_connectedComponent] at hH
  push Not at hH
  obtain ⟨D, h2⟩ := hH
  obtain ⟨φ₀, hφ₀⟩ := Categorical.colorable_iff.1 hGH
  let φ : V → D → Fin n := fun v w ↦ φ₀ v w.1
  have h1 := D.connected_toSimpleGraph.preconnected
  have h3 : IsProper G D.toSimpleGraph φ := fun _ _ hx _ _ hw ↦ hφ₀ hx hw
  have hTc := hT D.toSimpleGraph φ h1 h2 h3
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  have hcol : ∀ C : (G.induce Tᶜ).ConnectedComponent, ∃ c : V → Fin n,
      (∀ x ∈ componentFinset C, ∀ y ∈ componentFinset C, G.Adj x y → c x ≠ c y) ∧
      ∀ x ∈ componentFinset C, ∀ q ∈ T, G.Adj x q → c x ≠ φ q w₀ := by
    intro C
    rcases hC C with h | h
    · obtain ⟨s, hs⟩ := h.exists_section h1 h2 h3 hTc
      let t : V → D := fun x ↦ if hx : ∃ hx : x ∈ Tᶜ, (⟨x, hx⟩ : (Tᶜ : Set V)) ∈ C.supp then
        s ⟨⟨x, hx.1⟩, hx.2⟩ else w₀
      have ht : ∀ x (hx : x ∈ Tᶜ) (hx' : (⟨x, hx⟩ : (Tᶜ : Set V)) ∈ C.supp),
          t x = s ⟨⟨x, hx⟩, hx'⟩ := fun x hx hx' ↦ dif_pos ⟨hx, hx'⟩
      refine ⟨fun x ↦ φ x (t x), fun x hx y hy hxy ↦ ?_, fun x hx q hq hxq ↦ ?_⟩
      · obtain ⟨hx, hx'⟩ := mem_componentFinset.1 hx
        obtain ⟨hy, hy'⟩ := mem_componentFinset.1 hy
        simp only [ht x hx hx', ht y hy hy']
        exact hs (x := ⟨⟨x, hx⟩, hx'⟩) (y := ⟨⟨y, hy⟩, hy'⟩) hxy
      · obtain ⟨w', hw'⟩ :=
          HedetniemiCompatible.exists_adj_of_not_colorable h1 (φ x w₀).pos h2 (t x)
        rw [hTc q hq w₀ w']
        exact h3 hxq hw'
    · exact exists_coloring_of_low_degree C h h1 h2 h3 hTc w₀
  choose c hc1 hc2 using hcol
  refine (chromaticNumber_eq_succ_iff.1 hG).2 ⟨Coloring.mk (fun x ↦ if hx : x ∈ Tᶜ then
    c ((G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩) x else φ x w₀) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x ∈ Tᶜ <;> by_cases hy : y ∈ Tᶜ <;>
    simp only [hx, hy, dite_true, dite_false]
  · have hadj : (G.induce Tᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    have he : (G.induce Tᶜ).connectedComponentMk ⟨y, hy⟩ =
        (G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩ := ConnectedComponent.sound hadj.symm.reachable
    rw [he]
    exact hc1 _ x (mem_componentFinset.2 ⟨hx, rfl⟩) y (mem_componentFinset.2 ⟨hy, he⟩) hxy
  · exact hc2 _ x (mem_componentFinset.2 ⟨hx, rfl⟩) y (not_not.1 hy) hxy
  · exact (hc2 _ y (mem_componentFinset.2 ⟨hy, rfl⟩) x (not_not.1 hx) hxy.symm).symm
  · obtain ⟨w', hw'⟩ :=
      HedetniemiCompatible.exists_adj_of_not_colorable h1 (φ x w₀).pos h2 w₀
    rw [hTc y (not_not.1 hy) w₀ w']
    exact h3 hxy hw'

/-- Skeletons: start with the vertices in `n`-cliques, and repeatedly add a vertex whose neighbours
in the current set show at least `n - 1` colours in every proper `n`-colouring of that set. -/
inductive IsSkeleton (G : SimpleGraph V) (n : ℕ) : Set V → Prop
  | base : IsSkeleton G n (cliqueVertices G n)
  | insert {T : Set V} (x : V) (hT : IsSkeleton G n T)
      (hx : ∀ c : (G.induce T).Coloring (Fin n), ∃ S : Finset (Fin n), n ≤ S.card + 1 ∧
        ∀ a ∈ S, ∃ t : T, G.Adj x t ∧ c t = a) : IsSkeleton G n (Insert.insert x T)

omit [Fintype V] in
theorem IsSkeleton.frozen (h : IsSkeleton G n T) : Frozen G n T := by
  induction h with
  | base => exact frozen_cliqueVertices
  | insert x _ hx ih => exact ih.insert hx

/-- **Skeleton theorem.** Let `χ(G) = n + 1` and let `T` be a skeleton. If each component of `G - T`
is bipartite or has only vertices of degree at most `n` in `G`, then `G` is compatible. -/
theorem compatible_of_skeleton [DecidableRel G.Adj] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hT : IsSkeleton G n T)
    (hC : ∀ C : (G.induce Tᶜ).ConnectedComponent, C.toSimpleGraph.Colorable 2 ∨
      ∀ x ∈ componentFinset C, G.degree x ≤ n) : Compatible G :=
  compatible_of_frozen_components hG hT.frozen fun C ↦ (hC C).imp_left fun h ↦
    ⟨0, ∅, Set.empty_subset _, by simp, by simp, sectional_of_colorable_two h⟩

/-- If `χ(G) = n + 1` and every vertex of degree at least `n + 1` lies in an `n`-clique, then `G` is
compatible. -/
theorem compatible_of_degree [DecidableRel G.Adj] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : ∀ x, n + 1 ≤ G.degree x → x ∈ cliqueVertices G n) : Compatible G :=
  compatible_of_skeleton hG .base fun C ↦ Or.inr fun x hx ↦ by
    by_contra hlt
    exact (mem_componentFinset.1 hx).1 (h x (by omega))

end HedetniemiCompatible
