/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Rigidity
import HedetniemiCompatible.Robust

/-!
# A recursive sufficient condition

`Sectional G n`: every proper `n`-colouring `φ` of `G × H`, with `H` connected and not
`n`-colourable, has a *section*, a map `s : V(G) → V(H)` such that `x ↦ φ (x, s x)` is proper.

* `Sectional.persistent`: if `χ(G) = n + 1` and `Sectional G n`, then `G` is persistent.
* `sectional_of_colorable_two`, `sectional_of_le_three`, `sectional_of_colorGraph`: basic examples.
  They are bipartite graphs, connected graphs for `n ≤ 3`, and graphs whose graph `K_n ^ G` is
  `n`-colourable, such as robust graphs and those of Turzík.
* `sectional_of_components` (**recursive theorem**): let `T` be frozen. Suppose that for each
  component `C` of `G - T` there are `j` and `Q ⊆ T`, completely joined to `C`, with `χ(G[Q]) ≥ j`
  and `Sectional C (n - j)`. Then `Sectional G n`.
* `persistent_of_clique_neighbors`: if `Q` is a clique of size `χ(G) - 4` and the common
  neighbourhood of `Q` is not `3`-colourable, then `G` is persistent.
* `persistent_join_complete`: if `χ(R) = 4`, then `R ∨ K_j` is persistent for every `j`.

The human-readable proofs are in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join

universe u

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Every proper `n`-colouring of `G × H`, with `H` connected and not `n`-colourable, restricts to
a proper colouring of `G` along some map `V(G) → V(H)`. -/
def Sectional (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ ⦃W : Type u⦄ (H : SimpleGraph W) (φ : V → W → Fin n), H.Preconnected → ¬ H.Colorable n →
    IsProper G H φ → ∃ s : V → W, ∀ ⦃x y⦄, G.Adj x y → φ x (s x) ≠ φ y (s y)

/-- A sectional graph of chromatic number `n + 1` is persistent. -/
theorem Sectional.persistent (h : Sectional G n) (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    Persistent G := by
  refine (persistent_iff_colorable hG).2 fun W _ H hGH ↦ ?_
  by_contra hH
  rw [colorable_iff_forall_connectedComponent] at hH
  push Not at hH
  obtain ⟨D, hD⟩ := hH
  obtain ⟨φ, hφ⟩ := Categorical.colorable_iff.1 hGH
  obtain ⟨s, hs⟩ := h D.toSimpleGraph (fun v w ↦ φ v w.1)
    D.connected_toSimpleGraph.preconnected hD fun _ _ hx _ _ hw ↦ hφ hx hw
  exact (chromaticNumber_eq_succ_iff.1 hG).2 ⟨Coloring.mk _ fun hxy ↦ hs hxy⟩

/-- An edge of `H`, and the fact that `H` has no isolated vertex, from a product colouring. -/
theorem exists_adj_of_product {W : Type u} {H : SimpleGraph W} (φ : V → W → Fin n) (v : V)
    (h1 : H.Preconnected) (h2 : ¬ H.Colorable n) (w : W) : ∃ w', H.Adj w w' :=
  exists_adj_of_not_colorable h1 (φ v w).pos h2 w

theorem nonempty_of_not_colorable {W : Type*} {H : SimpleGraph W} (h : ¬ H.Colorable n) :
    Nonempty W := by
  by_contra hW
  rw [not_nonempty_iff] at hW
  exact h (.of_isEmpty n)

/-- Bipartite graphs are sectional for every number of colours. -/
theorem sectional_of_colorable_two (hG : G.Colorable 2) : Sectional G n := by
  intro W H φ h1 h2 h3
  have ⟨w⟩ := nonempty_of_not_colorable h2
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨fun _ ↦ w, fun x ↦ isEmptyElim x⟩
  | inr hV =>
    obtain ⟨w', hw⟩ := exists_adj_of_product φ hV.some h1 h2 w
    exact ElZaharSauer.exists_section_of_bipartite h3 hG hw

/-- El-Zahar–Sauer: connected graphs are sectional for at most three colours. -/
theorem sectional_of_le_three (hG : G.Preconnected) (hn : n ≤ 3) : Sectional G n := by
  intro W H φ h1 h2 h3
  have ⟨w⟩ := nonempty_of_not_colorable h2
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨fun _ ↦ w, fun x ↦ isEmptyElim x⟩
  | inr hV =>
    have : Nonempty W := ⟨w⟩
    obtain ⟨e⟩ : Nonempty (Fin n ↪ ZMod 3) :=
      Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using hn)
    rcases ElZaharSauer.exists_section (φ := fun v w ↦ e (φ v w)) hG h1
      (fun _ _ hx _ _ hw he ↦ h3 hx hw (e.injective he)) with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨s, fun x y hxy he ↦ hs hxy (congrArg e he)⟩
    · exact absurd ⟨Coloring.mk (fun w ↦ φ (s w) w) fun h he ↦ hs h (congrArg e he)⟩ h2

/-- If `G` is not `n`-colourable but `K_n ^ G` is, then `G` is (vacuously) sectional. This covers
robust graphs and graphs satisfying Turzík's condition. -/
theorem sectional_of_colorGraph (hG : ¬ G.Colorable n) (h : (colorGraph n G).Colorable n) :
    Sectional G n := fun W H φ _ h2 h3 ↦
  absurd ((colorGraph_colorable_iff hG).1 h W H (Categorical.colorable_iff.2 ⟨φ, h3⟩)) h2

/-- A condition on a component `C` of `G - T` which gives a section over `C`: some `Q ⊆ T` with
`χ(G[Q]) ≥ j` is completely joined to `C`, and `C` is sectional for `n - j` colours. -/
def SectionalComponent (G : SimpleGraph V) (n : ℕ) (T : Set V)
    (C : (G.induce Tᶜ).ConnectedComponent) : Prop :=
  ∃ (j : ℕ) (Q : Set V), Q ⊆ T ∧ (∀ y : (Tᶜ : Set V), y ∈ C.supp → ∀ q ∈ Q, G.Adj y q) ∧
    (j : ℕ∞) ≤ (G.induce Q).chromaticNumber ∧ Sectional C.toSimpleGraph (n - j)

theorem SectionalComponent.exists_section {T : Set V} {C : (G.induce Tᶜ).ConnectedComponent}
    (hC : SectionalComponent G n T C) {W : Type u} {H : SimpleGraph W} {φ : V → W → Fin n}
    (h1 : H.Preconnected) (h2 : ¬ H.Colorable n) (h3 : IsProper G H φ)
    (hTc : ∀ x ∈ T, ∀ w w', φ x w = φ x w') :
    ∃ s : C → W, ∀ ⦃x y⦄, C.toSimpleGraph.Adj x y → φ x.1 (s x) ≠ φ y.1 (s y) := by
  classical
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  obtain ⟨j, Q, hQT, hQ, hj, hCs⟩ := hC
  have ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
  have hnb := exists_adj_of_product φ x₀.1.1 h1 h2
  obtain ⟨w₁, hw₁⟩ := hnb w₀
  -- the colours used on `Q`; there are at least `j` of them
  let S : Finset (Fin n) := Finset.univ.filter fun c ↦ ∃ q ∈ Q, φ q w₀ = c
  have hQS : (G.induce Q).Colorable S.card := by
    have c : (G.induce Q).Coloring S := Coloring.mk
      (fun q ↦ ⟨φ q w₀, by simpa [S] using ⟨q.1, q.2, rfl⟩⟩) fun {q r} h he ↦ by
        have h4 : φ q w₀ = φ r w₀ := congrArg Subtype.val he
        rw [hTc r (hQT r.2) w₀ w₁] at h4
        exact h3 h hw₁ h4
    simpa using c.colorable
  have hjS : j ≤ S.card := by exact_mod_cast hj.trans hQS.chromaticNumber_le
  have hcard : Fintype.card (Sᶜ : Finset (Fin n)) ≤ Fintype.card (Fin (n - j)) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hmem : ∀ (y : C) (w : W), φ y.1 w ∈ (Sᶜ : Finset (Fin n)) := by
    intro y w
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro q hq he
    obtain ⟨w', hw'⟩ := hnb w
    rw [hTc q (hQT hq) w₀ w'] at he
    exact h3 (hQ y.1 y.2 q hq) hw' he.symm
  obtain ⟨s, hs⟩ := hCs H (fun y w ↦ e ⟨φ y.1 w, hmem y w⟩) h1
    (fun h ↦ h2 (h.mono (Nat.sub_le _ _)))
    fun _ _ hx _ _ hw he ↦ h3 hx hw (congrArg Subtype.val (e.injective he))
  exact ⟨s, fun x y h he ↦ hs h (congrArg e (Subtype.ext he))⟩

/-- **Recursive theorem.** Let `T` be frozen. If each component `C` of `G - T` is completely joined
to some `Q ⊆ T` with `χ(G[Q]) ≥ j` and is sectional for `n - j` colours, then `G` is sectional for
`n` colours. The choice `j = 0`, `Q = ∅` is allowed. -/
theorem sectional_of_components {T : Set V} (hT : Frozen G n T)
    (hC : ∀ C, SectionalComponent G n T C) : Sectional G n := by
  classical
  intro W H φ h1 h2 h3
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  have hTc := hT H φ h1 h2 h3
  have hsec := fun C ↦ (hC C).exists_section h1 h2 h3 hTc
  choose s hs using hsec
  let t : V → W := fun x ↦ if hx : x ∈ Tᶜ then
    s ((G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩ else w₀
  refine ⟨t, fun x y hxy ↦ ?_⟩
  have hnb := exists_adj_of_product φ x h1 h2
  by_cases hx : x ∈ T
  · obtain ⟨w, hw⟩ := hnb (t y)
    rw [hTc x hx (t x) w]
    exact h3 hxy hw.symm
  by_cases hy : y ∈ T
  · obtain ⟨w, hw⟩ := hnb (t x)
    rw [hTc y hy (t y) w]
    exact h3 hxy hw
  have hadj : (G.induce Tᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  have hxc : x ∈ Tᶜ := hx
  have hyc : y ∈ Tᶜ := hy
  simp only [t, hxc, hyc, dite_true]
  have key : ∀ (C : (G.induce Tᶜ).ConnectedComponent)
      (hyC : (G.induce Tᶜ).connectedComponentMk ⟨y, hy⟩ = C),
      s ((G.induce Tᶜ).connectedComponentMk ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩ = s C ⟨⟨y, hy⟩, hyC⟩ := by
    rintro _ rfl
    rfl
  rw [key _ (ConnectedComponent.sound hadj.symm.reachable)]
  exact hs ((G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩) (x := ⟨⟨x, hx⟩, rfl⟩)
    (y := ⟨⟨y, hy⟩, ConnectedComponent.sound hadj.symm.reachable⟩) hadj

/-- The set of vertices known to be frozen from the structure of `G`: those in `n`-cliques and the
hubs of odd wheels. -/
def rigidVertices (G : SimpleGraph V) (n : ℕ) : Set V := cliqueVertices G n ∪ hubVertices G n

theorem frozen_rigidVertices : Frozen G n (rigidVertices G n) :=
  frozen_cliqueVertices.union frozen_hubVertices

/-- **Strengthened main theorem.** Let `χ(G) = n + 1` and let `T` consist of vertices in
`n`-cliques and hubs of odd wheels. If every component of `G - T` is bipartite, or completely joined
to some `Q ⊆ T` with `χ(G[Q]) ≥ n - 3`, then `G` is persistent. -/
theorem persistent_of_rigid_components (hG : G.chromaticNumber = (n + 1 : ℕ)) {T : Set V}
    (hT : T ⊆ rigidVertices G n)
    (hC : ∀ C : (G.induce Tᶜ).ConnectedComponent, C.toSimpleGraph.Colorable 2 ∨ ∃ Q ⊆ T,
      (∀ y : (Tᶜ : Set V), y ∈ C.supp → ∀ q ∈ Q, G.Adj y q) ∧
        ((n - 3 : ℕ) : ℕ∞) ≤ (G.induce Q).chromaticNumber) : Persistent G := by
  refine (sectional_of_components (frozen_rigidVertices.mono hT) fun C ↦ ?_).persistent hG
  rcases hC C with h | ⟨Q, hQT, hQ, hQn⟩
  · exact ⟨0, ∅, Set.empty_subset _, by simp, by simp, sectional_of_colorable_two h⟩
  · exact ⟨n - 3, Q, hQT, hQ, hQn,
      sectional_of_le_three C.connected_toSimpleGraph.preconnected (by omega)⟩

/-- If `χ(R) = 4`, the join of `R` with a complete graph is persistent. There is no condition on
the cliques of `R`. -/
theorem persistent_join_complete {X : Type u} [Finite X] {R : SimpleGraph V}
    (hR : R.chromaticNumber = 4) : Persistent (join R (⊤ : SimpleGraph X)) := by
  classical
  have := Fintype.ofFinite X
  have hR' := (chromaticNumber_eq_succ_iff (G := R) (n := 3)).1 (by rw [hR]; rfl)
  have hχ : (join R (⊤ : SimpleGraph X)).chromaticNumber = ((Fintype.card X + 3) + 1 : ℕ) := by
    rw [chromaticNumber_join, hR, chromaticNumber_top, add_comm]
    rfl
  refine persistent_of_rigid_components hχ (T := Set.range Sum.inr) ?_ fun C ↦ Or.inr
    ⟨Set.range Sum.inr, subset_rfl, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine Or.inr ⟨Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩, Set.range Sum.inl, ?_, by simp,
      by simp, ?_, fun h ↦ hR'.2 (.mono (by omega : 2 ≤ 3) ?_)⟩
    · rintro (a | a) ha (b | b) hb hne
      · simp at ha
      · simp at ha
      · simp at hb
      · exact join_adj_inr.2 fun h ↦ hne (congrArg _ h)
    · rintro _ ⟨r, rfl⟩ (q | q) hq
      · simp at hq
      · exact join_adj_inl_inr
    · have f : R →g (join R (⊤ : SimpleGraph X)).induce (Set.range Sum.inl) :=
        ⟨fun x ↦ ⟨.inl x, x, rfl⟩, fun h ↦ join_adj_inl.2 h⟩
      exact h.of_hom f
  · rintro ⟨y | y, hy⟩ - _ ⟨x, rfl⟩
    · exact join_adj_inl_inr
    · exact absurd ⟨y, rfl⟩ hy
  · have f : (⊤ : SimpleGraph X) →g (join R (⊤ : SimpleGraph X)).induce (Set.range Sum.inr) :=
      ⟨fun x ↦ ⟨.inr x, x, rfl⟩, fun h ↦ join_adj_inr.2 h⟩
    have h := chromaticNumber_mono_of_hom f
    rw [chromaticNumber_top] at h
    simpa using h

/-- **A clique with a non-`3`-colourable common neighbourhood.** Suppose `G` has a clique `Q` with
`χ(G) ≤ |Q| + 4` whose common neighbourhood is not `3`-colourable. Then `G` is persistent.
The case `Q = ∅` is the El-Zahar–Sauer theorem for `χ(G) = 4`, and any clique of size
`χ(G) ≥ 4` provides such a `Q` by deleting four of its vertices. -/
theorem persistent_of_clique_neighbors {Q : Finset V} (hQ : G.IsClique Q)
    (hχ : G.chromaticNumber ≤ Q.card + 4)
    (hN : ¬ (G.induce {x | ∀ q ∈ Q, G.Adj x q}).Colorable 3) : Persistent G := by
  let R := G.induce {x | ∀ q ∈ Q, G.Adj x q}
  let f : join R (⊤ : SimpleGraph Q) →g G :=
    { toFun := Sum.elim Subtype.val Subtype.val
      map_rel' := by
        rintro (a | a) (b | b) h
        · have h' : R.Adj a b := join_adj_inl.1 h
          exact h'
        · exact a.2 b b.2
        · exact (b.2 a a.2).symm
        · exact hQ a.2 b.2 fun he ↦ join_adj_inr.1 h (Subtype.ext he) }
  have h1 : R.chromaticNumber + Q.card ≤ Q.card + 4 := by
    have h := (chromaticNumber_mono_of_hom f).trans hχ
    rwa [chromaticNumber_join, chromaticNumber_top, Fintype.card_coe] at h
  have h2 : R.chromaticNumber = 4 := by
    refine le_antisymm ?_ ?_
    · rw [add_comm] at h1
      exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).1 h1
    · by_contra hlt
      rw [not_le, show (4 : ℕ∞) = 3 + 1 by rfl] at hlt
      exact hN (chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one hlt))
  refine (persistent_join_complete (X := Q) h2).of_hom f ?_
  rw [chromaticNumber_join, chromaticNumber_top, Fintype.card_coe, h2, add_comm]
  exact hχ

end HedetniemiCompatible
