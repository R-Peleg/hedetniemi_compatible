/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Selector
import GraphCity.Coloring.SelectorThree
import HedetniemiCompatible.Expansion

/-!
# Selectors and cones

A *selector* for `G` at level `n` colours the maps from `V(G)` to all palettes at once. It gives
each map one of its values, or one of a fixed set `E` of extra colours, and co-proper maps with at
most `n` values in total get different colours (`GraphCity.Selector.HasSelector`). A selector
without extra colours, at level `χ(G) - 1`, implies that `G` is compatible. Unlike for
compatibility, we can show that it passes to cones.

* `compatible_of_hasSelector`, `compatible_join_top_of_hasSelector`: a graph with a selector is
  compatible, and so are its iterated cones. With extra colours, all iterated cones with at least
  `|E|` new vertices are compatible.
* `HasSelector.join_robust`: the join of a graph with a selector and a robust graph has a selector.
* `Robust.hasSelector`, `Expanding.hasSelector`, `hasSelector_of_edges`: robust graphs, expanding
  graphs, and graphs with Turzík's condition have selectors.
* `Compatible.hasSelector`: if `G` contains a clique of size `χ(G) - 1`, then `G` is compatible iff
  it has a selector.
* `Compatible.join_top`: so if `G` is compatible and `ω(G) ≥ χ(G) - 1`, all iterated cones over `G`
  are compatible.
* `compatible_join_of_four`: `R ∨ S` is compatible if `χ(R) = 4` and `S` is `(χ(S) - 1)`-robust, for
  example `S = C_5` or `S = C_5 ∨ C_7` (`compatible_join_four_three`).

We did not find these statements in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join
  GraphCity.Selector

universe u

section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {a b n : ℕ} {E : Type*}

/-- Robust graphs have selectors. -/
theorem Robust.hasSelector [Nonempty V] (h : Robust G n) : HasSelector G n E := fun N ↦ by
  classical
  let Ψ : (V → Fin N) → Fin N := fun f ↦
    if hf : Safe G f then hf.choose else f (Classical.arbitrary V)
  have hsafe : ∀ f, Safe G f → SafeAt G f (Ψ f) := by
    intro f hf
    simp only [Ψ, hf, dite_true]
    exact hf.choose_spec
  have hmem : ∀ f, ∃ x, f x = Ψ f := by
    intro f
    by_cases hf : Safe G f
    · obtain ⟨y, -, hy⟩ := hsafe f hf (Classical.arbitrary V)
      exact ⟨y, hy⟩
    · exact ⟨Classical.arbitrary V, by simp only [Ψ, hf, dite_false]⟩
  have key : ∀ f g : V → Fin N, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Safe G f → Ψ f ≠ Ψ g := by
    intro f g hfg hf he
    obtain ⟨x, hx⟩ := hmem g
    exact (hsafe f hf).ne hfg x (hx.trans he.symm)
  refine ⟨fun f ↦ .inl (Ψ f), fun f c hc ↦ ?_, fun f g S hf hg hS hfg he ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hmem f
    exact ⟨x, hx.trans (Sum.inl_injective hc)⟩
  · have he : Ψ f = Ψ g := Sum.inl_injective he
    rcases h f g S hf hg hS hfg with h | h
    · exact key f g hfg h he
    · exact key g f (fun u v huv ↦ (hfg huv.symm).symm) h he.symm

/-- There is a family of pairwise touching vertex sets such that every map with at most `n` values
is constant on a member. -/
def HasTouchingFamily (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ D : Set (Set V), (∀ X ∈ D, ∀ Y ∈ D, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) ∧
    ∀ (N : ℕ) (f : V → Fin N) (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ n →
      ∃ X ∈ D, ∃ c, ∀ x ∈ X, f x = c

theorem HasTouchingFamily.hasSelector [Nonempty V] (h : HasTouchingFamily G n) :
    HasSelector G n E := by
  obtain ⟨D, hD, h⟩ := h
  exact hasSelector_of_touching D hD h

/-- In an expanding graph the sets of weight at least `1 / n` are a touching family. -/
theorem Expanding.hasTouchingFamily [Fintype V] (h : Expanding G n) : HasTouchingFamily G n := by
  classical
  obtain ⟨μ, -, hμ, h⟩ := h
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp at hμ
  refine ⟨{X | 1 / (n : ℝ) ≤ ∑ v with v ∈ X, μ v}, ?_, ?_⟩
  · intro X hX Y hY
    obtain ⟨x, hx, y, hy, hxy⟩ := h _ _ hX hY
    exact ⟨x, (Finset.mem_filter.1 hx).2, y, (Finset.mem_filter.1 hy).2, hxy⟩
  · intro N f S hf hS
    have hS0 : S.Nonempty := ⟨_, hf (Classical.arbitrary V)⟩
    have hn : (0 : ℝ) < n := by
      exact_mod_cast (Finset.card_pos.2 hS0).trans_le hS
    obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (s := S) (f := fun _ ↦ 1 / (n : ℝ))
      (g := fun c ↦ ∑ v with f v = c, μ v) hS0 (by
        rw [Finset.sum_fiberwise_of_maps_to fun v _ ↦ hf v, hμ, Finset.sum_const, nsmul_eq_mul,
          mul_one_div, div_le_one hn]
        exact_mod_cast hS)
    exact ⟨{v | f v = c}, by simpa using hc, c, fun v hv ↦ hv⟩

/-- Expanding graphs have selectors. -/
theorem Expanding.hasSelector [Fintype V] (h : Expanding G n) : HasSelector G n E := by
  have : Nonempty V := by
    by_contra hV
    obtain ⟨μ, -, hμ, -⟩ := h
    rw [not_nonempty_iff] at hV
    simp at hμ
  exact h.hasTouchingFamily.hasSelector

/-- If `F` is not `n`-colourable and any two edges of `F` touch in `G`, then the edges of `F`
are a touching family. For `F = G` this is Turzík's condition. -/
theorem hasTouchingFamily_of_edges {F : SimpleGraph V} (hF : ¬ F.Colorable n)
    (h : ∀ ⦃a b c d⦄, F.Adj a b → F.Adj c d → Touching.Touch G {a, b} {c, d}) :
    HasTouchingFamily G n := by
  refine ⟨{X | ∃ a b, F.Adj a b ∧ X = {a, b}}, ?_, ?_⟩
  · rintro _ ⟨a, b, hab, rfl⟩ _ ⟨c, d, hcd, rfl⟩
    exact h hab hcd
  · intro N f S hf hS
    by_contra hne
    push Not at hne
    have c : F.Coloring S := Coloring.mk (fun v ↦ ⟨f v, hf v⟩) fun {a b} hab he ↦ by
      obtain ⟨x, hx, hx'⟩ := hne {a, b} ⟨a, b, hab, rfl⟩ (f a)
      rcases hx with rfl | rfl
      · exact hx' rfl
      · exact hx' (congrArg Subtype.val he).symm
    have := c.colorable
    rw [Fintype.card_coe] at this
    exact hF (this.mono hS)

/-- If `F` is not `n`-colourable and any two edges of `F` touch in `G`, then `G` has a selector. -/
theorem hasSelector_of_edges {F : SimpleGraph V} (hF : ¬ F.Colorable n)
    (h : ∀ ⦃a b c d⦄, F.Adj a b → F.Adj c d → Touching.Touch G {a, b} {c, d}) :
    HasSelector G n E := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hF (.of_isEmpty n)
  exact (hasTouchingFamily_of_edges hF h).hasSelector

/-- **Joins with robust graphs.** If `G` has a selector at level `a` and `H` is `b`-robust, then
`G ∨ H` has a selector at level `a + b + 1`, with the same extra colours. -/
theorem _root_.GraphCity.Selector.HasSelector.join_robust [Nonempty W] (hG : HasSelector G a E)
    (hH : Robust H b) : HasSelector (join G H) (a + b + 1) E := fun N ↦ by
  classical
  obtain ⟨Ψ, h1, h2⟩ := hG N
  obtain ⟨v₀⟩ := hG.nonempty
  let Φ : (V ⊕ W → Fin N) → Fin N ⊕ E := fun F ↦
    if hF : Safe (join G H) F then .inl hF.choose else Ψ (F ∘ .inl)
  have hsafe : ∀ F, Safe (join G H) F → ∃ c, Φ F = .inl c ∧ SafeAt (join G H) F c := by
    intro F hF
    exact ⟨_, by simp only [Φ, hF, dite_true], hF.choose_spec⟩
  have hun : ∀ F, ¬ Safe (join G H) F → Φ F = Ψ (F ∘ .inl) := by
    intro F hF
    simp only [Φ, hF, dite_false]
  have hmem : ∀ F c, Φ F = .inl c → ∃ x, F x = c := by
    intro F c hc
    by_cases hF : Safe (join G H) F
    · obtain ⟨d, hd, hd'⟩ := hsafe F hF
      obtain ⟨y, -, hy⟩ := hd' (.inl v₀)
      exact ⟨y, hy.trans (Sum.inl_injective (hd.symm.trans hc))⟩
    · obtain ⟨v, hv⟩ := h1 _ c ((hun F hF).symm.trans hc)
      exact ⟨.inl v, hv⟩
  have key : ∀ F F' : V ⊕ W → Fin N, (∀ ⦃u v⦄, (join G H).Adj u v → F u ≠ F' v) →
      Safe (join G H) F → Φ F ≠ Φ F' := by
    intro F F' hFF' hF he
    obtain ⟨c, hc, hc'⟩ := hsafe F hF
    obtain ⟨x, hx⟩ := hmem F' c (he.symm.trans hc)
    exact hc'.ne hFF' x hx
  -- a safe colour on `H`, or a colour common to both sides, gives safety of the join
  have hr : ∀ F : V ⊕ W → Fin N, Safe H (F ∘ Sum.inr) → Safe (join G H) F := by
    rintro F ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro (x | y)
    · obtain ⟨z, -, hz'⟩ := hc (Classical.arbitrary W)
      exact ⟨.inr z, join_adj_inl_inr, hz'⟩
    · obtain ⟨z, hz, hz'⟩ := hc y
      exact ⟨.inr z, join_adj_inr.2 hz, hz'⟩
  have hc : ∀ (F : V ⊕ W → Fin N) x y, F (.inl x) = F (.inr y) → Safe (join G H) F := by
    intro F x y hxy
    refine ⟨F (.inl x), ?_⟩
    rintro (z | z)
    · exact ⟨.inr y, join_adj_inl_inr, hxy.symm⟩
    · exact ⟨.inl x, join_adj_inr_inl, rfl⟩
  refine ⟨Φ, hmem, fun F F' S hF hF' hS hFF' ↦ ?_⟩
  have hF'F : ∀ ⦃u v⦄, (join G H).Adj u v → F' u ≠ F v := fun u v huv ↦ (hFF' huv.symm).symm
  by_cases hs : Safe (join G H) F
  · exact key F F' hFF' hs
  by_cases hs' : Safe (join G H) F'
  · exact (key F' F hF'F hs').symm
  rw [hun F hs, hun F' hs']
  -- the colours used on `G` and on `H`
  let A := S.filter fun c ↦ ∃ x, F (.inl x) = c ∨ F' (.inl x) = c
  let B := S.filter fun c ↦ ∃ y, F (.inr y) = c ∨ F' (.inr y) = c
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hcA
    obtain ⟨-, y, hy⟩ := Finset.mem_filter.1 hcB
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hs (hc F x y (hx.trans hy.symm))
    · exact hFF' join_adj_inl_inr (hx.trans hy.symm)
    · exact hFF' join_adj_inr_inl (hy.trans hx.symm)
    · exact hs' (hc F' x y (hx.trans hy.symm))
  have hcard : A.card + B.card ≤ a + b + 1 := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hS
  have hB : ¬ B.card ≤ b := by
    intro hB
    rcases hH (F ∘ Sum.inr) (F' ∘ Sum.inr) B
      (fun y ↦ Finset.mem_filter.2 ⟨hF _, y, Or.inl rfl⟩)
      (fun y ↦ Finset.mem_filter.2 ⟨hF' _, y, Or.inr rfl⟩) hB
      (fun _ _ h ↦ hFF' (join_adj_inr.2 h)) with h | h
    · exact hs (hr F h)
    · exact hs' (hr F' h)
  exact h2 (F ∘ Sum.inl) (F' ∘ Sum.inl) A
    (fun x ↦ Finset.mem_filter.2 ⟨hF _, x, Or.inl rfl⟩)
    (fun x ↦ Finset.mem_filter.2 ⟨hF' _, x, Or.inr rfl⟩) (by omega)
    fun _ _ h ↦ hFF' (join_adj_inl.2 h)

end

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n b j : ℕ} {E : Type*}

/-- A graph with a selector at level `χ(G) - 1`, without extra colours, is compatible. -/
theorem compatible_of_hasSelector [IsEmpty E] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : HasSelector G n E) : Compatible G :=
  compatible_of_colorGraph hG h.colorGraph_colorable

theorem chromaticNumber_join_top [Nonempty V] (hG : G.chromaticNumber = (n + 1 : ℕ)) (j : ℕ) :
    (join G (⊤ : SimpleGraph (Fin j))).chromaticNumber = (n + j + 1 : ℕ) := by
  rw [chromaticNumber_join, hG, chromaticNumber_top, Fintype.card_fin]
  push_cast
  ring

/-- **Iterated cones.** If `G` has a selector at level `χ(G) - 1` with extra colours `E`, then the
join of `G` with a complete graph on at least `|E|` vertices is compatible. -/
theorem compatible_join_top_of_hasSelector [Fintype E] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : HasSelector G n E) (hj : Fintype.card E ≤ j) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) := by
  have := h.nonempty
  exact compatible_of_hasSelector (chromaticNumber_join_top hG j) (h.join_complete_of_card_le hj)

/-- A compatible graph with a clique of size `χ(G) - 1` has a selector. -/
theorem Compatible.hasSelector [Finite V] (h : Compatible G) (hG : G.chromaticNumber = (n + 1 : ℕ))
    {Q : Finset V} (hQ : G.IsNClique n Q) : HasSelector G n E :=
  hasSelector_of_isNClique hQ (chromaticNumber_eq_succ_iff.1 hG).2
    ((compatible_iff_colorGraph hG).1 h)

/-- **Cones over graphs with a large clique.** If `G` is compatible and contains a clique of size
`χ(G) - 1`, then all iterated cones over `G` are compatible. -/
theorem Compatible.join_top [Finite V] (h : Compatible G) (hG : G.chromaticNumber = (n + 1 : ℕ))
    {Q : Finset V} (hQ : G.IsNClique n Q) (j : ℕ) :
    Compatible (join G (⊤ : SimpleGraph (Fin j))) :=
  compatible_join_top_of_hasSelector (E := Empty) hG (h.hasSelector hG hQ) (by simp)

/-- If `G` has a selector and `H` is `(χ(H) - 1)`-robust, then `G ∨ H` is compatible. -/
theorem compatible_join_of_hasSelector [IsEmpty E] [Nonempty W]
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (h : HasSelector G n E)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) : Compatible (join G H) := by
  have := h.nonempty
  refine compatible_of_hasSelector (n := n + b + 1) ?_ (h.join_robust hr)
  rw [chromaticNumber_join, hG, hH]
  push_cast
  ring

/-- If `G` is compatible with `ω(G) ≥ χ(G) - 1` and `H` is `(χ(H) - 1)`-robust, then `G ∨ H` is
compatible. -/
theorem Compatible.join_robust [Finite V] [Nonempty W] (h : Compatible G)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) {Q : Finset V} (hQ : G.IsNClique n Q)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) : Compatible (join G H) :=
  compatible_join_of_hasSelector (E := Empty) hG (h.hasSelector hG hQ) hH hr

/-- **Joins with a `4`-chromatic graph.** If `R` is finite with `χ(R) = 4` and `S` is
`(χ(S) - 1)`-robust, then `R ∨ S` is compatible. -/
theorem compatible_join_of_four [Finite V] [Nonempty W] (hG : G.chromaticNumber = 4)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) : Compatible (join G H) := by
  have hG : G.chromaticNumber = (3 + 1 : ℕ) := by rw [hG]; rfl
  exact compatible_join_of_hasSelector hG
    (hasSelector_three (chromaticNumber_eq_succ_iff.1 hG).2) hH hr

/-- The join of a finite `4`-chromatic graph and a connected `3`-chromatic graph is compatible. -/
theorem compatible_join_four_three [Finite V] (hG : G.chromaticNumber = 4)
    (hH : H.Connected) (hH3 : H.chromaticNumber = 3) : Compatible (join G H) := by
  have := hH.nonempty
  have hH3 : H.chromaticNumber = (2 + 1 : ℕ) := by rw [hH3]; rfl
  exact compatible_join_of_four hG hH3
    (robust_two hH.preconnected (chromaticNumber_eq_succ_iff.1 hH3).2)

end HedetniemiCompatible
