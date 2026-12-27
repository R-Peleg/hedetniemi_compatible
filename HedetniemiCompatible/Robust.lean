/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Characterization
import GraphCity.Coloring.Touching

/-!
# Robust graphs and joins

A map `f` on the vertices of `G` is *safe* if some colour `c` is seen by every vertex: each vertex
has a neighbour of colour `c`. Then no map co-proper to `f` uses `c`.

`G` is *`m`-robust* if of any two co-proper maps using at most `m` colours in total one is safe.

* `Robust.compatible`: an `n`-robust graph with `χ(G) = n + 1` is compatible.
* `Robust.join`: if `G` is `a`-robust and `H` is `b`-robust, `G ∨ H` is `(a + b + 1)`-robust. As
  `χ - 1` behaves in the same way, being `(χ - 1)`-robust is closed under joins.
* `robust_zero`, `robust_one`, `robust_two`: nonempty graphs, graphs with an edge, and connected
  non-bipartite graphs are `0`-, `1`- and `2`-robust.

So every join of connected graphs of chromatic number at most `3` is compatible, for instance
`K_j ∨ C_5 ∨ C_5`. The human-readable proof is in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join

universe u

section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {a b n m : ℕ}

/-- Every vertex of `G` has a neighbour of colour `c`. -/
def SafeAt (G : SimpleGraph V) (f : V → Fin n) (c : Fin n) : Prop := ∀ x, ∃ y, G.Adj x y ∧ f y = c

/-- Some colour is seen by every vertex. -/
def Safe (G : SimpleGraph V) (f : V → Fin n) : Prop := ∃ c, SafeAt G f c

theorem SafeAt.ne {f g : V → Fin n} {c : Fin n} (h : SafeAt G f c)
    (hfg : ∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) (x : V) : g x ≠ c := by
  obtain ⟨y, hy, rfl⟩ := h x
  exact (hfg hy.symm).symm

/-- Of two co-proper maps with at most `m` colours in total, one is safe. -/
def Robust (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (f g : V → Fin n) (S : Finset (Fin n)), (∀ x, f x ∈ S) → (∀ x, g x ∈ S) →
    S.card ≤ m → (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Safe G f ∨ Safe G g

theorem Robust.colorGraph_colorable [Nonempty V] (h : Robust G n) :
    (colorGraph n G).Colorable n := by
  classical
  let Ψ : (V → Fin n) → Fin n := fun f ↦
    if hf : Safe G f then hf.choose else f (Classical.arbitrary V)
  -- `Ψ f` is a colour of `f`
  have hmem : ∀ f, ∃ x, f x = Ψ f := by
    intro f
    by_cases hf : Safe G f
    · obtain ⟨y, -, hy⟩ := hf.choose_spec (Classical.arbitrary V)
      exact ⟨y, by simp only [Ψ, hf, dite_true, hy]⟩
    · exact ⟨Classical.arbitrary V, by simp only [Ψ, hf, dite_false]⟩
  have key : ∀ f g : V → Fin n, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Safe G f → Ψ f ≠ Ψ g := by
    intro f g hfg hf he
    obtain ⟨x, hx⟩ := hmem g
    refine hf.choose_spec.ne hfg x (hx.trans (he.symm.trans ?_))
    simp only [Ψ, hf, dite_true]
  refine ⟨Coloring.mk Ψ fun {f g} hfg ↦ ?_⟩
  have h1 : ∀ ⦃u v⦄, G.Adj u v → f u ≠ g v := fun u v huv ↦ hfg.2 huv
  have h2 : ∀ ⦃u v⦄, G.Adj u v → g u ≠ f v := fun u v huv ↦ (h1 huv.symm).symm
  rcases h f g Finset.univ (by simp) (by simp) (by simp) h1 with hf | hg
  · exact key f g h1 hf
  · exact (key g f h2 hg).symm

theorem robust_zero [Nonempty V] : Robust G 0 := by
  intro n f g S hf _ hS _
  have := hf (Classical.arbitrary V)
  rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)] at this
  simp at this

theorem robust_one {x y : V} (hxy : G.Adj x y) : Robust G 1 := by
  intro n f g S hf hg hS hfg
  exact absurd (Finset.card_le_one.1 hS _ (hf x) _ (hg y)) (hfg hxy)

/-- With two colours in total, co-proper maps on a connected non-bipartite graph are constant. -/
theorem robust_two (hG : G.Preconnected) (hG2 : ¬ G.Colorable 2) : Robust G 2 := by
  classical
  intro n f g S hf hg hS hfg
  -- among three elements of `S` two agree
  have two : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → c ≠ b → a = c := by
    intro a ha b hb c hc hab hcb
    by_contra hac
    have : ({a, b, c} : Finset (Fin n)).card ≤ S.card :=
      Finset.card_le_card (by simp [Finset.insert_subset_iff, ha, hb, hc])
    rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hcb.symm, rfl⟩] at this
    omega
  obtain ⟨x₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG2 (.of_isEmpty 2)
  have hstep : ∀ ⦃x y⦄, G.Adj x y → f x = g x → f y = g y := by
    intro x y hxy hx
    refine two _ (hf y) _ (hf x) _ (hg y) ?_ (hfg hxy).symm
    rw [hx]
    exact hfg hxy.symm
  have hprop : ∀ x y, f x = g x → f y = g y := by
    intro x y hx
    obtain ⟨p⟩ := hG x y
    induction p with
    | nil => exact hx
    | cons h _ ih => exact ih (hstep h hx)
  have hne : ∀ x, f x ≠ g x := by
    intro x hx
    -- otherwise `f = g` is a proper colouring with two colours
    have hfgeq : ∀ y, f y = g y := fun y ↦ hprop x y hx
    have c : G.Coloring S := Coloring.mk (fun y ↦ ⟨f y, hf y⟩) fun {y z} hyz he ↦
      hfg hyz ((congrArg Subtype.val he).trans (hfgeq z))
    have := c.colorable
    rw [Fintype.card_coe] at this
    exact hG2 (this.mono hS)
  have hadj : ∀ ⦃x y⦄, G.Adj x y → f y = f x := fun x y hxy ↦
    two _ (hf y) _ (hg y) _ (hf x) (hne y) (hfg hxy)
  have hconst : ∀ y, f y = f x₀ := by
    intro y
    obtain ⟨p⟩ := hG x₀ y
    induction p with
    | nil => rfl
    | cons h _ ih => exact ih.trans (hadj h)
  refine Or.inl ⟨f x₀, fun x ↦ ?_⟩
  -- `x` has a neighbour, as `G` is connected and has an edge
  by_contra hno
  push Not at hno
  have hiso : ∀ y, ¬ G.Adj x y := fun y hy ↦ hno y hy (hconst y)
  have hall : ∀ y, y = x := by
    intro y
    obtain ⟨p⟩ := hG x y
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hiso _)
  exact hG2 ⟨Coloring.mk (fun _ ↦ 0) fun {y z} h ↦ by
    rw [hall y, hall z] at h
    exact absurd h G.irrefl⟩

/-- **Robustness is additive under joins.** -/
theorem Robust.join [Nonempty V] [Nonempty W] (hG : Robust G a) (hH : Robust H b) :
    Robust (join G H) (a + b + 1) := by
  classical
  intro n f g S hf hg hS hfg
  -- safety on one side, or a colour common to both sides, gives safety of the join
  have hl : ∀ F : V ⊕ W → Fin n, Safe G (F ∘ Sum.inl) → Safe (Join.join G H) F := by
    rintro F ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro (x | y)
    · obtain ⟨z, hz, hz'⟩ := hc x
      exact ⟨.inl z, join_adj_inl.2 hz, hz'⟩
    · obtain ⟨z, -, hz'⟩ := hc (Classical.arbitrary V)
      exact ⟨.inl z, join_adj_inr_inl, hz'⟩
  have hr : ∀ F : V ⊕ W → Fin n, Safe H (F ∘ Sum.inr) → Safe (Join.join G H) F := by
    rintro F ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro (x | y)
    · obtain ⟨z, -, hz'⟩ := hc (Classical.arbitrary W)
      exact ⟨.inr z, join_adj_inl_inr, hz'⟩
    · obtain ⟨z, hz, hz'⟩ := hc y
      exact ⟨.inr z, join_adj_inr.2 hz, hz'⟩
  have hc : ∀ (F : V ⊕ W → Fin n) x y, F (.inl x) = F (.inr y) → Safe (Join.join G H) F := by
    intro F x y hxy
    refine ⟨F (.inl x), ?_⟩
    rintro (z | z)
    · exact ⟨.inr y, join_adj_inl_inr, hxy.symm⟩
    · exact ⟨.inl x, join_adj_inr_inl, rfl⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hf', hg'⟩ := hne
  -- the colours used on `G` and on `H`
  let A := S.filter fun c ↦ ∃ x, f (.inl x) = c ∨ g (.inl x) = c
  let B := S.filter fun c ↦ ∃ y, f (.inr y) = c ∨ g (.inr y) = c
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hcA
    obtain ⟨-, y, hy⟩ := Finset.mem_filter.1 hcB
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hf' (hc f x y (hx.trans hy.symm))
    · exact hfg join_adj_inl_inr (hx.trans hy.symm)
    · exact hfg join_adj_inr_inl (hy.trans hx.symm)
    · exact hg' (hc g x y (hx.trans hy.symm))
  have hcard : A.card + B.card ≤ a + b + 1 := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hS
  rcases Nat.lt_or_ge a A.card with hA | hA
  · rcases hH (f ∘ Sum.inr) (g ∘ Sum.inr) B
      (fun y ↦ Finset.mem_filter.2 ⟨hf _, y, Or.inl rfl⟩)
      (fun y ↦ Finset.mem_filter.2 ⟨hg _, y, Or.inr rfl⟩) (by omega)
      (fun _ _ h ↦ hfg (join_adj_inr.2 h)) with h | h
    · exact hf' (hr f h)
    · exact hg' (hr g h)
  · rcases hG (f ∘ Sum.inl) (g ∘ Sum.inl) A
      (fun x ↦ Finset.mem_filter.2 ⟨hf _, x, Or.inl rfl⟩)
      (fun x ↦ Finset.mem_filter.2 ⟨hg _, x, Or.inr rfl⟩) hA
      (fun _ _ h ↦ hfg (join_adj_inl.2 h)) with h | h
    · exact hf' (hl f h)
    · exact hg' (hl g h)

end

variable {V X : Type u} {G : SimpleGraph V} {K : SimpleGraph X} {n : ℕ}

/-- If `χ(G) = n + 1` and `K_n ^ G` is `n`-colourable, then `G` is compatible. No finiteness of `G`
is needed in this direction. -/
theorem compatible_of_colorGraph (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : (colorGraph n G).Colorable n) : Compatible G :=
  (compatible_iff_colorable hG).2 fun W _ H hGH ↦
    (colorGraph_colorable_iff (chromaticNumber_eq_succ_iff.1 hG).2).1 h W H hGH

theorem Robust.compatible (h : Robust G n) (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    Compatible G := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact (chromaticNumber_eq_succ_iff.1 hG).2 (.of_isEmpty n)
  exact compatible_of_colorGraph hG h.colorGraph_colorable

/-- The join of two connected `3`-chromatic graphs is compatible; e.g. `C_5 ∨ C_5`. Here
`χ = 6`, while cliques may have size `4` only. -/
theorem compatible_join_of_three (hG : G.Preconnected) (hK : K.Preconnected)
    (hG3 : G.chromaticNumber = 3) (hK3 : K.chromaticNumber = 3) : Compatible (join G K) := by
  have h2 : ∀ {Y : Type u} {L : SimpleGraph Y}, L.chromaticNumber = 3 →
      ¬ L.Colorable 2 ∧ Nonempty Y := by
    intro Y L hL
    have h := (chromaticNumber_eq_succ_iff (n := 2)).1 (by rw [hL]; rfl)
    refine ⟨h.2, ?_⟩
    by_contra hY
    rw [not_nonempty_iff] at hY
    exact h.2 (.of_isEmpty 2)
  obtain ⟨hG2, _⟩ := h2 hG3
  obtain ⟨hK2, _⟩ := h2 hK3
  refine ((robust_two hG hG2).join (robust_two hK hK2)).compatible ?_
  rw [chromaticNumber_join, hG3, hK3]
  rfl

/-- **Turzík 1983**, with a small extension: it is enough that the edges of some graph `F` on the
same vertices, e.g. a subgraph with `χ(F) = χ(G)`, pairwise touch in `G`. -/
theorem compatible_of_edges {F : SimpleGraph V} (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hF : ¬ F.Colorable n)
    (h : ∀ ⦃a b c d⦄, F.Adj a b → F.Adj c d → Touching.Touch G {a, b} {c, d}) : Compatible G :=
  compatible_of_colorGraph hG (Touching.colorGraph_colorable_of_edges hF h)

/-- **Turzík 1983.** If any two edges of `G` without a common vertex are joined by an edge, then `G`
is compatible. -/
theorem compatible_of_turzik (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) : Compatible G :=
  compatible_of_colorGraph hG
    (Touching.colorGraph_colorable_of_turzik (chromaticNumber_eq_succ_iff.1 hG).2 h)

end HedetniemiCompatible
