/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Selector

/-!
# Joins with partial selectors

A *partial selector* for `H` at level `b` chooses for some maps `f : V(H) → [N]` one of the values
of `f`, such that co-proper maps never get the same value, and such that of two co-proper maps with
at most `b` values in total at least one gets a value.

* `Robust.hasPartialSelector`: robust graphs have partial selectors; choose a safe colour.
* `HasTouchingFamily.hasPartialSelector`: so do graphs with a touching family of sets, for example
  expanding graphs; choose a value on a member on which `f` is constant.
* `HasSelector.join_partial`: if `G` has a selector at level `a` and `H` has a partial selector at
  level `b`, then `G ∨ H` has a selector at level `a + b + 1`.
* `persistent_join_of_partialSelector`, `persistent_join_four_of_partialSelector`: so `G ∨ H` is
  persistent if `a = χ(G) - 1` and `b = χ(H) - 1`, for example if `χ(G) = 4`.

This contains the theorem on joins with robust graphs in `HedetniemiCompatible.Selector`. The case
of a `4`-chromatic graph and graphs with touching families is the join theorem in Section 2 of the
notes https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`, which were
written by a language model. A human-readable proof is in `docs/theorems.md`, Section 27.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Exponential GraphCity.Join GraphCity.Selector

universe u

section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {a b : ℕ} {E : Type*}

/-- A partial choice of values for the maps `W → Fin N`: co-proper maps never get the same value,
and one of two co-proper maps with at most `b` values in total gets a value. -/
def HasPartialSelector (H : SimpleGraph W) (b : ℕ) : Prop :=
  ∀ N : ℕ, ∃ Φ : (W → Fin N) → Option (Fin N), (∀ f c, Φ f = some c → ∃ w, f w = c) ∧
    (∀ f g : W → Fin N, (∀ ⦃u v⦄, H.Adj u v → f u ≠ g v) → ∀ c, Φ f = some c → Φ g ≠ some c) ∧
    ∀ (f g : W → Fin N) (S : Finset (Fin N)), (∀ w, f w ∈ S) → (∀ w, g w ∈ S) → S.card ≤ b →
      (∀ ⦃u v⦄, H.Adj u v → f u ≠ g v) → Φ f ≠ none ∨ Φ g ≠ none

theorem Robust.hasPartialSelector [Nonempty W] (h : Robust H b) : HasPartialSelector H b :=
    fun N ↦ by
  classical
  let Φ : (W → Fin N) → Option (Fin N) := fun f ↦ if hf : Safe H f then some hf.choose else none
  have hΦ : ∀ f c, Φ f = some c → SafeAt H f c := by
    intro f c hc
    simp only [Φ] at hc
    split_ifs at hc with hf
    exact Option.some.inj hc ▸ hf.choose_spec
  have hv : ∀ f c, Φ f = some c → ∃ w, f w = c := fun f c hc ↦ by
    obtain ⟨y, -, hy⟩ := hΦ f c hc (Classical.arbitrary W)
    exact ⟨y, hy⟩
  refine ⟨Φ, hv, fun f g hfg c hf hg ↦ ?_, fun f g S hf hg hS hfg ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hv g c hg
    exact (hΦ f c hf).ne hfg w hw
  · refine (h f g S hf hg hS hfg).imp (fun h ↦ ?_) fun h ↦ ?_ <;> simp [Φ, h]

theorem HasTouchingFamily.hasPartialSelector (h : HasTouchingFamily H b) :
    HasPartialSelector H b := fun N ↦ by
  classical
  obtain ⟨D, hD, h⟩ := h
  let Φ : (W → Fin N) → Option (Fin N) := fun f ↦
    if hf : ∃ c, ∃ X ∈ D, ∀ x ∈ X, f x = c then some hf.choose else none
  have hΦ : ∀ f c, Φ f = some c → ∃ X ∈ D, ∀ x ∈ X, f x = c := by
    intro f c hc
    simp only [Φ] at hc
    split_ifs at hc with hf
    exact Option.some.inj hc ▸ hf.choose_spec
  refine ⟨Φ, fun f c hc ↦ ?_, fun f g hfg c hf hg ↦ ?_, fun f g S hf _ hS _ ↦ .inl ?_⟩
  · obtain ⟨X, hX, h1⟩ := hΦ f c hc
    obtain ⟨x, hx, -⟩ := hD X hX X hX
    exact ⟨x, h1 x hx⟩
  · obtain ⟨X, hX, h1⟩ := hΦ f c hf
    obtain ⟨Y, hY, h2⟩ := hΦ g c hg
    obtain ⟨x, hx, y, hy, hxy⟩ := hD X hX Y hY
    exact hfg hxy ((h1 x hx).trans (h2 y hy).symm)
  · obtain ⟨X, hX, c, hc⟩ := h N f S hf hS
    have : ∃ c, ∃ X ∈ D, ∀ x ∈ X, f x = c := ⟨c, X, hX, hc⟩
    simp [Φ, this]

/-- **Joins with partial selectors.** If `G` has a selector at level `a` and `H` has a partial
selector at level `b`, then `G ∨ H` has a selector at level `a + b + 1` with the same extra colours.
-/
theorem _root_.GraphCity.Selector.HasSelector.join_partial (hG : HasSelector G a E)
    (hH : HasPartialSelector H b) : HasSelector (join G H) (a + b + 1) E := fun N ↦ by
  classical
  obtain ⟨Ψ, h1, h2⟩ := hG N
  obtain ⟨Φ, k1, k2, k3⟩ := hH N
  -- a colour which occurs on both sides
  let Common : (V ⊕ W → Fin N) → Prop := fun F ↦ ∃ c, ∃ x y, F (.inl x) = c ∧ F (.inr y) = c
  let Θ : (V ⊕ W → Fin N) → Fin N ⊕ E := fun F ↦ if hF : Common F then .inl hF.choose else
    match Φ (F ∘ .inr) with
    | some c => .inl c
    | none => Ψ (F ∘ .inl)
  have hcom : ∀ F, Common F → ∃ c, Θ F = .inl c ∧ ∃ x y, F (.inl x) = c ∧ F (.inr y) = c := by
    intro F hF
    exact ⟨_, by simp only [Θ, hF, dite_true], hF.choose_spec⟩
  have hsome : ∀ F, ¬ Common F → ∀ c, Φ (F ∘ .inr) = some c → Θ F = .inl c := by
    intro F hF c hc
    simp only [Θ, hF, dite_false, hc]
  have hnone : ∀ F, ¬ Common F → Φ (F ∘ .inr) = none → Θ F = Ψ (F ∘ .inl) := by
    intro F hF hc
    simp only [Θ, hF, dite_false, hc]
  have hmem : ∀ F c, Θ F = .inl c → ∃ x, F x = c := by
    intro F c hc
    by_cases hF : Common F
    · obtain ⟨d, hd, x, -, hx, -⟩ := hcom F hF
      exact ⟨.inl x, hx.trans (Sum.inl_injective (hd.symm.trans hc))⟩
    rcases hd : Φ (F ∘ .inr) with _ | d
    · obtain ⟨x, hx⟩ := h1 _ c ((hnone F hF hd).symm.trans hc)
      exact ⟨.inl x, hx⟩
    · obtain ⟨y, hy⟩ := k1 _ d hd
      exact ⟨.inr y, hy.trans (Sum.inl_injective ((hsome F hF d hd).symm.trans hc))⟩
  have key : ∀ F F' : V ⊕ W → Fin N, (∀ ⦃u v⦄, (join G H).Adj u v → F u ≠ F' v) →
      Common F → Θ F ≠ Θ F' := by
    intro F F' hFF' hF he
    obtain ⟨c, hc, x, y, hx, hy⟩ := hcom F hF
    obtain ⟨z | z, hz⟩ := hmem F' c (he.symm.trans hc)
    · exact hFF' join_adj_inr_inl (hy.trans hz.symm)
    · exact hFF' join_adj_inl_inr (hx.trans hz.symm)
  refine ⟨Θ, hmem, fun F F' S hF hF' hS hFF' ↦ ?_⟩
  have hF'F : ∀ ⦃u v⦄, (join G H).Adj u v → F' u ≠ F v := fun u v huv ↦ (hFF' huv.symm).symm
  by_cases hs : Common F
  · exact key F F' hFF' hs
  by_cases hs' : Common F'
  · exact (key F' F hF'F hs').symm
  -- a value chosen on `H` differs from a value chosen on `G`
  have mixed : ∀ F F' : V ⊕ W → Fin N, (∀ ⦃u v⦄, (join G H).Adj u v → F u ≠ F' v) →
      ¬ Common F → ¬ Common F' → ∀ c, Φ (F ∘ .inr) = some c → Φ (F' ∘ .inr) = none →
        Θ F ≠ Θ F' := by
    intro F F' hFF' hs hs' c hc hn he
    rw [hsome F hs c hc, hnone F' hs' hn] at he
    obtain ⟨x, hx⟩ := h1 _ c he.symm
    obtain ⟨y, hy⟩ := k1 _ c hc
    exact hFF' join_adj_inr_inl (hy.trans hx.symm)
  rcases hd : Φ (F ∘ .inr) with _ | d <;> rcases hd' : Φ (F' ∘ .inr) with _ | d'
  · rw [hnone F hs hd, hnone F' hs' hd']
    -- the colours used on `G` and on `H`
    let A := S.filter fun c ↦ ∃ x, F (.inl x) = c ∨ F' (.inl x) = c
    let B := S.filter fun c ↦ ∃ y, F (.inr y) = c ∨ F' (.inr y) = c
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro c hcA hcB
      obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hcA
      obtain ⟨-, y, hy⟩ := Finset.mem_filter.1 hcB
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hs ⟨c, x, y, hx, hy⟩
      · exact hFF' join_adj_inl_inr (hx.trans hy.symm)
      · exact hFF' join_adj_inr_inl (hy.trans hx.symm)
      · exact hs' ⟨c, x, y, hx, hy⟩
    have hcard : A.card + B.card ≤ a + b + 1 := by
      rw [← Finset.card_union_of_disjoint hAB]
      exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans hS
    have hB : ¬ B.card ≤ b := by
      intro hB
      rcases k3 (F ∘ Sum.inr) (F' ∘ Sum.inr) B
        (fun y ↦ Finset.mem_filter.2 ⟨hF _, y, Or.inl rfl⟩)
        (fun y ↦ Finset.mem_filter.2 ⟨hF' _, y, Or.inr rfl⟩) hB
        (fun _ _ h ↦ hFF' (join_adj_inr.2 h)) with h | h
      · exact h hd
      · exact h hd'
    exact h2 (F ∘ Sum.inl) (F' ∘ Sum.inl) A
      (fun x ↦ Finset.mem_filter.2 ⟨hF _, x, Or.inl rfl⟩)
      (fun x ↦ Finset.mem_filter.2 ⟨hF' _, x, Or.inr rfl⟩) (by omega)
      fun _ _ h ↦ hFF' (join_adj_inl.2 h)
  · exact (mixed F' F hF'F hs' hs d' hd' hd).symm
  · exact mixed F F' hFF' hs hs' d hd hd'
  · rw [hsome F hs d hd, hsome F' hs' d' hd']
    exact fun he ↦ k2 _ _ (fun _ _ h ↦ hFF' (join_adj_inr.2 h)) d hd
      (Sum.inl_injective he ▸ hd')

end

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n b : ℕ} {E : Type*}

/-- Let `G` have a selector at level `χ(G) - 1` and let `H` have a partial selector at level
`χ(H) - 1`. Then `G ∨ H` is persistent. -/
theorem persistent_join_of_partialSelector [IsEmpty E] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : HasSelector G n E) (hH : H.chromaticNumber = (b + 1 : ℕ))
    (hr : HasPartialSelector H b) : Persistent (join G H) := by
  refine persistent_of_hasSelector (n := n + b + 1) ?_ (h.join_partial hr)
  rw [chromaticNumber_join, hG, hH]
  push_cast
  ring

/-- **Joins with a `4`-chromatic graph.** If `G` is finite with `χ(G) = 4` and `H` has a partial
selector at level `χ(H) - 1`, for example a touching family of sets, then `G ∨ H` is persistent. -/
theorem persistent_join_four_of_partialSelector [Finite V] (hG : G.chromaticNumber = 4)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : HasPartialSelector H b) :
    Persistent (join G H) := by
  have hG : G.chromaticNumber = (3 + 1 : ℕ) := by rw [hG]; rfl
  exact persistent_join_of_partialSelector hG
    (hasSelector_three (chromaticNumber_eq_succ_iff.1 hG).2) hH hr

/-- The join of a persistent graph `G` which has a clique of size `χ(G) - 1` with a graph which has
a partial selector is persistent. -/
theorem Persistent.join_partial [Finite V] (h : Persistent G)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) {Q : Finset V} (hQ : G.IsNClique n Q)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : HasPartialSelector H b) :
    Persistent (join G H) :=
  persistent_join_of_partialSelector (E := Empty) hG (h.hasSelector hG hQ) hH hr

/-- The join of a `4`-chromatic graph and an expanding graph is persistent. -/
theorem persistent_join_four_of_expanding [Finite V] [Fintype W] (hG : G.chromaticNumber = 4)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (h : Expanding H b) : Persistent (join G H) :=
  persistent_join_four_of_partialSelector hG hH h.hasTouchingFamily.hasPartialSelector

end HedetniemiCompatible
