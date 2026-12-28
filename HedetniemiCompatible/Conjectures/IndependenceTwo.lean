/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Selector
import Mathlib.Combinatorics.Pigeonhole

/-!
# Conjecture: graphs with independence number two are compatible

**Status: open.** This is Conjecture 4 of the note *Hedetniemi compatible graphs*.

* `IndependenceTwoConjecture`: if `α(G) ≤ 2`, then `G` is compatible.

Partial result (`compatible_of_independence_two`): it holds if `|V(G)| ≥ 2 χ(G) - 1` and any two
disjoint triangles of `G` are joined by an edge. In terms of the complement: `G` is the complement
of a graph without triangles and without `K_{3,3}` which has a matching missing at most one vertex.
In this case `G` has a selector, so joins of `G` with robust graphs are compatible as well.

*Proof.* A map with at most `χ(G) - 1` values is constant on a set of three vertices. Suppose there
are no edges between the sets `X`, `Y` of size at least three. If they had a common vertex `z`, all
other vertices of `X ∪ Y` would be pairwise adjacent, and this gives an edge between `X` and `Y`. So
they are disjoint. As `α(G) ≤ 2`, both are cliques, and there are two disjoint triangles without
edges between them.

Compatibility alone also follows from the expansion theorem of the note (`Expanding.compatible`),
with equal weights on the vertices.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity GraphCity.Selector

universe u

/-- `G` has no independent set of size three. -/
def IndependenceTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- **Conjecture (open).** Finite graphs without independent sets of size three are compatible. -/
def IndependenceTwoConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IndependenceTwo G → Compatible G

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- If `α(G) ≤ 2` and any two disjoint triangles are joined by an edge, then any two sets of at
least three vertices are joined by an edge. -/
theorem exists_adj_of_three_le (hα : IndependenceTwo G)
    (h : ∀ S T : Finset V, G.IsNClique 3 S → G.IsNClique 3 T → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, G.Adj s t) {X Y : Finset V} (hX : 3 ≤ X.card) (hY : 3 ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  classical
  obtain ⟨S, hSX, hS⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨T, hTY, hT⟩ := Finset.exists_subset_card_eq hY
  by_contra hne
  push Not at hne
  have hno : ∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t := fun s hs t ht ↦ hne s (hSX hs) t (hTY ht)
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    -- two further members of `S`, and one of `T`
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
      (by rw [Finset.card_erase_of_mem hzS]; omega : 1 < (S.erase z).card)
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1
      (by rw [Finset.card_erase_of_mem hzT]; omega : 1 < (T.erase z).card)
    rw [Finset.mem_erase] at ha hb hc hd
    -- `z` has no neighbour in `S ∪ T`, so any two other members are adjacent
    have hz : ∀ s ∈ S, ¬ G.Adj z s := fun s hs hzs ↦ hno s hs z hzT hzs.symm
    have hz' : ∀ t ∈ T, ¬ G.Adj z t := fun t ht ↦ hno z hzS t ht
    have key : ∀ s ∈ S, s ≠ z → ∀ t ∈ T, t ≠ z → s = t := by
      intro s hs hsz t ht htz
      by_contra hst
      rcases hα hsz.symm htz.symm hst with h1 | h1 | h1
      · exact hz s hs h1
      · exact hz' t ht h1
      · exact hno s hs t ht h1
    exact hcd ((key a ha.2 ha.1 c hc.2 hc.1).symm.trans (key a ha.2 ha.1 d hd.2 hd.1))
  have hclique : ∀ A B : Finset V, A.card = 3 → 0 < B.card → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → G.IsNClique 3 A := by
    intro A B hA hB hAB hno
    refine ⟨fun a ha a' ha' haa' ↦ ?_, hA⟩
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hB
    have h1 : ∀ a ∈ A, a ≠ b := fun a ha he ↦ Finset.disjoint_left.1 hAB ha (he ▸ hb)
    rcases hα haa' (h1 a ha) (h1 a' ha') with h2 | h2 | h2
    · exact h2
    · exact absurd h2 (hno a ha b hb)
    · exact absurd h2 (hno a' ha' b hb)
  obtain ⟨s, hs, t, ht, hst⟩ := h S T (hclique S T hS (by omega) hdis hno)
    (hclique T S hT (by omega) hdis.symm fun t ht s hs hts ↦ hno s hs t ht hts.symm) hdis
  exact hno s hs t ht hst

theorem hasSelector_of_independence_two [Fintype V] (hα : IndependenceTwo G)
    (hV : 2 * n + 1 ≤ Fintype.card V)
    (h : ∀ S T : Finset V, G.IsNClique 3 S → G.IsNClique 3 T → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, G.Adj s t) : HasSelector G n Empty := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  refine hasSelector_of_touching {X | 3 ≤ (Finset.univ.filter fun v ↦ v ∈ X).card} ?_ ?_
  · intro X hX Y hY
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_of_three_le hα h hX hY
    exact ⟨x, by simpa using hx, y, by simpa using hy, hxy⟩
  · intro N f S hf hS
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ) (t := S) (f := f) (n := 2) (fun v _ ↦ hf v)
      (by rw [Finset.card_univ]; omega)
    exact ⟨{v | f v = c}, Nat.succ_le_of_lt (by simpa using hc), c, fun v hv ↦ hv⟩

/-- The conjecture holds if `|V(G)| ≥ 2 χ(G) - 1` and any two disjoint triangles are joined by an
edge. -/
theorem compatible_of_independence_two [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hα : IndependenceTwo G) (hV : 2 * n + 1 ≤ Fintype.card V)
    (h : ∀ S T : Finset V, G.IsNClique 3 S → G.IsNClique 3 T → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, G.Adj s t) : Compatible G :=
  compatible_of_hasSelector hG (hasSelector_of_independence_two hα hV h)

end HedetniemiCompatible.Conjectures
