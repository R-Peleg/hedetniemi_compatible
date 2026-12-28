/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Repair
import HedetniemiCompatible.Threshold

/-!
# Conjecture: joins and cones of compatible graphs are compatible

**Status: open.**

* `ConeConjecture`: if `G` is compatible, so is the cone `G ∨ K_1`. This is Conjecture 2 of the note
  *Hedetniemi compatible graphs*.
* `JoinConjecture`: if `G` and `H` are compatible, so is `G ∨ H`.
* `SelectorConjecture`: every compatible graph has a selector at level `χ(G) - 1`.

Proved here: `JoinConjecture → ConeConjecture` and `SelectorConjecture → ConeConjecture`.

Partial results: the cone conjecture holds for `G` if one of the following is true.

* `χ(G) ≤ 4` (`compatible_cone_of_chromaticNumber_le_four`).
* `ω(G) ≥ χ(G) - 1` (`Compatible.cone_of_isNClique`).
* More generally, `G` contains a clique of size `χ(G) - 4` completely joined to a connected
  non-bipartite subgraph (`Compatible.cone_of_hasHub`). For `χ(G) = 5` this means that `G` contains
  an odd wheel.
* `G` has a selector (`compatible_cone_of_hasSelector`), for example `G` is robust.
* `G` satisfies the hypothesis of the expansion or the skeleton theorem (`Expanding.cone`,
  `SkeletonCondition.cone`).

The converse of the cone conjecture is false: `exists_compatible_cone_not_compatible`.

`SelectorConjecture` has a price: it implies that some graph has no compatible iterated cone, see
`SelectorConjecture.not_repairStatement` in `Repair.lean`.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity GraphCity.Join GraphCity.Selector

/-- **Conjecture (open).** The cone over a compatible graph is compatible. -/
def ConeConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Compatible G → Compatible (cone G)

/-- **Conjecture (open).** The join of two compatible graphs is compatible. -/
def JoinConjecture : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
    Compatible G → Compatible H → Compatible (join G H)

/-- **Conjecture (open).** Compatible graphs have selectors: the `n`-colourings of the graphs
`K_n ^ G` for different palettes can be chosen consistently. -/
def SelectorConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (n : ℕ), G.chromaticNumber = (n + 1 : ℕ) →
    Compatible G → HasSelector G n Empty

theorem JoinConjecture.coneConjecture (h : JoinConjecture) : ConeConjecture := fun V _ G hG ↦
  h V PUnit G ⊥ hG (compatible_of_chromaticNumber_le_four (by
    rw [chromaticNumber_bot]
    norm_num))

universe u

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- The cone over a graph with a selector is compatible. -/
theorem compatible_cone_of_hasSelector (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : HasSelector G n Empty) : Compatible (cone G) := by
  have h1 := compatible_join_top_of_hasSelector (j := 1) hG h (by simp)
  exact (compatible_congr ⟨Sum.elim .inl fun _ ↦ .inr PUnit.unit, by
    rintro (v | i) (w | i') h
    · exact join_adj_inl.2 (join_adj_inl.1 h)
    · exact join_adj_inl_inr
    · exact join_adj_inr_inl
    · exact absurd (Subsingleton.elim i i') (join_adj_inr.1 h)⟩
    ⟨Sum.elim .inl fun _ ↦ .inr 0, by
    rintro (v | i) (w | i') h
    · exact join_adj_inl.2 (join_adj_inl.1 h)
    · exact join_adj_inl_inr
    · exact join_adj_inr_inl
    · exact absurd (join_adj_inr.1 h) (by simp)⟩).1 h1

/-- The cone conjecture for `χ(G) ≤ 4`. -/
theorem compatible_cone_of_chromaticNumber_le_four [Finite V] (h : G.chromaticNumber ≤ 4) :
    Compatible (cone G) := by
  rcases h.lt_or_eq with h | h
  · refine compatible_of_chromaticNumber_le_four ?_
    rw [chromaticNumber_join, chromaticNumber_bot]
    exact Order.add_one_le_of_lt h
  · have h : G.chromaticNumber = (3 + 1 : ℕ) := by rw [h]; rfl
    exact compatible_cone_of_hasSelector h
      (hasSelector_three (chromaticNumber_eq_succ_iff.1 h).2)

/-- The cone conjecture for graphs with a clique of size `χ(G) - 1`. -/
theorem _root_.HedetniemiCompatible.Compatible.cone_of_isNClique [Finite V] (h : Compatible G)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) {Q : Finset V} (hQ : G.IsNClique n Q) :
    Compatible (cone G) :=
  compatible_cone_of_hasSelector hG (h.hasSelector hG hQ)

/-- The cone conjecture for graphs which contain a clique of size `χ(G) - 4` completely joined to a
connected non-bipartite subgraph. -/
theorem _root_.HedetniemiCompatible.Compatible.cone_of_hasHub [Finite V] {m : ℕ} (h : Compatible G)
    (hG : G.chromaticNumber = (m + 3 + 1 : ℕ)) (hhub : HasHub G m) : Compatible (cone G) :=
  compatible_cone_of_hasSelector hG (h.hasSelector_of_hasHub hG hhub)

theorem SelectorConjecture.coneConjecture (h : SelectorConjecture) : ConeConjecture := by
  intro V _ G hG
  cases isEmpty_or_nonempty V
  · exact compatible_cone_of_chromaticNumber_le_four (by simp)
  · obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
    exact compatible_cone_of_hasSelector hn (h V G n hn hG)

end HedetniemiCompatible.Conjectures
