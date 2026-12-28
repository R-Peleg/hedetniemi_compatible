/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.EventualCones
import HedetniemiCompatible.Repair

/-!
# Conjecture: joins and cones of compatible graphs are compatible

**Status: open.**

* `ConeConjecture`: if `G` is compatible, so is the cone `G ∨ K_1`. This is Conjecture 2 of the note
  *Hedetniemi compatible graphs*.
* `JoinConjecture`: if `G` and `H` are compatible, so is `G ∨ H`.

Proved here: `JoinConjecture → ConeConjecture`.

Partial results: the cone conjecture holds for `G` if one of the following is true.

* `χ(G) ≤ 4` (`compatible_cone_of_chromaticNumber_le_four`).
* `ω(G) ≥ χ(G) - 1` (`Compatible.cone_of_isNClique`).
* More generally, `G` contains a clique of size `χ(G) - 4` completely joined to a connected
  non-bipartite subgraph (`Compatible.cone_of_hasHub`). For `χ(G) = 5` this means that `G` contains
  an odd wheel.
* `G` has a selector (`compatible_cone_of_hasSelector`), for example `G` is robust.
* `G` satisfies the hypothesis of the expansion or the skeleton theorem (`Expanding.cone`,
  `SkeletonCondition.cone`).

**Only boundedly many cones are open.** If `G` is compatible, then `G ∨ K_j` is compatible for all
`j ≥ J(χ(G))` (`exists_forall_compatible_join_top`). For `χ(G) = 5` one can take `J = 8`, and the
cone conjecture is open only if all neighbourhoods in `G` are bipartite, and no odd cycle of `G` has
the property that any four of its vertices have a common neighbour
(`Compatible.of_not_compatible_join_top`). Triangle-free graphs are the main open case.

The converse of the cone conjecture is false: `exists_compatible_cone_not_compatible`.

Selectors do not settle the conjecture. It is false that every compatible graph has a selector:
`exists_compatible_not_hasSelector`.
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

end HedetniemiCompatible.Conjectures
