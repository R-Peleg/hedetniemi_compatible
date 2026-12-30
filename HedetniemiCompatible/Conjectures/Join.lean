/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.EventualCones

/-!
# Conjecture: joins of persistent graphs are persistent

**Status: open.**

* `JoinConjecture`: if `G` and `H` are persistent, so is `G ∨ H`.

The case `H = K_1` was the cone conjecture, Conjecture 2 of the note *Hedetniemi compatible graphs*.
It is true: see `Persistent.cone` in `EventualCones.lean`.

Partial results. The join `G ∨ H` of persistent graphs is persistent if one of the following is
true.

* `H` contains a clique of size `χ(H)` (`Persistent.join_of_isClique`), for example `H` is
  bipartite.
* `G` has a selector and `H` is `(χ(H) - 1)`-robust (`persistent_join_of_hasSelector`).

The converse is false, already for `H = K_1`: `exists_persistent_cone_not_persistent`.

Selectors do not settle the conjecture. It is false that every persistent graph has a selector:
`exists_persistent_not_hasSelector`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Join

universe u

/-- The join of a persistent graph with a graph `H` which contains a clique of size `χ(H)` is
persistent. -/
theorem Persistent.join_of_isClique {V W : Type u} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : Persistent G) {Q : Finset W} (hQ : H.IsClique Q)
    (hH : H.chromaticNumber ≤ Q.card) : Persistent (join G H) := by
  classical
  let e := Q.equivFin.symm
  refine (h.join_top Q.card).of_hom (G' := join G H)
    ⟨Sum.elim .inl fun i ↦ .inr (e i : W), fun {x y} hxy ↦ ?_⟩ ?_
  · rcases x with v | i <;> rcases y with w | i'
    · exact join_adj_inl.2 (join_adj_inl.1 hxy)
    · exact join_adj_inl_inr
    · exact join_adj_inr_inl
    · exact join_adj_inr.2 (hQ (e i).2 (e i').2 fun he ↦
        join_adj_inr.1 hxy (e.injective (Subtype.ext he)))
  · rw [chromaticNumber_join, chromaticNumber_join, chromaticNumber_top, Fintype.card_fin]
    gcongr

namespace Conjectures

/-- **Conjecture (open).** The join of two persistent graphs is persistent. -/
def JoinConjecture : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
    Persistent G → Persistent H → Persistent (join G H)

end Conjectures

end HedetniemiCompatible
