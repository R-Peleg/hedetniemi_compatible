/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorSharedHub
import HedetniemiCompatible.Threshold

/-!
# Cones over graphs in which four vertices of an odd cycle have a common neighbour

Let `χ(G) = m + 5`. Suppose that `G` contains a clique `Q` of size `m` completely joined to a
connected non-bipartite subgraph on a set `U`, such that any four vertices of `U` have a common
neighbour adjacent to all of `Q` (`GraphCity.Selector.HasSharedHub`). For `χ(G) = 5` this means that
any four vertices of `U` have a common neighbour. An odd wheel is the special case where this is
always the same vertex, but there are such graphs without odd wheels.

* `persistent_join_top_iff_of_hasSharedHub`: `G ∨ K_j` is persistent iff `χ(K_{m + 4} ^ G) ≤ m + 4 +
  j`.
* `Persistent.join_robust_of_hasSharedHub`: if `G` is persistent, so are its joins with robust
  graphs.

We did not find these statements in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join
  GraphCity.Selector

universe u

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {m n b j : ℕ} {E : Type*}

/-- **The exact number of cone vertices for graphs with a shared hub.** -/
theorem persistent_join_top_iff_of_hasSharedHub [Finite V]
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) ↔
      (colorGraph (m + 4) G).Colorable (m + 4 + j) :=
  ⟨Persistent.colorGraph_colorable_add hG, fun h ↦ persistent_join_top_of_hasSelector hG
    (hhub.hasSelector (chromaticNumber_eq_succ_iff.1 hG).2 h) (by simp)⟩

/-- A persistent graph with a shared hub has a selector. -/
theorem Persistent.hasSelector_of_hasSharedHub [Finite V] (h : Persistent G)
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m) :
    HasSelector G (m + 4) E := by
  have h1 : HasSelector G (m + 4) (Fin 0) := hhub.hasSelector (chromaticNumber_eq_succ_iff.1 hG).2
    ((persistent_iff_colorGraph hG).1 h)
  exact h1.map ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Persistence passes to joins with robust graphs, for graphs with a shared hub. -/
theorem Persistent.join_robust_of_hasSharedHub [Finite V] [Nonempty W] (h : Persistent G)
    (hG : G.chromaticNumber = (m + 4 + 1 : ℕ)) (hhub : HasSharedHub G m)
    (hH : H.chromaticNumber = (b + 1 : ℕ)) (hr : Robust H b) : Persistent (join G H) :=
  persistent_join_of_hasSelector (E := Empty) hG (h.hasSelector_of_hasSharedHub hG hhub) hH hr

end HedetniemiCompatible
