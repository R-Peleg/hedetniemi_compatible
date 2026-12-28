/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorSweep
import HedetniemiCompatible.Conjectures.Cone
import HedetniemiCompatible.Threshold

/-!
# Question: does every graph have a compatible iterated cone?

**Status: open.** We have no opinion about the answer.

* `RepairStatement`: for every finite graph `G` there is `j` such that `G ∨ K_j` is compatible.

Partial results:

* it holds for `G` if `G` has a selector at level `χ(G) - 1` with finitely many extra colours
  (`compatible_join_top_of_hasSelector`);
* so it holds for connected graphs with `χ(G) = 5` in which no independent set separates two odd
  cycles (`exists_compatible_join_top`), for example for the incompatible graphs `K(2 k + 3, k)`;
* it holds if `G` contains a clique of size `χ(G) - 4` completely joined to a connected
  non-bipartite subgraph (`exists_compatible_join_top_of_hasHub`), so if `ω(G) ≥ χ(G) - 1`, or if
  `χ(G) = 5` and `G` contains an odd wheel (`exists_compatible_join_top_of_wheel`). Then the least
  `j` is known: `compatible_join_top_iff_of_hasHub`.

**Selectors are not enough.** The shift graphs of `5`-tuples have no selector at levels `n ≥ 4`, for
any finite set of extra colours. So no iterated cone over them has a selector
(`exists_join_top_not_hasSelector`). Hence the repair statement and `SelectorConjecture` are not
both true (`SelectorConjecture.not_repairStatement`). Shift graphs are the natural candidates for
graphs without compatible iterated cones.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity GraphCity.Join GraphCity.Selector

/-- **Question (open).** Every finite graph has a compatible iterated cone. -/
def RepairStatement : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), ∃ j : ℕ,
    Compatible (join G (⊤ : SimpleGraph (Fin j)))

/-- The statement holds for connected `5`-chromatic graphs in which no independent set separates two
odd cycles. -/
theorem exists_compatible_join_top {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hχ : G.chromaticNumber = 5) (hsep : Unseparated G) :
    ∃ j : ℕ, Compatible (join G (⊤ : SimpleGraph (Fin j))) := by
  have := Fintype.ofFinite V
  exact ⟨_, compatible_join_top_of_unseparated hG hχ hsep le_rfl⟩

/-- The statement holds if `G` contains a clique of size `χ(G) - 4` completely joined to a connected
non-bipartite subgraph. -/
theorem exists_compatible_join_top_of_hasHub {V : Type} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hG : G.chromaticNumber = (m + 3 + 1 : ℕ)) (hhub : HasHub G m) :
    ∃ j : ℕ, Compatible (join G (⊤ : SimpleGraph (Fin j))) := by
  have := Fintype.ofFinite V
  exact ⟨_, compatible_join_top_of_hasHub hG hhub (Nat.le_add_left _ _)⟩

/-- The statement holds for `5`-chromatic graphs which contain an odd wheel, that is, in which some
neighbourhood is not bipartite. -/
theorem exists_compatible_join_top_of_wheel {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.chromaticNumber = 5) {x : V} (hx : ¬ (G.induce (G.neighborSet x)).Colorable 2) :
    ∃ j : ℕ, Compatible (join G (⊤ : SimpleGraph (Fin j))) :=
  exists_compatible_join_top_of_hasHub (m := 1) (by rw [hG]; rfl) (hasHub_one hx)

/-- There is a finite graph `G` such that no iterated cone over `G` has a selector at the level one
below its chromatic number. -/
theorem exists_join_top_not_hasSelector : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (n : ℕ),
    G.chromaticNumber = (n + 1 : ℕ) ∧
      ∀ j : ℕ, ¬ HasSelector (join G (⊤ : SimpleGraph (Fin j))) (n + j) Empty := by
  obtain ⟨V, _, G, hG, h⟩ := exists_not_hasSelector 4
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty 4)
  obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
  have h4 : 4 ≤ n := by
    by_contra hlt
    exact hG ((chromaticNumber_eq_succ_iff.1 hn).1.mono (by omega))
  exact ⟨V, inferInstance, G, n, hn, fun j hj ↦ h (Fin j) n h4 hj.of_join_top⟩

/-- **At least one of the two statements is false**: either some compatible graph has no selector,
or some graph has no compatible iterated cone. -/
theorem SelectorConjecture.not_repairStatement (h : SelectorConjecture) : ¬ RepairStatement := by
  intro hr
  obtain ⟨V, _, G, n, hn, hsel⟩ := exists_join_top_not_hasSelector
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact (chromaticNumber_eq_succ_iff.1 hn).2 (.of_isEmpty n)
  obtain ⟨j, hj⟩ := hr V G
  exact hsel j (h _ _ (n + j) (chromaticNumber_join_top hn j) hj)

end HedetniemiCompatible.Conjectures
