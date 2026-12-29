/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Parameters

/-!
# Graphs of the least possible tree-width

The tree-width of a graph is at least `χ(G) - 1`.

* `TreewidthStatement d`: all graphs with tree-width at most `χ(G) - 1 + d` are persistent.
* `not_treewidthStatement_two`: this is false for `d = 2`.
* `treewidthStatement_of_le`: it holds for `χ(G) ≤ 4`, for all `d`.

The cases `d = 0` and `d = 1` are open questions. An equivalent form for `d = 0` is: if `H` is not
`n`-colourable, then the local consistency test with `n + 1` pebbles does not find out that `K_n ^
H` is not `n`-colourable.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity

/-- **Open question for `d ≤ 1`.** Is a graph persistent if its tree-width is at most
`χ(G) - 1 + d`? -/
def TreewidthStatement (d : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (n : ℕ), G.chromaticNumber = (n + 1 : ℕ) →
    EliminationWidthLE G (n + d) → Persistent G

/-- The statement is false for `d = 2`. -/
theorem not_treewidthStatement_two : ¬ TreewidthStatement 2 := by
  intro h
  obtain ⟨V, _, G, h1, h2, h3⟩ := exists_not_persistent_eliminationWidth (χ := 8) le_rfl
  exact h2 (h V G 7 h1 h3)

/-- The statement for a fixed `d` follows from the one for a larger `d`. -/
theorem TreewidthStatement.anti {d e : ℕ} (hde : d ≤ e) (h : TreewidthStatement e) :
    TreewidthStatement d := by
  intro V _ G n hG hw
  obtain ⟨L, G', h1, h2, h3⟩ := hw
  exact h V G n hG ⟨L, G', h1, h2, fun v t ht ↦ (h3 v t ht).trans (by omega)⟩

/-- For chromatic number at most `4` nothing is needed. -/
theorem treewidthStatement_of_le {V : Type} [Finite V] {G : SimpleGraph V} {n : ℕ} (hn : n ≤ 3)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) : Persistent G :=
  persistent_of_chromaticNumber_le_four (by rw [hG]; exact_mod_cast (by omega : n + 1 ≤ 4))

end HedetniemiCompatible.Conjectures
