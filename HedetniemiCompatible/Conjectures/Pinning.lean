/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Hajos

/-!
# Conjecture: pinned-incompatible critical graphs with few colours

**Status: open.** This is Conjecture 5 of the note *Hedetniemi compatible graphs*.

* `PinningConjecture`: for every `n ≥ 4` some `(n + 1)`-critical graph is pinned-incompatible at
  some vertex.
* `CliqueConjecture`: for every `n ≥ 4` some `(n + 1)`-critical nonpersistent graph contains `K_n`.
  The note derives it from the first conjecture.

Partial results:

* the two conjectures are equivalent, for each `n` (`pinningConjecture_iff_cliqueConjecture`);
* both hold for all large `n` (`exists_critical_pinnedIncompatible`,
  `exists_critical_not_persistent_clique`).

So the first open case, `n = 4`, asks if every `5`-critical graph which contains `K_4` is
persistent.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity GraphCity.HajosSum GraphCity.Pinned

/-- **Conjecture (open).** For every `n ≥ 4` some `(n + 1)`-critical graph is pinned-incompatible.
-/
def PinningConjecture : Prop := ∀ n ≥ 4, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (x : V),
  IsCritical G n ∧ PinnedIncompatible n G x

/-- **Conjecture (open).** For every `n ≥ 4` some `(n + 1)`-critical nonpersistent graph contains an
`n`-clique. -/
def CliqueConjecture : Prop := ∀ n ≥ 4, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
  IsCritical G n ∧ ¬ Persistent G ∧ ∃ Q : Finset V, G.IsNClique n Q

/-- The two conjectures are equivalent. -/
theorem pinningConjecture_iff_cliqueConjecture : PinningConjecture ↔ CliqueConjecture :=
  forall₂_congr fun _ hn ↦ exists_pinned_iff_exists_clique (by omega)

end HedetniemiCompatible.Conjectures
