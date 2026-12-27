/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Categorical

/-!
# The question

Hedetniemi's conjecture (1966) stated `χ(G × H) = min (χ G) (χ H)` for all finite graphs. It was
disproved by Y. Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. 190 (2019).

**Question.** Which finite graphs `G` never take part in a counterexample?

"Never take part in a counterexample" can be read in two ways, and both are formalized:

* `Compatible G`: `χ(G × H) = min (χ G) (χ H)` for *every* finite `H`.
* `WeaklyCompatible G`: `χ(G × H) = χ G` for every finite `H` with `χ H > χ G`.

`Compatible` implies `WeaklyCompatible` (`Compatible.weaklyCompatible`). In terms of the graph
`K_n ^ G` of all `n`-colourings, with `n = χ(G) - 1`, the first says `χ(K_n ^ G) ≤ n` and the second
says `χ(K_n ^ G) ≤ n + 1`; see `Characterization.lean`. We do not know whether they are equivalent.

Which graphs are compatible is raised as an open problem in Section 6 of X. Zhu, *A survey on
Hedetniemi's conjecture*, arXiv:2502.16078 (2025).
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity.Categorical

universe u

/-- `G` never takes part in a counterexample to Hedetniemi's conjecture. -/
def Compatible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
    (product G H).chromaticNumber = min G.chromaticNumber H.chromaticNumber

/-- For every finite `H` of larger chromatic number, `χ(G × H) = χ G`. -/
def WeaklyCompatible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), G.chromaticNumber < H.chromaticNumber →
    (product G H).chromaticNumber = G.chromaticNumber

theorem Compatible.weaklyCompatible {V : Type u} {G : SimpleGraph V} (h : Compatible G) :
    WeaklyCompatible G := fun W _ H hlt ↦ by rw [h W H, min_eq_left hlt.le]

end HedetniemiCompatible
