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

Two formulations are given:

* `Compatible G`: `χ(G × H) = min (χ G) (χ H)` for *every* finite `H`.
* `WeaklyCompatible G`: `χ(G × H) = χ G` for every finite `H` with `χ H ≥ χ G`.

They are equivalent for finite `G`: see `weaklyCompatible_iff_compatible` in
`Characterization.lean`. The second only looks at `H` of chromatic number at least `χ G`. Sauer and
Zhu call this property *persistent*.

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

/-- For every finite `H` with `χ H ≥ χ G`, `χ(G × H) = χ G`. -/
def WeaklyCompatible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), G.chromaticNumber ≤ H.chromaticNumber →
    (product G H).chromaticNumber = G.chromaticNumber

theorem Compatible.weaklyCompatible {V : Type u} {G : SimpleGraph V} (h : Compatible G) :
    WeaklyCompatible G := fun W _ H hle ↦ by rw [h W H, min_eq_left hle]

end HedetniemiCompatible
