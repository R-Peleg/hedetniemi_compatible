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

* `Persistent G`: `χ(G × H) = min (χ G) (χ H)` for *every* finite `H`.
* `WeaklyPersistent G`: `χ(G × H) = χ G` for every finite `H` with `χ H ≥ χ G`.

They are equivalent for finite `G`: see `weaklyPersistent_iff_persistent` in
`Characterization.lean`. The second only looks at `H` of chromatic number at least `χ G`.

The term *persistent* is due to N. W. Sauer and X. Zhu, *An approach to Hedetniemi's conjecture*, J.
Graph Theory 16 (1992). They fix `n` and call a graph `G` with `χ G > n` persistent if `χ(G × H) =
n + 1` for all `H` with `χ H = n + 1`. This is `GraphCity.Persistence.Persistent G n`. For `n = χ G -
1` it is equivalent to `Persistent G`: see `persistent_iff_persistentAt` in `RandomGraphs.lean`.
Earlier versions of this project said *compatible* instead of *persistent*.

Which graphs are persistent is raised as an open problem in Section 6 of X. Zhu, *A survey on
Hedetniemi's conjecture*, arXiv:2502.16078 (2025).
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity.Categorical

universe u

/-- `G` never takes part in a counterexample to Hedetniemi's conjecture. -/
def Persistent {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
    (product G H).chromaticNumber = min G.chromaticNumber H.chromaticNumber

/-- For every finite `H` with `χ H ≥ χ G`, `χ(G × H) = χ G`. -/
def WeaklyPersistent {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), G.chromaticNumber ≤ H.chromaticNumber →
    (product G H).chromaticNumber = G.chromaticNumber

theorem Persistent.weaklyPersistent {V : Type u} {G : SimpleGraph V} (h : Persistent G) :
    WeaklyPersistent G := fun W _ H hle ↦ by rw [h W H, min_eq_left hle]

end HedetniemiCompatible
