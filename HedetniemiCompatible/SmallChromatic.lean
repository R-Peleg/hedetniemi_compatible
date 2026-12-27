/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Characterization
import GraphCity.Products.ElZaharSauer

/-!
# Graphs of chromatic number at most four are compatible

M. El-Zahar, N. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
Combinatorica 5 (1985) 121–126.

X. Zhu's survey (arXiv:2502.16078, 2025) states the result as "Hedetniemi's conjecture holds for
`n ≤ 3`". There `n` is the number of colours of the *product* in "if neither `G` nor `H` is
`n`-colourable, then `G × H` is not `n`-colourable". So it covers `χ(G) ≤ 4`, not only `χ(G) ≤ 3`.
Four is best possible, by C. Tardif, *The chromatic number of the product of 5-chromatic graphs can
be 4*, Combinatorica 43 (2023).
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- **El-Zahar–Sauer 1985.** Every graph of chromatic number at most `4` is compatible. -/
theorem compatible_of_chromaticNumber_le_four (h : G.chromaticNumber ≤ 4) : Compatible G := by
  have h4 : G.Colorable 4 := chromaticNumber_le_iff_colorable.1 (by exact_mod_cast h)
  rw [compatible_iff_forall_colorable]
  intro n hn W _ H hGH
  have hn3 : n ≤ 3 := by
    by_contra hlt
    exact hn (h4.mono (by omega))
  exact (ElZaharSauer.colorable_of_le_three hn3 hGH).resolve_left hn

/-- The case `χ(G) ≤ 3`. -/
theorem compatible_of_chromaticNumber_le_three (h : G.chromaticNumber ≤ 3) : Compatible G :=
  compatible_of_chromaticNumber_le_four (h.trans (by norm_num))

/-- The literal form of the question: if `χ(G) ≤ 4` and `χ(H) > χ(G)`, then `χ(G × H) = χ(G)`. -/
theorem weaklyCompatible_of_chromaticNumber_le_four (h : G.chromaticNumber ≤ 4) :
    WeaklyCompatible G := (compatible_of_chromaticNumber_le_four h).weaklyCompatible

/-- A graph that takes part in a counterexample has chromatic number at least `5`. -/
theorem five_le_chromaticNumber_of_not_compatible (h : ¬ Compatible G) :
    5 ≤ G.chromaticNumber := by
  by_contra hlt
  refine h (compatible_of_chromaticNumber_le_four ?_)
  rw [not_le, show (5 : ℕ∞) = 4 + 1 by norm_num] at hlt
  exact Order.le_of_lt_add_one hlt

end HedetniemiCompatible
