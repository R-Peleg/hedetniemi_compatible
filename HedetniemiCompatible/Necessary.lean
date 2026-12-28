/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Characterization
import GraphCity.Coloring.Wide
import Mathlib.Data.Finset.Sort

/-!
# Necessary conditions for compatibility

A colouring is *wide* at `ℓ` if no walk of length `ℓ` joins two vertices of the same colour.

* `Compatible.not_isWide`: a compatible graph with `χ ≥ 5` has no colouring with at most `2 ^ k`
  colours which is wide at `4 k + 1`, for any `k ≥ 1`.
* `Compatible.exists_closed_walk`: hence a compatible graph with `χ ≥ 5` on `N` vertices has an odd
  closed walk of length `4 ⌈log₂ N⌉ + 1`, so its odd girth is at most `4 ⌈log₂ N⌉ + 1`.

The input is Tardif's theorem (`GraphCity.Coloring.Wide`). The logarithmic odd girth bound is its
specialization to the colouring giving every vertex its own colour.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Exponential GraphCity.Wide

universe u

variable {V : Type u} {G : SimpleGraph V} {C : Type*} [Fintype C] {k : ℕ} {c : V → C}

/-- A compatible graph of chromatic number at least `5` has no wide colouring with few colours. -/
theorem Compatible.not_isWide [Finite V] (h : Compatible G) (hχ : 5 ≤ G.chromaticNumber)
    (hk : 1 ≤ k) (hC : Fintype.card C ≤ 2 ^ k) : ¬ IsWide G (4 * k + 1) c := by
  intro hc
  cases isEmpty_or_nonempty V
  · simp at hχ
  obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
  have hn4 : 4 ≤ n := by
    rw [hn] at hχ
    have : 5 ≤ n + 1 := by exact_mod_cast hχ
    omega
  exact not_colorable_colorGraph hn4 hk hC hc (chromaticNumber_eq_succ_iff.1 hn).2
    ((compatible_iff_colorGraph hn).1 h)

/-- If every vertex gets its own colour, wideness at `ℓ` means that there is no closed walk of
length `ℓ`. -/
theorem isWide_id_iff {ℓ : ℕ} :
    IsWide G ℓ (id : V → V) ↔ ¬ ∃ (v : V) (p : G.Walk v v), p.length = ℓ := by
  constructor
  · rintro h ⟨v, p, hp⟩
    exact h p hp rfl
  · rintro h v w p hp (rfl : v = w)
    exact h ⟨v, p, hp⟩

theorem one_le_clog {N : ℕ} (h : 2 ≤ N) : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) h

theorem two_le_card [Fintype V] (h : 5 ≤ G.chromaticNumber) : 2 ≤ Fintype.card V := by
  have h1 : (5 : ℕ∞) ≤ Fintype.card V := h.trans G.colorable_of_fintype.chromaticNumber_le
  have h2 : 5 ≤ Fintype.card V := by exact_mod_cast h1
  omega

/-- A compatible graph with `χ ≥ 5` on `N` vertices has a closed walk of the odd length
`4 ⌈log₂ N⌉ + 1`. Equivalently, its odd girth is at most `4 ⌈log₂ N⌉ + 1`. -/
theorem Compatible.exists_closed_walk [Fintype V] (h : Compatible G)
    (hχ : 5 ≤ G.chromaticNumber) :
    ∃ (v : V) (p : G.Walk v v), p.length = 4 * Nat.clog 2 (Fintype.card V) + 1 := by
  by_contra hne
  exact h.not_isWide hχ (one_le_clog (two_le_card hχ)) (Nat.le_pow_clog (by norm_num) _)
    (isWide_id_iff.2 hne)

end HedetniemiCompatible
