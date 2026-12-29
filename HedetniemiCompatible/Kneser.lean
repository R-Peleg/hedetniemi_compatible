/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Families.KneserWide
import HedetniemiCompatible.Necessary

/-!
# Kneser graphs of large order are nonpersistent

Let `K(m, k)` be the Kneser graph, with `χ(K(m, k)) = m - 2 k + 2` (Lovász).

* `not_persistent_of_hom_kneser`: if `((4 j + 5) r)² < 2 ^ j ≤ 2 k + r`, then every finite graph
  with chromatic number at least `5` which maps to `K(2 k + r, k)` is nonpersistent.
* `not_persistent_kneser`: for `r ≥ 3` and all large `k`, `K(2 k + r, k)` is nonpersistent.
* `not_persistent_kneser_three`: `K(2 k + 3, k)`, of chromatic number `5`, is nonpersistent for all
  `k ≥ 32767`.
* `exists_not_persistent_large_odd_girth`: there are nonpersistent graphs of any chromatic number
  `n ≥ 5` and arbitrarily large odd girth.

The first theorem also applies to the Schrijver graph `SG(2 k + r, k)`, a subgraph of
`K(2 k + r, k)` which has the same chromatic number (A. Schrijver, *Vertex-critical subgraphs of
Kneser-graphs*, Nieuw Arch. Wisk. 26 (1978) 454–461; not formalized here). Lovász's topological
lower bound for the chromatic number is attained by Kneser graphs, so equality in it is not
sufficient for persistence.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Kneser GraphCity.Wide

variable {k r j : ℕ}

/-- Finite graphs with chromatic number at least `5` which map to `K(2 k + r, k)` are nonpersistent,
if `k` is large. -/
theorem not_persistent_of_hom_kneser {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : 5 ≤ G.chromaticNumber) (f : G →g kneser (2 * k + r) k)
    (h : ((4 * j + 5) * r) ^ 2 < 2 ^ j) (hj : 2 ^ j ≤ 2 * k + r) : ¬ Persistent G := by
  intro hc
  obtain ⟨c, hwide⟩ := exists_isWide (m := 2 * k + r) (k := k) (j := j) (ℓ := 4 * (j + 1) + 1)
    (by omega) (by rwa [Nat.add_sub_cancel_left, show 4 * (j + 1) + 1 = 4 * j + 5 by ring]) hj
  refine hc.not_isWide hG (k := j + 1) (by omega) ?_ (hwide.comp f)
  simp [pow_succ]

/-- `χ(K(2 k + r, k)) = r + 2`. -/
theorem chromaticNumber_kneser_add (hk : 0 < k) :
    (kneser (2 * k + r) k).chromaticNumber = (r + 2 : ℕ) := by
  rw [chromaticNumber_kneser hk (by omega), Nat.add_sub_cancel_left]

/-- The exponential bound used below. -/
theorem exists_large_pow (r g : ℕ) : ∃ j, g ≤ j ∧ ((4 * j + 5) * r) ^ 2 < 2 ^ j := by
  have h1 : ∀ i : ℕ, i + 1 ≤ 2 ^ i := fun i ↦ Nat.lt_two_pow_self
  -- with `j = 4 i` one has `2 ^ j = (2 ^ i) ^ 4`
  let i := 21 * (r + 1) + g
  refine ⟨4 * i, by omega, ?_⟩
  have h2 : (4 * (4 * i) + 5) * r < (i + 1) ^ 2 := by
    have h3 : 21 * (r + 1) ≤ i := Nat.le_add_right _ _
    nlinarith
  calc ((4 * (4 * i) + 5) * r) ^ 2 < ((i + 1) ^ 2) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    _ ≤ ((2 ^ i) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (h1 i) 2) 2
    _ = 2 ^ (4 * i) := by rw [← pow_mul, ← pow_mul]; congr 1; ring

/-- For `r ≥ 3` and all large `k`, the Kneser graph `K(2 k + r, k)` is nonpersistent. -/
theorem not_persistent_kneser (hr : 3 ≤ r) :
    ∃ k₀, ∀ k ≥ k₀, ¬ Persistent (kneser (2 * k + r) k) := by
  obtain ⟨j, -, hj⟩ := exists_large_pow r 0
  refine ⟨2 ^ j, fun k hk ↦ not_persistent_of_hom_kneser ?_ Hom.id hj (by omega)⟩
  rw [chromaticNumber_kneser_add (lt_of_lt_of_le (by positivity) hk)]
  exact_mod_cast (by omega : 5 ≤ r + 2)

/-- `K(2 k + 3, k)` has chromatic number `5` and is nonpersistent for `k ≥ 32767`. -/
theorem not_persistent_kneser_three (hk : 32767 ≤ k) :
    (kneser (2 * k + 3) k).chromaticNumber = 5 ∧ ¬ Persistent (kneser (2 * k + 3) k) := by
  have h : (kneser (2 * k + 3) k).chromaticNumber = 5 := chromaticNumber_kneser_add (by omega)
  exact ⟨h, not_persistent_of_hom_kneser (j := 16) h.ge Hom.id (by norm_num) (by omega)⟩

/-- Large odd girth is not sufficient: for `n ≥ 5` and any `g` there is a finite nonpersistent graph
with chromatic number `n` and without odd closed walks of length at most `g`. -/
theorem exists_not_persistent_large_odd_girth {n : ℕ} (hn : 5 ≤ n) (g : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.chromaticNumber = n ∧ ¬ Persistent G ∧
      ∀ (v : V) (p : G.Walk v v), p.length % 2 = 1 → g < p.length := by
  obtain ⟨j, hgj, hj⟩ := exists_large_pow (n - 2) g
  have h1 : (kneser (2 * 2 ^ j + (n - 2)) (2 ^ j)).chromaticNumber = n := by
    rw [chromaticNumber_kneser_add (by positivity), Nat.sub_add_cancel (by omega)]
  refine ⟨_, inferInstance, kneser (2 * 2 ^ j + (n - 2)) (2 ^ j), h1,
    not_persistent_of_hom_kneser (by rw [h1]; exact_mod_cast hn) Hom.id hj (by omega),
    fun v p hp ↦ ?_⟩
  obtain ⟨c, hwide⟩ := exists_isWide (m := 2 * 2 ^ j + (n - 2)) (k := 2 ^ j) (j := j)
    (ℓ := 4 * j + 5) (by omega) (by rwa [Nat.add_sub_cancel_left]) (by omega)
  have := hwide.lt_length (by omega) p hp
  omega

end HedetniemiCompatible
