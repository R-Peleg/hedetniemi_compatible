/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Persistent
import GraphCity.Random.JoinedSets
import GraphCity.Random.PartiteColoring
import HedetniemiCompatible.Expansion
import HedetniemiCompatible.Obstructions
import HedetniemiCompatible.Sufficient

/-!
# Persistence of random graphs of large girth

Consider the random graph `G(n, D / n)` with a large constant `D`, and any girth `g`.

* `tendsto_persistent`: condition on `χ(G) = k` and on having no cycle of length at most `g`. Then
  the probability that `G` is persistent tends to `1`. Here `D ≥ 64 k ^ 5`.
* `tendsto_persistentAt`: condition only on having no cycle of length at most `g`. Then the
  probability that `G` is persistent at `q` tends to `1`, if `D ≥ 72 q ^ 2`. This means that `χ(G) >
  q`, and that `G × H` is not `q`-colourable for any finite `H` with `χ(H) > q`.

So large girth, or being locally a tree, is not what makes graphs nonpersistent, although there are
nonpersistent graphs of any girth (`exists_not_persistent_large_girth`). The theorems are from the
notes at https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`, which
were written by a language model. The human-readable proofs are in `docs/theorems.md`, Section 27.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.BinomialGraph GraphCity.Persistence GraphCity.Exponential
  MeasureTheory Filter Topology

/-- Persistence is persistence at `χ(G) - 1`. -/
theorem persistent_iff_persistentAt.{u} {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) : Persistent G ↔ Persistence.Persistent G n :=
  persistent_iff_colorable hG

theorem persistent_of_strong {n q : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Colorable (q + 1))
    (h : Strong (q + 1) q G) : G.chromaticNumber = (q + 1 : ℕ) ∧ Persistent G := by
  have h1 : G.chromaticNumber = (q + 1 : ℕ) :=
    chromaticNumber_eq_succ_iff.2 ⟨hG, h.not_colorable le_rfl (by omega)⟩
  obtain ⟨π, -, hB⟩ := h
  have h2 : (⊤ : SimpleGraph (Fin (q + 1))).chromaticNumber = (q + 1 : ℕ) := by
    rw [chromaticNumber_top, Fintype.card_fin]
  refine ⟨h1, persistent_of_replacement (persistent_of_isClique (Q := Finset.univ) ?_ ?_) h2 h1 hB⟩
  · exact fun _ _ _ _ h ↦ h
  · rw [h2, Finset.card_univ, Fintype.card_fin]

/-- **Random graphs of large girth with a given chromatic number are persistent.** -/
theorem tendsto_persistent {k g : ℕ} (hk : 2 ≤ k) {D : ℝ} (hD : 64 * k ^ 5 ≤ D) :
    Tendsto (fun n ↦ (ProbabilityTheory.cond (SimpleGraph.binomialRandom (Fin n) (density D n))
      {G | G.chromaticNumber = k ∧ LargeGirth g G}).real {G | Persistent G}) atTop (𝓝 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  let ε : ℕ → ℝ := fun n ↦
    2 ^ (q + 1) * Real.exp (2 * ∑ l ∈ Finset.range g, D ^ (l + 1)) * (1 / 2) ^ n
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 ^ (q + 1) * Real.exp (2 * ∑ l ∈ Finset.range g, D ^ (l + 1)))
  refine tendsto_cond_one (ε := fun n ↦ 2 * ε n) (by simpa using hε.const_mul 2) ?_
  filter_upwards [eventually_ge_atTop ⌈2 * D⌉₊,
    hε.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn hεn
  obtain ⟨h1, h2⟩ := prob_not_strong_le (g := g) (q := q) (by omega) (by omega) (by omega) hD
    (Nat.ceil_le.1 hn)
  change _ ≤ ε n * _ at h2
  set A : Set (SimpleGraph (Fin n)) := {G | G.Colorable (q + 1) ∧ LargeGirth g G}
  set B : Set (SimpleGraph (Fin n)) := {G | (G.Colorable (q + 1) ∧ LargeGirth g G) ∧
    ¬ Strong (q + 1) q G}
  set A' : Set (SimpleGraph (Fin n)) := {G | G.chromaticNumber = (q + 1 : ℕ) ∧ LargeGirth g G}
  have h3 : A ⊆ A' ∪ B := by
    intro G hG
    by_cases hs : Strong (q + 1) q G
    · exact .inl ⟨(persistent_of_strong hG.1 hs).1, hG.2⟩
    · exact .inr ⟨hG, hs⟩
  have h4 : A' \ {G | Persistent G} ⊆ B := fun G hG ↦
    have hc := (chromaticNumber_eq_succ_iff.1 hG.1.1).1
    ⟨⟨hc, hG.1.2⟩, fun hs ↦ hG.2 (persistent_of_strong hc hs).2⟩
  have h5 := (prob_mono h3).trans (prob_union_le (p := density D n))
  have h6 := prob_mono (p := density D n) h4
  have h7 : 0 ≤ ε n := by positivity
  have h8 : ε n * prob (density D n) A ≤ 1 / 2 * prob (density D n) A := by gcongr
  have h9 : ε n * prob (density D n) A ≤ ε n * (2 * prob (density D n) A') := by
    gcongr
    linarith
  constructor <;> linarith

/-- **Random graphs of large girth are persistent** at every fixed `q`, if the average degree is
large. -/
theorem tendsto_persistentAt {q g : ℕ} (hq : 0 < q) {D : ℝ} (hD : 72 * q ^ 2 ≤ D) :
    Tendsto (fun n ↦ (ProbabilityTheory.cond (SimpleGraph.binomialRandom (Fin n) (density D n))
      {G | LargeGirth g G}).real {G | Persistence.Persistent G q}) atTop (𝓝 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  set E : ℝ := ∑ l ∈ Finset.range g, D ^ (l + 1) with hE
  refine tendsto_cond_one (ε := fun n ↦ Real.exp (2 * E) * (1 / 2) ^ n) ?_ ?_
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (Real.exp (2 * E))
  filter_upwards [eventually_ge_atTop ⌈2 * D⌉₊] with n hn
  have hn' : 2 * D ≤ n := Nat.ceil_le.1 hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp := coe_density hD0.le (n := n) (by linarith)
  have h1 := exp_le_prob_largeGirth (V := Fin n) (p := density D n) (g := g) (by
    rw [hp, div_le_iff₀ hn0]; linarith)
  rw [Fintype.card_fin, show (n : ℝ) * density D n = D by rw [hp]; field_simp, ← hE] at h1
  have h2 := prob_not_joined_le hq hD (n := n) (by linarith)
  refine ⟨lt_of_lt_of_le (Real.exp_pos _) h1, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast hn0⟩⟩
  have h3 : {G : SimpleGraph (Fin n) | LargeGirth g G} \ {G | Persistence.Persistent G q} ⊆
      {G | ¬ Joined q G} := by
    intro G hG hJ
    have hx : Expanding G q := expanding_of_card hq fun A B hA hB ↦ hJ A B hA hB
    refine hG.2 (Persistence.persistent_iff_colorGraph.2 ⟨hx.not_colorable hq, ?_⟩)
    obtain ⟨μ, -, hμ, h⟩ := hx
    exact Touching.colorGraph_colorable_of_weight hq μ hμ h
  calc _ ≤ (1 / 2 : ℝ) ^ n := (prob_mono h3).trans h2
    _ = Real.exp (2 * E) * (1 / 2) ^ n * Real.exp (-(2 * E)) := by
        rw [mul_right_comm, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

end HedetniemiCompatible
