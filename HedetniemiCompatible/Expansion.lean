/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Robust
import GraphCity.Spectral.ExpanderMixing

/-!
# Expanding graphs are compatible

* `Expanding.compatible`: let `χ(G) = n + 1`, `n ≥ 1`, and let `μ` be a probability weight on the
  vertices such that any two vertex sets of weight at least `1 / n`, possibly overlapping, are
  joined by an edge. Then `G` is compatible.
* `compatible_of_spectralBound`: a `d`-regular graph whose eigenvalues, other than one copy of `d`,
  have absolute value at most `lam > 0`, and with `χ(G) < 2 + d / lam`, is compatible.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Join

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}

/-- There is a probability weight such that sets of weight at least `1 / n` are pairwise joined by
an edge. -/
def Expanding (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ μ : V → ℝ, (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1 ∧
    ∀ A B : Finset V, 1 / (n : ℝ) ≤ ∑ v ∈ A, μ v → 1 / (n : ℝ) ≤ ∑ v ∈ B, μ v →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- **Expansion theorem.** -/
theorem Expanding.compatible (h : Expanding G n) (hn : 0 < n)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) : Compatible G := by
  obtain ⟨μ, -, hμ, h⟩ := h
  exact compatible_of_colorGraph hG (Touching.colorGraph_colorable_of_weight hn μ hμ h)

/-- An expanding graph is not `n`-colourable. -/
theorem Expanding.not_colorable (h : Expanding G n) (hn : 0 < n) : ¬ G.Colorable n := by
  classical
  rintro ⟨c⟩
  obtain ⟨μ, -, hμ, h⟩ := h
  have hlt : ∀ i : Fin n, ∑ v with c v = i, μ v < 1 / (n : ℝ) := by
    intro i
    by_contra hge
    obtain ⟨a, ha, b, hb, hab⟩ := h _ _ (not_lt.1 hge) (not_lt.1 hge)
    exact c.valid hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    fun i _ ↦ hlt i
  rw [Finset.sum_fiberwise, hμ] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel hn'] at h1
  exact lt_irrefl _ h1

/-- Expansion for the uniform weight. -/
theorem expanding_of_card [Nonempty V] (hn : 0 < n)
    (h : ∀ A B : Finset V, Fintype.card V ≤ n * A.card → Fintype.card V ≤ n * B.card →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) : Expanding G n := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ A : Finset V, 1 / (n : ℝ) ≤ ∑ _v ∈ A, 1 / (Fintype.card V : ℝ) →
      Fintype.card V ≤ n * A.card := by
    intro A hA
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ hn' hN, one_mul] at hA
    rw [mul_comm]
    exact_mod_cast hA
  refine ⟨fun _ ↦ 1 / Fintype.card V, fun _ ↦ by positivity, ?_, fun A B hA hB ↦
    h A B (key A hA) (key B hB)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hN.ne']

/-- **Spectral condition.** -/
theorem compatible_of_spectralBound [DecidableRel G.Adj] {d : ℕ} {lam : ℝ}
    (hd : G.IsRegularOfDegree d) (hlam : 0 < lam) (h : ExpanderMixing.SpectralBound G lam)
    (hn : 0 < n) (hG : G.chromaticNumber = (n + 1 : ℕ)) (hχ : (n + 1 : ℝ) < 2 + d / lam) :
    Compatible G := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact (chromaticNumber_eq_succ_iff.1 hG).2 (.of_isEmpty n)
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ A : Finset V, ∑ _v ∈ A, 1 / (Fintype.card V : ℝ) = A.card / Fintype.card V := by
    intro A
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  refine Expanding.compatible (n := n) ⟨fun _ ↦ 1 / Fintype.card V, fun _ ↦ by positivity, ?_, ?_⟩
    hn hG
  · rw [hsum, Finset.card_univ, div_self hN.ne']
  · intro A B hA hB
    rw [hsum] at hA hB
    by_contra hne
    push Not at hne
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := ExpanderMixing.density_le_of_not_adj hd hlam.le h hne (r := 1 / n) (by positivity)
      hA hB
    have h2 : (d : ℝ) ≤ lam * (n - 1) := by
      have := mul_le_mul_of_nonneg_right h1 hn'.le
      have e1 : (d : ℝ) * (1 / n) * n = d := by field_simp
      have e2 : lam * (1 - 1 / n) * n = lam * (n - 1) := by field_simp
      rwa [e1, e2] at this
    have h3 : (d : ℝ) / lam ≤ n - 1 := by rwa [div_le_iff₀ hlam, mul_comm]
    linarith

end HedetniemiCompatible
