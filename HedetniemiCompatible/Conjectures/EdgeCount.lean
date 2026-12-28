/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.EdgeCount

/-!
# How many vertices and edges can be allowed?

Let `χ(G) = k`. If `|V(G)| ≤ k + c √(k / log k)`, then `G` is compatible
(`compatible_of_sq_card_sub_le`). On the other hand, for each `k ≥ 9` there is an incompatible graph
with at most `k + 2 (√k + 2) ^ 2` vertices (`exists_not_compatible_explicit`). This is about `3 k`.
We do not know the right order of magnitude of the excess `|V(G)| - k`.

* `LinearExcessStatement`: there is `C` such that `C (|V(G)| - χ(G)) ≤ χ(G)` implies compatibility.
  This is an open question. We have no strong reason to believe it.
* `LinearExcessStatement.edges`: it implies the same for edges: for some `C`, all graphs with
  `χ(G) = n + 1` and `C (2 |E(G)| - n (n + 1)) ≤ n (n + 1)` are compatible. Up to the constant this
  would be optimal.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph

/-- **Open question.** Is a graph compatible if it has at most `(1 + ε) χ(G)` vertices, for some
fixed `ε = 1 / C`? -/
def LinearExcessStatement : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), G.chromaticNumber = k →
    C * (Fintype.card V - k) ≤ k → Compatible G

/-- A linear bound for the vertices gives a quadratic bound for the edges. -/
theorem LinearExcessStatement.edges (h : LinearExcessStatement) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
      G.chromaticNumber = (n + 1 : ℕ) →
        C * (2 * G.edgeFinset.card - n * (n + 1)) ≤ n * (n + 1) → Compatible G := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun V _ G _ n hG hE ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact compatible_of_chromaticNumber_le_four (by rw [hG]; exact_mod_cast (by norm_num))
  let x := 2 * G.edgeFinset.card - n * (n + 1)
  have h1 : x < n * (x / n + 1) := Nat.lt_mul_div_succ x hn
  have h2 : C * (x / n) ≤ n + 1 := by
    refine Nat.le_of_mul_le_mul_right ?_ hn
    calc C * (x / n) * n = C * (x / n * n) := by ring
      _ ≤ C * x := Nat.mul_le_mul_left _ (Nat.div_mul_le_self x n)
      _ ≤ n * (n + 1) := hE
      _ = (n + 1) * n := mul_comm _ _
  refine compatible_of_forall_induce (N := n + 1 + x / n) hG ?_ fun U hU hχ ↦
    hC _ _ _ hχ (le_trans (Nat.mul_le_mul_left _ ?_) h2)
  · have h3 : n * (n + 1 + x / n + 1) = n * (n + 1) + n * (x / n + 1) := by ring
    omega
  · exact Nat.sub_le_iff_le_add'.2 (by simpa using hU)

end HedetniemiCompatible.Conjectures
