/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Fractional
import GraphCity.Constructions.WideFactorWidth
import GraphCity.Extremal.SparseExpander
import GraphCity.Families.PairCayley
import HedetniemiCompatible.EdgeCount
import HedetniemiCompatible.ExplicitNonpersistent
import HedetniemiCompatible.Nonpersistent
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike

/-!
# Persistence and other graph parameters

*Sufficient conditions.* Let `χ(G) = n + 1`.
* `persistent_of_lt_minDegree`: minimum degree more than `(3 n - 4) / (3 n - 1) |V(G)|`.
* `persistent_of_forall_card_edges_le`: all large sets `U` of vertices span at most
  `(a |U| + b) / 2` edges, where `b < (n - a) (n + p + 2)` and `15 p ^ 2 L + 2 p ≤ n + 1 ≤ 2 ^ L`.
* `persistent_of_heawood`: `G` is embedded in a surface with Heawood number `h`, and
  `60 (q + 1) ^ 2 L + 4 (q + 1) ≤ χ(G) ≤ 2 ^ L`, where `q = h - χ(G)`. So on a given surface all
  graphs whose chromatic number is close to the maximum are persistent. We only use the bound of
  Euler's formula for the number of edges of the subgraphs.

*Not sufficient,* even with the extreme value of the parameter, or nearly so for the tree-width.
* `exists_not_persistent_vertexTransitive`: there are vertex-transitive nonpersistent graphs with
  arbitrarily large chromatic number, for which `χ(G) = |V(G)| / α(G)`. So the chromatic number is
  equal to the fractional chromatic number, and to the circular chromatic number.
* `exists_isDegenerate_not_persistent`: if there is a nonpersistent graph with `χ = n + 1`, there is
  also one which is `n`-degenerate. A smaller degeneracy is impossible.
* `exists_not_persistent_eliminationWidth`: for each `χ ≥ 8` there is a nonpersistent graph with
  tree-width at most `χ + 1`. The least possible tree-width is `χ - 1`.

We did not find these statements in the literature. The proofs are in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Pinned GraphCity.Fractional GraphCity.PairCayley
  GraphCity.WideFactor GraphCity.Join

universe u

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- **Large minimum degree.** By the theorem of Andrásfai, Erdős and Sós. -/
theorem persistent_of_lt_minDegree [Fintype V] [DecidableRel G.Adj]
    (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : (3 * n - 4) * Fintype.card V / (3 * n - 1) < G.minDegree) : Persistent G := by
  classical
  have hcf : ¬ G.CliqueFree (n + 1) := fun hcf ↦
    (chromaticNumber_eq_succ_iff.1 hG).2 (colorable_of_cliqueFree_lt_minDegree hcf h)
  rw [CliqueFree] at hcf
  push Not at hcf
  obtain ⟨Q, hQ⟩ := hcf
  exact persistent_of_isClique hQ.isClique (by rw [hG, hQ.card_eq])

/-- **Sparse subgraphs.** If each set `U` of more than `n` vertices spans at most `(a |U| + b) / 2`
edges, then a subgraph with chromatic number `n + 1` has few vertices. -/
theorem persistent_of_forall_card_edges_le [Finite V] [DecidableRel G.Adj]
    {a b p L : ℕ} (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : ∀ U : Finset V, n < U.card → ∑ u ∈ U, (U.filter (G.Adj u)).card ≤ a * U.card + b)
    (hb : b < (n - a) * (n + p + 2)) (hL : n + 1 ≤ 2 ^ L) (hp : 15 * p ^ 2 * L + 2 * p ≤ n + 1) :
    Persistent G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨U, hU, hdeg⟩ :=
    exists_finset_forall_le_degree (chromaticNumber_eq_succ_iff.1 hG).2
  have hcard : n < U.card := by
    by_contra hle
    exact hU ((colorable_of_fintype _).mono (by simpa using not_lt.1 hle))
  have h1 : n * U.card ≤ a * U.card + b := by
    refine le_trans ?_ (h U hcard)
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hdeg
  have h2 : (n - a) * U.card < (n - a) * (n + p + 2) := by
    rw [Nat.sub_mul]
    omega
  have h3 : U.card < n + p + 2 := Nat.lt_of_mul_lt_mul_left h2
  have hχ : (G.induce (U : Set V)).chromaticNumber = (n + 1 : ℕ) :=
    chromaticNumber_eq_succ_iff.2
      ⟨(chromaticNumber_eq_succ_iff.1 hG).1.of_hom (Embedding.induce _).toHom, hU⟩
  exact (persistent_of_card_le_add (p := p) hχ (by simpa using (by omega : U.card ≤ n + 1 + p)) hL
    hp).of_hom (Embedding.induce _).toHom (by rw [hG, hχ])

/-- **Graphs on surfaces.** Let `g` be the Euler genus of a surface. By Euler's formula a graph with
`N ≥ 3` vertices on it has at most `3 N + 3 g - 6` edges. The Heawood number `h` of the surface
satisfies `6 g < (h - 2) (h - 3)`. If `χ(G) = h - q` and `60 (q + 1) ^ 2 L + 4 (q + 1) ≤ χ(G)`,
where `χ(G) ≤ 2 ^ L`, then `G` is persistent. -/
theorem persistent_of_heawood [Finite V] [DecidableRel G.Adj] {g h q L : ℕ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hh : h = n + 1 + q)
    (hE : ∀ U : Finset V, n < U.card →
      ∑ u ∈ U, (U.filter (G.Adj u)).card + 12 ≤ 6 * U.card + 6 * g)
    (hg : 6 * g < (h - 2) * (h - 3)) (hL : n + 1 ≤ 2 ^ L)
    (hq : 60 * (q + 1) ^ 2 * L + 4 * (q + 1) ≤ n + 1) : Persistent G := by
  have hL0 : 0 < L := by
    by_contra h0
    obtain rfl : L = 0 := by omega
    omega
  have h1 : 60 * (q + 1) ^ 2 ≤ 60 * (q + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ hL0
  have h0 : 1 ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  refine persistent_of_forall_card_edges_le (a := 6) (b := 6 * g - 12) (p := 2 * q + 2) (L := L) hG
    (fun U hU ↦ by have := hE U hU; omega) ?_ hL ?_
  · have h2 : (h - 2) * (h - 3) = (m + q + 5) * (m + q + 4) := by
      rw [hh]
      congr 1 <;> omega
    rw [h2] at hg
    have h3 : m + 6 - 6 = m := by omega
    rw [h3]
    have h4 : (m + q + 5) * (m + q + 4) ≤ m * (m + 6 + (2 * q + 2) + 2) + 12 := by nlinarith
    have h5 : 0 < m * (m + 6 + (2 * q + 2) + 2) := by
      have : 0 < m := by nlinarith
      positivity
    omega
  · calc 15 * (2 * q + 2) ^ 2 * L + 2 * (2 * q + 2) = 60 * (q + 1) ^ 2 * L + 4 * (q + 1) := by ring
      _ ≤ _ := hq

/-- **Vertex-transitive nonpersistent graphs** with `χ(G) α(G) = |V(G)|`. The last statement says
that the fractional chromatic number is equal to the chromatic number. -/
theorem exists_not_persistent_vertexTransitive (N : ℕ) : ∃ (V : Type u) (_ : Fintype V)
    (_ : DecidableEq V) (G : SimpleGraph V) (χ : ℕ), N ≤ χ ∧ G.chromaticNumber = χ ∧
      ¬ Persistent G ∧ (∀ x y, ∃ φ : G ≃g G, φ x = y) ∧ χ * G.indepNum = Fintype.card V ∧
      ∀ w, IsFractionalColoring G w → (χ : ℝ) ≤ ∑ I, w I := by
  classical
  obtain ⟨X, _, F, hX, -, hg, hE⟩ :=
    SparseExpander.exists_sparse_expander.{u} (k := 6) (by norm_num) 5
  have hF : NoFive F := noFive_of_girth hg
  have hodd : ∀ (x : X) (p : F.Walk x x), Odd p.length → 5 < p.length := by
    intro x p hp
    by_contra hle
    rcases p with _ | ⟨h1, p⟩
    · simp at hp
    rcases p with _ | ⟨h2, p⟩
    · exact F.irrefl h1
    rcases p with _ | ⟨h3, p⟩
    · exact absurd hp (by simp [Nat.odd_iff])
    rcases p with _ | ⟨h4, p⟩
    · exact hF.no_triangle h1 h2 h3
    rcases p with _ | ⟨h5, p⟩
    · exact absurd hp (by simp [Nat.odd_iff])
    rcases p with _ | ⟨h6, p⟩
    · exact hF _ _ _ _ _ h1 h2 h3 h4 h5
    · simp only [Walk.length_cons] at hle
      omega
  have hind : ∀ I : Finset X, F.IsIndepSet I → 5 * I.card < Fintype.card X := by
    intro I hI
    by_contra hlt
    obtain ⟨a, ha, b, hb, hab⟩ := hE I I (by simpa using hlt) (by simpa using hlt)
    exact hI ha hb hab.ne hab
  let C := pairCayley F
  have hC : ∀ t f g, C.Adj f g → C.Adj (f + t) (g + t) := fun t _ _ h ↦ (adj_add_right t).2 h
  have hC5 : NoFive C := by
    intro a b c d e h1 h2 h3 h4 h5
    exact lt_irrefl _ (odd_girth hodd
      (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))) (by decide : Odd 5))
  set α := C.indepNum with hα
  set Γ := Fintype.card (X → ZMod 2) with hΓ
  have h5 : 5 * α < Γ := by
    obtain ⟨J, hJ⟩ := C.exists_isNIndepSet_indepNum
    have := card_mul_card_lt hC (ofBase F) hind J hJ.isIndepSet
    rwa [hJ.card_eq] at this
  have hα0 : 0 < α := by
    have : C.IsIndepSet (({0} : Finset (X → ZMod 2)) : Set (X → ZMod 2)) := by simp [IsIndepSet]
    exact Nat.succ_le_iff.1 (by simpa using this.card_le_indepNum)
  let m := 2 * Γ + 3 + N
  let G := blowup C (α * m)
  have hq : 0 < α * m := Nat.mul_pos hα0 (by omega)
  have hχ : G.chromaticNumber = (Γ * m : ℕ) := chromaticNumber_blowup hC m
  have hlarge : 4 * (α * m) + 2 * Γ + 3 ≤ Γ * m := by
    have h6 : (5 * α + 1) * m ≤ Γ * m := Nat.mul_le_mul_right _ h5
    have h7 : (5 * α + 1) * m = 5 * (α * m) + m := by ring
    omega
  have hind' : G.indepNum = α := indepNum_blowup hq
  have hcard : Γ * m * G.indepNum = Fintype.card ((X → ZMod 2) × Fin (α * m)) := by
    rw [hind', Fintype.card_prod, Fintype.card_fin, mul_assoc, mul_comm m α]
  refine ⟨_, inferInstance, inferInstance, G, Γ * m, ?_, hχ, ?_,
    exists_iso_blowup fun t _ _ ↦ adj_add_right t, hcard, fun w hw ↦ ?_⟩
  · have : 1 * m ≤ Γ * m := Nat.mul_le_mul_right _ (by omega)
    omega
  · obtain ⟨n, hn⟩ : ∃ n, Γ * m = n + 1 := ⟨Γ * m - 1, by omega⟩
    rw [hn] at hχ
    have : NeZero n := ⟨by omega⟩
    intro h
    exact (pinnedIncompatible_blowup hC5 (by omega) ((0 : X → ZMod 2), ⟨0, hq⟩)).not_colorable
      (chromaticNumber_eq_succ_iff.1 hχ).2 ((persistent_iff_colorGraph hχ).1 h)
  · have h6 := card_le_indepNum_mul hw
    rw [← hcard, hind', Nat.cast_mul, mul_comm] at h6
    exact le_of_mul_le_mul_left h6 (by exact_mod_cast hα0)

/-- **Degenerate nonpersistent graphs.** The degeneracy `χ - 1` is the least possible. -/
theorem exists_isDegenerate_not_persistent [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hinc : ¬ Persistent G) : ∃ (W : Type u) (_ : Finite W) (F : SimpleGraph W),
      F.chromaticNumber = (n + 1 : ℕ) ∧ ¬ Persistent F ∧ IsDegenerate F n := by
  obtain ⟨W, hW, F, π, hdeg, hF⟩ :=
    Degenerate.exists_isDegenerate_hom (chromaticNumber_eq_succ_iff.1 hG).2
  have hχ : F.chromaticNumber = (n + 1 : ℕ) := chromaticNumber_eq_succ_iff.2 ⟨hdeg.colorable, hF⟩
  exact ⟨W, hW, F, hχ, fun h ↦ hinc (h.of_hom π (by rw [hG, hχ])), hdeg⟩

/-- **Nonpersistent graphs of small tree-width.** The least possible tree-width is `χ - 1`. -/
theorem exists_not_persistent_eliminationWidth {χ : ℕ} (h : 8 ≤ χ) : ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V), G.chromaticNumber = χ ∧ ¬ Persistent G ∧ EliminationWidthLE G (χ + 1) := by
  obtain ⟨n, hn, hn'⟩ : ∃ n, χ ≤ n * 2 ∧ n + 4 ≤ χ := ⟨(χ + 1) / 2, by omega, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, χ = n + 2 + 1 + j + 1 := ⟨χ - (n + 4), by omega⟩
  exact ⟨_, inferInstance, join (factor n 2 (n + 2 + 1)) (⊤ : SimpleGraph (Fin j)),
    chromaticNumber_join_factor le_rfl (by omega) j,
    not_persistent_join_factor le_rfl (by omega) (by omega), eliminationWidthLE_join_factor le_rfl⟩

end HedetniemiCompatible
