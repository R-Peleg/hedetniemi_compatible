/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.TouchingSharp
import GraphCity.Spectral.CliqueBlowup
import GraphCity.Spectral.HoffmanTight
import HedetniemiCompatible.Expansion
import HedetniemiCompatible.Nonpersistent

/-!
# Persistence and standard measures of expansion

Let `χ(G) = n + 1` and let `N` be the number of vertices.

*Sufficient conditions.* They include the boundary cases.
* `persistent_of_weight_le`: for some positive probability weight, two sets which are not joined by
  an edge never have weights `≥ 1 / n` and `> 1 / n`.
* `persistent_of_card_neighbors`: vertex expansion. Each set with at least `N / n` vertices has at
  least `(1 - 1 / n) N` neighbours.
* `persistent_of_expansion_factor`: each set with exactly `⌈N / n⌉` vertices has at least `n - 1`
  times as many neighbours.
* `persistent_of_walkEigenvalue`: normalised spectral gap. All eigenvalues of the random walk on
  `G`, except the trivial one, have absolute value at most `1 / (n - 1)`. The graph need not be
  regular, and we may use any weights on the edges.
* `persistent_of_spectralBound_le`: if `G` is `d`-regular, `λ ≤ d / (n - 1)` is enough.
* `persistent_of_bijumbled`: `G` is `(p, β)`-bijumbled with `n β ≤ p N`.

*These bounds are sharp.*
* `exists_not_persistent_expander`: for all large `n` and each `ε > 0` there is a nonpersistent
  graph for which the eigenvalues are at most `ε` and at least `-1 / (n - 1) - ε`, the conductance
  is at least `(1 - ε) / 2`, and any two sets with at least `(1 / n + ε) N` vertices are joined.

So no upper bound `ε > 0` for the second eigenvalue is sufficient, and no lower bound smaller than
`1 / 2` for the conductance. The least eigenvalue alone is not sufficient either.
* `exists_not_persistent_hoffman`: there are nonpersistent graphs with arbitrarily large chromatic
  number for which Hoffman's bound, for a weighted adjacency matrix, is equal to the chromatic
  number. So the vector chromatic number is equal to the chromatic number, and so is every parameter
  between them, like Lovász's `ϑ` of the complement and the fractional chromatic number.

We did not find these statements in the literature. The proofs are in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Pinned GraphCity.WalkMixing GraphCity.CliqueBlowup
  GraphCity.HoffmanTight GraphCity.HajosSum Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- **The expansion theorem, with the boundary case.** The weight has to be positive. -/
theorem persistent_of_weight_le [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ)) (hn : 0 < n)
    (μ : V → ℝ) (hpos : ∀ v, 0 < μ v) (hμ : ∑ v, μ v = 1)
    (h : ∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → 1 / (n : ℝ) ≤ ∑ v ∈ A, μ v →
      ∑ v ∈ B, μ v ≤ 1 / (n : ℝ)) : Persistent G :=
  persistent_of_colorGraph hG (Touching.colorGraph_colorable_of_weight_le hn μ hpos hμ h)

theorem nonempty_of_chromaticNumber (hG : G.chromaticNumber = (n + 1 : ℕ)) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  exact (chromaticNumber_eq_succ_iff.1 hG).2 (.of_isEmpty n)

/-- The same for the uniform weight. -/
theorem persistent_of_card_le [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ)) (hn : 0 < n)
    (h : ∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → Fintype.card V ≤ n * A.card →
      n * B.card ≤ Fintype.card V) : Persistent G := by
  have := nonempty_of_chromaticNumber hG
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine persistent_of_weight_le hG hn (fun _ ↦ 1 / Fintype.card V) (fun _ ↦ by positivity) ?_ ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hN.ne']
  · intro A B hAB hA
    rw [sum_const, nsmul_eq_mul, mul_one_div] at hA ⊢
    rw [div_le_div_iff₀ hn' hN, one_mul] at hA
    rw [div_le_div_iff₀ hN hn', one_mul]
    have := h A B hAB (by rw [mul_comm]; exact_mod_cast hA)
    rw [mul_comm]
    exact_mod_cast this

/-- **Vertex expansion.** -/
theorem persistent_of_card_neighbors [Fintype V] [DecidableRel G.Adj]
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hn : 0 < n)
    (h : ∀ A : Finset V, Fintype.card V ≤ n * A.card →
      (n - 1) * Fintype.card V ≤ n * (univ.filter fun v ↦ ∃ a ∈ A, G.Adj a v).card) :
    Persistent G := by
  classical
  refine persistent_of_card_le hG hn fun A B hAB hA ↦ ?_
  have h1 : Disjoint (univ.filter fun v ↦ ∃ a ∈ A, G.Adj a v) B := by
    rw [Finset.disjoint_left]
    intro v hv hvB
    obtain ⟨a, ha, hav⟩ := (mem_filter.1 hv).2
    exact hAB a ha v hvB hav
  have h2 := card_le_univ ((univ.filter fun v ↦ ∃ a ∈ A, G.Adj a v) ∪ B)
  rw [card_union_of_disjoint h1] at h2
  have h3 := Nat.mul_le_mul_left n h2
  have h4 := h A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h4
  rw [mul_add] at h3
  have h5 : (m + 1) * Fintype.card V = m * Fintype.card V + Fintype.card V := by ring
  omega

/-- **Expansion factor `χ(G) - 2`** for the sets with `⌈N / (χ(G) - 1)⌉` vertices. -/
theorem persistent_of_expansion_factor [Fintype V] [DecidableRel G.Adj]
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hn : 0 < n)
    (h : ∀ A : Finset V, A.card = (Fintype.card V + n - 1) / n →
      (n - 1) * A.card ≤ (univ.filter fun v ↦ ∃ a ∈ A, G.Adj a v).card) : Persistent G := by
  classical
  refine persistent_of_card_neighbors hG hn fun A hA ↦ ?_
  have h0 : (Fintype.card V + n - 1) / n ≤ A.card := by
    rw [Nat.div_le_iff_le_mul_add_pred hn]
    omega
  obtain ⟨A', hA', hcard⟩ := exists_subset_card_eq h0
  have h1 : Fintype.card V ≤ n * A'.card := by
    rw [hcard]
    have := Nat.lt_mul_div_succ (Fintype.card V + n - 1) hn
    rw [mul_add] at this
    omega
  calc (n - 1) * Fintype.card V ≤ (n - 1) * (n * A'.card) := Nat.mul_le_mul_left _ h1
    _ = n * ((n - 1) * A'.card) := by ring
    _ ≤ n * (univ.filter fun v ↦ ∃ a ∈ A', G.Adj a v).card := Nat.mul_le_mul_left _ (h A' hcard)
    _ ≤ _ := by
      refine Nat.mul_le_mul_left _ (card_le_card fun v hv ↦ ?_)
      obtain ⟨a, ha, hav⟩ := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ v, a, hA' ha, hav⟩

/-- **Normalised spectral gap.** Here `W` is any symmetric weight on the edges of `G` with positive
weighted degrees, for example the adjacency matrix. -/
theorem persistent_of_walkEigenvalue [Fintype V] {W : Matrix V V ℝ} {lam : ℝ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hW : W.IsSymm) (hWG : ∀ v u, W v u ≠ 0 → G.Adj v u)
    (hd : ∀ v, 0 < deg W v) (h : ∀ θ, IsWalkEigenvalue W θ → |θ| ≤ lam) (hlam : 0 ≤ lam)
    (hn : (n - 1) * lam ≤ 1) : Persistent G := by
  classical
  have := nonempty_of_chromaticNumber hG
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · exact persistent_of_chromaticNumber_le_four (by
      rw [hG]
      exact_mod_cast (by omega : n + 1 ≤ 4))
  have hD := vol_univ_pos hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith
  have hsum : ∀ A : Finset V, ∑ v ∈ A, deg W v / vol W univ = vol W A / vol W univ := fun A ↦
    (sum_div _ _ _).symm
  refine persistent_of_weight_le hG (by omega) (fun v ↦ deg W v / vol W univ)
    (fun v ↦ div_pos (hd v) hD) (by rw [hsum, div_self hD.ne']) fun A B hAB hA ↦ ?_
  rw [hsum] at hA ⊢
  refine vol_le_of_cut_eq_zero hW hd hlam h ?_ (by positivity) ?_ ?_ hA
  · refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
    by_contra h0
    exact hAB a ha b hb (hWG a b h0)
  · rw [div_lt_one hn0]
    linarith
  · rw [le_div_iff₀ hn0]
    calc lam * (1 - 1 / (n : ℝ)) * n = (n - 1) * lam := by field_simp
      _ ≤ 1 := hn

/-- The adjacency matrix of `G`, for graphs which need not be regular. -/
theorem persistent_of_walkEigenvalue_adjMatrix [Fintype V] [DecidableRel G.Adj] {lam : ℝ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hd : ∀ v, 0 < G.degree v)
    (h : ∀ θ, IsWalkEigenvalue (G.adjMatrix ℝ) θ → |θ| ≤ lam) (hlam : 0 ≤ lam)
    (hn : (n - 1) * lam ≤ 1) : Persistent G := by
  refine persistent_of_walkEigenvalue hG G.isSymm_adjMatrix (fun v u h0 ↦ ?_) (fun v ↦ ?_) h hlam hn
  · by_contra hne
    exact h0 (by rw [adjMatrix_apply, if_neg hne])
  · have : deg (G.adjMatrix ℝ) v = G.degree v := by
      simp only [deg, adjMatrix_apply, sum_boole]
      rw [← card_neighborFinset_eq_degree]
      congr 2
      ext u
      simp
    rw [this]
    exact_mod_cast hd v

/-- **Regular graphs:** `λ ≤ d / (χ(G) - 2)` is sufficient. -/
theorem persistent_of_spectralBound_le [Fintype V] [DecidableRel G.Adj] {d : ℕ} {lam : ℝ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hd : G.IsRegularOfDegree d) (hd0 : 0 < d)
    (h : ExpanderMixing.SpectralBound G lam) (hlam : 0 ≤ lam) (hn : (n - 1) * lam ≤ d) :
    Persistent G := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdeg : ∀ v, deg (G.adjMatrix ℝ) v = d := by
    intro v
    simp only [deg, adjMatrix_apply, sum_boole]
    rw [← hd v, ← card_neighborFinset_eq_degree]
    congr 2
    ext u
    simp
  refine persistent_of_walkEigenvalue_adjMatrix hG (lam := lam / d)
    (fun v ↦ by rw [hd v]; exact hd0)
    ?_ (by positivity) (by rw [mul_div_assoc', div_le_one hd']; exact hn)
  rintro θ ⟨x, hx, hx0, hθ⟩
  simp only [hdeg, ← mul_sum] at hx0
  have h1 := h (θ * d) x hx ((mul_eq_zero.1 hx0).resolve_left hd'.ne') (by
    funext v
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    have := hθ v
    rw [hdeg] at this
    exact this)
  rwa [abs_mul, abs_of_pos hd', ← le_div_iff₀ hd'] at h1

/-- **Bijumbled graphs.** The number of pairs in `A × B` which are edges differs from `p |A| |B|` by
at most `β √(|A| |B|)`. This notion goes back to Thomason. -/
theorem persistent_of_bijumbled [Fintype V] [DecidableRel G.Adj] {p β : ℝ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hn : 0 < n) (hp : 0 < p)
    (h : ∀ A B : Finset V, |(∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then (1 : ℝ) else 0) -
      p * A.card * B.card| ≤ β * √(A.card * B.card))
    (hβ : n * β ≤ p * Fintype.card V) : Persistent G := by
  refine persistent_of_card_le hG hn fun A B hAB hA ↦ ?_
  by_contra hB
  push Not at hB
  have := nonempty_of_chromaticNumber hG
  have hN : 0 < Fintype.card V := Fintype.card_pos
  have hN' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA' : (Fintype.card V : ℝ) ≤ n * A.card := by exact_mod_cast hA
  have hB' : (Fintype.card V : ℝ) < n * B.card := by exact_mod_cast hB
  have h1 := h A B
  rw [sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ if_neg (hAB a ha b hb), zero_sub, abs_neg,
    mul_assoc, abs_of_nonneg (by positivity)] at h1
  set s := √((A.card : ℝ) * B.card) with hs
  have hs2 : s * s = A.card * B.card := Real.mul_self_sqrt (by positivity)
  have h2 : (Fintype.card V : ℝ) < n * s := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc (Fintype.card V : ℝ) ^ 2 = Fintype.card V * Fintype.card V := sq _
      _ < (n * A.card) * (n * B.card) := mul_lt_mul' hA' hB' hN'.le (hN'.trans_le hA')
      _ = (n * s) ^ 2 := by rw [mul_pow, sq s, hs2]; ring
  have hs0 : 0 < s := by
    by_contra h0
    nlinarith
  rw [← hs2, ← mul_assoc] at h1
  have h3 := le_of_mul_le_mul_right h1 hs0
  nlinarith

/-- Critical graphs are connected. -/
theorem connected_of_isCritical (h : IsCritical G n) : G.Connected := by
  classical
  have hcomp : ∃ c : G.ConnectedComponent, ¬ (G.induce c.supp).Colorable n := by
    by_contra hne
    push Not at hne
    exact h.not_colorable (colorable_iff_forall_connectedComponent.2 hne)
  obtain ⟨c, hc⟩ := hcomp
  obtain ⟨v₀, hv₀⟩ := c.exists_rep
  have : Nonempty V := ⟨v₀⟩
  refine ⟨fun a b ↦ ?_⟩
  have key : ∀ x, G.connectedComponentMk x = c := by
    intro x
    by_contra hx
    obtain ⟨y, hxy⟩ := h.exists_adj x
    obtain ⟨φ⟩ := h.delete hxy
    refine hc ⟨Coloring.mk (fun v ↦ φ v.1) fun {v w} hvw ↦ φ.valid ?_⟩
    refine deleteEdges_adj.2 ⟨hvw, fun he ↦ ?_⟩
    have hv : G.connectedComponentMk v.1 = c := v.2
    have hw : G.connectedComponentMk w.1 = c := w.2
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hx (h1 ▸ hv)
    · exact hx (h1 ▸ hw)
  exact ConnectedComponent.exact ((key a).trans (key b).symm)

/-- **The expansion theorems are sharp.** For all large `n` and each `ε > 0` there is a
nonpersistent graph with chromatic number `n + 1` such that
* all eigenvalues of the random walk, except the trivial one, are within `ε` of `0` or of
  `-1 / (n - 1)`;
* the conductance is at least `(1 - ε) / 2`;
* any two sets with at least `(1 / n + ε) N` of the `N` vertices are joined by an edge. -/
theorem exists_not_persistent_expander : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ∃ (V : Type u)
    (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.chromaticNumber = (n + 1 : ℕ) ∧ ¬ Persistent G ∧ (∀ v, 0 < deg (G.adjMatrix ℝ) v) ∧
      (∀ θ, IsWalkEigenvalue (G.adjMatrix ℝ) θ → |θ| ≤ ε ∨ |θ + 1 / (n - 1)| ≤ ε) ∧
      (∀ A : Finset V, vol (G.adjMatrix ℝ) A ≤ vol (G.adjMatrix ℝ) univ / 2 →
        (1 - ε) / 2 * vol (G.adjMatrix ℝ) A ≤ cut (G.adjMatrix ℝ) A Aᶜ) ∧
      ∀ A B : Finset V, (1 / n + ε) * Fintype.card V ≤ A.card →
        (1 / n + ε) * Fintype.card V ≤ B.card → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  classical
  obtain ⟨n₀, h⟩ := exists_critical_not_persistent_clique.{u}
  refine ⟨max n₀ 2, fun n hn ε hε ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨X, hX, H, hcrit, hχ, hinc, ⟨Q, hQ⟩, -⟩ := h n ((le_max_left _ _).trans hn)
  have := Fintype.ofFinite X
  obtain ⟨t, ht⟩ := exists_isRank (connected_of_isCritical hcrit) hQ (by omega)
  obtain ⟨s, hs, hdeg, hev, htouch⟩ := exists_blowup ht hn2 hε
  let π : blow H s →g H := ⟨Sigma.fst, fun h ↦ h⟩
  let σ : H →g blow H s := ⟨fun x ↦ ⟨x, ⟨0, hs x⟩⟩, fun h ↦ h⟩
  have hχ' : (blow H s).chromaticNumber = H.chromaticNumber :=
    le_antisymm (chromaticNumber_mono_of_hom π) (chromaticNumber_mono_of_hom σ)
  refine ⟨Σ x, Fin (s x), inferInstance, inferInstance, blow H s, inferInstance, hχ'.trans hχ,
    fun hc ↦ hinc (hc.of_hom π hχ'.ge), hdeg, hev, fun A hA ↦ ?_, htouch⟩
  have hup : ∀ θ, IsWalkEigenvalue ((blow H s).adjMatrix ℝ) θ → θ ≤ ε := by
    intro θ hθ
    rcases hev θ hθ with h1 | h1
    · exact (le_abs_self θ).trans h1
    · have h2 := (le_abs_self _).trans h1
      have h3 : (0 : ℝ) ≤ 1 / (n - 1) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        exact one_div_nonneg.2 (by linarith)
      linarith
  have hne : Nonempty (Σ x, Fin (s x)) := by
    obtain ⟨x⟩ := nonempty_of_chromaticNumber hχ
    exact ⟨σ x⟩
  have hD := vol_univ_pos hdeg
  have h1 := le_cut_compl (blow H s).isSymm_adjMatrix hdeg hup A
  have hA0 : 0 ≤ vol ((blow H s).adjMatrix ℝ) A := sum_nonneg fun v _ ↦ (hdeg v).le
  by_cases hε1 : ε ≤ 1
  · refine le_trans ?_ h1
    have h2 : vol ((blow H s).adjMatrix ℝ) A / vol ((blow H s).adjMatrix ℝ) univ ≤ 1 / 2 := by
      rw [div_le_iff₀ hD]
      linarith
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤
      1 - vol ((blow H s).adjMatrix ℝ) A / vol ((blow H s).adjMatrix ℝ) univ) hA0
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - ε)
    linarith
  · push Not at hε1
    have h2 : 0 ≤ cut ((blow H s).adjMatrix ℝ) A Aᶜ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
      rw [adjMatrix_apply]
      positivity
    nlinarith

/-- **Tight Hoffman bound.** There are vertex-transitive nonpersistent graphs with arbitrarily large
chromatic number `χ` which have a weighted adjacency matrix with row sums `χ - 1` and least
eigenvalue `-1`. The last statement says that the vector chromatic number is `χ`. -/
theorem exists_not_persistent_hoffman (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (χ : ℕ), N ≤ χ ∧ G.chromaticNumber = χ ∧ ¬ Persistent G ∧
      (∀ v u, ∃ φ : G ≃g G, φ v = u) ∧ (∃ w, IsHoffmanWeight G w (χ - 1)) ∧
      ∀ (ι : Type) [Fintype ι] (x : V → ι → ℝ) (κ : ℝ), 1 < κ → (∀ v, ∑ i, x v i ^ 2 = 1) →
        (∀ v u, G.Adj v u → ∑ i, x v i * x u i ≤ -(1 / (κ - 1))) → (χ : ℝ) ≤ κ := by
  obtain ⟨X, _, _, F, hX, hF, h⟩ := exists_tight (r := 5) (by norm_num)
  let q := 2 * Fintype.card X + 3 + N
  obtain ⟨hcol, ⟨w, hw⟩, htrans⟩ := h q
  have hq : 0 < q := by omega
  obtain ⟨x₀⟩ := hX
  have hne : Nonempty (X × Fin q) := ⟨(x₀, ⟨0, hq⟩)⟩
  have hχ : (blowup F q).chromaticNumber = (5 * q : ℕ) := by
    refine le_antisymm hcol.chromaticNumber_le ?_
    refine le_chromaticNumber_iff_colorable.2 fun k hk ↦ Nat.cast_le.2 ?_
    have := hw.le_of_colorable hk
    have : ((5 * q : ℕ) : ℝ) ≤ k := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have hw' : IsHoffmanWeight (blowup F q) w (((5 * q : ℕ) : ℝ) - 1) := by
    push_cast at hw ⊢
    exact hw
  refine ⟨_, inferInstance, inferInstance, blowup F q, 5 * q, by omega, hχ, ?_, htrans, ⟨w, hw'⟩,
    fun ι _ x κ hκ hx hadj ↦ ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, 5 * q = n + 1 := ⟨5 * q - 1, by omega⟩
    rw [hn] at hχ
    have : NeZero n := ⟨by omega⟩
    intro hc
    exact (pinnedIncompatible_blowup hF (by omega) (x₀, ⟨0, hq⟩)).not_colorable
      (chromaticNumber_eq_succ_iff.1 hχ).2 ((persistent_iff_colorGraph hχ).1 hc)
  · have h1 := hw'.mul_le x hx hadj
    rw [mul_one_div, div_le_one (by linarith)] at h1
    linarith

end HedetniemiCompatible
