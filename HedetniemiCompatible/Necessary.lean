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
* `WeaklyCompatible.not_isWide`, `WeaklyCompatible.exists_closed_walk`: the same for weakly
  compatible graphs with `χ ≥ 9`.

The input is Tardif's theorem (`GraphCity.Coloring.Wide`). The logarithmic odd girth bound is its
specialization to the colouring giving every vertex its own colour. The weak versions add a
counting argument over disjoint palettes; compare Theorem 5.1 of Zhu's survey, arXiv:2502.16078.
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

/-- The exponential graph of a widely coloured graph needs at least `n + 2` colours if `n ≥ 8`:
two disjoint palettes of four colours each cost an extra colour. -/
theorem not_exists_coloring_succ {n : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k)
    (hC : Fintype.card C ≤ 2 ^ k) (hc : IsWide G (4 * k + 1) c) :
    ¬ ∃ Ψ : (V → Fin n) → Fin (n + 1), ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g := by
  classical
  rintro ⟨Ψ, hΨ⟩
  -- colours used by `Ψ` on functions with values in the palette `P`
  let U : Finset (Fin n) → Finset (Fin (n + 1)) := fun P ↦
    Finset.univ.filter fun i ↦ ∃ f : V → Fin n, (∀ v, f v ∈ P) ∧ Ψ f = i
  have hUmem : ∀ {P} {f : V → Fin n}, (∀ v, f v ∈ P) → Ψ f ∈ U P := fun {P f} hf ↦ by
    simpa [U] using ⟨f, hf, rfl⟩
  have hdisj : ∀ {P P'}, Disjoint P P' → Disjoint (U P) (U P') := by
    intro P P' hPP
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    obtain ⟨f, hf, rfl⟩ := hi
    obtain ⟨g, hg, hfg⟩ := hi'
    exact hΨ (f := f) (g := g) (fun u v _ he ↦
      Finset.disjoint_left.1 hPP (hf u) (by rw [he]; exact hg v)) hfg.symm
  have hcard : ∀ P, P.card ≤ (U P).card := fun P ↦
    Finset.card_le_card_of_injOn (fun i ↦ Ψ fun _ ↦ i) (fun i hi ↦ hUmem fun _ ↦ hi)
      fun i _ j _ hij ↦ by
        by_contra hne
        exact hΨ (f := fun _ ↦ i) (g := fun _ ↦ j) (fun _ _ _ ↦ hne) hij
  have hfive : ∀ P, P.card = 4 → 5 ≤ (U P).card := by
    intro P hP
    by_contra hlt
    obtain ⟨e⟩ : Nonempty (U P ↪ Fin 4) :=
      Function.Embedding.nonempty_of_card_le (by simp; omega)
    let ι := P.orderEmbOfFin hP
    have hι : ∀ g : V → Fin 4, ∀ v, (ι ∘ g) v ∈ P := fun g v ↦ P.orderEmbOfFin_mem hP _
    refine not_exists_coloring (n := 4) le_rfl hk hC hc
      ⟨fun g ↦ e ⟨Ψ (ι ∘ g), hUmem (hι g)⟩, fun f g hfg he ↦ ?_⟩
    exact hΨ (f := ι ∘ f) (g := ι ∘ g) (fun u v huv h ↦ hfg huv (ι.injective h))
      (congrArg Subtype.val (e.injective he))
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := 4) (by simp; omega)
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := 4)
    (by rw [Finset.card_compl, hA, Fintype.card_fin]; omega)
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun x hx hx' ↦
    Finset.mem_compl.1 (hBA hx') hx
  have hR : ((A ∪ B)ᶜ).card = n - 8 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hAB, hA, hB, Fintype.card_fin]
  have h1 := hdisj hAB
  have h2 : Disjoint (U A ∪ U B) (U (A ∪ B)ᶜ) := Finset.disjoint_union_left.2
    ⟨hdisj (Finset.disjoint_left.2 fun x hx hx' ↦
      Finset.mem_compl.1 hx' (Finset.mem_union_left _ hx)),
     hdisj (Finset.disjoint_left.2 fun x hx hx' ↦
      Finset.mem_compl.1 hx' (Finset.mem_union_right _ hx))⟩
  have h3 := Finset.card_le_univ ((U A ∪ U B) ∪ U (A ∪ B)ᶜ)
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, Fintype.card_fin] at h3
  have h4 := hfive A hA
  have h5 := hfive B hB
  have h6 := hcard (A ∪ B)ᶜ
  omega

/-- The literal form of the question also forces narrow colourings, once `χ(G) ≥ 9`. -/
theorem WeaklyCompatible.not_isWide [Finite V] (h : WeaklyCompatible G)
    (hχ : 9 ≤ G.chromaticNumber) (hk : 1 ≤ k) (hC : Fintype.card C ≤ 2 ^ k) :
    ¬ IsWide G (4 * k + 1) c := by
  intro hc
  cases isEmpty_or_nonempty V
  · simp at hχ
  obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
  have hn8 : 8 ≤ n := by
    rw [hn] at hχ
    have : 9 ≤ n + 1 := by exact_mod_cast hχ
    omega
  obtain ⟨Ψ⟩ := (weaklyCompatible_iff_colorGraph hn).1 h
  have := isEmpty_hom_iff.2 (chromaticNumber_eq_succ_iff.1 hn).2
  exact not_exists_coloring_succ hn8 hk hC hc
    ⟨Ψ, fun f g hfg ↦ Ψ.valid (adj_iff_coproper.2 hfg)⟩

/-- A weakly compatible graph with `χ ≥ 9` on `N` vertices has a closed walk of the odd length
`4 ⌈log₂ N⌉ + 1`. -/
theorem WeaklyCompatible.exists_closed_walk [Fintype V] (h : WeaklyCompatible G)
    (hχ : 9 ≤ G.chromaticNumber) :
    ∃ (v : V) (p : G.Walk v v), p.length = 4 * Nat.clog 2 (Fintype.card V) + 1 := by
  have h59 : (5 : ℕ∞) ≤ 9 := Nat.cast_le (α := ℕ∞).2 (by omega : 5 ≤ 9)
  by_contra hne
  exact h.not_isWide hχ (one_le_clog (two_le_card (h59.trans hχ)))
    (Nat.le_pow_clog (by norm_num) _) (isWide_id_iff.2 hne)

end HedetniemiCompatible
