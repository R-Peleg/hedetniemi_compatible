/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Kneser
import HedetniemiCompatible.Necessary
import GraphCity.Coloring.LocalObstruction
import GraphCity.Extremal.SparseReplacement
import GraphCity.Families.StableKneser

/-!
# Obstructions from short walks, and nonpersistent graphs of large girth

## Necessary conditions

* `Persistent.not_isWide_five`: let `χ(G) = n + 1 ≥ 6`. If `G` is persistent, then in every
  colouring with at most `⌊n² / 4⌋` colours some walk of length `5` has ends of the same colour.
* `Persistent.exists_walk_seven`: let `χ(G) ≥ 5`. If `G` is persistent, then in every optimal
  colouring some walk of length `7` has ends of the same colour.
* `not_persistent_of_local`: an obstruction which only uses colourings of small neighbourhoods.
* `exists_not_persistent_isWide`: for all `n ≥ 5` and odd `ℓ` there is a nonpersistent graph with
  chromatic number `n` and an `n`-colouring in which no walk of length `ℓ` has ends of the same
  colour.

## Replacing vertices by sets

* `persistent_of_replacement`: if `X` is persistent, `χ(G) = χ(X) = q + 1`, and `G` has a family of
  sets `B x`, `x ∈ V(X)`, such that for `xy ∈ E(X)` any subsets of `B x` and `B y` which contain at
  least the fraction `1 / q` of these sets are joined by an edge, then `G` is persistent.
* `exists_large_girth_persistent_iff`: for each finite graph `X` and each `g` there is a finite
  graph `G` without cycles of length at most `g` with `χ(G) = χ(X)` which is persistent iff `X` is.
* `exists_not_persistent_large_girth`: so for each `n ≥ 5` there are nonpersistent graphs with
  chromatic number `n` and arbitrarily large girth.

The theorems on walks and replacement are proved in `GraphCity`. They are from Sections 4–6 of the
notes https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`, which were
written by a language model. Human-readable proofs are in `docs/theorems.md`, Section 27.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Exponential GraphCity.Wide GraphCity.SparseReplacement

universe u

variable {V : Type u} {G : SimpleGraph V} {C : Type*} {n : ℕ}

/-- A persistent graph of chromatic number `n + 1 ≥ 6` has no colouring with at most `⌊n² / 4⌋`
colours in which the ends of all walks of length `5` have different colours. -/
theorem Persistent.not_isWide_five [Finite V] [Fintype C] (h : Persistent G)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hn : 5 ≤ n) (hC : Fintype.card C ≤ n ^ 2 / 4)
    (c : V → C) : ¬ IsWide G 5 c := fun hc ↦
  not_colorable_colorGraph_five hn hC hc (chromaticNumber_eq_succ_iff.1 hG).2
    ((persistent_iff_colorGraph hG).1 h)

/-- **Walks of length seven.** In every optimal colouring of a persistent graph with `χ(G) ≥ 5` the
ends of some walk of length `7` have the same colour. -/
theorem Persistent.exists_walk_seven [Finite V] (h : Persistent G)
    (hG : G.chromaticNumber = n) (hn : 5 ≤ n) (c : V → Fin n) :
    ∃ (v w : V) (p : G.Walk v w), p.length = 7 ∧ c v = c w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hne
  push Not at hne
  exact not_colorable_colorGraph_seven (by omega) (by simp)
    (fun v w p hp ↦ hne v w p hp : IsWide G 7 c) (chromaticNumber_eq_succ_iff.1 hG).2
    ((persistent_iff_colorGraph hG).1 h)

/-- **Walks of length five.** In every optimal colouring of a persistent graph with `χ(G) ≥ 6` the
ends of some walk of length `5` have the same colour. -/
theorem Persistent.exists_walk_five [Finite V] (h : Persistent G)
    (hG : G.chromaticNumber = n) (hn : 6 ≤ n) (c : V → Fin n) :
    ∃ (v w : V) (p : G.Walk v w), p.length = 5 ∧ c v = c w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hne
  push Not at hne
  refine h.not_isWide_five hG (by omega) ?_ c fun v w p hp ↦ hne v w p hp
  rw [Fintype.card_fin, Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

/-- **Local obstruction.** Let `χ(G) = n + 1`, and let `V(G)` be divided into classes `c⁻¹(i)`. Let
`D_i` be the set of ends of walks of length two which begin in the class `i`. If each `G[D_i]` has a
proper colouring with `b i` colours, of which at most `a i` occur on the vertices of `D_i` with a
neighbour outside `D_i`, and `a i + max (b i) (p - 1) + 2 ≤ n`, where `p` is the number of classes,
then `G` is not persistent. -/
theorem not_persistent_of_local [Finite V] {ι : Type*} [Fintype ι]
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (c : V → ι) (a b : ι → ℕ)
    (h : ∀ i, BoundaryColorable G (nbr G (nbr G (c ⁻¹' {i}))) (a i) (b i))
    (hab : ∀ i, a i + max (b i) (Fintype.card ι - 1) + 2 ≤ n) : ¬ Persistent G := fun hc ↦
  not_colorable_colorGraph_of_local (chromaticNumber_eq_succ_iff.1 hG).2 c a b h hab
    ((persistent_iff_colorGraph hG).1 hc)

/-- For all `n ≥ 5` and odd `ℓ` there is a nonpersistent graph with chromatic number `n` which has
an `n`-colouring in which the ends of all walks of length `ℓ` have different colours. -/
theorem exists_not_persistent_isWide {ℓ : ℕ} (hn : 5 ≤ n) (hℓ : ℓ % 2 = 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.chromaticNumber = n ∧ ¬ Persistent G ∧
      ∃ c : V → Fin n, IsWide G ℓ c := by
  obtain ⟨V, _, G, hG, c, hc⟩ :=
    Kneser.exists_isWide_not_colorable n (ℓ + 7 + 1) (by omega) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, ℓ = 2 * i + 1 := ⟨ℓ / 2, by omega⟩
  have hcol : G.Colorable (m + 1) := ⟨Coloring.mk c fun {v w} hvw ↦
    IsWide.of_add_two_mul (ℓ := 1) le_rfl (i + 4)
      (by rwa [show 1 + 2 * (i + 4) = ℓ + 7 + 1 by omega]) (.cons hvw .nil) (by simp)⟩
  have hχ : G.chromaticNumber = (m + 1 : ℕ) :=
    chromaticNumber_eq_succ_iff.2 ⟨hcol, by simpa using hG⟩
  refine ⟨V, inferInstance, G, hχ, fun h ↦ ?_, c, hc.of_add_two_mul (by omega) 4⟩
  obtain ⟨v, w, p, hp, he⟩ := h.exists_walk_seven hχ hn c
  exact IsWide.of_add_two_mul (ℓ := 7) (by norm_num) (i + 1)
    (by rwa [show 7 + 2 * (i + 1) = ℓ + 7 + 1 by omega]) p hp he

/-! ### Replacing vertices by sets -/

/-- **Replacement.** Let `X` be persistent with `χ(X) = χ(G) = q + 1`, and let `G` contain a
replacement of `X` with parameter `q`. Then `G` is persistent. -/
theorem persistent_of_replacement {X₀ : Type u} [Finite X₀] {X : SimpleGraph X₀} {q : ℕ}
    {B : X₀ → Finset V} (hX : Persistent X) (hXq : X.chromaticNumber = (q + 1 : ℕ))
    (hG : G.chromaticNumber = (q + 1 : ℕ)) (hB : IsReplacement G X q B) : Persistent G :=
  (persistent_iff_colorable hG).2 fun W _ H h ↦
    (persistent_iff_colorable hXq).1 hX W H (hB.product_colorable le_rfl h)

/-- **Persistence does not depend on the girth.** For every finite graph `X` and all `g` there is
a finite graph `G` without cycles of length at most `g`, with `χ(G) = χ(X)`, which is persistent iff
`X` is persistent. In fact `χ(G × H) = χ(X × H)` for all `H`. -/
theorem exists_large_girth_persistent_iff {X₀ : Type u} [Finite X₀] (X : SimpleGraph X₀) (g : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Nonempty (G →g X) ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
        G.chromaticNumber = X.chromaticNumber ∧ (Persistent G ↔ Persistent X) := by
  obtain ⟨V, _, G, hGX, hg, hχ, hH⟩ := exists_sparse_same_products.{u, u} X g
  refine ⟨V, inferInstance, G, hGX, hg, hχ, ?_⟩
  simp only [Persistent, hχ, hH]

/-- **Nonpersistent graphs of large girth.** For all `n ≥ 5` and `g` there is a finite nonpersistent
graph with chromatic number `n` and no cycle of length at most `g`. -/
theorem exists_not_persistent_large_girth (hn : 5 ≤ n) (g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ Persistent G ∧ G.chromaticNumber = n ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length := by
  obtain ⟨X₀, _, X, hχ, hX, -⟩ := exists_not_persistent_isWide (ℓ := 1) hn rfl
  obtain ⟨V, _, G, -, hg, hχ', hiff⟩ := exists_large_girth_persistent_iff X g
  exact ⟨V, inferInstance, G, fun h ↦ hX (hiff.1 h), hχ'.trans hχ, hg⟩

end HedetniemiCompatible
