/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Defs
import GraphCity.Products.Exponential
import GraphCity.Products.Join
import Mathlib.Data.Finite.Sum

/-!
# Characterizations of compatibility

Let `G` be a finite graph with `χ(G) = n + 1`.

* `compatible_iff_colorable`: `G` is compatible iff `G × H` `n`-colourable implies `H`
  `n`-colourable, for finite `H`. So only the single number `n` of colours has to be examined; the
  counterexamples with `χ(H) < χ(G)` need no separate treatment. The proof joins `H` with a complete
  graph.
* `compatible_iff_forall_chromaticNumber_eq`: only `H` with `χ(H) = χ(G)` matter.
* `compatible_iff_colorGraph`: `G` is compatible iff `χ(K_n ^ G) ≤ n` (El-Zahar–Sauer 1985).
* `weaklyCompatible_iff_colorGraph`: `G` is weakly compatible iff `χ(K_n ^ G) ≤ n + 1`.
* `Compatible.of_hom`: if `G → G'`, `χ(G) = χ(G')` and `G` is compatible, then so is `G'`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join

universe u

variable {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'} {n : ℕ}

theorem chromaticNumber_eq_succ_iff :
    G.chromaticNumber = (n + 1 : ℕ) ↔ G.Colorable (n + 1) ∧ ¬ G.Colorable n := by
  rw [← chromaticNumber_le_iff_colorable, ← chromaticNumber_le_iff_colorable, not_le]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, by exact_mod_cast Nat.lt_succ_self n⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    push_cast
    exact Order.add_one_le_of_lt h2

/-- The empty graph and, more generally, every graph with no vertices is compatible. -/
theorem compatible_of_isEmpty [IsEmpty V] : Compatible G := fun W _ H ↦ by
  simp

/-- A nonempty finite graph has chromatic number `n + 1` for some `n`. -/
theorem exists_chromaticNumber_eq_succ [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ n : ℕ, G.chromaticNumber = (n + 1 : ℕ) := by
  have := Fintype.ofFinite V
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩)
  cases k with
  | zero =>
    rw [Nat.cast_zero, eq_comm, chromaticNumber_eq_zero_iff] at hk
    exact absurd ‹Nonempty V› (not_nonempty_iff.2 hk)
  | succ n => exact ⟨n, hk.symm⟩

/-- `G × (H ∨ K)` maps to `(G × H) ∨ K`. -/
def productJoinHom {V W X : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X) :
    product G (join H K) →g join (product G H) K where
  toFun p := p.2.elim (fun w ↦ .inl (p.1, w)) .inr
  map_rel' := by
    rintro ⟨v, w | x⟩ ⟨v', w' | x'⟩ h
    · exact join_adj_inl.2 ⟨h.1, join_adj_inl.1 h.2⟩
    · exact join_adj_inl_inr
    · exact join_adj_inr_inl
    · exact join_adj_inr.2 (join_adj_inr.1 h.2)

/-- Compatibility in terms of `n`-colourability, for all `n < χ(G)` at once. -/
theorem compatible_iff_forall_colorable :
    Compatible G ↔ ∀ n, ¬ G.Colorable n → ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      (product G H).Colorable n → H.Colorable n := by
  constructor
  · intro h n hG W _ H hGH
    rw [← chromaticNumber_le_iff_colorable] at hG hGH ⊢
    rw [h W H, min_le_iff] at hGH
    exact hGH.resolve_left hG
  · intro h W _ H
    refine le_antisymm chromaticNumber_le_min ?_
    by_cases htop : (product G H).chromaticNumber = ⊤
    · simp [htop]
    obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.1 htop
    have hn : (product G H).Colorable n := chromaticNumber_le_iff_colorable.1 hn'.symm.le
    rw [← hn']
    by_cases hG : G.Colorable n
    · exact (min_le_left _ _).trans hG.chromaticNumber_le
    · exact (min_le_right _ _).trans (h n hG W H hn).chromaticNumber_le

/-- **One number of colours suffices.** If `χ(G) = n + 1`, then `G` is compatible iff
`n`-colourability of `G × H` implies `n`-colourability of `H`, for every finite `H`. -/
theorem compatible_iff_colorable (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    Compatible G ↔ ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      (product G H).Colorable n → H.Colorable n := by
  obtain ⟨hG1, hG0⟩ := chromaticNumber_eq_succ_iff.1 hG
  rw [compatible_iff_forall_colorable]
  refine ⟨fun h ↦ h n hG0, fun h k hk W _ H hGH ↦ ?_⟩
  have hkn : k ≤ n := by
    by_contra hlt
    exact hk (hG1.mono (by omega))
  -- join `H` with a complete graph on `n - k` vertices
  have h1 : (product G (join H (⊤ : SimpleGraph (Fin (n - k))))).Colorable n := by
    have h2 : (⊤ : SimpleGraph (Fin (n - k))).Colorable (n - k) := by
      simpa using (⊤ : SimpleGraph (Fin (n - k))).colorable_of_fintype
    have h3 := (colorable_add hGH h2).of_hom (productJoinHom G H _)
    rwa [Nat.add_sub_cancel' hkn] at h3
  obtain ⟨a, b, hab, hHa, hb⟩ := Join.colorable_iff.1 (h _ _ h1)
  have hb' : n - k ≤ b := by
    have := hb.chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin] at this
    exact_mod_cast this
  exact hHa.mono (by omega)

/-- Only graphs `H` of the *same* chromatic number have to be tested. -/
theorem compatible_iff_forall_chromaticNumber_eq [Finite V] :
    Compatible G ↔ ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      H.chromaticNumber = G.chromaticNumber →
        (product G H).chromaticNumber = G.chromaticNumber := by
  refine ⟨fun h W _ H hH ↦ by rw [h W H, hH, min_self], fun h ↦ ?_⟩
  cases isEmpty_or_nonempty V
  · exact compatible_of_isEmpty
  obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
  obtain ⟨hG1, hG0⟩ := chromaticNumber_eq_succ_iff.1 hn
  rw [compatible_iff_colorable hn]
  intro W _ H hGH
  by_contra hH
  -- `H` may have larger chromatic number than `G`; pass to an induced subgraph of chromatic
  -- number exactly `n + 1`.
  have := Fintype.ofFinite W
  obtain ⟨s, hs⟩ := exists_induce_chromaticNumber_eq
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, H.colorable_of_fintype⟩) hH
  have h1 := h s (H.induce s) (hs.trans hn.symm)
  have h2 : (product G (H.induce s)).Colorable n :=
    hGH.of_hom (Categorical.map Hom.id (Embedding.induce s).toHom)
  have h3 := h2.chromaticNumber_le
  rw [h1, hn] at h3
  exact absurd (by exact_mod_cast h3 : n + 1 ≤ n) (by omega)

/-- **El-Zahar–Sauer 1985.** For `χ(G) = n + 1`, `G` is compatible iff the graph `K_n ^ G` of all
`n`-colourings of `G` is `n`-colourable. In particular compatibility is a finite check. -/
theorem compatible_iff_colorGraph [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    Compatible G ↔ (colorGraph n G).Colorable n := by
  obtain ⟨-, hG0⟩ := chromaticNumber_eq_succ_iff.1 hG
  rw [compatible_iff_colorable hG]
  exact ⟨fun h ↦ h _ _ (product_colorGraph_colorable n G),
    fun h W _ H hGH ↦ (colorGraph_colorable_iff hG0).1 h W H hGH⟩

/-- For `χ(G) = n + 1`, `G` is weakly compatible iff `K_n ^ G` is `(n + 1)`-colourable. -/
theorem weaklyCompatible_iff_colorGraph [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    WeaklyCompatible G ↔ (colorGraph n G).Colorable (n + 1) := by
  obtain ⟨-, hG0⟩ := chromaticNumber_eq_succ_iff.1 hG
  constructor
  · intro h
    by_contra hne
    rw [← chromaticNumber_le_iff_colorable, not_le, ← hG] at hne
    have h1 := (product_colorGraph_colorable n G).chromaticNumber_le
    rw [h _ _ hne, hG] at h1
    exact absurd (by exact_mod_cast h1 : n + 1 ≤ n) (by omega)
  · intro h W _ H hlt
    refine le_antisymm (chromaticNumber_le_min.trans (min_le_left _ _)) ?_
    by_contra hne
    rw [not_le, hG] at hne
    have h1 : (product G H).Colorable n := by
      rw [← chromaticNumber_le_iff_colorable]
      push_cast at hne
      exact Order.le_of_lt_add_one hne
    obtain ⟨ψ⟩ := (product_colorable_iff hG0).1 h1
    have h2 := (h.of_hom ψ).chromaticNumber_le
    rw [hG] at hlt
    exact absurd hlt (not_lt.2 h2)

/-- **Monotonicity.** A graph of the same chromatic number above a compatible graph in the
homomorphism order is compatible. In particular it suffices to find a compatible subgraph with the
same chromatic number. -/
theorem Compatible.of_hom (h : Compatible G) (f : G →g G')
    (hχ : G'.chromaticNumber ≤ G.chromaticNumber) : Compatible G' := fun W _ H ↦ by
  refine le_antisymm chromaticNumber_le_min ?_
  calc min G'.chromaticNumber H.chromaticNumber
      ≤ min G.chromaticNumber H.chromaticNumber := min_le_min_right _ hχ
    _ = (product G H).chromaticNumber := (h W H).symm
    _ ≤ _ := Categorical.chromaticNumber_mono f Hom.id

/-- Compatibility depends only on the homomorphic-equivalence class; e.g. a graph is compatible
iff its core is. -/
theorem compatible_congr (f : G →g G') (g : G' →g G) : Compatible G ↔ Compatible G' :=
  ⟨fun h ↦ h.of_hom f (chromaticNumber_mono_of_hom g),
    fun h ↦ h.of_hom g (chromaticNumber_mono_of_hom f)⟩

end HedetniemiCompatible
