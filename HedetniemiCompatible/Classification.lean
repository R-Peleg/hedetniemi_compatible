/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.BoundedTests
import GraphCity.Coloring.CoverOrder
import GraphCity.Coloring.PartnerSize
import GraphCity.Coloring.QueryTree
import HedetniemiCompatible.RandomGraphs

/-!
# Structural characterizations of persistent graphs

Let `G` be a finite graph with `χ(G) = q + 1`.

* `persistent_iff_orders`: `G` is persistent iff some partial order on tuples of closed vertex sets
  has `q` linear extensions such that every live cover `A` is above its opposite in one of them.
* `persistent_iff_exists_tree`: `G` is persistent iff there is a tree with inner nodes named by
  vertices, with `q` children for each inner node, and a marking of its leaves with `q` marks, such
  that the paths to two leaves with the same mark take the same branch at the ends of an edge of
  `G`.
* `exists_small_partner_of_not_persistent`: if `G` is not persistent, then some `H` with `χ(H) = q +
  1` and `χ(G × H) ≤ q` has at most `b ^ n` vertices, where `n = |G|` and `b < q` only depends on
  `q`. The exponential graph gives `q ^ n`.
* `exists_same_tests`: this size cannot be bounded by a function of `q`, and small subgraphs do not
  determine persistence. If `X` is persistent and `χ(X) ≥ 5`, then for all `t` and `g` there are a
  persistent graph `G₁` and a nonpersistent graph `G₂` with chromatic number `χ(X)` and no cycles of
  length at most `g`, which have the same degree sequence, the same numbers of homomorphisms, copies
  and induced copies of each graph with at most `t` vertices, the same homomorphisms to such graphs,
  and the same chromatic number of the product with each such graph.
* `exists_large_partners`: in particular, for `k ≥ 5` there is a nonpersistent graph `G` with `χ(G)
  = k` and `χ(G × F) = min (χ(G)) (χ(F))` for all `F` with at most `t` vertices.

The statements are from the notes at https://github.com/elazarg/fresh,
`algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`, which were written by a language model.
The changes are explained in `docs/theorems.md`, Section 27, where the human-readable proofs are.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Persistence GraphCity.HomCounts

universe u

variable {V : Type u} {G : SimpleGraph V} {q : ℕ}

/-- **Order criterion.** -/
theorem persistent_iff_orders [Finite V] (hG : G.chromaticNumber = (q + 1 : ℕ)) : Persistent G ↔
    ∃ L : Fin q → LinearOrder (coverPoset G q), (∀ c A B, A ≤ B → (L c).le A B) ∧
      ∀ A, ∀ hA : A ∈ liveCovers G q, ∃ c, (L c).lt ⟨opps G A, .inr ⟨A, hA, rfl⟩⟩ ⟨A, .inl hA⟩ :=
  (persistent_iff_persistentAt hG).trans Persistence.persistent_iff_orders

/-- **Tree criterion.** -/
theorem persistent_iff_exists_tree [Finite V] (hG : G.chromaticNumber = (q + 1 : ℕ)) :
    Persistent G ↔ ∃ T : QueryTree V q, T.Reduced ∧ ∃ μ, QueryTree.IsMarking G T μ :=
  (persistent_iff_persistentAt hG).trans Persistence.persistent_iff_exists_tree

/-- **Small partners.** -/
theorem exists_small_partner_of_not_persistent [Fintype V] (hq : 2 ≤ q)
    (hG : G.chromaticNumber = (q + 1 : ℕ)) (h : ¬ Persistent G) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), (m : ℝ) ≤ base q ^ Fintype.card V ∧ base q < q ∧
      H.chromaticNumber = (q + 1 : ℕ) ∧ (Categorical.product G H).chromaticNumber ≤ q := by
  obtain ⟨m, H, hm, hH, hGH⟩ := exists_small_partner hq (chromaticNumber_eq_succ_iff.1 hG).2
    fun h' ↦ h ((persistent_iff_persistentAt hG).2 h')
  exact ⟨m, H, hm, base_lt hq, hH, hGH.chromaticNumber_le⟩

/-- **Small tests do not detect persistence.** -/
theorem exists_same_tests {X₀ : Type} [Finite X₀] {X : SimpleGraph X₀} (hX : Persistent X)
    (hX5 : 5 ≤ X.chromaticNumber) (t g : ℕ) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticNumber = X.chromaticNumber ∧ G₂.chromaticNumber = X.chromaticNumber ∧
      (∀ (x : V₁) (p : G₁.Walk x x), p.IsCycle → g < p.length) ∧
      (∀ (x : V₂) (p : G₂.Walk x x), p.IsCycle → g < p.length) ∧
      Persistent G₁ ∧ ¬ Persistent G₂ ∧ (∀ d, degNum G₁ d = degNum G₂ d) ∧
      ∀ (U : Type) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t →
        homNum F G₁ = homNum F G₂ ∧ injNum F G₁ = injNum F G₂ ∧ embNum F G₁ = embNum F G₂ ∧
        (Nonempty (G₁ →g F) ↔ Nonempty (G₂ →g F)) ∧
        (Categorical.product G₁ F).chromaticNumber =
          (Categorical.product G₂ F).chromaticNumber := by
  have := Fintype.ofFinite X₀
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, X.colorable_of_fintype⟩)
  rw [← hn] at hX5
  have hn5 : 5 ≤ n := by exact_mod_cast hX5
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  obtain ⟨V₁, V₂, _, _, G₁, G₂, hχ₁, hχ₂, hg₁, hg₂, hp, hnot, hdeg, htest⟩ :=
    BoundedTests.exists_same_tests.{0, 0} (by omega) hn.symm t g
  refine ⟨V₁, V₂, inferInstance, inferInstance, G₁, G₂, hχ₁.trans hn, hχ₂.trans hn, hg₁, hg₂,
    fun W _ H ↦ ?_, fun h ↦ hnot ((persistent_iff_persistentAt hχ₂).1 h), hdeg, htest⟩
  rw [hp W H, hχ₁.trans hn]
  exact hX W H

/-- **The partner of a nonpersistent graph can be large.** -/
theorem exists_large_partners {k : ℕ} (hk : 5 ≤ k) (t g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.chromaticNumber = k ∧ ¬ Persistent G ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
        ∀ (U : Type) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t →
          (Categorical.product G F).chromaticNumber = min G.chromaticNumber F.chromaticNumber := by
  have hχ : (⊤ : SimpleGraph (Fin k)).chromaticNumber = k := by
    rw [chromaticNumber_top, Fintype.card_fin]
  have hc : Persistent (⊤ : SimpleGraph (Fin k)) := by
    refine persistent_of_isClique (Q := Finset.univ) (fun _ _ _ _ h ↦ h) ?_
    rw [hχ, Finset.card_univ, Fintype.card_fin]
  obtain ⟨V₁, V₂, _, _, G₁, G₂, hχ₁, hχ₂, -, hg₂, h₁, h₂, -, htest⟩ :=
    exists_same_tests hc (by rw [hχ]; exact_mod_cast hk) t g
  refine ⟨V₂, inferInstance, G₂, hχ₂.trans hχ, h₂, hg₂, fun U _ F hU ↦ ?_⟩
  rw [← (htest U F hU).2.2.2.2, h₁ U F, hχ₁, hχ₂]

end HedetniemiCompatible
