/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.CliqueJoin
import GraphCity.Coloring.CriticalDegree
import HedetniemiCompatible.EventualCones
import HedetniemiCompatible.Nonpersistent
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Conditions on the number of vertices and edges

*Few vertices.* Let `χ(G) = k ≤ 2 ^ L`.
* `persistent_of_sq_card_sub_le`: if `17 (|V(G)| - k) ^ 2 L ≤ k`, then `G` is persistent. So
  `|V(G)| ≤ k + √(k / (17 ⌈log₂ k⌉))` is sufficient.
* `persistent_of_card_le_add_two`: if `|V(G)| ≤ k + 2`, then `G` is persistent, for all `k`.

*Few edges.* A graph with `χ(G) = n + 1` has at least `n (n + 1) / 2` edges. Let `n + 1 ≤ 2 ^ L`.
* `persistent_of_sq_card_edgeFinset_sub_le`: if
  `17 (2 |E(G)| - n (n + 1)) ^ 2 L ≤ (n + 1) n ^ 2`, then `G` is persistent. So at most
  `n (n + 1) / 2 + n √((n + 1) / (68 L))` edges are sufficient.
* `persistent_of_card_edgeFinset_lt`: if `2 |E(G)| < n (n + 4)`, then `G` is persistent, for all
  `n`.
* `exists_not_persistent_card_le`: there is a constant `C` such that for all large `n` some
  nonpersistent graph has `χ(G) = n + 1`, at most `C n` vertices and at most `C n ^ 2` edges. For
  explicit numbers see `ExplicitNonpersistent.lean`: for each `χ ≥ 9` there is a nonpersistent graph
  with about `3 χ` vertices and `(5 / 2) χ ^ 2` edges, and all larger numbers occur too.

*Many edges.*
* `persistent_of_sq_card_compl_le`: if `m` pairs of vertices are not adjacent, `|V(G)| ≤ 2 ^ L` and
  `10 m ^ 2 L ≤ |V(G)|`, then `G` is persistent.
* `persistent_of_card_turanGraph_lt`: if `χ(G) = n + 1` and `G` has more edges than the Turán graph
  with `n` parts, then `G` is persistent, since it contains `K_{n + 1}`.

For the first two parts, `G` is up to few vertices a clique which is completely joined to a small
set (`GraphCity.CliqueJoin.exists_clique_join`), and cones with many cone vertices are persistent
(`persistent_of_clique_join_order`). We did not find these statements in the literature, except that
graphs with few vertices are considered by Fukasaku, Furuya and Higashitani (arXiv:1911.09799). The
human-readable proofs are in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.CliqueJoin GraphCity.Join

universe u

variable {V : Type u} {G : SimpleGraph V} {k n p : ℕ}

/-- **Few vertices**, with a parameter. -/
theorem persistent_of_card_le_add [Fintype V] {L : ℕ} (hk : G.chromaticNumber = k)
    (hp : Fintype.card V ≤ k + p) (hL : k ≤ 2 ^ L) (h : 15 * p ^ 2 * L + 2 * p ≤ k) :
    Persistent G := by
  obtain ⟨Q, W, hQ, hQW, hW, hQk, hχ⟩ := exists_clique_join hk hp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2
    ⟨_, (G.induce (W : Set V)).colorable_of_fintype⟩)
  have hmk : m + Q.card = k := by
    rw [← hm] at hχ
    exact_mod_cast hχ
  refine persistent_of_clique_join_order hQ hQW hm.ge (hmk.trans_le hL) ?_ (by rw [hk]; exact hχ.ge)
  calc W.card * ((W.card + m) * L) ≤ 3 * p * ((3 * p + 2 * p) * L) :=
        Nat.mul_le_mul hW (Nat.mul_le_mul_right _ (by omega))
    _ = 15 * p ^ 2 * L := by ring
    _ ≤ Q.card := by omega

/-- **Few vertices.** If `χ(G) = k ≤ 2 ^ L` and `17 (|V(G)| - k) ^ 2 L ≤ k`, then `G` is persistent.
-/
theorem persistent_of_sq_card_sub_le [Fintype V] {L : ℕ} (hk : G.chromaticNumber = k)
    (hL : k ≤ 2 ^ L) (h : 17 * (Fintype.card V - k) ^ 2 * L ≤ k) : Persistent G := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · exact persistent_of_chromaticNumber_le_four (by
      rw [hk]
      exact_mod_cast hL.trans (by norm_num))
  refine persistent_of_card_le_add (p := Fintype.card V - k) hk (by omega) hL ?_
  set p := Fintype.card V - k
  have h1 : p ≤ p ^ 2 * L := (Nat.le_self_pow (by norm_num) p).trans (Nat.le_mul_of_pos_right _ hL0)
  have h2 : 17 * p ^ 2 * L = 15 * p ^ 2 * L + 2 * (p ^ 2 * L) := by ring
  omega

/-- **Two more vertices than colours.** If `|V(G)| ≤ χ(G) + 2`, then `G` is persistent. -/
theorem persistent_of_card_le_add_two [Fintype V] (hk : G.chromaticNumber = k)
    (hp : Fintype.card V ≤ k + 2) : Persistent G := by
  classical
  rcases Nat.lt_or_ge 4 k with h4 | h4
  swap
  · exact persistent_of_chromaticNumber_le_four (by rw [hk]; exact_mod_cast h4)
  obtain ⟨Q, W, hQ, hQW, -, hQk, hχ⟩ := exists_clique_join hk hp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2
    ⟨_, (G.induce (W : Set V)).colorable_of_fintype⟩)
  have hmk : m + Q.card = k := by
    rw [← hm] at hχ
    exact_mod_cast hχ
  -- move `4 - m` vertices of the clique to `W`
  obtain ⟨Q', hQ', hcard⟩ := Finset.exists_subset_card_eq (s := Q) (n := 4 - m) (by omega)
  have hQ1 : G.IsClique ((Q \ Q' : Finset V) : Set V) := hQ.subset (by simp)
  have hQ2 : G.IsClique (Q' : Set V) := hQ.subset (by exact_mod_cast hQ')
  have hjoin : ∀ w ∈ W ∪ Q', ∀ q ∈ Q \ Q', G.Adj w q := by
    intro w hw q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.1 hq
    rcases Finset.mem_union.1 hw with hw | hw
    · exact hQW w hw q hq1
    · exact hQ (hQ' hw) hq1 fun h ↦ hq2 (h ▸ hw)
  have hc := Finset.card_sdiff_add_card_eq_card hQ'
  have h1 := chromaticNumber_induce_add_card_le hQ2 (fun w hw q hq ↦ hQW w hw q (hQ' hq))
    (U := W ∪ Q') Finset.subset_union_right Finset.subset_union_left
  have h2 := chromaticNumber_induce_add_card_le hQ1 hjoin (Finset.subset_univ _)
    (Finset.subset_univ _)
  have h3 : (G.induce ((Finset.univ : Finset V) : Set V)).chromaticNumber ≤ G.chromaticNumber :=
    chromaticNumber_mono_of_hom (Embedding.induce _).toHom
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2
    ⟨_, (G.induce ((W ∪ Q' : Finset V) : Set V)).colorable_of_fintype⟩)
  have h4 := h2.trans h3
  rw [← hr, ← hm] at h1
  rw [← hr, hk] at h4
  have h1 : m + Q'.card ≤ r := by exact_mod_cast h1
  have h4 : r + (Q \ Q').card ≤ k := by exact_mod_cast h4
  have hr4 : r = 4 := by omega
  let X := {q // q ∈ Q \ Q'}
  let φ : join (G.induce ((W ∪ Q' : Finset V) : Set V)) (⊤ : SimpleGraph X) →g G :=
    { toFun := Sum.elim Subtype.val Subtype.val
      map_rel' := by
        rintro (v | i) (w | i') h
        · exact (join_adj_inl.1 h : (G.induce ((W ∪ Q' : Finset V) : Set V)).Adj v w)
        · exact hjoin v v.2 _ i'.2
        · exact (hjoin w w.2 _ i.2).symm
        · exact hQ1 i.2 i'.2 fun he ↦ join_adj_inr.1 h (Subtype.ext he) }
  refine (persistent_join_complete (X := X) (by rw [← hr, hr4]; rfl)).of_hom φ ?_
  rw [chromaticNumber_join, chromaticNumber_top, ← hr, hk, Fintype.card_coe]
  exact_mod_cast (by omega : k ≤ r + (Q \ Q').card)

/-- If `2 |E(G)| < n (N + 1)` and `χ(G) = n + 1`, it is enough to consider the induced subgraphs
with at most `N` vertices and the same chromatic number. -/
theorem persistent_of_forall_induce [Fintype V] [DecidableRel G.Adj] {N : ℕ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hE : 2 * G.edgeFinset.card < n * (N + 1))
    (h : ∀ U : Finset V, U.card ≤ N → (G.induce (U : Set V)).chromaticNumber = (n + 1 : ℕ) →
      Persistent (G.induce (U : Set V))) : Persistent G := by
  obtain ⟨hG1, hG0⟩ := chromaticNumber_eq_succ_iff.1 hG
  obtain ⟨U, hU, hcard⟩ := exists_finset_mul_card_le hG0
  have hUχ : (G.induce (U : Set V)).chromaticNumber = (n + 1 : ℕ) :=
    chromaticNumber_eq_succ_iff.2 ⟨hG1.of_hom (Embedding.induce _).toHom, hU⟩
  refine (h U ?_ hUχ).of_hom (Embedding.induce _).toHom (by rw [hG, hUχ])
  have := lt_of_mul_lt_mul_left (hcard.trans_lt hE) (Nat.zero_le n)
  omega

/-- **Few edges**, with a parameter. -/
theorem persistent_of_card_edgeFinset_lt_add [Fintype V] [DecidableRel G.Adj] {L : ℕ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hE : 2 * G.edgeFinset.card < n * (n + p + 2))
    (hL : n + 1 ≤ 2 ^ L) (h : 15 * p ^ 2 * L + 2 * p ≤ n + 1) : Persistent G :=
  persistent_of_forall_induce (N := n + 1 + p) hG (hE.trans_eq (by ring)) fun U hU hχ ↦
    persistent_of_card_le_add hχ (by simpa using hU) hL h

/-- **Few edges.** Let `χ(G) = n + 1 ≤ 2 ^ L`. If `2 |E(G)| - n (n + 1)` is at most
`n √((n + 1) / (17 L))`, then `G` is persistent. -/
theorem persistent_of_sq_card_edgeFinset_sub_le [Fintype V] [DecidableRel G.Adj] {L : ℕ}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hL : n + 1 ≤ 2 ^ L)
    (h : 17 * (2 * G.edgeFinset.card - n * (n + 1)) ^ 2 * L ≤ (n + 1) * n ^ 2) :
    Persistent G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact persistent_of_chromaticNumber_le_four (by rw [hG]; exact_mod_cast (by norm_num))
  have hL0 : 0 < L := by
    by_contra hL0
    obtain rfl : L = 0 := by omega
    omega
  let x := 2 * G.edgeFinset.card - n * (n + 1)
  have h1 : x < n * (x / n + 1) := Nat.lt_mul_div_succ x hn
  have h2 : x / n * n ≤ x := Nat.div_mul_le_self x n
  refine persistent_of_card_edgeFinset_lt_add (p := x / n) hG ?_ hL ?_
  · have h3 : n * (n + x / n + 2) = n * (n + 1) + n * (x / n + 1) := by ring
    omega
  · have h3 : 17 * (x / n) ^ 2 * L ≤ n + 1 := by
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hn 2)
      calc 17 * (x / n) ^ 2 * L * n ^ 2 = 17 * (x / n * n) ^ 2 * L := by ring
        _ ≤ 17 * x ^ 2 * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2))
        _ ≤ _ := h
    have h4 : x / n ≤ (x / n) ^ 2 * L :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_right _ hL0)
    have h5 : 17 * (x / n) ^ 2 * L = 15 * (x / n) ^ 2 * L + 2 * ((x / n) ^ 2 * L) := by ring
    omega

/-- **Few edges, for all chromatic numbers.** If `χ(G) = n + 1` and `2 |E(G)| < n (n + 4)`, then `G`
is persistent. -/
theorem persistent_of_card_edgeFinset_lt [Fintype V] [DecidableRel G.Adj]
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hE : 2 * G.edgeFinset.card < n * (n + 4)) :
    Persistent G :=
  persistent_of_forall_induce (N := n + 3) hG hE fun U hU hχ ↦
    persistent_of_card_le_add_two hχ (by simpa using hU)

/-- **The edge condition is at most quadratic.** For all large `n` there is a nonpersistent graph
with `χ(G) = n + 1`, at most `C n` vertices and at most `C n ^ 2` edges. -/
theorem exists_not_persistent_card_le : ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∃ (V : Type u) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.chromaticNumber = (n + 1 : ℕ) ∧
      ¬ Persistent G ∧ Fintype.card V ≤ C * n ∧ G.edgeFinset.card ≤ C * n ^ 2 := by
  classical
  obtain ⟨C, n₀, h⟩ := exists_critical_pinnedIncompatible_card_le.{u}
  refine ⟨C ^ 2 + C, max n₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨V, _, G, x, hG, hpin, hcard⟩ := h n ((le_max_left _ _).trans hn)
  have := Fintype.ofFinite V
  have : NeZero n := ⟨by have := (le_max_right n₀ 1).trans hn; omega⟩
  have hχ := IsCritical.chromaticNumber hG
  rw [Nat.card_eq_fintype_card] at hcard
  refine ⟨V, inferInstance, G, inferInstance, hχ,
    fun h ↦ hpin.not_colorable hG.not_colorable ((persistent_iff_colorGraph hχ).1 h), ?_, ?_⟩
  · exact hcard.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · calc G.edgeFinset.card ≤ (Fintype.card V).choose 2 := card_edgeFinset_le_card_choose_two
      _ ≤ Fintype.card V ^ 2 := Nat.choose_le_pow _ _
      _ ≤ (C * n) ^ 2 := Nat.pow_le_pow_left hcard 2
      _ = C ^ 2 * n ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- **Few missing edges.** If `m` pairs of vertices of `G` are not adjacent, `|V(G)| ≤ 2 ^ L`, and
`10 m ^ 2 L ≤ |V(G)|`, then `G` is persistent. -/
theorem persistent_of_sq_card_compl_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {L : ℕ}
    (hL : Fintype.card V ≤ 2 ^ L)
    (h : 10 * (Gᶜ).edgeFinset.card ^ 2 * L ≤ Fintype.card V) : Persistent G := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · exact persistent_of_chromaticNumber_le_four
      ((G.colorable_of_fintype.mono (hL.trans (by norm_num))).chromaticNumber_le)
  let W := Finset.univ.filter fun v ↦ 0 < (Gᶜ).degree v
  have hW : W.card ≤ 2 * (Gᶜ).edgeFinset.card := by
    rw [← (Gᶜ).sum_degrees_eq_twice_card_edges, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.1 hv).2).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ W))
  have hQ : ∀ q ∈ Wᶜ, ∀ v, v ≠ q → G.Adj v q := by
    intro q hq v hv
    by_contra hadj
    refine Finset.mem_compl.1 hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [degree_pos_iff_exists_adj]
    exact ⟨v, (compl_adj _ _ _).2 ⟨hv.symm, fun h ↦ hadj h.symm⟩⟩
  have hWc := Finset.card_compl W
  have hWV : W.card ≤ Fintype.card V := Finset.card_le_univ W
  have hWχ : (G.induce (W : Set V)).chromaticNumber ≤ W.card := by
    have := (G.induce (W : Set V)).colorable_of_fintype.chromaticNumber_le
    simpa using this
  refine persistent_of_clique_join_order (Q := Wᶜ) (W := W) (L := L)
    (fun a _ b hb hab ↦ hQ b hb a hab)
    (fun w hw q hq ↦ hQ q hq w fun he ↦ Finset.mem_compl.1 hq (he ▸ hw)) hWχ (by omega) ?_ ?_
  · set m := (Gᶜ).edgeFinset.card
    have h1 : W.card * ((W.card + W.card) * L) ≤ 2 * m * ((2 * m + 2 * m) * L) :=
      Nat.mul_le_mul hW (Nat.mul_le_mul_right _ (Nat.add_le_add hW hW))
    have h2 : 2 * m * ((2 * m + 2 * m) * L) = 8 * (m ^ 2 * L) := by ring
    have h3 : m ≤ m ^ 2 * L :=
      (Nat.le_self_pow (by norm_num) m).trans (Nat.le_mul_of_pos_right _ hL0)
    have h4 : 10 * m ^ 2 * L = 10 * (m ^ 2 * L) := by ring
    omega
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2
      ⟨_, (G.induce (W : Set V)).colorable_of_fintype⟩)
    rw [← hm]
    have h1 := (colorable_of_partners (chromaticNumber_le_iff_colorable.1 hm.ge) (Q := Wᶜ) (T := ∅)
      (fun v ↦ by simpa using em (v ∈ W)) (fun v ↦ v.1) Subtype.val_injective
      fun v ↦ absurd v.2 (Finset.notMem_empty _)).chromaticNumber_le
    exact_mod_cast h1

/-- **Many edges.** If `χ(G) = n + 1` and `G` has more edges than the Turán graph with `n` parts,
then `G` is persistent. -/
theorem persistent_of_card_turanGraph_lt [Fintype V] [DecidableRel G.Adj]
    (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : (turanGraph (Fintype.card V) n).edgeFinset.card < G.edgeFinset.card) : Persistent G := by
  have h1 : ¬ G.CliqueFree (n + 1) := fun hfree ↦
    absurd (hfree.card_edgeFinset_le.trans_eq card_edgeFinset_turanGraph.symm) (not_le.2 h)
  rw [CliqueFree] at h1
  push Not at h1
  obtain ⟨Q, hQ⟩ := h1
  exact persistent_of_isClique hQ.isClique (by rw [hG, hQ.card_eq])

/-- The same with a simpler bound: `|E(G)| > (1 - 1 / n) |V(G)| ^ 2 / 2`. -/
theorem persistent_of_sq_card_lt [Fintype V] [DecidableRel G.Adj]
    (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : (n - 1) * Fintype.card V ^ 2 < 2 * n * G.edgeFinset.card) : Persistent G :=
  persistent_of_card_turanGraph_lt hG
    (lt_of_mul_lt_mul_left (mul_card_edgeFinset_turanGraph_le.trans_lt h) (Nat.zero_le _))

end HedetniemiCompatible
