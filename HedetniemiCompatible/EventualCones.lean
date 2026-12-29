/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.ConeBounds
import GraphCity.Coloring.ConeCodeFour
import GraphCity.Coloring.ConeOrder
import GraphCity.Coloring.SelectorSweep
import HedetniemiCompatible.Repair
import HedetniemiCompatible.SharedHub
import HedetniemiCompatible.Sufficient
import HedetniemiCompatible.Threshold

/-!
# Every graph has persistent iterated cones

* `persistent_join_top_of_cubic_le`: for every finite graph `G`, the join `G ∨ K_j` is persistent
  for all `j ≥ 64 |V(G)| ^ 3`. So every graph becomes persistent if we add enough cone vertices.
* `persistent_join_top_of_order`: a better bound. If `χ(G) = n + 1`, then
  `j ≥ |V(G)| (|V(G)| + n) L` is enough, where `n + j < 2 ^ L`. This is about `|V(G)| ^ 2 log
  |V(G)|`.
* `persistent_of_clique_join`: the same for a clique `Q` which is completely joined to a set `W`
  with `64 |W| ^ 3 ≤ |Q|`, in any graph of chromatic number at most `χ(G[W]) + |Q|`. See
  `persistent_of_clique_join_order` for the better bound.
* `exists_forall_persistent_join_top`: if `G` is persistent, then `G ∨ K_j` is persistent for all
  `j ≥ J`, where `J` depends only on `χ(G)`. So only a bounded number of cones is open in the
  conjecture that cones over persistent graphs are persistent.

For `χ(G) = 5` the bounds are much better.

* `persistent_join_top_of_five`: `G ∨ K_j` is persistent for `j ≥ χ(K_4 ^ G) + 5`. It is not
  persistent for `j < χ(K_4 ^ G) - 4`, by `Persistent.colorGraph_colorable_add`.
* `persistent_join_top_of_five_card`: so it is persistent for `j ≥ 4 |V(G)| + 1`.
* `Persistent.join_top_of_five`: if `G` is persistent, `G ∨ K_j` is persistent for `j ≥ 8`. So the
  only open cases are `j ≤ 7`, for graphs in which no connected non-bipartite subgraph has the
  property that any four of its vertices have a common neighbour. In particular all neighbourhoods
  are bipartite (`Persistent.of_not_persistent_join_top`).

Finally, `exists_persistent_not_hasSelector`: a persistent graph need not have a selector at the
level one below its chromatic number.

We did not find these statements in the literature. The human-readable proofs are in
`docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.ConeCode GraphCity.Exponential GraphCity.Join
  GraphCity.Selector

universe u

variable {V : Type u} {G : SimpleGraph V} {n j q : ℕ}

/-- **Every graph has persistent iterated cones.** For every finite graph `G`, the graph `G ∨ K_j`
is persistent for all `j ≥ 64 |V(G)| ^ 3`. -/
theorem persistent_join_top_of_cubic_le [Fintype V] (G : SimpleGraph V)
    (hj : 64 * Fintype.card V ^ 3 ≤ j) : Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  classical
  cases isEmpty_or_nonempty V
  · refine persistent_of_isClique (Q := Finset.univ) ?_ (colorable_of_fintype _).chromaticNumber_le
    rintro (v | i) - (w | i') - h
    · exact isEmptyElim v
    · exact isEmptyElim v
    · exact isEmptyElim w
    · exact join_adj_inr.2 fun he ↦ h (by rw [he])
  · obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
    exact persistent_of_colorGraph (chromaticNumber_join_top hn j)
      (colorGraph_join_top_colorable_of_cubic_le (chromaticNumber_eq_succ_iff.1 hn).2 hj)

/-- **Quadratically many cone vertices, up to a logarithm.** If `χ(G) = n + 1` and
`|V(G)| (|V(G)| + n) L ≤ j`, where `n + j < 2 ^ L`, then `G ∨ K_j` is persistent. -/
theorem persistent_join_top_of_order [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ)) {L : ℕ}
    (hL : n + j < 2 ^ L) (hj : Fintype.card V * ((Fintype.card V + n) * L) ≤ j) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty n)
  exact persistent_of_colorGraph (chromaticNumber_join_top hG j)
    (colorGraph_join_top_colorable_of_order hG0 hL hj)

/-- If a clique `Q` is completely joined to `W` and `χ(G) ≤ χ(G[W]) + |Q|`, it is enough to consider
the iterated cone `G[W] ∨ K_{|Q|}`. -/
theorem persistent_of_persistent_join_top {Q W : Finset V} (hQ : G.IsClique Q)
    (hQW : ∀ w ∈ W, ∀ q ∈ Q, G.Adj w q)
    (hχ : G.chromaticNumber ≤ (G.induce (W : Set V)).chromaticNumber + Q.card)
    (h : Persistent (join (G.induce (W : Set V)) (⊤ : SimpleGraph (Fin Q.card)))) :
    Persistent G := by
  classical
  let e := Q.equivFin.symm
  have hφ : ∀ x y, (join (G.induce (W : Set V)) (⊤ : SimpleGraph (Fin Q.card))).Adj x y →
      G.Adj (Sum.elim Subtype.val (fun i ↦ (e i : V)) x)
        (Sum.elim Subtype.val (fun i ↦ (e i : V)) y) := by
    rintro (v | i) (w | i') h
    · exact (join_adj_inl.1 h : (G.induce (W : Set V)).Adj v w)
    · exact hQW v v.2 _ (e i').2
    · exact (hQW w w.2 _ (e i).2).symm
    · exact hQ (e i).2 (e i').2 fun he ↦ join_adj_inr.1 h (e.injective (Subtype.ext he))
  refine h.of_hom ⟨_, fun {x y} h ↦ hφ x y h⟩ ?_
  rwa [chromaticNumber_join, chromaticNumber_top, Fintype.card_fin]

/-- **Cliques joined to small sets**, with the better bound. Let `χ(G[W]) ≤ m`, let `Q` be a clique
which is completely joined to `W`, and let `|W| (|W| + m) L ≤ |Q|`, where `m + |Q| ≤ 2 ^ L`. If
`χ(G) ≤ χ(G[W]) + |Q|`, then `G` is persistent. -/
theorem persistent_of_clique_join_order {Q W : Finset V} (hQ : G.IsClique Q)
    (hQW : ∀ w ∈ W, ∀ q ∈ Q, G.Adj w q) {m L : ℕ}
    (hm : (G.induce (W : Set V)).chromaticNumber ≤ m) (hL : m + Q.card ≤ 2 ^ L)
    (hcard : W.card * ((W.card + m) * L) ≤ Q.card)
    (hχ : G.chromaticNumber ≤ (G.induce (W : Set V)).chromaticNumber + Q.card) : Persistent G := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · refine persistent_of_isClique hQ (hχ.trans_eq ?_)
    have : IsEmpty ((∅ : Finset V) : Set V) := by simp
    rw [chromaticNumber_eq_zero_of_isEmpty, zero_add]
  · have : Nonempty (W : Set V) := hW.to_subtype
    obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ (G.induce (W : Set V))
    have hnm : n + 1 ≤ m := by
      rw [hn] at hm
      exact_mod_cast hm
    refine persistent_of_persistent_join_top hQ hQW hχ
      (persistent_join_top_of_order hn (by omega : n + Q.card < 2 ^ L) ?_)
    have h1 : Fintype.card (W : Set V) = W.card := by simp
    rw [h1]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))).trans hcard

/-- **Cliques joined to small sets.** Let `Q` be a clique which is completely joined to `W`, with
`64 |W| ^ 3 ≤ |Q|`. If `χ(G) ≤ χ(G[W]) + |Q|`, then `G` is persistent. -/
theorem persistent_of_clique_join {Q W : Finset V} (hQ : G.IsClique Q)
    (hQW : ∀ w ∈ W, ∀ q ∈ Q, G.Adj w q) (hcard : 64 * W.card ^ 3 ≤ Q.card)
    (hχ : G.chromaticNumber ≤ (G.induce (W : Set V)).chromaticNumber + Q.card) : Persistent G :=
  persistent_of_persistent_join_top hQ hQW hχ
    (persistent_join_top_of_cubic_le (G.induce (W : Set V)) (j := Q.card) (by simpa using hcard))

/-- **Persistent graphs have persistent iterated cones, with boundedly many exceptions.** The bound
depends only on the chromatic number. -/
theorem exists_forall_persistent_join_top (n : ℕ) : ∃ J : ℕ, ∀ (V : Type u) [Finite V]
    (G : SimpleGraph V), G.chromaticNumber = (n + 1 : ℕ) → Persistent G → ∀ j, J ≤ j →
      Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  obtain ⟨J, hJ⟩ := exists_colorGraph_join_top_colorable.{u} n n
  refine ⟨J, fun V _ G hG h j hj ↦ ?_⟩
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty n)
  exact persistent_of_colorGraph (chromaticNumber_join_top hG j)
    (hJ V G hG0 ((persistent_iff_colorGraph hG).1 h) j hj)

/-- **Iterated cones over `5`-chromatic graphs.** If `χ(G) = 5` and `χ(K_4 ^ G) ≤ q`, then `G ∨ K_j`
is persistent for all `j ≥ q + 5`. -/
theorem persistent_join_top_of_five [Finite V] (hG : G.chromaticNumber = 5)
    (hq : (colorGraph 4 G).Colorable q) (hj : q + 5 ≤ j) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  have hG : G.chromaticNumber = (4 + 1 : ℕ) := by rw [hG]; rfl
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty 4)
  exact persistent_of_colorGraph (chromaticNumber_join_top hG j)
    (colorGraph_four_join_top_colorable hG0 hq hj)

/-- If `χ(G) = 5`, then `G ∨ K_j` is persistent for all `j ≥ 4 |V(G)| + 1`. -/
theorem persistent_join_top_of_five_card [Fintype V] (hG : G.chromaticNumber = 5)
    (hj : 4 * Fintype.card V + 1 ≤ j) : Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  classical
  have h5 : G.chromaticNumber = (4 + 1 : ℕ) := by rw [hG]; rfl
  have hG0 := (chromaticNumber_eq_succ_iff.1 h5).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty 4)
  have h1 := colorGraph_colorable_of_monochromatic
    (meetsMonochromatic_erase hG0 (Classical.arbitrary V))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have := Fintype.card_pos (α := V)
  exact persistent_join_top_of_five hG h1 (by omega)

/-- For the Kneser graphs `K(2 k + 3, k)`, which are nonpersistent for large `k`, a linear number of
cone vertices is enough. -/
theorem persistent_kneser_three_join_top_of_le {k : ℕ} (hk : 0 < k)
    (hj : 4 * (2 * k + 3).choose k + 1 ≤ j) :
    Persistent (join (Kneser.kneser (2 * k + 3) k) (⊤ : SimpleGraph (Fin j))) := by
  refine persistent_join_top_of_five_card (chromaticNumber_kneser_add hk) ?_
  rwa [Fintype.card_finset_len, Fintype.card_fin]

/-- **Cones over persistent `5`-chromatic graphs.** If `χ(G) = 5` and `G` is persistent, then `G ∨
K_j` is persistent for all `j ≥ 8`. -/
theorem Persistent.join_top_of_five [Finite V] (h : Persistent G) (hG : G.chromaticNumber = 5)
    (hj : 8 ≤ j) : Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  have hG : G.chromaticNumber = (4 + 1 : ℕ) := by rw [hG]; rfl
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty 4)
  exact persistent_of_colorGraph (chromaticNumber_join_top hG j)
    (colorGraph_four_join_top_colorable_of_colorable hG0 ((persistent_iff_colorGraph hG).1 h) hj)

/-- **What is open for `5`-chromatic graphs.** If `G` is persistent with `χ(G) = 5`, but some
iterated cone `G ∨ K_j` is not, then `j ≤ 7`, and `G` has no connected non-bipartite subgraph in
which any four vertices have a common neighbour. In particular all neighbourhoods in `G` are
bipartite: `G` contains no odd wheel. -/
theorem Persistent.of_not_persistent_join_top [Finite V] (h : Persistent G)
    (hG : G.chromaticNumber = 5) (hj : ¬ Persistent (join G (⊤ : SimpleGraph (Fin j)))) :
    j ≤ 7 ∧ ¬ HasSharedHub G 0 ∧ ∀ x, (G.induce (G.neighborSet x)).Colorable 2 := by
  have hno : ¬ HasSharedHub G 0 := fun hhub ↦
    hj (h.join_top_of_hasSharedHub (m := 0) (by rw [hG]; rfl) hhub j)
  refine ⟨?_, hno, fun x ↦ ?_⟩
  · by_contra hlt
    exact hj (h.join_top_of_five hG (by omega))
  · by_contra hx
    exact hno (hasHub_one hx).hasSharedHub

/-- There is a finite graph `G` such that no iterated cone over `G` has a selector at the level one
below its chromatic number. -/
theorem exists_join_top_not_hasSelector : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (n : ℕ),
    G.chromaticNumber = (n + 1 : ℕ) ∧
      ∀ j : ℕ, ¬ HasSelector (join G (⊤ : SimpleGraph (Fin j))) (n + j) Empty := by
  obtain ⟨V, _, G, hG, h⟩ := exists_not_hasSelector 4
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty 4)
  obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
  have h4 : 4 ≤ n := by
    by_contra hlt
    exact hG ((chromaticNumber_eq_succ_iff.1 hn).1.mono (by omega))
  exact ⟨V, inferInstance, G, n, hn, fun j hj ↦ h (Fin j) n h4 hj.of_join_top⟩

/-- **Persistent graphs need not have selectors.** An iterated cone over a shift graph is persistent
but has no selector at the level one below its chromatic number. -/
theorem exists_persistent_not_hasSelector : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (n : ℕ),
    G.chromaticNumber = (n + 1 : ℕ) ∧ Persistent G ∧ ¬ HasSelector G n Empty := by
  obtain ⟨V, _, G, n, hn, h⟩ := exists_join_top_not_hasSelector
  have := Fintype.ofFinite V
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact (chromaticNumber_eq_succ_iff.1 hn).2 (.of_isEmpty n)
  exact ⟨_, inferInstance, _, _, chromaticNumber_join_top hn _,
    persistent_join_top_of_cubic_le G le_rfl, h _⟩

end HedetniemiCompatible
