/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorSweep
import GraphCity.Coloring.Wide
import GraphCity.Families.StableKneser
import HedetniemiCompatible.Repair
import HedetniemiCompatible.Threshold

/-!
# Joins with cliques

Let `χ(G) = n + 1` and `q = χ(K_n ^ G)`. We write `G ∨ K_j` for the join with a clique.

* `Persistent.cone`, `Persistent.join_top`: if `G` is persistent, so are the cone `G ∨ K_1` and all
  `G ∨ K_j`. This was the cone conjecture in earlier versions.
* `persistent_join_top_of_colorable`: `G ∨ K_j` is persistent for all `j ≥ q`.
* `exists_threshold`: so there is `t` such that `G ∨ K_j` is persistent iff `j ≥ t`, and
  `q - n ≤ t ≤ q`.
* `persistent_join_top_of_isIndepSet`, `persistent_join_top_of_mul_le`: `t ≤ n (|V(G)| - α(G))`, and
  so `t ≤ n (|V(G)| - 1)`. Hence every graph becomes persistent if we
  add at most `(|V(G)| - 1) ^ 2` cone vertices (`persistent_join_top_of_sq_le`).
* `persistent_of_clique_join`: the same for a clique `Q` which is completely joined to a set `W`, in
  a larger graph.
* `exists_not_persistent_join_top`: for each `n ≥ 4` the number `t` is unbounded, by Tardif's
  theorem. So no bound can depend on `χ(G)` alone.
* `exists_persistent_not_hasSelector`: a persistent graph need not have a selector at the level one
  below its chromatic number.

## The method

Let `F` be a map on `G ∨ K_1` with values in `[m + 1]`. We delete the cone vertex `a` and replace
the colour `m + 1` by `F a` on `G`. This preserves co-properness: on an edge at most one of the two
values is `m + 1`, and `F a` differs from all values of a co-proper map on `G`. The new map has
values in `[m]`, unless `F` takes the value `m + 1` both at `a` and on `G`. The maps of the second
kind are pairwise not co-proper, so one more colour is enough for them.

For `G ∨ K_j` we repeat this for the clique vertices one after the other (`strip`). If the colours
of the clique vertices occur only once, we get a map `R F : V(G) → [n]`. A colouring of `K_n ^ G`
with `j` colours sends it to a clique vertex `i`, and we give `F` the colour `F i`.

The argument is from the note *Persistence under clique joins* by GPT Astra (30 December 2026).
It replaces two weaker bounds in earlier versions, `64 |V(G)| ^ 3` and about
`|V(G)| ^ 2 log |V(G)|`. We did not find these statements in the literature. The human-readable
proofs are in `docs/theorems.md`, Section 22, and in `paper/`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Join
  GraphCity.Selector

universe u

variable {V : Type u} {G : SimpleGraph V} {m n j q : ℕ}

/-! ### One cone vertex -/

/-- **Deleting a cone vertex.** `χ(K_{m + 1} ^ (G ∨ K_1)) ≤ χ(K_m ^ G) + 1`. -/
theorem colorGraph_cone_colorable (hG : ¬ G.Colorable m) (hq : (colorGraph m G).Colorable q) :
    (colorGraph (m + 1) (cone G)).Colorable (q + 1) := by
  classical
  have := isEmpty_hom_iff.2 hG
  obtain ⟨c⟩ := hq
  let a : V ⊕ PUnit.{u + 1} := .inr PUnit.unit
  -- `D F` is defined unless `F` is bad
  let Bad : (V ⊕ PUnit.{u + 1} → Fin (m + 1)) → Prop := fun F ↦
    F a = Fin.last m ∧ ∃ u, F (.inl u) = Fin.last m
  let D : (V ⊕ PUnit.{u + 1} → Fin (m + 1)) → V → Fin (m + 1) := fun F u ↦
    if F (.inl u) = Fin.last m then F a else F (.inl u)
  have hD : ∀ F, ¬ Bad F → ∀ u, D F u ≠ Fin.last m := by
    intro F hF u
    simp only [D]
    split_ifs with h
    · exact fun ha ↦ hF ⟨ha, u, h⟩
    · exact h
  let Φ : (V ⊕ PUnit.{u + 1} → Fin (m + 1)) → Option (Fin q) := fun F ↦
    if hF : Bad F then none else some (c fun u ↦ (D F u).castPred (hD F hF u))
  have col : (colorGraph (m + 1) (cone G)).Coloring (Option (Fin q)) := by
    refine Coloring.mk Φ fun {F F'} hFF' ↦ ?_
    have hVV : ∀ ⦃u v⦄, G.Adj u v → F (.inl u) ≠ F' (.inl v) :=
      fun u v h ↦ hFF'.2 (join_adj_inl.2 h)
    have hKV : ∀ v, F a ≠ F' (.inl v) := fun v ↦ hFF'.2 join_adj_inr_inl
    have hVK : ∀ v, F (.inl v) ≠ F' a := fun v ↦ hFF'.2 join_adj_inl_inr
    by_cases hF : Bad F <;> by_cases hF' : Bad F'
    · obtain ⟨u, hu⟩ := hF'.2
      exact absurd (hF.1.trans hu.symm) (hKV u)
    · simp [Φ, hF, hF']
    · simp [Φ, hF, hF']
    · simp only [Φ, hF, hF', dite_false, ne_eq, Option.some.injEq]
      refine c.valid (adj_iff_coproper.2 fun u v huv ↦ ?_)
      have h1 := hVV huv
      have h2 := hKV v
      have h3 := hVK u
      simp only [completeGraph, top_adj, ne_eq, Fin.castPred_inj, D]
      split_ifs with hu hv hv
      · exact absurd (hu.trans hv.symm) h1
      · exact h2
      · exact h3
      · exact h1
  simpa using col.colorable

/-- **Cones over persistent graphs are persistent.** -/
theorem Persistent.cone [Finite V] (h : Persistent G) : Persistent (cone G) := by
  cases isEmpty_or_nonempty V
  · refine persistent_of_chromaticNumber_le_four ?_
    rw [chromaticNumber_join, chromaticNumber_eq_zero_of_isEmpty, chromaticNumber_bot]
    norm_num
  · obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
    exact persistent_of_colorGraph (chromaticNumber_cone hn)
      (colorGraph_cone_colorable (chromaticNumber_eq_succ_iff.1 hn).2
        ((persistent_iff_colorGraph hn).1 h))

/-- **Joins of persistent graphs with cliques are persistent.** -/
theorem Persistent.join_top [Finite V] (h : Persistent G) (j : ℕ) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  induction j with
  | zero => exact persistent_join_top_zero_iff.2 h
  | succ j ih => exact persistent_join_top_succ_iff.2 ih.cone

/-- If `G ∨ K_i` is persistent and `i ≤ j`, then `G ∨ K_j` is persistent. -/
theorem persistent_join_top_mono [Finite V] {i j : ℕ} (hij : i ≤ j)
    (h : Persistent (join G (⊤ : SimpleGraph (Fin i)))) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact persistent_join_top_succ_iff.2 ih.cone

/-! ### Many clique vertices

We use maps with values in `ℕ` and clique vertices `0, 1, 2, …`, of which only the first `s` matter.
-/

/-- Delete the clique vertices `s - 1, …, 1, 0` in this order. When `i` is deleted, the largest
colour `n + i` is replaced by the present colour of `i`. -/
def strip (n : ℕ) : ℕ → (V ⊕ ℕ → ℕ) → V → ℕ
  | 0, F => fun v ↦ F (.inl v)
  | s + 1, F => strip n s fun x ↦ if F x = n + s then F (.inr s) else F x

/-- `F` has values below `n + s` on `G` and on the first `s` clique vertices, and the colours of
these clique vertices occur only once. -/
structure Clean (n s : ℕ) (F : V ⊕ ℕ → ℕ) : Prop where
  lt_left : ∀ v, F (.inl v) < n + s
  lt_right : ∀ i < s, F (.inr i) < n + s
  ne_left : ∀ i < s, ∀ v, F (.inr i) ≠ F (.inl v)
  ne_right : ∀ i < s, ∀ k < s, i ≠ k → F (.inr i) ≠ F (.inr k)

/-- `F` and `F'` are co-proper on the join of `G` and the first `s` clique vertices. -/
structure CoproperUpTo (G : SimpleGraph V) (s : ℕ) (F F' : V ⊕ ℕ → ℕ) : Prop where
  left : ∀ ⦃u v⦄, G.Adj u v → F (.inl u) ≠ F' (.inl v)
  right_left : ∀ i < s, ∀ v, F (.inr i) ≠ F' (.inl v)
  left_right : ∀ i < s, ∀ v, F (.inl v) ≠ F' (.inr i)
  right : ∀ i < s, ∀ k < s, i ≠ k → F (.inr i) ≠ F' (.inr k)

theorem Clean.step {s : ℕ} {F : V ⊕ ℕ → ℕ} (h : Clean n (s + 1) F) :
    Clean n s fun x ↦ if F x = n + s then F (.inr s) else F x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs := h2 s (by omega)
  refine ⟨fun v ↦ ?_, fun i hi ↦ ?_, fun i hi v ↦ ?_, fun i hi k hk hik ↦ ?_⟩
  · have := h1 v
    have := h3 s (by omega) v
    split_ifs <;> omega
  · have := h2 i (by omega)
    have := h4 s (by omega) i (by omega) (by omega)
    split_ifs <;> omega
  · have := h3 i (by omega) v
    have := h3 s (by omega) v
    have := h4 s (by omega) i (by omega) (by omega)
    split_ifs <;> omega
  · have := h4 i (by omega) k (by omega) hik
    have := h4 s (by omega) i (by omega) (by omega)
    have := h4 s (by omega) k (by omega) (by omega)
    split_ifs <;> omega

/-- The key observation: replacing the largest colour by the colour of the deleted vertex preserves
co-properness. -/
theorem CoproperUpTo.step {s : ℕ} {F F' : V ⊕ ℕ → ℕ} (h : CoproperUpTo G (s + 1) F F') (c : ℕ) :
    CoproperUpTo G s (fun x ↦ if F x = c then F (.inr s) else F x)
      fun x ↦ if F' x = c then F' (.inr s) else F' x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun u v huv ↦ ?_, fun i hi v ↦ ?_, fun i hi v ↦ ?_, fun i hi k hk hik ↦ ?_⟩
  · have := h1 huv
    have := h2 s (by omega) v
    have := h3 s (by omega) u
    split_ifs <;> omega
  · have := h2 i (by omega) v
    have := h2 s (by omega) v
    have := h4 i (by omega) s (by omega) (by omega)
    split_ifs <;> omega
  · have := h3 i (by omega) v
    have := h3 s (by omega) v
    have := h4 s (by omega) i (by omega) (by omega)
    split_ifs <;> omega
  · have := h4 i (by omega) k (by omega) hik
    have := h4 i (by omega) s (by omega) (by omega)
    have := h4 s (by omega) k (by omega) (by omega)
    split_ifs <;> omega

theorem Clean.strip_lt {s : ℕ} : ∀ {F : V ⊕ ℕ → ℕ}, Clean n s F → ∀ v, strip n s F v < n := by
  induction s with
  | zero => exact fun h ↦ h.lt_left
  | succ s ih => exact fun h ↦ ih h.step

theorem CoproperUpTo.strip {s : ℕ} : ∀ {F F' : V ⊕ ℕ → ℕ}, CoproperUpTo G s F F' →
    ∀ ⦃u v⦄, G.Adj u v → strip n s F u ≠ strip n s F' v := by
  induction s with
  | zero => exact fun h ↦ h.left
  | succ s ih => exact fun h ↦ ih (h.step _)

/-- **The upper bound for exponential graphs.** If `K_n ^ G` is `j`-colourable, then
`K_{n + j} ^ (G ∨ K_j)` is `(n + j)`-colourable. -/
theorem colorGraph_join_top_colorable (hG : ¬ G.Colorable n) (hj : (colorGraph n G).Colorable j) :
    (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  have := isEmpty_hom_iff.2 hG
  obtain ⟨c⟩ := hj
  -- a colour which occurs on the clique and once more is seen by all vertices
  let Rep : (V ⊕ Fin j → Fin (n + j)) → Fin j → Prop := fun F i ↦ ∃ y, y ≠ .inr i ∧ F y = F (.inr i)
  let ext : (V ⊕ Fin j → Fin (n + j)) → V ⊕ ℕ → ℕ := fun F ↦
    Sum.elim (fun v ↦ F (.inl v)) fun i ↦ if h : i < j then F (.inr ⟨i, h⟩) else 0
  have hr : ∀ F i (hi : i < j), ext F (.inr i) = F (.inr ⟨i, hi⟩) := fun F i hi ↦ by simp [ext, hi]
  have hclean : ∀ F, (¬ ∃ i, Rep F i) → Clean n j (ext F) := by
    intro F hF
    simp only [Rep, not_exists, not_and] at hF
    refine ⟨fun v ↦ (F (.inl v)).2, fun i hi ↦ ?_, fun i hi v he ↦ ?_, fun i hi k hk hik he ↦ ?_⟩
    · rw [hr F i hi]
      exact (F _).2
    · rw [hr F i hi] at he
      exact hF ⟨i, hi⟩ (.inl v) (by simp) (Fin.ext he.symm)
    · rw [hr F i hi, hr F k hk] at he
      exact hF ⟨i, hi⟩ (.inr ⟨k, hk⟩) (by simpa using Ne.symm hik) (Fin.ext he.symm)
  let R : ∀ F, (¬ ∃ i, Rep F i) → V → Fin n := fun F hF v ↦
    ⟨strip n j (ext F) v, (hclean F hF).strip_lt v⟩
  let pos : (V ⊕ Fin j → Fin (n + j)) → Fin j := fun F ↦
    if hF : ∃ i, Rep F i then hF.choose else c (R F hF)
  have hpos : ∀ F, (∃ i, Rep F i) → Rep F (pos F) := by
    intro F hF
    simp only [pos, hF, dite_true]
    exact hF.choose_spec
  -- a co-proper map does not use a repeated colour
  have key : ∀ F F' : V ⊕ Fin j → Fin (n + j),
      (∀ ⦃x y⦄, (join G (⊤ : SimpleGraph (Fin j))).Adj x y → F x ≠ F' y) →
      (∃ i, Rep F i) → ∀ x, F (.inr (pos F)) ≠ F' x := by
    intro F F' hFF' hF x
    obtain ⟨y, hy, he⟩ := hpos F hF
    by_cases hx : x = .inr (pos F)
    · rw [← he, hx]
      refine hFF' ?_
      rcases y with v | i
      · exact join_adj_inl_inr
      · exact join_adj_inr.2 fun h ↦ hy (by rw [h])
    · refine hFF' ?_
      rcases x with v | i
      · exact join_adj_inr_inl
      · exact join_adj_inr.2 fun h ↦ hx (by rw [h])
  refine ⟨Coloring.mk (fun F ↦ F (.inr (pos F))) fun {F F'} hadj ↦ ?_⟩
  have hFF' : ∀ ⦃x y⦄, (join G (⊤ : SimpleGraph (Fin j))).Adj x y → F x ≠ F' y := hadj.2
  by_cases hF : ∃ i, Rep F i
  · exact key F F' hFF' hF _
  by_cases hF' : ∃ i, Rep F' i
  · exact (key F' F (fun x y h ↦ (hFF' h.symm).symm) hF' _).symm
  refine hFF' (join_adj_inr.2 ?_)
  simp only [pos, hF, hF', dite_false]
  have hco : CoproperUpTo G j (ext F) (ext F') := by
    refine ⟨fun u v huv he ↦ hFF' (join_adj_inl.2 huv) (Fin.ext he), fun i hi v he ↦ ?_,
      fun i hi v he ↦ ?_, fun i hi k hk hik he ↦ ?_⟩
    · rw [hr F i hi] at he
      exact hFF' (x := .inr ⟨i, hi⟩) (y := .inl v) join_adj_inr_inl (Fin.ext he)
    · rw [hr F' i hi] at he
      exact hFF' (x := .inl v) (y := .inr ⟨i, hi⟩) join_adj_inl_inr (Fin.ext he)
    · rw [hr F i hi, hr F' k hk] at he
      exact hFF' (x := .inr ⟨i, hi⟩) (y := .inr ⟨k, hk⟩)
        (join_adj_inr.2 fun h ↦ hik (congrArg Fin.val h)) (Fin.ext he)
  exact c.valid (adj_iff_coproper.2 fun u v huv he ↦ hco.strip huv (congrArg Fin.val he))

/-- **Every graph has persistent joins with cliques.** If `χ(G) = n + 1` and `χ(K_n ^ G) ≤ q`, then
`G ∨ K_j` is persistent for all `j ≥ q`. -/
theorem persistent_join_top_of_colorable [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hq : (colorGraph n G).Colorable q) (hj : q ≤ j) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG0 (.of_isEmpty n)
  exact persistent_of_colorGraph (chromaticNumber_join_top hG j)
    (colorGraph_join_top_colorable hG0 (hq.mono hj))

/-- **The threshold.** Let `χ(G) = n + 1` and `χ(K_n ^ G) = q`. There is `t` with `q - n ≤ t ≤ q`
such that `G ∨ K_j` is persistent iff `j ≥ t`. -/
theorem exists_threshold [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hq : (colorGraph n G).chromaticNumber = q) : ∃ t : ℕ, q ≤ n + t ∧ t ≤ q ∧
      ∀ j, Persistent (join G (⊤ : SimpleGraph (Fin j))) ↔ t ≤ j := by
  classical
  have h1 := persistent_join_top_of_colorable hG (chromaticNumber_le_iff_colorable.1 hq.le) le_rfl
  have hex : ∃ t, Persistent (join G (⊤ : SimpleGraph (Fin t))) := ⟨q, h1⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex h1, fun j ↦
    ⟨fun h ↦ Nat.find_min' hex h, fun h ↦ persistent_join_top_mono h (Nat.find_spec hex)⟩⟩
  have h2 := (Persistent.colorGraph_colorable_add hG (Nat.find_spec hex)).chromaticNumber_le
  rw [hq] at h2
  exact_mod_cast h2

/-- **An explicit bound.** If `χ(G) = n + 1` and `I` is an independent set, then `G ∨ K_j` is
persistent for all `j ≥ n (|V(G)| - |I|)`. -/
theorem persistent_join_top_of_isIndepSet [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    {I : Finset V} (hI : G.IsIndepSet I) (hj : n * (Fintype.card V - I.card) ≤ j) :
    Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  classical
  have hG0 := (chromaticNumber_eq_succ_iff.1 hG).2
  have hU : ConeCode.MeetsMonochromatic G n Iᶜ := by
    intro f
    by_contra hne
    push Not at hne
    refine hG0 ⟨Coloring.mk f fun {u w} huw he ↦ ?_⟩
    by_cases hu : u ∈ I
    · by_cases hw : w ∈ I
      · exact hI hu hw huw.ne huw
      · exact hne w (Finset.mem_compl.2 hw) u huw.symm he.symm
    · exact hne u (Finset.mem_compl.2 hu) w huw he
  have h1 := ConeCode.colorGraph_colorable_of_monochromatic hU
  rw [Finset.card_compl, mul_comm] at h1
  exact persistent_join_top_of_colorable hG h1 hj

/-- If `χ(G) = n + 1`, then `G ∨ K_j` is persistent for all `j ≥ n (|V(G)| - 1)`. -/
theorem persistent_join_top_of_mul_le [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hj : n * (Fintype.card V - 1) ≤ j) : Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact (chromaticNumber_eq_succ_iff.1 hG).2 (.of_isEmpty n)
  exact persistent_join_top_of_isIndepSet hG (I := {Classical.arbitrary V}) (by simp)
    (by simpa using hj)

/-- For every finite graph `G`, the graph `G ∨ K_j` is persistent for all `j ≥ (|V(G)| - 1) ^ 2`. -/
theorem persistent_join_top_of_sq_le [Fintype V] (G : SimpleGraph V)
    (hj : (Fintype.card V - 1) ^ 2 ≤ j) : Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  cases isEmpty_or_nonempty V
  · exact (persistent_of_isEmpty (G := G)).join_top j
  · obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
    refine persistent_join_top_of_mul_le hn (le_trans ?_ hj)
    have h1 := G.colorable_of_fintype.chromaticNumber_le
    rw [hn] at h1
    have h1 : n + 1 ≤ Fintype.card V := by exact_mod_cast h1
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### Cliques in larger graphs -/

/-- If a clique `Q` is completely joined to `W` and `χ(G) ≤ χ(G[W]) + |Q|`, it is enough to consider
`G[W] ∨ K_{|Q|}`. -/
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

/-- **Cliques joined to small sets.** Let `χ(G[W]) ≤ m`, and let `Q` be a clique which is completely
joined to `W`, with `(m - 1) (|W| - 1) ≤ |Q|`. If `χ(G) ≤ χ(G[W]) + |Q|`, then `G` is persistent. -/
theorem persistent_of_clique_join {Q W : Finset V} (hQ : G.IsClique Q)
    (hQW : ∀ w ∈ W, ∀ q ∈ Q, G.Adj w q) {m : ℕ}
    (hm : (G.induce (W : Set V)).chromaticNumber ≤ m)
    (hcard : (m - 1) * (W.card - 1) ≤ Q.card)
    (hχ : G.chromaticNumber ≤ (G.induce (W : Set V)).chromaticNumber + Q.card) : Persistent G := by
  classical
  refine persistent_of_persistent_join_top hQ hQW hχ ?_
  cases isEmpty_or_nonempty (W : Set V)
  · exact persistent_of_isEmpty.join_top _
  · obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ (G.induce (W : Set V))
    refine persistent_join_top_of_mul_le hn (le_trans ?_ hcard)
    rw [hn] at hm
    have hm : n + 1 ≤ m := by exact_mod_cast hm
    have h1 : Fintype.card (W : Set V) = W.card := by simp
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### Kneser graphs, and lower bounds -/

/-- For the Kneser graphs `K(2 k + 3, k)`, which are nonpersistent for large `k`, a linear number of
cone vertices is enough. -/
theorem persistent_kneser_three_join_top_of_le {k : ℕ} (hk : 0 < k)
    (hj : 4 * ((2 * k + 3).choose k - 1) ≤ j) :
    Persistent (join (Kneser.kneser (2 * k + 3) k) (⊤ : SimpleGraph (Fin j))) := by
  refine persistent_join_top_of_mul_le (n := 4)
    (by rw [chromaticNumber_kneser_add hk]) ?_
  rwa [Fintype.card_finset_len, Fintype.card_fin]

/-- **The number of clique vertices is unbounded for each `χ(G) ≥ 5`.** For all `n ≥ 4` and `J`
there is a finite graph `G` with `χ(G) = n + 1` such that `G ∨ K_j` is not persistent for any
`j < J`. This follows from Tardif's theorem. -/
theorem exists_not_persistent_join_top (hn : 4 ≤ n) (J : ℕ) : ∃ (V : Type) (_ : Finite V)
    (G : SimpleGraph V), G.chromaticNumber = (n + 1 : ℕ) ∧
      ∀ j < J, ¬ Persistent (join G (⊤ : SimpleGraph (Fin j))) := by
  classical
  -- a graph `H` of large chromatic number `2 ^ k` with a wide colouring
  let k := n + J
  have hk : n + J < 2 ^ k := Nat.lt_two_pow_self
  obtain ⟨W, _, H, hH, c, hc⟩ :=
    Kneser.exists_isWide_not_colorable (2 ^ k) (4 * k + 1) (by positivity) (by omega)
  have hHn : ¬ H.Colorable n := fun h ↦ hH (h.mono (by omega))
  have h1 : ¬ (colorGraph n H).Colorable n :=
    Wide.not_colorable_colorGraph hn (by omega) (by simp) hc hHn
  -- a subgraph of `K_n ^ H` with chromatic number `n + 1`
  obtain ⟨s, hs⟩ := exists_induce_chromaticNumber_eq
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, (colorGraph n H).colorable_of_fintype⟩) h1
  refine ⟨s, inferInstance, (colorGraph n H).induce s, hs, fun j hj h ↦ hH ?_⟩
  let φ : product ((colorGraph n H).induce s) H →g product H (colorGraph n H) :=
    ⟨fun p ↦ (p.2, p.1.1), fun h ↦ ⟨h.2, h.1⟩⟩
  have h2 := (product_colorGraph_colorable n H).of_hom φ
  obtain ⟨ψ⟩ := (product_colorable_iff (chromaticNumber_eq_succ_iff.1 hs).2).1 h2
  exact ((Persistent.colorGraph_colorable_add hs h).of_hom ψ).mono (by omega)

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
    persistent_join_top_of_sq_le G le_rfl, h _⟩

end HedetniemiCompatible
