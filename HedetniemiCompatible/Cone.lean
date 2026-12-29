/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Join
import HedetniemiCompatible.Expansion
import HedetniemiCompatible.Skeleton

/-!
# Cones

The cone `cone G` is `G` with a new vertex adjacent to all others. We do not know if the cone over a
persistent graph is persistent. The two main sufficient conditions are preserved by cones.

* `Expanding.cone`: the hypothesis of the expansion theorem is preserved.
* `SkeletonCondition.cone`: if `χ(G) ≥ 3`, the hypothesis of the skeleton theorem is preserved.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Join GraphCity.ListColoring

universe u

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- `G` with a new vertex adjacent to all others. -/
abbrev cone (G : SimpleGraph V) : SimpleGraph (V ⊕ PUnit.{u + 1}) := join G ⊥

theorem chromaticNumber_cone [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ)) :
    (cone G).chromaticNumber = (n + 1 + 1 : ℕ) := by
  rw [chromaticNumber_join, hG]
  have : (⊥ : SimpleGraph PUnit.{u + 1}).chromaticNumber = 1 := chromaticNumber_bot
  rw [this]
  push_cast
  rfl

/-- The hypothesis of the expansion theorem is preserved by cones. -/
theorem Expanding.cone [Fintype V] (h : Expanding G n) (hn : 0 < n) :
    Expanding (cone G) (n + 1) := by
  classical
  obtain ⟨μ, h0, h1, h⟩ := h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- the largest weight below `1 / n`
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset V ↦ ∑ v ∈ A, μ v < 1 / (n : ℝ)) (fun A ↦ ∑ v ∈ A, μ v)
    ⟨∅, by simpa using hn⟩
  have hs := (Finset.mem_filter.1 hS).2
  have hs0 : 0 ≤ ∑ v ∈ S, μ v := Finset.sum_nonneg fun v _ ↦ h0 v
  set s := ∑ v ∈ S, μ v
  have hns : n * s < 1 := by
    rw [lt_div_iff₀ hn0] at hs
    linarith
  have hs1 : s < 1 := by nlinarith
  let ε : ℝ := (1 - n * s) / (2 * (n + 1))
  have hε : ε * (2 * (n + 1)) = 1 - n * s := by
    simp only [ε]
    field_simp
  let w : ℝ := 1 / (n + 1) - ε
  have hw : w * (n + 1) = 1 - ε * (n + 1) := by
    simp only [w]
    field_simp
  have hε0 : 0 < ε := by
    simp only [ε]
    exact div_pos (by linarith) (by linarith)
  have hns0 : 0 ≤ n * s := by positivity
  have hw0 : 0 < w := by
    by_contra hle
    nlinarith
  have hwn : w < 1 / (n + 1) := by simp only [w]; linarith
  have hw1 : w < 1 := hwn.trans_le (by rw [div_le_one (by linarith)]; linarith)
  have key : ∀ A : Finset V, 1 / ((n : ℝ) + 1) ≤ ∑ v ∈ A, (1 - w) * μ v →
      1 / (n : ℝ) ≤ ∑ v ∈ A, μ v := by
    intro A hA
    by_contra hlt
    have hle : ∑ v ∈ A, μ v ≤ s := hmax A (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩)
    rw [← Finset.mul_sum, div_le_iff₀ (by linarith)] at hA
    have h2 : (1 - w) * ∑ v ∈ A, μ v ≤ (1 - w) * s :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have h3 : 1 ≤ (1 - w) * s * (n + 1) :=
      hA.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
    have h4 : (1 - w) * s * (n + 1) = n * s + s * (ε * (n + 1)) := by
      have : (1 - w) * s * (n + 1) = s * (n + 1 - w * (n + 1)) := by ring
      rw [this, hw]
      ring
    have h5 : s * (ε * (n + 1)) ≤ ε * (n + 1) :=
      mul_le_of_le_one_left (by positivity) hs1.le
    have h6 : ε * (n + 1) = (1 - n * s) / 2 := by linarith
    linarith
  let μ' : V ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun v ↦ (1 - w) * μ v) fun _ ↦ w
  -- sets of large weight contain an old vertex
  have hold : ∀ B : Finset (V ⊕ PUnit.{u + 1}), 1 / ((n : ℝ) + 1) ≤ ∑ v ∈ B, μ' v →
      ∃ v, Sum.inl v ∈ B := by
    intro B hB
    by_contra hne
    push Not at hne
    have hsub : B ⊆ {Sum.inr PUnit.unit} := by
      rintro (v | ⟨⟩) hv
      · exact absurd hv (hne v)
      · exact Finset.mem_singleton_self _
    have hμ' : ∀ x, 0 ≤ μ' x := by
      rintro (v | v)
      · exact mul_nonneg (by linarith) (h0 v)
      · exact hw0.le
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := μ') hsub fun x _ _ ↦ hμ' x
    rw [Finset.sum_singleton] at this
    exact absurd (hB.trans this) (not_le.2 hwn)
  have hsplit : ∀ A : Finset (V ⊕ PUnit.{u + 1}), Sum.inr PUnit.unit ∉ A →
      ∑ v ∈ A, μ' v = ∑ v ∈ A.toLeft, (1 - w) * μ v := by
    intro A hA
    have hA' : A = A.toLeft.map Function.Embedding.inl := by
      ext (v | ⟨⟩) <;> simp [hA]
    conv_lhs => rw [hA', Finset.sum_map]
    rfl
  refine ⟨μ', ?_, ?_, fun A B hA hB ↦ ?_⟩
  · rintro (v | v)
    · exact mul_nonneg (by linarith) (h0 v)
    · exact hw0.le
  · rw [Fintype.sum_sum_type]
    simp only [μ', Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, h1]
    simp
  · push_cast at hA hB
    by_cases hzA : Sum.inr PUnit.unit ∈ A
    · obtain ⟨v, hv⟩ := hold B hB
      exact ⟨_, hzA, _, hv, join_adj_inr_inl⟩
    · by_cases hzB : Sum.inr PUnit.unit ∈ B
      · obtain ⟨v, hv⟩ := hold A hA
        exact ⟨_, hv, _, hzB, join_adj_inl_inr⟩
      · rw [hsplit A hzA] at hA
        rw [hsplit B hzB] at hB
        obtain ⟨a, ha, b, hb, hab⟩ := h _ _ (key _ hA) (key _ hB)
        exact ⟨_, Finset.mem_toLeft.1 ha, _, Finset.mem_toLeft.1 hb, join_adj_inl.2 hab⟩

open Classical in
/-- The hypothesis of the skeleton theorem. -/
def SkeletonCondition [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ T : Set V, IsSkeleton G n T ∧ ∀ C : (G.induce Tᶜ).ConnectedComponent,
    C.toSimpleGraph.Colorable 2 ∨ ∀ x ∈ componentFinset C, G.degree x ≤ n

theorem SkeletonCondition.persistent [Fintype V] (h : SkeletonCondition G n)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) : Persistent G := by
  classical
  obtain ⟨T, hT, hC⟩ := h
  refine persistent_of_skeleton hG hT fun C ↦ (hC C).imp_right fun h x hx ↦ ?_
  convert h x hx

/-- The skeleton condition gives a vertex in an `n`-clique if `χ(G) = n + 1 ≥ 3`. -/
theorem SkeletonCondition.exists_clique [Fintype V] (h : SkeletonCondition G n) (hn : 2 ≤ n)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) : (cliqueVertices G n).Nonempty := by
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨T, hT, hC⟩ := h
  have hT0 : T = ∅ := by
    induction hT with
    | base => exact hne
    | @insert T x _ hx ih =>
      exfalso
      have hT0 : T = ∅ := by
        rename_i hT
        clear hC ih hx
        induction hT with
        | base => exact hne
        | @insert T x _ hx ih =>
          subst ih
          obtain ⟨S, hS, h⟩ := hx (Coloring.mk (fun t ↦ t.2.elim) fun {t} ↦ t.2.elim)
          obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
          obtain ⟨t, -⟩ := h a ha
          exact t.2.elim
      subst hT0
      obtain ⟨S, hS, h⟩ := hx (Coloring.mk (fun t ↦ t.2.elim) fun {t} ↦ t.2.elim)
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      obtain ⟨t, -⟩ := h a ha
      exact t.2.elim
  subst hT0
  have hncol := (chromaticNumber_eq_succ_iff.1 hG).2
  have hncol' : ¬ (G.induce (∅ : Set V)ᶜ).Colorable n := fun h ↦
    hncol (h.of_hom (⟨fun v ↦ ⟨v, fun h ↦ h⟩, fun h ↦ h⟩ : G →g G.induce (∅ : Set V)ᶜ))
  rw [colorable_iff_forall_connectedComponent] at hncol'
  push Not at hncol'
  obtain ⟨C, hCn⟩ := hncol'
  have hdeg := (hC C).resolve_left fun h ↦ hCn (h.mono hn)
  let S := componentFinset C
  have hconn : Conn G S := conn_componentFinset C
  have hnb : ∀ x ∈ S, (nb G S x).card ≤ n := fun x hx ↦
    (Finset.card_le_card fun y hy ↦ (G.mem_neighborFinset _ _).2 (mem_nb.1 hy).2).trans
      (hdeg x hx)
  have hlist : ¬ ∃ c, IsListColoring G S (fun _ ↦ (Finset.univ : Finset (Fin n))) c := by
    rintro ⟨c, -, hc⟩
    exact hCn ⟨Coloring.mk (fun x ↦ c x.1.1) fun {x y} hxy ↦
      hc _ (mem_componentFinset.2 ⟨x.1.2, x.2⟩) _ (mem_componentFinset.2 ⟨y.1.2, y.2⟩) hxy⟩
  have hreg : ∀ x ∈ S, (nb G S x).card = (Finset.univ : Finset (Fin n)).card := by
    intro x hx
    rw [Finset.card_univ, Fintype.card_fin]
    refine le_antisymm (hnb x hx) (not_lt.1 fun hlt ↦ hlist ?_)
    exact exists_coloring_of_lt hconn (by simpa using hnb) hx (by simpa using hlt)
  obtain ⟨x, hx⟩ := hconn.1
  have hxn := hreg x hx
  rw [Finset.card_univ, Fintype.card_fin] at hxn
  -- it is enough to find a clique with `n` vertices
  have hfin : ∀ Q : Finset V, G.IsNClique n Q → False := by
    intro Q hQ
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by rw [hQ.card_eq]; omega : 0 < Q.card)
    exact (hne ▸ (⟨Q, hQ, hq⟩ : q ∈ cliqueVertices G n) : q ∈ (∅ : Set V))
  rcases hn.lt_or_eq with h3 | rfl
  · have hcl : G.IsClique S := by
      by_contra hcl
      exact hlist (exists_coloring_of_regular hconn
        (by rw [Finset.card_univ, Fintype.card_fin]; omega) hreg hcl)
    refine hfin (nb G S x) ⟨hcl.subset ?_, hxn⟩
    exact fun y hy ↦ (mem_nb.1 hy).1
  · obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < (nb G S x).card)
    have hxy := (mem_nb.1 hy).2
    refine hfin {x, y} ⟨?_, Finset.card_pair hxy.ne⟩
    rw [Finset.coe_pair]
    exact isClique_pair.2 fun _ ↦ hxy

/-- The vertices of the cone over `T`. -/
def coneSet (T : Set V) : Set (V ⊕ PUnit.{u + 1}) := Sum.elim T fun _ ↦ True

theorem inl_mem_coneSet {T : Set V} {v : V} : Sum.inl v ∈ coneSet T ↔ v ∈ T := Iff.rfl

theorem inr_mem_coneSet {T : Set V} {v : PUnit.{u + 1}} : Sum.inr v ∈ coneSet T := trivial

theorem cliqueVertices_cone (hn : 0 < n) (h : (cliqueVertices G n).Nonempty) :
    cliqueVertices (cone G) (n + 1) = coneSet (cliqueVertices G n) := by
  classical
  have hup : ∀ Q : Finset V, G.IsNClique n Q →
      (cone G).IsNClique (n + 1) (insert (Sum.inr PUnit.unit) (Q.map Function.Embedding.inl)) := by
    intro Q hQ
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
        Finset.mem_coe] at hx hy
      rcases hx with rfl | ⟨x, hx, rfl⟩ <;> rcases hy with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl hxy
      · exact join_adj_inr_inl
      · exact join_adj_inl_inr
      · exact join_adj_inl.2 (hQ.isClique hx hy fun h ↦ hxy (by rw [h]))
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hQ.card_eq]
  ext (v | ⟨⟩)
  · rw [inl_mem_coneSet]
    constructor
    · rintro ⟨Q, hQ, hv⟩
      have hv' : v ∈ Q.toLeft := Finset.mem_toLeft.2 hv
      have hcl : G.IsClique Q.toLeft := fun x hx y hy hxy ↦ join_adj_inl.1
        (hQ.isClique (Finset.mem_toLeft.1 hx) (Finset.mem_toLeft.1 hy)
          fun h ↦ hxy (Sum.inl_injective h))
      have hcard : n ≤ Q.toLeft.card := by
        have h1 := Finset.card_toLeft_add_card_toRight (u := Q)
        have h2 : Q.toRight.card ≤ 1 := by
          simpa using Finset.card_le_univ Q.toRight
        have h3 := hQ.card_eq
        omega
      obtain ⟨Q', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (s := {v}) (n := n)
        (Finset.singleton_subset_iff.2 hv') (by rw [Finset.card_singleton]; omega) hcard
      exact ⟨Q', ⟨hcl.subset (by exact_mod_cast h2), h3⟩, h1 (Finset.mem_singleton_self v)⟩
    · rintro ⟨Q, hQ, hv⟩
      exact ⟨_, hup Q hQ, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv)⟩
  · refine ⟨fun _ ↦ inr_mem_coneSet, fun _ ↦ ?_⟩
    obtain ⟨v, Q, hQ, -⟩ := h
    exact ⟨_, hup Q hQ, Finset.mem_insert_self _ _⟩

/-- Cones over skeletons are skeletons. -/
theorem IsSkeleton.cone {T : Set V} (hT : IsSkeleton G n T) (hn : 0 < n)
    (h : (cliqueVertices G n).Nonempty) : IsSkeleton (cone G) (n + 1) (coneSet T) := by
  classical
  induction hT with
  | base =>
    rw [← cliqueVertices_cone hn h]
    exact .base
  | @insert T x _ hx ih =>
    have he : coneSet (Insert.insert x T) = Insert.insert (Sum.inl x) (coneSet T) := by
      ext (v | v)
      · simp only [inl_mem_coneSet, Set.mem_insert_iff, Sum.inl.injEq]
      · exact ⟨fun _ ↦ Or.inr trivial, fun _ ↦ trivial⟩
    rw [he]
    refine .insert _ ih fun c ↦ ?_
    let z : coneSet T := ⟨Sum.inr PUnit.unit, trivial⟩
    have hz : ∀ t : T, c ⟨Sum.inl t, t.2⟩ ≠ c z := fun t ↦
      c.valid (show (join G ⊥).Adj (Sum.inl t.1) (Sum.inr PUnit.unit) from join_adj_inl_inr)
    choose d hd using fun t : T ↦ Fin.exists_succAbove_eq (hz t)
    obtain ⟨S, hS, hS'⟩ := hx (Coloring.mk d fun {s t} hst hdst ↦ by
      refine c.valid (show ((GraphCity.Join.join G ⊥).induce (coneSet T)).Adj
        ⟨Sum.inl s, s.2⟩ ⟨Sum.inl t, t.2⟩ from join_adj_inl.2 hst) ?_
      rw [← hd s, ← hd t, hdst])
    refine ⟨Insert.insert (c z) (S.map (c z).succAboveEmb), ?_, fun a ha ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_map]
      · omega
      · simp [Fin.succAbove_ne]
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨z, join_adj_inl_inr, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨t, hxt, rfl⟩ := hS' b hb
        exact ⟨⟨Sum.inl t, t.2⟩, join_adj_inl.2 hxt, (hd t).symm⟩

/-- If `χ(G) = n + 1 ≥ 3`, the hypothesis of the skeleton theorem is preserved by cones. -/
theorem SkeletonCondition.cone [Fintype V] (h : SkeletonCondition G n) (hn : 2 ≤ n)
    (hG : G.chromaticNumber = (n + 1 : ℕ)) : SkeletonCondition (cone G) (n + 1) := by
  classical
  have hne := h.exists_clique hn hG
  obtain ⟨T, hT, hC⟩ := h
  refine ⟨coneSet T, hT.cone (by omega) hne, fun C' ↦ ?_⟩
  -- outside the skeleton nothing has changed
  have hex : ∀ x : ((coneSet T)ᶜ : Set (V ⊕ PUnit.{u + 1})), ∃ v : (Tᶜ : Set V),
      x.1 = Sum.inl v.1 := by
    rintro ⟨v | v, hv⟩
    · exact ⟨⟨v, hv⟩, rfl⟩
    · exact absurd trivial hv
  choose g hg using hex
  let f : (HedetniemiCompatible.cone G).induce (coneSet T)ᶜ →g G.induce Tᶜ :=
    ⟨g, fun {x y} hxy ↦ by
      change (HedetniemiCompatible.cone G).Adj x.1 y.1 at hxy
      rw [hg x, hg y] at hxy
      exact (join_adj_inl (H := (⊥ : SimpleGraph PUnit.{u + 1}))).1 hxy⟩
  have hf : ∀ x ∈ C'.supp, f x ∈ (C'.map f).supp := by
    rintro x rfl
    rfl
  refine (hC (C'.map f)).imp (fun h ↦ ?_) fun h x hx ↦ ?_
  · exact h.of_hom (⟨fun x ↦ ⟨f x.1, hf _ x.2⟩, fun h ↦ f.map_adj h⟩ :
      C'.toSimpleGraph →g (C'.map f).toSimpleGraph)
  · obtain ⟨hx, hxC⟩ := mem_componentFinset.1 hx
    have h1 := h (g ⟨x, hx⟩) (mem_componentFinset.2 ⟨(g ⟨x, hx⟩).2, hf _ hxC⟩)
    have h2 := hg ⟨x, hx⟩
    simp only at h2
    rw [h2]
    generalize (g ⟨x, hx⟩).1 = v at h1
    have hsub : (HedetniemiCompatible.cone G).neighborFinset (Sum.inl v) ⊆
        insert (Sum.inr PUnit.unit) ((G.neighborFinset v).map Function.Embedding.inl) := by
      rintro (w | ⟨⟩) hw
      · refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ?_)
        rw [mem_neighborFinset] at hw ⊢
        exact join_adj_inl.1 hw
      · exact Finset.mem_insert_self _ _
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h3
    omega

end HedetniemiCompatible
