/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.EdgeCount
import HedetniemiCompatible.Selector
import HedetniemiCompatible.Skeleton
import HedetniemiCompatible.ThreeSets

/-!
# Conjecture: graphs with independence number two are compatible

**Status: open.** This is Conjecture 4 of the note *Hedetniemi compatible graphs*.

* `IndependenceTwoConjecture`: if `α(G) ≤ 2`, then `G` is compatible.

Partial results:
* `compatible_of_independence_two`: it holds if any two disjoint triangles of `G` are joined by an
  edge. In terms of the complement (`compatible_compl`): `G` is the complement of a graph without
  triangles and without `K_{3,3}`. In this case `G` has a selector, so joins of `G` with robust
  graphs are compatible as well.
* `compatible_of_independence_two_of_card_le_eight`: every such graph with `|V(G)| ≤ 8` is
  compatible. The proof reduces to a vertex-critical `5`-chromatic graph on eight vertices and uses
  the degree criterion `compatible_of_degree`. A vertex of degree at least six lies in a `4`-clique
  by `R(3,3) = 6`; a vertex of degree five outside all `4`-cliques yields either four disjoint
  nonedges covering the vertices, hence a `4`-colouring, or a contradiction to `α(G) ≤ 2`.

*Proof.* Suppose there are no edges between the sets `X`, `Y` of size at least three. If they had a
common vertex `z`, all other vertices of `X ∪ Y` would be pairwise adjacent, and this gives an edge
between `X` and `Y`. So they are disjoint. As `α(G) ≤ 2`, both are cliques, and there are two
disjoint triangles without edges between them. So any two sets of three vertices are joined by an
edge, and we can use `compatible_of_threeSets`, which is a consequence of Tutte's theorem.
-/

namespace HedetniemiCompatible.Conjectures

open SimpleGraph GraphCity GraphCity.Selector GraphCity.CliqueJoin

universe u

/-- `G` has no independent set of size three. -/
def IndependenceTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- **Conjecture (open).** Finite graphs without independent sets of size three are compatible. -/
def IndependenceTwoConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IndependenceTwo G → Compatible G

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- A set of at least six vertices in a graph without independent triples contains a triangle.
This is the `R(3,3) = 6` argument in the special form needed below. -/
private theorem exists_isNClique_three_of_six_le_card (hα : IndependenceTwo G)
    {S : Finset V} (hS : 6 ≤ S.card) :
    ∃ T : Finset V, T ⊆ S ∧ G.IsNClique 3 T := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter fun w ↦ ¬ G.Adj v w
  have hsum : N.card + M.card = (S.erase v).card := by
    simpa [N, M] using (Finset.card_filter_add_card_filter_not (s := S.erase v) (p := G.Adj v))
  have hpart : 3 ≤ N.card ∨ 3 ≤ M.card := by
    have := Finset.card_erase_of_mem hv
    omega
  have hNsub : ∀ {x}, x ∈ N → x ∈ S := fun hx ↦
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
  have hMsub : ∀ {x}, x ∈ M → x ∈ S := fun hx ↦
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
  rcases hpart with hN | hM
  · obtain ⟨U, hUN, hUcard⟩ := Finset.exists_subset_card_eq hN
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hUcard
    have haN : a ∈ N := hUN (by simp)
    have hbN : b ∈ N := hUN (by simp)
    have hcN : c ∈ N := hUN (by simp)
    have haS := hNsub haN
    have hbS := hNsub hbN
    have hcS := hNsub hcN
    have hva : G.Adj v a := (Finset.mem_filter.1 haN).2
    have hvb : G.Adj v b := (Finset.mem_filter.1 hbN).2
    have hvc : G.Adj v c := (Finset.mem_filter.1 hcN).2
    rcases hα hab hac hbc with hab' | hac' | hbc'
    · refine ⟨{v, a, b}, ?_, is3Clique_triple_iff.mpr ⟨hva, hvb, hab'⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hv, haS, hbS]
    · refine ⟨{v, a, c}, ?_, is3Clique_triple_iff.mpr ⟨hva, hvc, hac'⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hv, haS, hcS]
    · refine ⟨{v, b, c}, ?_, is3Clique_triple_iff.mpr ⟨hvb, hvc, hbc'⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hv, hbS, hcS]
  · obtain ⟨U, hUM, hUcard⟩ := Finset.exists_subset_card_eq hM
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hUcard
    have haM : a ∈ M := hUM (by simp)
    have hbM : b ∈ M := hUM (by simp)
    have hcM : c ∈ M := hUM (by simp)
    have haS := hMsub haM
    have hbS := hMsub hbM
    have hcS := hMsub hcM
    have hma : ¬ G.Adj v a := (Finset.mem_filter.1 haM).2
    have hmb : ¬ G.Adj v b := (Finset.mem_filter.1 hbM).2
    have hmc : ¬ G.Adj v c := (Finset.mem_filter.1 hcM).2
    have hav : a ≠ v := (Finset.mem_erase.1 (Finset.mem_filter.1 haM).1).1
    have hbv : b ≠ v := (Finset.mem_erase.1 (Finset.mem_filter.1 hbM).1).1
    have hcv : c ≠ v := (Finset.mem_erase.1 (Finset.mem_filter.1 hcM).1).1
    have hab' : G.Adj a b := by
      rcases hα hav.symm hbv.symm hab with h | h | h
      · exact absurd h hma
      · exact absurd h hmb
      · exact h
    have hac' : G.Adj a c := by
      rcases hα hav.symm hcv.symm hac with h | h | h
      · exact absurd h hma
      · exact absurd h hmc
      · exact h
    have hbc' : G.Adj b c := by
      rcases hα hbv.symm hcv.symm hbc with h | h | h
      · exact absurd h hmb
      · exact absurd h hmc
      · exact h
    refine ⟨{a, b, c}, ?_, is3Clique_triple_iff.mpr ⟨hab', hac', hbc'⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [haS, hbS, hcS]

/-- A five-vertex triangle-free graph without independent triples remains, after deleting any
vertex, the union of two nonedges. -/
private theorem exists_two_nonadj_pairs_of_card_five [DecidableEq V] (hα : IndependenceTwo G)
    {S : Finset V} (hS : S.card = 5)
    (htri : ∀ T : Finset V, T ⊆ S → ¬ G.IsNClique 3 T)
    {a : V} (ha : a ∈ S) :
    ∃ p q r s : V,
      p ∈ S.erase a ∧ q ∈ S.erase a ∧ r ∈ S.erase a ∧ s ∈ S.erase a ∧
        ¬ G.Adj p q ∧ ¬ G.Adj r s ∧
        ({p, q} : Finset V) ∪ {r, s} = S.erase a := by
  classical
  let N := (S.erase a).filter (G.Adj a)
  let M := (S.erase a).filter fun w ↦ ¬ G.Adj a w
  have hNsubS : ∀ {x}, x ∈ N → x ∈ S := fun hx ↦
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
  have hMsubS : ∀ {x}, x ∈ M → x ∈ S := fun hx ↦
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
  have hNneA : ∀ {x}, x ∈ N → x ≠ a := fun hx ↦
    (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1
  have hMneA : ∀ {x}, x ∈ M → x ≠ a := fun hx ↦
    (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1
  have hNadjA : ∀ {x}, x ∈ N → G.Adj a x := fun hx ↦ (Finset.mem_filter.1 hx).2
  have hMnotAdjA : ∀ {x}, x ∈ M → ¬ G.Adj a x := fun hx ↦ (Finset.mem_filter.1 hx).2
  have hNMne : ∀ {x}, x ∈ N → x ∈ M → False := fun hx hM ↦
    (Finset.mem_filter.1 hM).2 (Finset.mem_filter.1 hx).2
  have htri' : ∀ {x y z : V}, x ∈ S → y ∈ S → z ∈ S →
      G.Adj x y → G.Adj x z → G.Adj y z → False := by
    intro x y z hx hy hz hxy hxz hyz
    refine htri {x, y, z} ?_ (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hx, hy, hz]
  have hNind : ∀ {x y}, x ∈ N → y ∈ N → x ≠ y → ¬ G.Adj x y := by
    intro x y hx hy hxy hxy'
    exact htri' ha (hNsubS hx) (hNsubS hy) (hNadjA hx) (hNadjA hy) hxy'
  have hMclique : ∀ {x y}, x ∈ M → y ∈ M → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    rcases hα (hMneA hx).symm (hMneA hy).symm hxy with h | h | h
    · exact absurd h (hMnotAdjA hx)
    · exact absurd h (hMnotAdjA hy)
    · exact h
  have hNle : N.card ≤ 2 := by
    by_contra hnot
    have h3 : 3 ≤ N.card := by omega
    obtain ⟨U, hUN, hUcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hUcard
    have hxN : x ∈ N := hUN (by simp)
    have hyN : y ∈ N := hUN (by simp)
    have hzN : z ∈ N := hUN (by simp)
    rcases hα hxy hxz hyz with h | h | h
    · exact hNind hxN hyN hxy h
    · exact hNind hxN hzN hxz h
    · exact hNind hyN hzN hyz h
  have hMle : M.card ≤ 2 := by
    by_contra hnot
    have h3 : 3 ≤ M.card := by omega
    obtain ⟨U, hUM, hUcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hUcard
    have hxM : x ∈ M := hUM (by simp)
    have hyM : y ∈ M := hUM (by simp)
    have hzM : z ∈ M := hUM (by simp)
    refine htri {x, y, z} ?_ (is3Clique_triple_iff.mpr
      ⟨hMclique hxM hyM hxy, hMclique hxM hzM hxz, hMclique hyM hzM hyz⟩)
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hMsubS hxM, hMsubS hyM, hMsubS hzM]
  have hsum : N.card + M.card = (S.erase a).card := by
    simpa [N, M] using (Finset.card_filter_add_card_filter_not (s := S.erase a) (p := G.Adj a))
  have herase : (S.erase a).card = 4 := by
    rw [Finset.card_erase_of_mem ha, hS]
  have hNcard : N.card = 2 := by omega
  have hMcard : M.card = 2 := by omega
  obtain ⟨n1, n2, hn12, hNeq⟩ := Finset.card_eq_two.1 hNcard
  obtain ⟨m1, m2, hm12, hMeq⟩ := Finset.card_eq_two.1 hMcard
  have hn1N : n1 ∈ N := by rw [hNeq]; simp
  have hn2N : n2 ∈ N := by rw [hNeq]; simp
  have hm1M : m1 ∈ M := by rw [hMeq]; simp
  have hm2M : m2 ∈ M := by rw [hMeq]; simp
  have hn12M : n1 ∈ M → False := hNMne hn1N
  have hn22M : n2 ∈ M → False := hNMne hn2N
  have hm1N : m1 ∈ N → False := fun h ↦ hNMne h hm1M
  have hm2N : m2 ∈ N → False := fun h ↦ hNMne h hm2M
  have hn1m1 : n1 ≠ m1 := fun h ↦ hm1N (h ▸ hn1N)
  have hn1m2 : n1 ≠ m2 := fun h ↦ hm2N (h ▸ hn1N)
  have hn2m1 : n2 ≠ m1 := fun h ↦ hm1N (h ▸ hn2N)
  have hn2m2 : n2 ≠ m2 := fun h ↦ hm2N (h ▸ hn2N)
  have hn12' : ¬ G.Adj n1 n2 := hNind hn1N hn2N hn12
  have hm12' : G.Adj m1 m2 := hMclique hm1M hm2M hm12
  have hMsub : ({m1, m2} : Finset V) = M := hMeq.symm
  have hNsub : ({n1, n2} : Finset V) = N := hNeq.symm
  have hcover : N ∪ M = S.erase a := by
    ext x
    simp only [N, M, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hx
      by_cases h : G.Adj a x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hm1_or : G.Adj m1 n1 ∨ G.Adj m1 n2 := by
    by_cases h1 : G.Adj m1 n1
    · exact Or.inl h1
    by_cases h2 : G.Adj m1 n2
    · exact Or.inr h2
    exfalso
    rcases hα hn12 hn1m1 hn2m1 with h | h | h
    · exact hn12' h
    · exact h1 h.symm
    · exact h2 h.symm
  rcases hm1_or with hm1n1 | hm1n2
  · -- pairs `(n1, m2)` and `(n2, m1)`
    have hn1m2' : ¬ G.Adj n1 m2 := by
      intro h
      exact htri' (hMsubS hm1M) (hMsubS hm2M) (hNsubS hn1N)
        hm12' hm1n1 h.symm
    have hm2n2 : G.Adj m2 n2 := by
      by_contra hnot
      rcases hα hn12 hn1m2 hn2m2 with h | h | h
      · exact hn12' h
      · exact hn1m2' h
      · exact hnot h.symm
    have hn2m1' : ¬ G.Adj n2 m1 := by
      intro h
      exact htri' (hMsubS hm1M) (hMsubS hm2M) (hNsubS hn2N)
        hm12' h.symm hm2n2
    have hn1E : n1 ∈ S.erase a := (Finset.mem_filter.1 hn1N).1
    have hn2E : n2 ∈ S.erase a := (Finset.mem_filter.1 hn2N).1
    have hm1E : m1 ∈ S.erase a := (Finset.mem_filter.1 hm1M).1
    have hm2E : m2 ∈ S.erase a := (Finset.mem_filter.1 hm2M).1
    refine ⟨n1, m2, n2, m1, hn1E, hm2E, hn2E, hm1E,
      hn1m2', hn2m1', ?_⟩
    calc
      ({n1, m2} : Finset V) ∪ {n2, m1} = ({n1, n2} : Finset V) ∪ {m1, m2} := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      _ = N ∪ M := by rw [hNeq, hMeq]
      _ = S.erase a := hcover
  · -- pairs `(n2, m2)` and `(n1, m1)`
    have hn2m2' : ¬ G.Adj n2 m2 := by
      intro h
      exact htri' (hMsubS hm1M) (hMsubS hm2M) (hNsubS hn2N)
        hm12' hm1n2 h.symm
    have hm2n1 : G.Adj m2 n1 := by
      by_contra hnot
      have hn1m2'' : ¬ G.Adj n1 m2 := fun h ↦ hnot h.symm
      rcases hα hn12 hn1m2 hn2m2 with h | h | h
      · exact hn12' h
      · exact hn1m2'' h
      · exact hn2m2' h
    have hn1m1' : ¬ G.Adj n1 m1 := by
      intro h
      exact htri' (hMsubS hm1M) (hMsubS hm2M) (hNsubS hn1N)
        hm12' h.symm hm2n1
    have hn1E : n1 ∈ S.erase a := (Finset.mem_filter.1 hn1N).1
    have hn2E : n2 ∈ S.erase a := (Finset.mem_filter.1 hn2N).1
    have hm1E : m1 ∈ S.erase a := (Finset.mem_filter.1 hm1M).1
    have hm2E : m2 ∈ S.erase a := (Finset.mem_filter.1 hm2M).1
    refine ⟨n2, m2, n1, m1, hn2E, hm2E, hn1E, hm1E,
      hn2m2', hn1m1', ?_⟩
    calc
      ({n2, m2} : Finset V) ∪ {n1, m1} = ({n1, n2} : Finset V) ∪ {m1, m2} := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      _ = N ∪ M := by rw [hNeq, hMeq]
      _ = S.erase a := hcover

/-- Four vertices covered by two pairs and a four-element set are pairwise distinct. -/
private theorem pair_parts_distinct [DecidableEq V] {p q r t : V} {E : Finset V}
    (hE : ({p, q} : Finset V) ∪ {r, t} = E) (hEcard : E.card = 4) :
    p ≠ q ∧ r ≠ t ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t := by
  classical
  have hunion : (({p, q} : Finset V) ∪ {r, t}).card = 4 := by rw [hE, hEcard]
  have h1 : ({p, q} : Finset V).card ≤ 2 := Finset.card_le_two
  have h2 : ({r, t} : Finset V).card ≤ 2 := Finset.card_le_two
  have hle := Finset.card_union_le ({p, q} : Finset V) {r, t}
  have hpq : ({p, q} : Finset V).card = 2 := by omega
  have hrt : ({r, t} : Finset V).card = 2 := by omega
  have hpq' : p ≠ q := Finset.card_pair_eq_two_iff.1 hpq
  have hrt' : r ≠ t := Finset.card_pair_eq_two_iff.1 hrt
  have hinter : ({p, q} : Finset V) ∩ {r, t} = ∅ := by
    apply Finset.card_eq_zero.1
    have h := Finset.card_union_add_card_inter ({p, q} : Finset V) {r, t}
    rw [hunion, hpq, hrt] at h
    omega
  have hdisj : Disjoint ({p, q} : Finset V) {r, t} :=
    Finset.disjoint_iff_inter_eq_empty.2 hinter
  have hmem : ∀ {x y : V}, x ∈ ({p, q} : Finset V) → y ∈ ({r, t} : Finset V) → x ≠ y :=
    fun hx hy he ↦ Finset.disjoint_left.1 hdisj (he ▸ hx) hy
  refine ⟨hpq', hrt', ?_, ?_, ?_, ?_⟩
  · exact hmem (by simp) (by simp)
  · exact hmem (by simp) (by simp)
  · exact hmem (by simp) (by simp)
  · exact hmem (by simp) (by simp)

/-- If `α(G) ≤ 2`, a vertex of degree at least six lies in a `4`-clique. -/
private theorem mem_cliqueVertices_of_six_le_degree [Fintype V] [DecidableRel G.Adj]
    (hα : IndependenceTwo G) {v : V}
    (hdeg : 6 ≤ G.degree v) : v ∈ cliqueVertices G 4 := by
  classical
  let N := G.neighborFinset v
  have hN : 6 ≤ N.card := by simpa [N] using hdeg
  obtain ⟨T, hTN, hT⟩ := exists_isNClique_three_of_six_le_card hα hN
  refine ⟨insert v T, ?_, Finset.mem_insert_self v T⟩
  refine hT.insert fun b hb ↦ ?_
  exact (G.mem_neighborFinset v b).1 (hTN hb)

/-- In an `8`-vertex vertex-critical `5`-chromatic graph with `α(G) ≤ 2`, a vertex of degree `5`
cannot lie outside all `4`-cliques. -/
private theorem mem_cliqueVertices_of_degree_eq_five [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hα : IndependenceTwo G) (hχ : G.chromaticNumber = 5)
    (hcard : Fintype.card V = 8)
    (hcrit : ∀ v, (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Colorable 4)
    {v : V} (hdeg : G.degree v = 5) : v ∈ cliqueVertices G 4 := by
  classical
  by_contra hnotK4
  have hnot4 : ¬ G.Colorable 4 := by
    intro h
    have hle : G.chromaticNumber ≤ (4 : ℕ∞) := chromaticNumber_le_iff_colorable.2 h
    rw [hχ] at hle
    exact not_le_of_gt (by norm_num : (4 : ℕ∞) < 5) hle
  let N : Finset V := G.neighborFinset v
  have hNcard : N.card = 5 := by simpa [N] using hdeg
  have hNprop : ∀ x ∈ N, G.Adj v x := by
    intro x hx
    simpa [N] using hx
  let M : Finset V := Finset.univ \ insert v N
  have hvN : v ∉ N := by simp [N]
  have hinsert : (insert v N).card = 6 := by
    rw [Finset.card_insert_of_notMem hvN, hNcard]
  have hMcard : M.card = 2 := by
    have h := Finset.card_sdiff_of_subset (s := insert v N) (t := (Finset.univ : Finset V))
      (Finset.subset_univ _)
    simpa [M, hcard, hinsert] using h
  have hMprop : ∀ m ∈ M, m ≠ v ∧ ¬ G.Adj v m := by
    intro m hm
    simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      N, mem_neighborFinset, not_or] at hm
    exact hm
  have hNM : ∀ x ∈ N, x ∉ M := by
    intro x hx hxM
    have hxnot : x ∉ insert v N := (Finset.mem_sdiff.1 hxM).2
    exact hxnot (Finset.mem_insert_of_mem hx)
  have hMN : ∀ {a b : V}, a ∈ M → b ∈ N → a ≠ b := by
    intro a b ha hb h
    exact hNM b hb (h ▸ ha)
  obtain ⟨m1, m2, hm12, hMeq⟩ := Finset.card_eq_two.1 hMcard
  have hm1M : m1 ∈ M := by rw [hMeq]; simp
  have hm2M : m2 ∈ M := by rw [hMeq]; simp
  have hm1m2 : G.Adj m1 m2 := by
    rcases hα (fun h ↦ (hMprop m1 hm1M).1 h.symm)
      (fun h ↦ (hMprop m2 hm2M).1 h.symm) hm12 with h | h | h
    · exact absurd h (hMprop m1 hm1M).2
    · exact absurd h (hMprop m2 hm2M).2
    · exact h
  have hNtri : ∀ T : Finset V, T ⊆ N → ¬ G.IsNClique 3 T := by
    intro T hTN hT
    apply hnotK4
    refine ⟨insert v T, hT.insert ?_, Finset.mem_insert_self v T⟩
    intro b hb
    exact hNprop b (hTN hb)
  by_cases hcross : ∃ m ∈ M, ∃ x ∈ N, ¬ G.Adj m x
  · obtain ⟨m, hmM, x, hxN, hmn⟩ := hcross
    have hMerase : (M.erase m).card = 1 := by
      rw [Finset.card_erase_of_mem hmM, hMcard]
    obtain ⟨m', hm'_eq⟩ := Finset.card_eq_one.1 hMerase
    have hm'mem : m' ∈ M.erase m := by rw [hm'_eq]; simp
    have hm'M : m' ∈ M := (Finset.mem_erase.1 hm'mem).2
    have hmm' : m' ≠ m := (Finset.mem_erase.1 hm'mem).1
    have hm'_notadj : ¬ G.Adj v m' := (hMprop m' hm'M).2
    obtain ⟨p, q, r, t, hpE, hqE, hrE, htE, hpq_nadj, hrt_nadj, hcov⟩ :=
      exists_two_nonadj_pairs_of_card_five hα hNcard hNtri hxN
    have hEcard : (N.erase x).card = 4 := by
      rw [Finset.card_erase_of_mem hxN, hNcard]
    obtain ⟨hpq, hrt, hpr, hpt, hqr, hqt⟩ := pair_parts_distinct hcov hEcard
    have hpN : p ∈ N := (Finset.mem_erase.1 hpE).2
    have hqN : q ∈ N := (Finset.mem_erase.1 hqE).2
    have hrN : r ∈ N := (Finset.mem_erase.1 hrE).2
    have htN : t ∈ N := (Finset.mem_erase.1 htE).2
    have hpx : p ≠ x := (Finset.mem_erase.1 hpE).1
    have hqx : q ≠ x := (Finset.mem_erase.1 hqE).1
    have hrx : r ≠ x := (Finset.mem_erase.1 hrE).1
    have htx : t ≠ x := (Finset.mem_erase.1 htE).1
    have hmv : m ≠ v := (hMprop m hmM).1
    have hm'v : m' ≠ v := (hMprop m' hm'M).1
    have hvp : v ≠ p := (hNprop p hpN).ne
    have hvr : v ≠ r := (hNprop r hrN).ne
    have hmp : m ≠ p := hMN hmM hpN
    have hmr : m ≠ r := hMN hmM hrN
    have hmq : m ≠ q := hMN hmM hqN
    have hmt : m ≠ t := hMN hmM htN
    have hxm : x ≠ m := (hMN hmM hxN).symm
    have hm'p : m' ≠ p := hMN hm'M hpN
    have hm'r : m' ≠ r := hMN hm'M hrN
    have hm'q : m' ≠ q := hMN hm'M hqN
    have hm't : m' ≠ t := hMN hm'M htN
    have hxm' : x ≠ m' := (hMN hm'M hxN).symm
    have hxv : x ≠ v := (hNprop x hxN).ne.symm
    have hxq : x ≠ q := hqx.symm
    have hxt : x ≠ t := htx.symm
    have hqv : q ≠ v := (hNprop q hqN).ne.symm
    have htv : t ≠ v := (hNprop t htN).ne.symm
    let S0 : Finset V := {m, v, p, r}
    let T0 : Finset V := {x, m', q, t}
    have hScard : S0.card = 4 := by
      apply Finset.card_eq_four.2
      exact ⟨m, v, p, r, hmv, hmp, hmr, hvp, hvr, hpr, rfl⟩
    have hTcard : T0.card = 4 := by
      apply Finset.card_eq_four.2
      exact ⟨x, m', q, t, hxm', hxq, hxt, hm'q, hm't, hqt, rfl⟩
    let g : S0 → V := fun y ↦
      if y.1 = m then x
      else if y.1 = v then m'
      else if y.1 = p then q
      else t
    have hyof : ∀ y : S0, y.1 = m ∨ y.1 = v ∨ y.1 = p ∨ y.1 = r := by
      intro y
      have h := y.2
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at h
      tauto
    have gm : ∀ y : S0, y.1 = m → g y = x := by
      intro y hy; simp [g, hy]
    have gv : ∀ y : S0, y.1 = v → g y = m' := by
      intro y hy; simp [g, hy, hmv.symm]
    have gp : ∀ y : S0, y.1 = p → g y = q := by
      intro y hy; simp [g, hy, hmp.symm, hvp.symm]
    have gr : ∀ y : S0, y.1 = r → g y = t := by
      intro y hy; simp [g, hy, hmr.symm, hvr.symm, hpr.symm]
    have hginj : Function.Injective g := by
      intro y z h
      rcases hyof y with hym | hyv | hyp | hyr
      · rcases hyof z with hzm | hzv | hzp | hzr
        · exact Subtype.ext (by rw [hym, hzm])
        · rw [gm y hym, gv z hzv] at h; exact (hxm' h).elim
        · rw [gm y hym, gp z hzp] at h; exact (hxq h).elim
        · rw [gm y hym, gr z hzr] at h; exact (hxt h).elim
      · rcases hyof z with hzm | hzv | hzp | hzr
        · rw [gv y hyv, gm z hzm] at h; exact (hxm' h.symm).elim
        · exact Subtype.ext (by rw [hyv, hzv])
        · rw [gv y hyv, gp z hzp] at h; exact (hm'q h).elim
        · rw [gv y hyv, gr z hzr] at h; exact (hm't h).elim
      · rcases hyof z with hzm | hzv | hzp | hzr
        · rw [gp y hyp, gm z hzm] at h; exact (hxq h.symm).elim
        · rw [gp y hyp, gv z hzv] at h; exact (hm'q h.symm).elim
        · exact Subtype.ext (by rw [hyp, hzp])
        · rw [gp y hyp, gr z hzr] at h; exact (hqt h).elim
      · rcases hyof z with hzm | hzv | hzp | hzr
        · rw [gr y hyr, gm z hzm] at h; exact (hxt h.symm).elim
        · rw [gr y hyr, gv z hzv] at h; exact (hm't h.symm).elim
        · rw [gr y hyr, gp z hzp] at h; exact (hqt h.symm).elim
        · exact Subtype.ext (by rw [hyr, hzr])
    have hnotmem : ∀ y : S0, g y ∉ S0 := by
      intro y
      rcases hyof y with hym | hyv | hyp | hyr
      · simp only [g, hym, if_true]
        simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxm, hxv, hpx.symm, hrx.symm⟩
      · simp only [g, hyv, hmv.symm, if_true, if_false]
        simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hmm', hm'v, hm'p, hm'r⟩
      · simp only [g, hyp, hmp.symm, hvp.symm, if_true, if_false]
        simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hmq.symm, hqv, hpq.symm, hqr⟩
      · simp only [g, hyr, hmr.symm, hvr.symm, hpr.symm, if_false]
        simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hmt.symm, htv, hpt.symm, hrt.symm⟩
    have hnonadj : ∀ y : S0, ¬ G.Adj y.1 (g y) := by
      intro y
      rcases hyof y with hym | hyv | hyp | hyr
      · rw [gm y hym, hym]; exact hmn
      · rw [gv y hyv, hyv]; exact hm'_notadj
      · rw [gp y hyp, hyp]; exact hpq_nadj
      · rw [gr y hyr, hyr]; exact hrt_nadj
    have hmatch : IsMatched G S0 := ⟨g, hginj, fun y ↦ ⟨hnotmem y, hnonadj y⟩⟩
    have hcol := hmatch.colorable
    rw [hcard, hScard] at hcol
    norm_num at hcol
    exact hnot4 hcol
  · -- `M` is completely joined to `N`.
    have hcross' : ∀ m ∈ M, ∀ x ∈ N, G.Adj m x := by
      intro m hm x hx
      by_contra h
      exact hcross ⟨m, hm, x, hx, h⟩
    let S : Finset V := Finset.univ.erase v
    have hcEx : (G.induce (S : Set V)).Colorable 4 := by
      simpa [S] using hcrit v
    obtain ⟨c⟩ := hcEx
    have hm1S : m1 ∈ S := by
      simp [S, (hMprop m1 hm1M).1]
    have hm2S : m2 ∈ S := by
      simp [S, (hMprop m2 hm2M).1]
    let ca : Fin 4 := c ⟨m1, hm1S⟩
    let cb : Fin 4 := c ⟨m2, hm2S⟩
    have hcab : ca ≠ cb := by
      change c ⟨m1, hm1S⟩ ≠ c ⟨m2, hm2S⟩
      exact c.valid hm1m2
    let K : Finset (Fin 4) := Finset.univ \ {ca, cb}
    have hKcard : K.card = 2 := by
      have hsub : ({ca, cb} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      change (Finset.univ \ {ca, cb}).card = 2
      rw [Finset.card_sdiff_of_subset hsub]
      simp [hcab]
    let f : V → Fin 4 := fun x ↦
      if hx : x ∈ S then c ⟨x, hx⟩ else ca
    have hxS : ∀ x ∈ N, x ∈ S := by
      intro x hx
      simp [S, (hNprop x hx).ne.symm]
    have hfmap : ∀ x ∈ N, f x ∈ K := by
      intro x hxN
      have hxS' := hxS x hxN
      have hfx : f x = c ⟨x, hxS'⟩ := by simp [f, hxS']
      rw [hfx]
      simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · intro h
        have hneq := c.valid (show (G.induce (S : Set V)).Adj ⟨m1, hm1S⟩ ⟨x, hxS'⟩ from
          hcross' m1 hm1M x hxN)
        exact hneq h.symm
      · intro h
        have hneq := c.valid (show (G.induce (S : Set V)).Adj ⟨m2, hm2S⟩ ⟨x, hxS'⟩ from
          hcross' m2 hm2M x hxN)
        exact hneq h.symm
    obtain ⟨col, -, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := N) (t := K) (f := f) (n := 2) hfmap (by rw [hKcard, hNcard]; norm_num)
    obtain ⟨u1, hu1F, u2, hu2F, u3, hu3F, hu12, hu13, hu23⟩ :=
      Finset.two_lt_card.1 hfiber
    have hu1N : u1 ∈ N := (Finset.mem_filter.1 hu1F).1
    have hu2N : u2 ∈ N := (Finset.mem_filter.1 hu2F).1
    have hu3N : u3 ∈ N := (Finset.mem_filter.1 hu3F).1
    have heq1 : f u1 = col := (Finset.mem_filter.1 hu1F).2
    have heq2 : f u2 = col := (Finset.mem_filter.1 hu2F).2
    have heq3 : f u3 = col := (Finset.mem_filter.1 hu3F).2
    have hno : ∀ {x y : V}, x ∈ N → y ∈ N → f x = f y → ¬ G.Adj x y := by
      intro x y hx hy hf hxy
      have hxS' := hxS x hx
      have hyS' := hxS y hy
      have hfx : f x = c ⟨x, hxS'⟩ := by simp [f, hxS']
      have hfy : f y = c ⟨y, hyS'⟩ := by simp [f, hyS']
      have hceq : c ⟨x, hxS'⟩ = c ⟨y, hyS'⟩ := by
        rw [← hfx, ← hfy, hf]
      exact c.valid (show (G.induce (S : Set V)).Adj ⟨x, hxS'⟩ ⟨y, hyS'⟩ from hxy) hceq
    rcases hα hu12 hu13 hu23 with h | h | h
    · exact hno hu1N hu2N (heq1.trans heq2.symm) h
    · exact hno hu1N hu3N (heq1.trans heq3.symm) h
    · exact hno hu2N hu3N (heq2.trans heq3.symm) h

/-- Every `5`-chromatic graph without independent triples on at most eight vertices is compatible.
-/
private theorem compatible_of_card_le_eight_of_chromaticNumber_eq_five [Fintype V]
    (hα : IndependenceTwo G) (hχ : G.chromaticNumber = 5)
    (hcard : Fintype.card V ≤ 8) : Compatible G := by
  classical
  by_cases hsmall : Fintype.card V ≤ 7
  · exact compatible_of_card_le_add_two hχ (by omega)
  have hcard8 : Fintype.card V = 8 := by omega
  -- Choose an induced subgraph of chromatic number `5` with as few vertices as possible.
  let P : Finset V → Prop := fun U ↦ (G.induce (U : Set V)).chromaticNumber = 5
  have hPuniv : P Finset.univ := by
    have hset : ((Finset.univ : Finset V) : Set V) = Set.univ := by
      ext x; simp
    have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
      rw [hset]
      exact SimpleGraph.induceUnivIso G
    exact (chromaticNumber_congr hiso).trans hχ
  have hnonempty : (Finset.univ.filter P).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPuniv⟩⟩
  obtain ⟨U, hUin, hUmin⟩ :=
    Finset.exists_min_image (Finset.univ.filter P) Finset.card hnonempty
  have hUP : P U := (Finset.mem_filter.1 hUin).2
  have hUcardmin : ∀ W : Finset V, P W → U.card ≤ W.card := fun W hW ↦
    hUmin W (Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW⟩)
  by_cases hU8 : U.card = 8
  · -- `U` is everything, so `G` is vertex-critical.
    have hUeq : U = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ U)
      rw [Finset.card_univ, hcard8, hU8]
    have hcritU : ∀ v ∈ U,
        (G.induce ((U.erase v : Finset V) : Set V)).Colorable 4 := by
      intro v hvU
      have hnot5 : (G.induce ((U.erase v : Finset V) : Set V)).chromaticNumber ≠ 5 := by
        intro h5
        have hle := hUcardmin (U.erase v) h5
        have hlt := Finset.card_erase_lt_of_mem hvU
        omega
      have hsub : (((U.erase v : Finset V) : Set V)) ⊆ (U : Set V) := by
        intro x hx
        exact Finset.erase_subset v U hx
      have hle5 : (G.induce ((U.erase v : Finset V) : Set V)).chromaticNumber ≤ 5 := by
        calc
          (G.induce ((U.erase v : Finset V) : Set V)).chromaticNumber
              ≤ (G.induce (U : Set V)).chromaticNumber :=
                chromaticNumber_mono_of_hom (G.induceHomOfLE hsub).toHom
          _ = 5 := hUP
      have hlt5 : (G.induce ((U.erase v : Finset V) : Set V)).chromaticNumber < 5 :=
        lt_of_le_of_ne hle5 hnot5
      have hle4 : (G.induce ((U.erase v : Finset V) : Set V)).chromaticNumber ≤ 4 := by
        have hlt5' : (G.induce ((U.erase v : Finset V) : Set V)).chromaticNumber <
            (5 : ℕ∞) := hlt5
        rw [show (5 : ℕ∞) = (4 : ℕ∞) + 1 by norm_num] at hlt5'
        exact Order.le_of_lt_add_one hlt5'
      exact chromaticNumber_le_iff_colorable.1 hle4
    have hcrit : ∀ v, (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Colorable 4 := by
      intro v
      have hvU : v ∈ U := by rw [hUeq]; simp
      have hmut := hcritU v hvU
      rw [hUeq] at hmut
      exact hmut
    refine compatible_of_degree (n := 4) (by simpa using hχ) ?_
    intro v hdeg
    rcases Nat.lt_or_ge (G.degree v) 6 with hlt6 | hge6
    · have hdeg5 : G.degree v = 5 := by omega
      exact mem_cliqueVertices_of_degree_eq_five hα (by simpa using hχ) hcard8 hcrit hdeg5
    · exact mem_cliqueVertices_of_six_le_degree hα hge6
  · -- `U` has at most seven vertices, so it is compatible by the small-order theorem.
    have hUcard7 : U.card ≤ 7 := by
      have hle8 : U.card ≤ 8 := by
        calc
          U.card ≤ Fintype.card V := Finset.card_le_univ U
          _ ≤ 8 := hcard
      omega
    have hcompU : Compatible (G.induce (U : Set V)) := by
      refine compatible_of_card_le_add_two (k := 5) hUP ?_
      simpa [Fintype.card_coe] using hUcard7
    exact hcompU.of_hom (Embedding.induce (U : Set V)).toHom (by rw [hχ, hUP])

/-- **Partial case of the conjecture.** Every graph without independent sets of size three on at
most eight vertices is compatible. -/
theorem compatible_of_independence_two_of_card_le_eight [Fintype V]
    (hα : IndependenceTwo G) (hcard : Fintype.card V ≤ 8) : Compatible G := by
  classical
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩)
  by_cases hk4 : k ≤ 4
  · exact compatible_of_chromaticNumber_le_four
      (by rw [← hk]; exact_mod_cast hk4)
  by_cases hk5 : k = 5
  · have hχ : G.chromaticNumber = 5 := by
      rw [← hk]
      exact_mod_cast hk5
    exact compatible_of_card_le_eight_of_chromaticNumber_eq_five hα hχ hcard
  · have hk6 : 6 ≤ k := by omega
    exact compatible_of_card_le_add_two hk.symm (by omega)

/-- If `α(G) ≤ 2` and any two disjoint triangles are joined by an edge, then any two sets of at
least three vertices are joined by an edge. -/
theorem exists_adj_of_three_le (hα : IndependenceTwo G)
    (h : ∀ S T : Finset V, G.IsNClique 3 S → G.IsNClique 3 T → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, G.Adj s t) {X Y : Finset V} (hX : 3 ≤ X.card) (hY : 3 ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  classical
  obtain ⟨S, hSX, hS⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨T, hTY, hT⟩ := Finset.exists_subset_card_eq hY
  by_contra hne
  push Not at hne
  have hno : ∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t := fun s hs t ht ↦ hne s (hSX hs) t (hTY ht)
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    -- two further members of `S`, and one of `T`
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
      (by rw [Finset.card_erase_of_mem hzS]; omega : 1 < (S.erase z).card)
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1
      (by rw [Finset.card_erase_of_mem hzT]; omega : 1 < (T.erase z).card)
    rw [Finset.mem_erase] at ha hb hc hd
    -- `z` has no neighbour in `S ∪ T`, so any two other members are adjacent
    have hz : ∀ s ∈ S, ¬ G.Adj z s := fun s hs hzs ↦ hno s hs z hzT hzs.symm
    have hz' : ∀ t ∈ T, ¬ G.Adj z t := fun t ht ↦ hno z hzS t ht
    have key : ∀ s ∈ S, s ≠ z → ∀ t ∈ T, t ≠ z → s = t := by
      intro s hs hsz t ht htz
      by_contra hst
      rcases hα hsz.symm htz.symm hst with h1 | h1 | h1
      · exact hz s hs h1
      · exact hz' t ht h1
      · exact hno s hs t ht h1
    exact hcd ((key a ha.2 ha.1 c hc.2 hc.1).symm.trans (key a ha.2 ha.1 d hd.2 hd.1))
  have hclique : ∀ A B : Finset V, A.card = 3 → 0 < B.card → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → G.IsNClique 3 A := by
    intro A B hA hB hAB hno
    refine ⟨fun a ha a' ha' haa' ↦ ?_, hA⟩
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hB
    have h1 : ∀ a ∈ A, a ≠ b := fun a ha he ↦ Finset.disjoint_left.1 hAB ha (he ▸ hb)
    rcases hα haa' (h1 a ha) (h1 a' ha') with h2 | h2 | h2
    · exact h2
    · exact absurd h2 (hno a ha b hb)
    · exact absurd h2 (hno a' ha' b hb)
  obtain ⟨s, hs, t, ht, hst⟩ := h S T (hclique S T hS (by omega) hdis hno)
    (hclique T S hT (by omega) hdis.symm fun t ht s hs hts ↦ hno s hs t ht hts.symm) hdis
  exact hno s hs t ht hst

/-- If `α(G) ≤ 2`, any two disjoint triangles are joined by an edge, and `G` is not `n`-colourable,
then `G` has a selector at level `n`. -/
theorem hasSelector_of_independence_two [Finite V] (hα : IndependenceTwo G)
    (hG : ¬ G.Colorable n)
    (h : ∀ S T : Finset V, G.IsNClique 3 S → G.IsNClique 3 T → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, G.Adj s t) : HasSelector G n Empty := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  exact (hasTouchingFamily_of_threeSets hG fun _ _ hX hY ↦
    exists_adj_of_three_le hα h hX.ge hY.ge).hasSelector

/-- The conjecture holds if any two disjoint triangles are joined by an edge. -/
theorem compatible_of_independence_two [Finite V] (hα : IndependenceTwo G)
    (h : ∀ S T : Finset V, G.IsNClique 3 S → G.IsNClique 3 T → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, G.Adj s t) : Compatible G :=
  compatible_of_threeSets fun _ _ hX hY ↦ exists_adj_of_three_le hα h hX.ge hY.ge

/-- **Complements.** Let `F` be a graph without triangles which does not contain `K_{3,3}`. Then the
complement of `F` is compatible. This includes all graphs `F` of girth at least five, and all
triangle-free planar graphs. -/
theorem compatible_compl [Finite V] {F : SimpleGraph V} (hF : F.CliqueFree 3)
    (h : ∀ S T : Finset V, S.card = 3 → T.card = 3 → Disjoint S T →
      ∃ s ∈ S, ∃ t ∈ T, ¬ F.Adj s t) :
    Compatible Fᶜ := by
  classical
  refine compatible_of_independence_two ?_ fun S T hS hT hST ↦ ?_
  · intro x y z hxy hxz hyz
    by_contra hno
    simp only [compl_adj, not_or, not_and, not_not] at hno
    exact hF _ (is3Clique_triple_iff.2 ⟨hno.1 hxy, hno.2.1 hxz, hno.2.2 hyz⟩)
  · obtain ⟨s, hs, t, ht, hst⟩ := h S T hS.2 hT.2 hST
    exact ⟨s, hs, t, ht,
      (compl_adj _ _ _).2 ⟨fun he ↦ Finset.disjoint_left.1 hST hs (he ▸ ht), hst⟩⟩

end HedetniemiCompatible.Conjectures
