/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Joins
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Pigeonhole

/-!
# Graphs in which any two sets of three vertices are joined by an edge

* `hasTouchingFamily_of_threeSets`: let `G` be a finite graph which is not `n`-colourable, such that
  any two sets of three vertices, possibly overlapping, are joined by an edge. Then `G` has a
  touching family at level `n`.
* `compatible_of_threeSets`: so `G` is compatible, for every value of `χ(G)`.
* `compatible_join_of_threeSets`: the join of two such graphs is compatible as well.

There is no condition on the number of vertices. If `|V(G)| > 2n`, some colour class has three
elements. Otherwise we use Tutte's theorem for the complement of `G`, with `2n - |V(G)|` additional
vertices joined to everything. A perfect matching would be an `n`-colouring of `G`. So there is a
set `u` whose removal leaves more than `|u|` odd components. The touching family consists of all
sets of three vertices, and of all pairs `x`, `y` outside `u` such that each vertex outside `u` is
adjacent to `x` or `y`. The human-readable proof is in `docs/theorems.md`, Section 30.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Join GraphCity.Selector

universe u

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- A perfect matching of non-adjacent pairs, with `j` additional vertices, is a colouring. -/
theorem colorable_of_isPerfectMatching [Fintype V] {j : ℕ} (hj : Fintype.card V + j = 2 * n)
    {M : ((G.map (Function.Embedding.inl : V ↪ V ⊕ Fin j))ᶜ).Subgraph} (hM : M.IsPerfectMatching) :
    G.Colorable n := by
  classical
  have h1 : ∀ x, M.spanningCoe.degree x = 1 := by
    intro x
    rw [degree_eq_one_iff_existsUnique_adj]
    exact Subgraph.isPerfectMatching_iff.1 hM x
  have h2 : M.spanningCoe.edgeFinset.card = n := by
    have := M.spanningCoe.sum_degrees_eq_twice_card_edges
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      smul_eq_mul, mul_one] at this
    omega
  choose p hp hpu using Subgraph.isPerfectMatching_iff.1 hM
  let c : G.Coloring M.spanningCoe.edgeFinset := Coloring.mk
    (fun v ↦ ⟨s(.inl v, p (.inl v)), by simpa using hp _⟩) (by
      intro v w hvw he
      have h3 : s((Sum.inl v : V ⊕ Fin j), p (.inl v)) = s(.inl w, p (.inl w)) :=
        congrArg Subtype.val he
      rcases Sym2.eq_iff.1 h3 with ⟨h, -⟩ | ⟨-, h⟩
      · exact hvw.ne (Sum.inl_injective h)
      · have h4 := M.adj_sub (hp (.inl v))
        rw [h, compl_adj] at h4
        exact h4.2 ((map_adj _ _ _ _).2 ⟨v, w, hvw, rfl, rfl⟩))
  have h4 := c.colorable
  rwa [Fintype.card_coe, h2] at h4

/-- If any two sets of three vertices are joined by an edge and `G` is not `n`-colourable, then `G`
has a touching family for maps with at most `n` values. -/
theorem hasTouchingFamily_of_threeSets [Finite V] (hG : ¬ G.Colorable n)
    (h : ∀ X Y : Finset V, X.card = 3 → Y.card = 3 → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    HasTouchingFamily G n := by
  classical
  have := Fintype.ofFinite V
  -- sets with at least three elements touch
  have h3 : ∀ X Y : Set V, 3 ≤ X.ncard → 3 ≤ Y.ncard → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
    intro X Y hX hY
    rw [Set.ncard_eq_toFinset_card'] at hX hY
    obtain ⟨S, hS, hS3⟩ := Finset.exists_subset_card_eq hX
    obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq hY
    obtain ⟨x, hx, y, hy, hxy⟩ := h S T hS3 hT3
    exact ⟨x, by simpa using hS hx, y, by simpa using hT hy, hxy⟩
  rcases Nat.lt_or_ge (2 * n) (Fintype.card V) with hV | hV
  · refine ⟨{X | 3 ≤ X.ncard}, fun X hX Y hY ↦ h3 X Y hX hY, fun N f S hf hS ↦ ?_⟩
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ) (t := S) (f := f) (n := 2) (fun v _ ↦ hf v)
      (by rw [Finset.card_univ]; omega)
    refine ⟨{v | f v = c}, ?_, c, fun v hv ↦ hv⟩
    rw [Set.mem_ofPred_eq, Set.ncard_eq_toFinset_card']
    simpa [Nat.succ_le_iff] using Nat.succ_le_of_lt hc
  obtain ⟨j, hj⟩ : ∃ j, Fintype.card V + j = 2 * n := ⟨2 * n - Fintype.card V, by omega⟩
  let F : SimpleGraph (V ⊕ Fin j) := (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin j))ᶜ
  have hcard : Nat.card (V ⊕ Fin j) = 2 * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, hj]
  obtain ⟨u, hu⟩ : ∃ u, F.IsTutteViolator u := by
    by_contra hno
    push Not at hno
    obtain ⟨M, hM⟩ := tutte.2 hno
    exact hG (colorable_of_isPerfectMatching hj hM)
  let K := ((⊤ : F.Subgraph).deleteVerts u).coe
  have hu : u.ncard < K.oddComponents.ncard := hu
  have hKadj : ∀ x y, K.Adj x y ↔ F.Adj x.1 y.1 := by
    intro x y
    have hx := x.2.2
    have hy := y.2.2
    simp only [K, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top, Set.mem_univ,
      Subgraph.top_adj, true_and]
    tauto
  have hKcard : Nat.card ((⊤ : F.Subgraph).deleteVerts u).verts + u.ncard = 2 * n := by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Nat.card_coe_set_eq,
      Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _), Set.ncard_univ, hcard]
  have hinr : ∀ i : Fin j, (.inr i : V ⊕ Fin j) ∈ u := by
    intro i
    by_contra hi
    -- otherwise the graph `K` is connected
    let z : ((⊤ : F.Subgraph).deleteVerts u).verts := ⟨.inr i, by simp, hi⟩
    have hr : ∀ x, K.Reachable x z := by
      intro x
      by_cases hx : x = z
      · rw [hx]
      · refine Adj.reachable ((hKadj _ _).2 ?_)
        rw [compl_adj]
        refine ⟨fun he ↦ hx (Subtype.ext he), fun ha ↦ ?_⟩
        obtain ⟨a, b, -, -, hb⟩ := (map_adj _ _ _ _).1 ha
        exact absurd hb (by simp [z])
    have h1 : K.oddComponents.ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      intro C _ D _
      induction C using ConnectedComponent.ind with | _ x
      induction D using ConnectedComponent.ind with | _ y
      exact ConnectedComponent.sound ((hr x).trans (hr y).symm)
    have h2 : K.oddComponents.ncard = 1 := by omega
    have h4 := (odd_ncard_oddComponents K).1 (by rw [h2]; exact odd_one)
    rw [show Nat.card _ = 2 * n by omega] at h4
    exact (Nat.not_odd_iff_even.2 (even_two_mul n)) h4
  -- the vertices of `K` are vertices of `G`
  have hp : ∀ x : ((⊤ : F.Subgraph).deleteVerts u).verts, ∃ v, x.1 = .inl v := by
    rintro ⟨v | i, hx⟩
    · exact ⟨v, rfl⟩
    · exact absurd (hinr i) hx.2
  choose p hp using hp
  have hpinj : Function.Injective p := fun x y hxy ↦ Subtype.ext (by rw [hp, hp, hxy])
  have hpu : ∀ x, (.inl (p x) : V ⊕ Fin j) ∉ u := fun x ↦ hp x ▸ x.2.2
  have hpadj : ∀ x y, x ≠ y → ¬ G.Adj (p x) (p y) → K.Adj x y := by
    intro x y hxy hG
    rw [hKadj, compl_adj]
    refine ⟨fun he ↦ hxy (Subtype.ext he), fun ha ↦ hG ?_⟩
    obtain ⟨a, b, hab, ha, hb⟩ := (map_adj _ _ _ _).1 ha
    rw [hp] at ha hb
    rwa [← Sum.inl_injective ha, ← Sum.inl_injective hb]
  let U : Set V := {v | (.inl v : V ⊕ Fin j) ∉ u}
  refine ⟨{X | X ⊆ U ∧ (3 ≤ X.ncard ∨ ∃ x ∈ X, ∃ y ∈ X, ∀ z ∈ U, G.Adj x z ∨ G.Adj y z)}, ?_, ?_⟩
  · rintro X ⟨hXU, hX⟩ Y ⟨hYU, hY⟩
    rcases hX with hX | ⟨x, hx, y, hy, hxy⟩
    · rcases hY with hY | ⟨x, hx, y, hy, hxy⟩
      · exact h3 X Y hX hY
      · obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (s := X) (by omega)
        rcases hxy z (hXU hz) with h | h
        exacts [⟨z, hz, x, hx, h.symm⟩, ⟨z, hz, y, hy, h.symm⟩]
    · obtain ⟨z, hz⟩ : Y.Nonempty := by
        rcases hY with hY | ⟨z, hz, -⟩
        exacts [Set.nonempty_of_ncard_ne_zero (by omega), ⟨z, hz⟩]
      rcases hxy z (hYU hz) with h | h
      exacts [⟨x, hx, z, hz, h⟩, ⟨y, hy, z, hz, h⟩]
  intro N f S hf hS
  by_contra hno
  let g := fun x ↦ f (p x)
  let B : Fin N → Finset ((⊤ : F.Subgraph).deleteVerts u).verts := fun c ↦ {x | g x = c}
  have hB : ∀ c, (B c).card ≤ 2 := by
    intro c
    by_contra hc
    refine hno ⟨p '' {x | g x = c}, ⟨?_, .inl ?_⟩, c, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact hpu x
    · rw [Set.ncard_image_of_injective _ hpinj, Set.ncard_eq_toFinset_card']
      have := Nat.lt_of_not_le hc
      simpa [B, Nat.succ_le_iff] using this
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
  -- vertices of the same colour are in the same component of `K`
  have hcomp : ∀ x y, g x = g y → K.connectedComponentMk x = K.connectedComponentMk y := by
    intro x y hxy
    by_contra hne
    refine hno ⟨{p x, p y}, ⟨?_, .inr ⟨p x, by simp, p y, by simp, ?_⟩⟩, g x, ?_⟩
    · rintro _ (rfl | rfl)
      exacts [hpu x, hpu y]
    · intro v hv
      by_contra hv'
      push Not at hv'
      let z : ((⊤ : F.Subgraph).deleteVerts u).verts := ⟨.inl v, by simp, hv⟩
      have hz : p z = v := (Sum.inl_injective (hp z)).symm
      have key : ∀ w, ¬ G.Adj (p w) v → K.Reachable w z := by
        intro w hw
        by_cases hwz : w = z
        · rw [hwz]
        · exact (hpadj w z hwz (by rwa [hz])).reachable
      exact hne (ConnectedComponent.sound ((key x hv'.1).trans (key y hv'.2).symm))
    · rintro _ (rfl | rfl)
      exacts [rfl, hxy.symm]
  -- each odd component contains a vertex which is alone in its colour class
  have hodd : ∀ C ∈ K.oddComponents, ∃ x, K.connectedComponentMk x = C ∧ (B (g x)).card = 1 := by
    intro C hC
    by_contra hC'
    push Not at hC'
    let A : Finset ((⊤ : F.Subgraph).deleteVerts u).verts := {x | K.connectedComponentMk x = C}
    have hA : Odd A.card := by
      have : Odd C.supp.ncard := hC
      rw [Set.ncard_eq_toFinset_card'] at this
      convert this using 2
      ext x
      simp [A, ConnectedComponent.mem_supp_iff]
    refine Nat.not_even_iff_odd.2 hA ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (fun _ _ ↦ by simp)]
    refine Finset.even_sum _ fun c _ ↦ ?_
    rcases Finset.eq_empty_or_nonempty (A.filter fun x ↦ g x = c) with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    · simp only [Finset.mem_filter, A, Finset.mem_univ, true_and] at hx
      obtain ⟨hx, rfl⟩ := hx
      have h5 : (A.filter fun y ↦ g y = g x) = B (g x) := by
        ext y
        simp only [Finset.mem_filter, A, B, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hy ↦ (hcomp y x hy).trans hx
      have h6 : 0 < (B (g x)).card := Finset.card_pos.2 ⟨x, by simp [B]⟩
      have h7 := hC' x hx
      have h8 := hB (g x)
      rw [h5, show (B (g x)).card = 2 by omega]
      exact even_two
  have : Nonempty ((⊤ : F.Subgraph).deleteVerts u).verts := by
    obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero (s := K.oddComponents) (by omega)
    obtain ⟨x, -⟩ := hodd C hC
    exact ⟨x⟩
  choose! r hr hr1 using hodd
  have : Fintype K.oddComponents := Fintype.ofFinite _
  -- so there are at least as many classes with one element as odd components
  have hsingle : K.oddComponents.ncard ≤ (S.filter fun c ↦ (B c).card = 1).card := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_le_card_of_injOn (fun C ↦ g (r C)) ?_ ?_
    · intro C hC
      have hC : C ∈ K.oddComponents := by simpa using hC
      simpa using ⟨hf _, hr1 C hC⟩
    · intro C hC D hD he
      have hC : C ∈ K.oddComponents := by simpa using hC
      have hD : D ∈ K.oddComponents := by simpa using hD
      rw [← hr C hC, ← hr D hD]
      exact hcomp _ _ he
  have hsum : Fintype.card ((⊤ : F.Subgraph).deleteVerts u).verts = ∑ c ∈ S, (B c).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ ↦ hf _)
  have hle : ∑ c ∈ S, (B c).card + (S.filter fun c ↦ (B c).card = 1).card ≤ 2 * S.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have := hB c
    split_ifs <;> omega
  rw [Nat.card_eq_fintype_card] at hKcard
  omega

section

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]

/-- **Three-set theorem.** If any two sets of three vertices of `G`, possibly overlapping, are
joined by an edge, then `G` is compatible. -/
theorem compatible_of_threeSets
    (h : ∀ X Y : Finset V, X.card = 3 → Y.card = 3 → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    Compatible G := by
  cases isEmpty_or_nonempty V
  · exact compatible_of_isEmpty
  obtain ⟨n, hn⟩ := exists_chromaticNumber_eq_succ G
  exact compatible_of_hasSelector (E := Empty) hn
    (hasTouchingFamily_of_threeSets (chromaticNumber_eq_succ_iff.1 hn).2 h).hasSelector

omit [Finite V] in
/-- If `H` satisfies the condition of the three-set theorem and `G` is any graph with a selector at
level `χ(G) - 1`, then `G ∨ H` is compatible. -/
theorem compatible_join_of_threeSets {E : Type*} [IsEmpty E] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hs : HasSelector G n E) (hH : H.chromaticNumber = (m + 1 : ℕ))
    (h : ∀ X Y : Finset W, X.card = 3 → Y.card = 3 → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y) :
    Compatible (join G H) :=
  compatible_join_of_partialSelector hG hs hH
    (hasTouchingFamily_of_threeSets (chromaticNumber_eq_succ_iff.1 hH).2 h).hasPartialSelector

end

end HedetniemiCompatible
