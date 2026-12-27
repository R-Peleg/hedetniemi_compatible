/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.SmallChromatic
import GraphCity.Products.CliqueRigidity
import GraphCity.Products.ElZaharSauer
import Mathlib.Data.ZMod.Basic

/-!
# Broad sufficient conditions for compatibility

Let `χ(G) = n + 1` and let `T` be a set of vertices, each lying in an `n`-clique of `G`.

**Main theorem** (`compatible_of_components`). Suppose that every connected component `C` of
`G - T` satisfies one of:

* `C` is bipartite;
* some `Q ⊆ T` is completely joined to `C` and has `χ(G[Q]) ≥ n - 3`.

Then `G` is compatible.

It contains both classical one-sided theorems:

* `T = V`: S. A. Burr, P. Erdős, L. Lovász (1976) and D. Duffus, B. Sands, R. E. Woodrow (1985),
  "every vertex in an `n`-clique" (`compatible_of_forall_mem_clique`);
* `n = 3`, `T = Q = ∅`: M. El-Zahar, N. Sauer (1985), `χ(G) = 4`.

Two consequences are essentially due to I. Broere, M. D. V. Matsoha, *Applications of Hajós-type
constructions to the Hedetniemi conjecture*, J. Graph Theory 85 (2017) 585–594:
`colorable_of_hom` is their main theorem (Theorem 4), and `compatible_of_bipartite_compl` slightly
extends their Theorem 3.

We have not found the combined statement in the literature. It is strengthened in
`Recursive.lean`. The human-readable proofs are in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Join

universe u

section sections

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

/-- The vertices of `G` which lie in an `n`-clique. -/
def cliqueVertices (G : SimpleGraph V) (n : ℕ) : Set V :=
  {x | ∃ Q : Finset V, G.IsNClique n Q ∧ x ∈ Q}

/-- Sections glue: if `φ` is constant in the second variable over `T`, a section which is proper
outside `T` gives a proper colouring of `G`. -/
theorem colorable_of_section {φ : V → W → Fin n} (hφ : IsProper G H φ) {T : Set V}
    (hT : ∀ x ∈ T, ∀ w w', φ x w = φ x w') (hnb : ∀ w, ∃ w', H.Adj w w') (s : V → W)
    (hs : ∀ ⦃x y⦄, x ∉ T → y ∉ T → G.Adj x y → φ x (s x) ≠ φ y (s y)) : G.Colorable n := by
  refine ⟨Coloring.mk (fun x ↦ φ x (s x)) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x ∈ T
  · obtain ⟨w, hw⟩ := hnb (s y)
    rw [hT x hx (s x) w]
    exact hφ hxy hw.symm
  by_cases hy : y ∈ T
  · obtain ⟨w, hw⟩ := hnb (s x)
    rw [hT y hy (s y) w]
    exact hφ hxy hw
  exact hs hx hy hxy

/-- A connected graph which is not `n`-colourable, `n > 0`, has no isolated vertex. -/
theorem exists_adj_of_not_colorable (hH : H.Preconnected) (hn : 0 < n) (hHn : ¬ H.Colorable n)
    (w : W) : ∃ w', H.Adj w w' := by
  by_contra hno
  push Not at hno
  have hall : ∀ w', w' = w := by
    intro w'
    obtain ⟨p⟩ := hH w w'
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hno _)
  exact hHn ⟨Coloring.mk (fun _ ↦ ⟨0, hn⟩) fun {a b} h ↦ by
    rw [hall a, hall b] at h
    exact absurd h (H.irrefl)⟩

/-- The key step for one component `C` of `G - T`: a section over `C` exists. -/
theorem exists_section_component {φ : V → W → Fin n} (hφ : IsProper G H φ) [Nonempty W]
    (hH : H.Preconnected) (hHn : ¬ H.Colorable n) (hnb : ∀ w, ∃ w', H.Adj w w') {T : Set V}
    (hT : ∀ x ∈ T, ∀ w w', φ x w = φ x w') (C : (G.induce Tᶜ).ConnectedComponent)
    (hC : C.toSimpleGraph.Colorable 2 ∨ ∃ Q ⊆ T,
      (∀ y : (Tᶜ : Set V), y ∈ C.supp → ∀ q ∈ Q, G.Adj y q) ∧
        (n : ℕ∞) ≤ (G.induce Q).chromaticNumber + 3) :
    ∃ s : C → W, ∀ ⦃x y⦄, C.toSimpleGraph.Adj x y → φ x.1 (s x) ≠ φ y.1 (s y) := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨w₁, hw₁⟩ := hnb w₀
  have hφC : IsProper C.toSimpleGraph H fun x w ↦ φ x.1 w := fun _ _ hx _ _ hw ↦ hφ hx hw
  rcases hC with hC | ⟨Q, hQT, hQ, hn⟩
  · exact ElZaharSauer.exists_section_of_bipartite hφC hC hw₁
  -- the colours used on `Q`; there are at least `n - 3` of them
  let S : Finset (Fin n) := Finset.univ.filter fun c ↦ ∃ q ∈ Q, φ q w₀ = c
  have hQS : (G.induce Q).Colorable S.card := by
    have c : (G.induce Q).Coloring S := Coloring.mk
      (fun q ↦ ⟨φ q w₀, by simpa [S] using ⟨q.1, q.2, rfl⟩⟩) fun {q r} h he ↦ by
        have h1 : φ q w₀ = φ r w₀ := congrArg Subtype.val he
        rw [hT r (hQT r.2) w₀ w₁] at h1
        exact hφ h hw₁ h1
    simpa using c.colorable
  have hcard : Fintype.card (Sᶜ : Finset (Fin n)) ≤ Fintype.card (ZMod 3) := by
    have h1 : (n : ℕ∞) ≤ S.card + 3 := hn.trans (by gcongr; exact hQS.chromaticNumber_le)
    have h2 : n ≤ S.card + 3 := by exact_mod_cast h1
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ZMod.card]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- all colours over `C` avoid those of `Q`
  have hmem : ∀ (y : C) (w : W), φ y.1 w ∈ (Sᶜ : Finset (Fin n)) := by
    intro y w
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro q hq he
    obtain ⟨w', hw'⟩ := hnb w
    rw [hT q (hQT hq) w₀ w'] at he
    exact hφ (hQ y.1 y.2 q hq) hw' he.symm
  have hψ : IsProper C.toSimpleGraph H fun y w ↦ e ⟨φ y.1 w, hmem y w⟩ :=
    fun _ _ hx _ _ hw he ↦ hφC hx hw (congrArg Subtype.val (e.injective he))
  have hCc := C.connected_toSimpleGraph
  have := hCc.nonempty
  have : Nonempty W := ⟨w₀⟩
  rcases ElZaharSauer.exists_section hCc.preconnected hH hψ with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨s, fun x y h he ↦ hs h (congrArg e (Subtype.ext he))⟩
  · exact absurd ⟨Coloring.mk (fun w ↦ φ (s w).1 w) fun h he ↦
      hs h (congrArg e (Subtype.ext he))⟩ hHn

/-- **Main theorem**, multiplicative form. Finiteness is not needed. -/
theorem colorable_of_product_colorable (hG : ¬ G.Colorable n) {T : Set V}
    (hT : T ⊆ cliqueVertices G n)
    (hC : ∀ C : (G.induce Tᶜ).ConnectedComponent, C.toSimpleGraph.Colorable 2 ∨ ∃ Q ⊆ T,
      (∀ y : (Tᶜ : Set V), y ∈ C.supp → ∀ q ∈ Q, G.Adj y q) ∧
        (n : ℕ∞) ≤ (G.induce Q).chromaticNumber + 3)
    (h : (product G H).Colorable n) : H.Colorable n := by
  classical
  by_contra hH
  rw [colorable_iff_forall_connectedComponent] at hH
  push Not at hH
  obtain ⟨D, hD⟩ := hH
  obtain ⟨φ₀, hφ₀⟩ := Categorical.colorable_iff.1 h
  have hDc := D.connected_toSimpleGraph
  have := hDc.nonempty
  let φ : V → D → Fin n := fun v w ↦ φ₀ v w.1
  have hφ : IsProper G D.toSimpleGraph φ := fun _ _ hx _ _ hw ↦ hφ₀ hx hw
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  have hn : 0 < n := (φ v₀ (Classical.arbitrary D)).pos
  have hnb := exists_adj_of_not_colorable hDc.preconnected hn hD
  have hrigid : ∀ x ∈ T, ∀ w w', φ x w = φ x w' := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hT hx
    exact CliqueRigidity.eq_of_mem_clique hφ hDc.preconnected hD hQ hxQ
  choose s hs using fun C ↦
    exists_section_component hφ hDc.preconnected hD hnb hrigid C (hC C)
  refine hG (colorable_of_section hφ hrigid hnb
    (fun x ↦ if hx : x ∈ Tᶜ then
      s ((G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩ else Classical.arbitrary D) ?_)
  intro x y hx hy hxy
  have hadj : (G.induce Tᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  have hxc : x ∈ Tᶜ := hx
  have hyc : y ∈ Tᶜ := hy
  simp only [hxc, hyc, dite_true]
  -- transport the section value at `y` to the component of `x`
  have key : ∀ (C : (G.induce Tᶜ).ConnectedComponent)
      (hyC : (G.induce Tᶜ).connectedComponentMk ⟨y, hy⟩ = C),
      s ((G.induce Tᶜ).connectedComponentMk ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩ = s C ⟨⟨y, hy⟩, hyC⟩ := by
    rintro _ rfl
    rfl
  rw [key _ (ConnectedComponent.sound hadj.symm.reachable)]
  exact hs ((G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩) (x := ⟨⟨x, hx⟩, rfl⟩)
    (y := ⟨⟨y, hy⟩, ConnectedComponent.sound hadj.symm.reachable⟩) hadj

/-- **Broere–Matsoha 2017, Theorem 4** (stated there for `χ(G) = χ(H) = n + 1`):
if the part of `G` outside its `n`-cliques maps to `H`, then `(G, H)` is
not a counterexample for `n` colours. -/
theorem colorable_of_hom (hG : ¬ G.Colorable n) (hH : H.Connected)
    (f : G.induce (cliqueVertices G n)ᶜ →g H) (h : (product G H).Colorable n) :
    H.Colorable n := by
  classical
  by_contra hHn
  obtain ⟨φ, hφ⟩ := Categorical.colorable_iff.1 h
  have := hH.nonempty
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  have hn : 0 < n := (φ v₀ (Classical.arbitrary W)).pos
  refine hG (colorable_of_section hφ (T := cliqueVertices G n) ?_
    (exists_adj_of_not_colorable hH.preconnected hn hHn)
    (fun x ↦ if hx : x ∈ (cliqueVertices G n)ᶜ then f ⟨x, hx⟩ else Classical.arbitrary W) ?_)
  · rintro x ⟨Q, hQ, hxQ⟩
    exact CliqueRigidity.eq_of_mem_clique hφ hH.preconnected hHn hQ hxQ
  · intro x y hx hy hxy
    have hxc : x ∈ (cliqueVertices G n)ᶜ := hx
    have hyc : y ∈ (cliqueVertices G n)ᶜ := hy
    simp only [hxc, hyc, dite_true]
    have hadj : (G.induce (cliqueVertices G n)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact hφ hxy (f.map_adj hadj)

end sections

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- **Main theorem.** Let `χ(G) = n + 1` and let `T` be a set of vertices lying in `n`-cliques. If
every component of `G - T` is bipartite, or is completely joined to some `Q ⊆ T` with
`χ(G[Q]) ≥ n - 3`, then `G` is compatible. -/
theorem compatible_of_components (hG : G.chromaticNumber = (n + 1 : ℕ)) (T : Set V)
    (hT : T ⊆ cliqueVertices G n)
    (hC : ∀ C : (G.induce Tᶜ).ConnectedComponent, C.toSimpleGraph.Colorable 2 ∨ ∃ Q ⊆ T,
      (∀ y : (Tᶜ : Set V), y ∈ C.supp → ∀ q ∈ Q, G.Adj y q) ∧
        (n : ℕ∞) ≤ (G.induce Q).chromaticNumber + 3) : Compatible G :=
  (compatible_iff_colorable hG).2 fun _ _ _ h ↦
    colorable_of_product_colorable (chromaticNumber_eq_succ_iff.1 hG).2 hT hC h

/-- If `χ(G) = n + 1` and the vertices lying in no `n`-clique induce a bipartite graph, then `G` is
compatible. Broere–Matsoha (2017, Theorem 3) prove this when some `(n + 1)`-colouring of `G` uses
only two colours on those vertices. -/
theorem compatible_of_bipartite_compl (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : (G.induce (cliqueVertices G n)ᶜ).Colorable 2) : Compatible G :=
  compatible_of_components hG _ subset_rfl fun C ↦ Or.inl (h.of_hom C.toSimpleGraph_hom)

/-- **Burr–Erdős–Lovász 1976, Duffus–Sands–Woodrow 1985.** If `χ(G) = n + 1` and every vertex of
`G` lies in an `n`-clique, then `G` is compatible. -/
theorem compatible_of_forall_mem_clique (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : ∀ x, ∃ Q : Finset V, G.IsNClique n Q ∧ x ∈ Q) : Compatible G := by
  refine compatible_of_bipartite_compl hG ?_
  have : IsEmpty ((cliqueVertices G n)ᶜ : Set V) := ⟨fun x ↦ x.2 (h x)⟩
  exact .of_isEmpty 2

/-- A graph containing a clique of size `χ(G)` is compatible (folklore). This covers all perfect
graphs. -/
theorem compatible_of_isClique {Q : Finset V} (hQ : G.IsClique Q)
    (h : G.chromaticNumber ≤ Q.card) : Compatible G := by
  classical
  rcases Nat.lt_or_ge Q.card 2 with h2 | h2
  · have h4 : Q.card ≤ 4 := by omega
    exact compatible_of_chromaticNumber_le_four (h.trans (by exact_mod_cast h4))
  obtain ⟨n, hn⟩ : ∃ n, Q.card = n + 1 := ⟨Q.card - 1, by omega⟩
  have htop : G.induce (Q : Set V) = ⊤ := by
    ext x y
    simp only [comap_adj, Function.Embedding.subtype_apply, top_adj]
    exact ⟨fun h he ↦ G.irrefl (he ▸ h), fun hne ↦ hQ x.2 y.2 fun he ↦ hne (Subtype.ext he)⟩
  have hχ : (G.induce (Q : Set V)).chromaticNumber = (n + 1 : ℕ) := by
    rw [htop, chromaticNumber_top, ← hn]
    simp
  refine Compatible.of_hom (G := G.induce (Q : Set V)) ?_ (Embedding.induce _).toHom
    (by rw [hχ, ← hn]; exact h)
  refine compatible_of_forall_mem_clique hχ fun x ↦ ?_
  have hcard : Fintype.card (Q : Set V) = n + 1 := by simp [hn]
  obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
    have : Nontrivial (Q : Set V) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact exists_ne x
  refine ⟨Finset.univ.erase y, ⟨?_, ?_⟩, by simp [hy.symm]⟩
  · rw [htop]
    exact fun _ _ _ _ hne ↦ hne
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    rfl

/-- Joins: if `χ(R) = 4`, `R` contains a triangle and every vertex of `K` lies in a clique of size
`χ(K)` (e.g. `K` complete or complete multipartite), then the join of `R` and `K` is compatible.
Vertices of `R` outside its triangles need not lie in any large clique of the join, so the clique
theorem `compatible_of_forall_mem_clique` does not apply directly. -/
theorem compatible_join {X : Type u} {R : SimpleGraph V} {K : SimpleGraph X} {j : ℕ}
    (hR : R.chromaticNumber = 4) {t : Finset V} (ht : R.IsNClique 3 t)
    (hK : K.chromaticNumber = j) (hKc : ∀ x, ∃ Q : Finset X, K.IsNClique j Q ∧ x ∈ Q) :
    Compatible (join R K) := by
  classical
  have hχ : (join R K).chromaticNumber = ((j + 3) + 1 : ℕ) := by
    rw [chromaticNumber_join, hR, hK]
    push_cast
    rw [add_comm, add_assoc]
    norm_num
  refine compatible_of_components hχ (Set.range Sum.inr) ?_ fun C ↦ Or.inr
    ⟨Set.range Sum.inr, subset_rfl, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨Q, hQ, hx⟩ := hKc x
    refine ⟨t.disjSum Q, ⟨?_, ?_⟩, by simpa using hx⟩
    · rintro (a | a) ha (b | b) hb hne
      · exact join_adj_inl.2 (ht.isClique (by simpa using ha) (by simpa using hb)
          (by simpa using hne))
      · exact join_adj_inl_inr
      · exact join_adj_inr_inl
      · exact join_adj_inr.2 (hQ.isClique (by simpa using ha) (by simpa using hb)
          (by simpa using hne))
    · rw [Finset.card_disjSum, ht.card_eq, hQ.card_eq, add_comm]
  · rintro ⟨y | y, hy⟩ - _ ⟨x, rfl⟩
    · exact join_adj_inl_inr
    · exact absurd ⟨y, rfl⟩ hy
  · have f : K →g (join R K).induce (Set.range Sum.inr) :=
      ⟨fun x ↦ ⟨.inr x, x, rfl⟩, fun h ↦ join_adj_inr.2 h⟩
    push_cast
    gcongr
    rw [← hK]
    exact chromaticNumber_mono_of_hom f

/-- El-Zahar–Sauer's theorem for `χ(G) = 4` is the case `T = Q = ∅` of the main theorem. -/
example (hG : G.chromaticNumber = (3 + 1 : ℕ)) : Compatible G :=
  compatible_of_components hG ∅ (Set.empty_subset _) fun _ ↦
    Or.inr ⟨∅, subset_rfl, by simp, by simp⟩

end HedetniemiCompatible
