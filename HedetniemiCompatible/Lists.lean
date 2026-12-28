/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Skeleton
import GraphCity.Coloring.Touching
import GraphCity.Walks.Periodic

/-!
# Frozen sets and lists of colours

Let `χ(G) = n + 1`, and let `T` be a frozen set of vertices, for example a set of vertices in
`n`-cliques. Compatibility of `G` can be tested on the rest of `G`, with lists of colours.

## Main results

* `compatible_iff_extensions`: an exact reduction. For a map `d : T → [n]`, take the maps
  `f : V → [n]` which extend `d` and for which no edge that meets `T` is monochromatic. `G` is
  compatible iff these maps induce an `n`-colourable subgraph of `K_n ^ G`, for every `d`.
* `compatible_of_lists`: let `L_d(x)` be the set of colours which do not occur in `d` on the
  neighbours of `x` in `T`. If for each proper colouring `d` of `G[T]` there is a set `C` which has
  no proper colouring from the lists `L_d`, and `C` is *list sectional*, then `G` is compatible.
* `compatible_of_list_tests`: `G` is compatible if for all `d` every component `C` of `G - T`
  satisfies one of the following conditions, which may depend on `d`:
  `C` is bipartite; all lists on `C` have at most two colours; the union of the lists on `C` has at
  most three colours; every list on `C` has at least as many colours as the degree in `C`.
* `compatible_of_list_touching`: another condition is that `G` has a family of pairwise touching
  sets such that every map with values in the lists on `C` is constant on one of them.

Human-readable proofs are in `docs/theorems.md`, Section 27. The exact reduction, for the set of all
vertices in `n`-cliques, and the conditions with two and three colours are from Section 3 of the
notes https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`, which were
written by a language model. We have added frozen sets and the condition on degrees.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.ListColoring

universe u

variable {V : Type u} {G : SimpleGraph V} {n : ℕ} {T C : Set V}

/-- The maps `V → [n]` which agree with `d` on `T` and for which no edge that meets `T` is
monochromatic. -/
def extensions (G : SimpleGraph V) (T : Set V) (d : V → Fin n) : Set (V → Fin n) :=
  {f | (∀ y ∈ T, f y = d y) ∧ ∀ ⦃x y⦄, y ∈ T → G.Adj x y → f x ≠ f y}

/-- A finite graph which refutes compatibility may be taken connected. -/
theorem compatible_of_forall_preconnected (hG : G.chromaticNumber = (n + 1 : ℕ))
    (h : ∀ ⦃W : Type u⦄ (H : SimpleGraph W) (φ : V → W → Fin n), H.Preconnected →
      ¬ H.Colorable n → ¬ IsProper G H φ) : Compatible G := by
  refine (compatible_iff_colorable hG).2 fun W _ H hGH ↦ ?_
  by_contra hH
  rw [colorable_iff_forall_connectedComponent] at hH
  push Not at hH
  obtain ⟨D, h2⟩ := hH
  obtain ⟨φ, hφ⟩ := Categorical.colorable_iff.1 hGH
  exact h D.toSimpleGraph (fun v w ↦ φ v w.1) D.connected_toSimpleGraph.preconnected h2
    fun _ _ hx _ _ hw ↦ hφ hx hw

/-- **Exact reduction.** Let `χ(G) = n + 1` and let `T` be frozen. Then `G` is compatible iff for
every `d` the maps in `extensions G T d` induce an `n`-colourable subgraph of `K_n ^ G`. -/
theorem compatible_iff_extensions [Finite V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hT : Frozen G n T) :
    Compatible G ↔ ∀ d : V → Fin n, ((colorGraph n G).induce (extensions G T d)).Colorable n := by
  constructor
  · intro h d
    exact ((compatible_iff_colorGraph hG).1 h).of_hom (Embedding.induce _).toHom
  · intro h
    refine compatible_of_forall_preconnected hG fun W H φ h1 h2 h3 ↦ h2 ?_
    have hTc := hT H φ h1 h2 h3
    have ⟨w₀⟩ := nonempty_of_not_colorable h2
    have := isEmpty_hom_iff.2 (chromaticNumber_eq_succ_iff.1 hG).2
    refine (h fun v ↦ φ v w₀).of_hom (⟨fun w ↦ ⟨fun v ↦ φ v w, fun y hy ↦ hTc y hy w w₀, ?_⟩, ?_⟩ :
      H →g (colorGraph n G).induce (extensions G T fun v ↦ φ v w₀))
    · intro x y hy hxy
      obtain ⟨w', hw'⟩ := exists_adj_of_product φ x h1 h2 w
      exact fun he ↦ h3 hxy hw' (he.trans (hTc y hy w w'))
    · exact fun {w w'} hw ↦ adj_iff_coproper.2 fun _ _ hv ↦ h3 hv hw

/-- The colours which do not occur in `d` on the neighbours of `x` in `T`. -/
def freeColors (G : SimpleGraph V) (T : Set V) (d : V → Fin n) (x : V) : Set (Fin n) :=
  {a | ∀ y ∈ T, G.Adj x y → d y ≠ a}

/-- `G[C]` has a proper colouring from the lists `L`. -/
def ListColorable (G : SimpleGraph V) (C : Set V) (L : V → Set (Fin n)) : Prop :=
  ∃ c : V → Fin n, (∀ x ∈ C, c x ∈ L x) ∧ ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → c x ≠ c y

/-- If a product `G × H`, with `H` connected and not `n`-colourable, has a proper colouring which
uses over `C` only colours from the lists `L`, then `G[C]` has a proper colouring from the lists. -/
def ListSectional (G : SimpleGraph V) (C : Set V) (L : V → Set (Fin n)) : Prop :=
  ∀ ⦃W : Type u⦄ (H : SimpleGraph W) (φ : V → W → Fin n), H.Preconnected → ¬ H.Colorable n →
    IsProper G H φ → (∀ x ∈ C, ∀ w, φ x w ∈ L x) → ListColorable G C L

/-- If `G` is not `n`-colourable, a proper colouring of `G[T]` does not extend by the lists. -/
theorem not_listColorable_compl (hG : ¬ G.Colorable n) {d : V → Fin n}
    (hd : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → d x ≠ d y) :
    ¬ ListColorable G Tᶜ (freeColors G T d) := by
  classical
  rintro ⟨c, hc1, hc2⟩
  refine hG ⟨Coloring.mk (fun x ↦ if x ∈ T then d x else c x) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp only [hx, hy, if_true, if_false]
  · exact hd x hx y hy hxy
  · exact hc1 y hy x hx hxy.symm
  · exact (hc1 x hx y hy hxy).symm
  · exact hc2 x hx y hy hxy

/-- **Reduction to lists.** Let `χ(G) = n + 1` and let `T` be frozen. Suppose that for every proper
`n`-colouring `d` of `G[T]` some set `C` is list sectional for the lists of free colours, but has no
proper colouring from these lists. Then `G` is compatible. -/
theorem compatible_of_lists (hG : G.chromaticNumber = (n + 1 : ℕ)) (hT : Frozen G n T)
    (h : ∀ d : V → Fin n, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → d x ≠ d y) →
      ∃ C : Set V, ListSectional G C (freeColors G T d) ∧
        ¬ ListColorable G C (freeColors G T d)) : Compatible G := by
  refine compatible_of_forall_preconnected hG fun W H φ h1 h2 h3 ↦ ?_
  have hTc := hT H φ h1 h2 h3
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  have hd : ∀ x, ∀ y ∈ T, G.Adj x y → ∀ w, φ y w₀ ≠ φ x w := by
    intro x y hy hxy w
    obtain ⟨w', hw'⟩ := exists_adj_of_product φ x h1 h2 w
    rw [hTc y hy w₀ w']
    exact h3 hxy.symm hw'.symm
  obtain ⟨C, hC1, hC2⟩ := h (fun v ↦ φ v w₀) fun x _ y hy hxy ↦ (hd x y hy hxy w₀).symm
  exact hC2 (hC1 H φ h1 h2 h3 fun x _ w y hy hxy ↦ hd x y hy hxy w)

/-- The vertices of `G` in a component of `G - T`. -/
def carrier (C : (G.induce Tᶜ).ConnectedComponent) : Set V := Subtype.val '' C.supp

theorem mem_carrier {C : (G.induce Tᶜ).ConnectedComponent} {x : V} (hx : x ∈ Tᶜ) :
    x ∈ carrier C ↔ (G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩ = C := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩

/-- If all components of `G - T` are list sectional for all `d`, then `G` is compatible. -/
theorem compatible_of_component_lists (hG : G.chromaticNumber = (n + 1 : ℕ)) (hT : Frozen G n T)
    (h : ∀ d : V → Fin n, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → d x ≠ d y) →
      ∀ C : (G.induce Tᶜ).ConnectedComponent, ListSectional G (carrier C) (freeColors G T d)) :
    Compatible G := by
  classical
  refine compatible_of_lists hG hT fun d hd ↦ ?_
  by_contra hne
  push Not at hne
  choose c hc1 hc2 using fun C ↦ hne (carrier C) (h d hd C)
  refine (chromaticNumber_eq_succ_iff.1 hG).2 ⟨Coloring.mk (fun x ↦ if hx : x ∈ Tᶜ then
    c ((G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩) x else d x) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x ∈ Tᶜ <;> by_cases hy : y ∈ Tᶜ <;> simp only [hx, hy, dite_true, dite_false]
  · have hadj : (G.induce Tᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    have he : (G.induce Tᶜ).connectedComponentMk ⟨y, hy⟩ =
        (G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩ := ConnectedComponent.sound hadj.symm.reachable
    rw [he]
    exact hc2 _ x ((mem_carrier hx).2 rfl) y ((mem_carrier hy).2 he) hxy
  · exact (hc1 _ x ((mem_carrier hx).2 rfl) y (not_not.1 hy) hxy).symm
  · exact hc1 _ y ((mem_carrier hy).2 rfl) x (not_not.1 hx) hxy.symm
  · exact hd x (not_not.1 hx) y (not_not.1 hy) hxy

/-! ### Conditions for list sectional sets -/

variable {L : V → Set (Fin n)}

/-- A section over `C` gives a colouring from the lists. -/
theorem ListColorable.of_section {W : Type*} {φ : V → W → Fin n} (h : ∀ x ∈ C, ∀ w, φ x w ∈ L x)
    (s : V → W) (hs : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → φ x (s x) ≠ φ y (s y)) :
    ListColorable G C L :=
  ⟨fun x ↦ φ x (s x), fun x hx ↦ h x hx _, hs⟩

/-- If `G[C]` is sectional for `n` colours, then `C` is list sectional for all lists. -/
theorem Sectional.listSectional (h : Sectional (G.induce C) n) : ListSectional G C L := by
  classical
  intro W H φ h1 h2 h3 h4
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  obtain ⟨s, hs⟩ := h H (fun x w ↦ φ x.1 w) h1 h2 fun _ _ hx _ _ hw ↦ h3 hx hw
  refine .of_section h4 (fun x ↦ if hx : x ∈ C then s ⟨x, hx⟩ else w₀) fun x hx y hy hxy ↦ ?_
  simp only [hx, hy, dite_true]
  exact hs (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy

/-- Bipartite graphs are list sectional. -/
theorem listSectional_of_colorable_two (h : (G.induce C).Colorable 2) : ListSectional G C L :=
  (sectional_of_colorable_two h).listSectional

/-- **At most two colours in each list.** Read the colouring along a closed walk of odd length in
`H` and take the more frequent colour. -/
theorem listSectional_of_two (h : ∀ x ∈ C, ∃ a b, L x ⊆ {a, b}) : ListSectional G C L := by
  classical
  intro W H φ h1 h2 h3 h4
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  by_cases hE : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y
  · exact .of_section h4 (fun _ ↦ w₀) fun x hx y hy hxy ↦ absurd hxy (hE x hx y hy)
  push Not at hE
  obtain ⟨x₀, -, y₀, -, hxy₀⟩ := hE
  -- `H` is not bipartite
  have hn : 2 ≤ n := by
    obtain ⟨w', hw'⟩ := exists_adj_of_product φ x₀ h1 h2 w₀
    have h5 := h3 hxy₀ hw'
    have := (φ x₀ w₀).2
    have := (φ y₀ w').2
    by_contra hlt
    exact h5 (Fin.ext (by omega))
  obtain ⟨N, u, hN, hu⟩ := not_colorable_two_iff.1 fun h5 ↦ h2 (h5.mono hn)
  let F : V → Fin n → ℕ → ℕ := fun x a i ↦ if φ x (u i) = a then 1 else 0
  have key : ∀ x, ∃ a, x ∈ C → a ∈ L x ∧ N < 2 * ∑ i ∈ Finset.range N, F x a i := by
    intro x
    by_cases hx : x ∈ C
    swap
    · exact ⟨φ x w₀, fun h ↦ absurd h hx⟩
    obtain ⟨a, b, hab⟩ := h x hx
    have h5 : N ≤ ∑ i ∈ Finset.range N, F x a i + ∑ i ∈ Finset.range N, F x b i := by
      rw [← Finset.sum_add_distrib]
      calc N = ∑ _i ∈ Finset.range N, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
          rcases hab (h4 x hx (u i)) with h6 | h6
          · simp only [F, h6, if_true]
            omega
          · simp only [F, Set.mem_singleton_iff.1 h6, if_true]
            omega
    have hmem : ∀ a, N < 2 * ∑ i ∈ Finset.range N, F x a i → a ∈ L x := by
      intro a ha
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by omega : ∑ i ∈ Finset.range N, F x a i ≠ 0)
      have h6 : φ x (u i) = a := by
        by_contra h6
        simp [F, h6] at hi
      exact h6 ▸ h4 x hx _
    obtain ⟨m, hm⟩ := hN
    rcases Nat.lt_or_ge N (2 * ∑ i ∈ Finset.range N, F x a i) with h6 | h6
    · exact ⟨a, fun _ ↦ ⟨hmem a h6, h6⟩⟩
    · have h7 : N < 2 * ∑ i ∈ Finset.range N, F x b i := by omega
      exact ⟨b, fun _ ↦ ⟨hmem b h7, h7⟩⟩
  choose c hc using key
  refine ⟨c, fun x hx ↦ (hc x hx).1, fun x hx y hy hxy he ↦ ?_⟩
  have h5 := (hc x hx).2
  have h6 := (hc y hy).2
  have h7 : ∑ i ∈ Finset.range N, F y (c y) (i + 1) = ∑ i ∈ Finset.range N, F y (c y) i :=
    sum_range_shift (by simp only [F]; rw [show u N = u 0 by simpa using hu.periodic 0])
  have h8 : ∑ i ∈ Finset.range N, F x (c x) i + ∑ i ∈ Finset.range N, F y (c y) (i + 1) ≤ N := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ _i ∈ Finset.range N, 1 := Finset.sum_le_sum fun i _ ↦ by
          have h9 := h3 hxy (hu.adj i)
          simp only [F, ← he]
          split_ifs with h10 h11
          · exact absurd (h10.trans h11.symm) h9
          all_goals norm_num
      _ = N := by simp
  omega

/-- **At most three colours in all lists.** -/
theorem listSectional_of_three (hC : (G.induce C).Preconnected) {S : Finset (Fin n)}
    (hS : S.card ≤ 3) (h : ∀ x ∈ C, L x ⊆ S) : ListSectional G C L := by
  classical
  intro W H φ h1 h2 h3 h4
  have ⟨w₀⟩ := nonempty_of_not_colorable h2
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  obtain ⟨s, hs⟩ := sectional_of_le_three hC hS H
    (fun x w ↦ S.equivFin ⟨φ x.1 w, h x.1 x.2 (h4 x.1 x.2 w)⟩) h1 (fun h5 ↦ h2 (h5.mono hSn))
    fun _ _ hx _ _ hw he ↦ h3 hx hw (congrArg Subtype.val (S.equivFin.injective he))
  refine .of_section h4 (fun x ↦ if hx : x ∈ C then s ⟨x, hx⟩ else w₀) fun x hx y hy hxy he ↦ ?_
  simp only [hx, hy, dite_true] at he
  exact hs (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy (congrArg S.equivFin (Subtype.ext he))

/-- **Lists at least as large as the degrees.** -/
theorem listSectional_of_degree {S : Finset V} (hS : Conn G S)
    (h : ∀ x ∈ S, (nb G S x).card ≤ (L x).ncard) : ListSectional G (S : Set V) L := by
  classical
  intro W H φ h1 h2 h3 h4
  let L' : V → Finset (Fin n) := fun x ↦ (L x).toFinite.toFinset
  obtain ⟨c, hc1, hc2⟩ := exists_listColoring_of_product (L := L') (N := n) hS
    (fun x hx ↦ (h x hx).trans (Set.ncard_eq_toFinset_card _).le)
    (fun x _ ↦ (Finset.card_le_univ _).trans (Fintype.card_fin n).le) h1 h2
    (f := φ) ⟨fun x hx w ↦ (Set.Finite.mem_toFinset _).2 (h4 x hx w),
      fun x _ y _ hxy w w' hw ↦ h3 hxy hw⟩
  exact ⟨c, fun x hx ↦ (Set.Finite.mem_toFinset _).1 (hc1 x hx), hc2⟩

/-- **Touching families.** -/
theorem listSectional_of_touching (D : Set (Set V))
    (hD : ∀ X ∈ D, ∀ Y ∈ D, Touching.Touch G X Y)
    (h : ∀ f : V → Fin n, (∀ x ∈ C, f x ∈ L x) → ∃ X ∈ D, ∃ a, ∀ x ∈ X, f x = a) :
    ListSectional G C L := by
  intro W H φ _ h2 h3 h4
  choose X hX a ha using fun w ↦ h (fun x ↦ φ x w) fun x hx ↦ h4 x hx w
  refine absurd ⟨Coloring.mk a fun {w w'} hw he ↦ ?_⟩ h2
  obtain ⟨x, hx, y, hy, hxy⟩ := hD _ (hX w) _ (hX w')
  exact h3 hxy hw ((ha w x hx).trans (he.trans (ha w' y hy).symm))

/-! ### Combined statements -/

theorem preconnected_carrier (C : (G.induce Tᶜ).ConnectedComponent) :
    (G.induce (carrier C)).Preconnected := by
  let f : C.toSimpleGraph →g G.induce (carrier C) :=
    ⟨fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩, fun h ↦ h⟩
  refine C.connected_toSimpleGraph.preconnected.map f ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- **List tests.** Let `χ(G) = n + 1` and let `T` be frozen. Suppose that for each proper
`n`-colouring `d` of `G[T]`, with lists `L` of free colours, every component `C` of `G - T` is
bipartite, or has at most two colours in each list, or has at most three colours in all its lists
together, or has at least as many colours in each list as the degree in `C`. Then `G` is
compatible. -/
theorem compatible_of_list_tests [Fintype V] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hT : Frozen G n T)
    (h : ∀ d : V → Fin n, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → d x ≠ d y) →
      ∀ C : (G.induce Tᶜ).ConnectedComponent,
        C.toSimpleGraph.Colorable 2 ∨
        (∀ x ∈ carrier C, ∃ a b, freeColors G T d x ⊆ {a, b}) ∨
        (∃ S : Finset (Fin n), S.card ≤ 3 ∧ ∀ x ∈ carrier C, freeColors G T d x ⊆ S) ∨
        ∀ x ∈ componentFinset C, (nb G (componentFinset C) x).card ≤ (freeColors G T d x).ncard) :
    Compatible G := by
  refine compatible_of_component_lists hG hT fun d hd C ↦ ?_
  rcases h d hd C with h | h | ⟨S, hS, h⟩ | h
  · refine listSectional_of_colorable_two (h.of_hom (⟨fun x ↦ ⟨⟨x.1, ?_⟩, ?_⟩, fun h ↦ h⟩ :
      G.induce (carrier C) →g C.toSimpleGraph))
    · obtain ⟨y, -, hy⟩ := x.2
      exact hy ▸ y.2
    · obtain ⟨y, hy, hyx⟩ := x.2
      have : y = ⟨x.1, hyx ▸ y.2⟩ := Subtype.ext hyx
      exact this ▸ hy
  · exact listSectional_of_two h
  · exact listSectional_of_three (preconnected_carrier C) hS h
  · have he : carrier C = (componentFinset C : Set V) := by
      ext x
      rw [Finset.mem_coe, mem_componentFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · exact fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩
    rw [he]
    exact listSectional_of_degree (conn_componentFinset C) h

/-- **Touching families for lists.** Let `χ(G) = n + 1` and let `T` be frozen. Suppose that for each
proper `n`-colouring `d` of `G[T]` there is a family of pairwise touching sets in `G` such that
every map with values in the lists of free colours outside `T` is constant on a member. Then `G` is
compatible. -/
theorem compatible_of_list_touching (hG : G.chromaticNumber = (n + 1 : ℕ)) (hT : Frozen G n T)
    (h : ∀ d : V → Fin n, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → d x ≠ d y) →
      ∃ D : Set (Set V), (∀ X ∈ D, ∀ Y ∈ D, Touching.Touch G X Y) ∧
        ∀ f : V → Fin n, (∀ x ∈ Tᶜ, f x ∈ freeColors G T d x) → ∃ X ∈ D, ∃ a, ∀ x ∈ X, f x = a) :
    Compatible G := by
  refine compatible_of_lists hG hT fun d hd ↦ ?_
  obtain ⟨D, hD, h⟩ := h d hd
  exact ⟨Tᶜ, listSectional_of_touching D hD h,
    not_listColorable_compl (chromaticNumber_eq_succ_iff.1 hG).2 hd⟩

end HedetniemiCompatible
