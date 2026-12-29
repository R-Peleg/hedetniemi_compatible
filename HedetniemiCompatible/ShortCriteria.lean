/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Obstructions
import HedetniemiCompatible.RandomGraphs
import HedetniemiCompatible.Skeleton
import HedetniemiCompatible.Nonpersistent
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.ZMod.Basic

/-!
# Short criteria

Consequences of the earlier theorems which have short proofs, for all values of `χ(G)`.

* `persistent_of_vertexTransitive`: vertex-transitive graphs with a clique of size `χ(G) - 1`.
* `persistent_of_circularClique`: graphs to which a circular clique `K_{p/q}` with
  `p / q > χ(G) - 1` maps. `chromaticNumber_circularClique`, `persistent_circularClique`: the circular
  cliques themselves.
* `persistent_lineGraph`, `persistent_lineGraph_of_regular`: line graphs of regular graphs, and more
  generally of graphs in which each edge `xy` has an end of maximum degree `Δ` or satisfies
  `deg x + deg y ≤ Δ + 2`. Vizing's theorem is a hypothesis, as it is not in Mathlib.
* `persistentAt_product_iff`, `persistent_product_iff`: the converse of closure under products.
* `persistentAt_sum_iff`: when a disjoint union is persistent.
* `exists_not_persistent_free`, `exists_not_persistent_isIndContained`: which conditions on subgraphs
  cannot be sufficient.

The human-readable proofs are in `docs/theorems.md`, Section 30.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical GraphCity.Exponential GraphCity.Persistence

universe u

/-! ### Vertex-transitive graphs -/

section Transitive

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Let `Q` be a clique of size `χ(G) - 1`. If every vertex is the image of a vertex of `Q` under an
endomorphism of `G`, then `G` is persistent. -/
theorem persistent_of_endomorphisms (hG : G.chromaticNumber = (n + 1 : ℕ)) {Q : Finset V}
    (hQ : G.IsNClique n Q) (h : ∀ x, ∃ φ : G →g G, ∃ q ∈ Q, φ q = x) : Persistent G := by
  classical
  refine persistent_of_forall_mem_clique hG fun x ↦ ?_
  obtain ⟨φ, q, hq, rfl⟩ := h x
  have hinj : Set.InjOn φ Q := fun a ha b hb hab ↦ by
    by_contra hne
    exact (φ.map_adj (hQ.1 ha hb hne)).ne hab
  refine ⟨Q.image φ, ⟨?_, by rw [Finset.card_image_of_injOn hinj, hQ.2]⟩,
    Finset.mem_image_of_mem _ hq⟩
  rw [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact φ.map_adj (hQ.1 ha hb fun h ↦ hab (h ▸ rfl))

/-- **Vertex-transitive graphs** with a clique of size `χ(G) - 1` are persistent. -/
theorem persistent_of_vertexTransitive (hG : G.chromaticNumber = (n + 1 : ℕ))
    (ht : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) {Q : Finset V} (hQ : G.IsNClique n Q) :
    Persistent G := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · have h0 : n = 0 := by simpa using hQ.2.symm
    subst h0
    exact persistent_of_chromaticNumber_le_four (by rw [hG]; norm_num)
  · refine persistent_of_endomorphisms hG hQ fun x ↦ ?_
    obtain ⟨φ, hφ⟩ := ht q x
    exact ⟨φ.toHom, q, hq, hφ⟩

end Transitive

/-! ### Circular cliques -/

section Circular

variable {p q n : ℕ}

/-- The circular clique `K_{p/q}`: residues modulo `p`, adjacent if their circular distance is at
least `q`. -/
def circularClique (p q : ℕ) : SimpleGraph (ZMod p) where
  Adj x y := x ≠ y ∧ ∃ d : ℕ, q ≤ d ∧ d + q ≤ p ∧ y = x + d
  symm := ⟨by
    rintro x y ⟨hne, d, h1, h2, rfl⟩
    refine ⟨hne.symm, p - d, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]
    ring⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem circularClique_adj_add (hq : 0 < q) (x : ZMod p) {d : ℕ} (h1 : q ≤ d) (h2 : d + q ≤ p) :
    (circularClique p q).Adj x (x + d) := by
  refine ⟨fun h ↦ ?_, d, h1, h2, rfl⟩
  have h3 : (d : ZMod p) = 0 := by simpa using h.symm
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)

/-- The vertices `x + q, x + 2q, …, x + (n - 1)q` together with `x + t`, where `nq ≤ t ≤ p`, are
pairwise adjacent. -/
theorem circularClique_adj_of_ne (hq : 0 < q) (x : ZMod p) {t : ℕ} (h1 : n * q ≤ t) (h2 : t ≤ p)
    {i j : Fin n} (hij : i < j) :
    (circularClique p q).Adj (if i.1 = 0 then x + t else x + (i.1 * q : ℕ))
      (if j.1 = 0 then x + t else x + (j.1 * q : ℕ)) := by
  have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
  have hjq : j.1 * q + q ≤ n * q := by
    have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.2)
    rwa [Nat.succ_mul] at this
  rw [if_neg hj]
  split_ifs with hi
  · have h3 : q ≤ j.1 * q := Nat.le_mul_of_pos_left q (by omega)
    have h4 := circularClique_adj_add (p := p) hq (x + (j.1 * q : ℕ) : ZMod p)
      (d := t - j.1 * q) (by omega) (by omega)
    have h6 : j.1 * q ≤ t := by omega
    have h5 : x + (j.1 * q : ℕ) + (t - j.1 * q : ℕ) = x + t := by
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' h6]
    rw [h5] at h4
    exact h4.symm
  · have h3 : i.1 * q + q ≤ j.1 * q := by
      have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hij)
      rwa [Nat.succ_mul] at this
    have h4 := circularClique_adj_add (p := p) hq (x + (i.1 * q : ℕ) : ZMod p)
      (d := j.1 * q - i.1 * q) (by omega) (by omega)
    have h5 : i.1 * q ≤ j.1 * q := by omega
    rwa [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' h5] at h4

/-- `K_{p/q}` is not `n`-colourable if `n < p / q`. -/
theorem not_colorable_circularClique (hq : 0 < q) (h2 : 2 * q ≤ p) (h : n * q < p) :
    ¬ (circularClique p q).Colorable n := by
  rintro ⟨c⟩
  have : NeZero p := ⟨by omega⟩
  -- consecutive residues have the same colour
  have h1 : ∀ x, c (x + (p - 1 : ℕ)) = c x := by
    intro x
    let F : ℕ → Fin n → Fin n := fun t i ↦ c (if i.1 = 0 then x + t else x + (i.1 * q : ℕ))
    have hF : ∀ t, n * q ≤ t → t ≤ p → Function.Injective (F t) := by
      intro t h1 h2 i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (c.valid (circularClique_adj_of_ne hq x h1 h2 h))
      · exact h
      · exact absurd hij.symm (c.valid (circularClique_adj_of_ne hq x h1 h2 h))
    have hn : 0 < n := Fin.pos (c x)
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective (hF (p - 1) (by omega) (by omega)) (c x)
    have h0 : F p ⟨0, hn⟩ = c x := by simp [F]
    by_cases hi0 : i.1 = 0
    · simpa [F, hi0] using hi
    · have h3 : F p i = c x := by
        rw [← hi]
        simp [F, hi0]
      exact absurd (congrArg Fin.val (hF p h.le le_rfl (h3.trans h0.symm))) hi0
  have h3 : ∀ x, c (x - 1) = c x := by
    intro x
    have h4 := h1 x
    rwa [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one,
      ← sub_eq_add_neg] at h4
  have h4 : ∀ k : ℕ, c (k : ZMod p) = c 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← h3 ((k + 1 : ℕ) : ZMod p)]
      push_cast
      rw [add_sub_cancel_right]
  have h5 := circularClique_adj_add hq (0 : ZMod p) le_rfl (by omega : q + q ≤ p)
  rw [zero_add] at h5
  exact c.valid h5 (h4 q).symm

/-- `K_{p/q}` is persistent at each `n < p / q`: every vertex is in an `n`-clique. -/
theorem colorable_of_product_circularClique {W : Type*} {H : SimpleGraph W} (hq : 0 < q)
    (h2 : 2 * q ≤ p) (h : n * q < p) (hH : (product (circularClique p q) H).Colorable n) :
    H.Colorable n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c⟩ := hH
    exact ⟨Coloring.mk (fun w ↦ c (0, w)) fun {w} _ ↦ (c (0, w)).elim0⟩
  have hall : ∀ x, x ∈ cliqueVertices (circularClique p q) n := by
    intro x
    let F : Fin n → ZMod p := fun i ↦ if i.1 = 0 then x + p else x + (i.1 * q : ℕ)
    have hadj : ∀ i j, i ≠ j → (circularClique p q).Adj (F i) (F j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact circularClique_adj_of_ne hq x h.le le_rfl h1
      · exact (circularClique_adj_of_ne hq x h.le le_rfl h1).symm
    have hinj : Function.Injective F := fun i j hij ↦ by
      by_contra hne
      exact (hadj i j hne).ne hij
    refine ⟨Finset.univ.image F, ⟨?_, ?_⟩, Finset.mem_image.2 ⟨⟨0, hn⟩, by simp, by simp [F]⟩⟩
    · intro a ha b hb hab
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact hadj i j fun h ↦ hab (h ▸ rfl)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact colorable_of_product_colorable (not_colorable_circularClique hq h2 h)
    (T := Set.univ) (fun x _ ↦ hall x)
    (fun C ↦ by
      induction C using ConnectedComponent.ind with | _ x
      exact absurd (Set.mem_univ x.1) x.2) hH

/-- **Circular cliques.** If `χ(G) = n + 1` and some circular clique `K_{p/q}` with `p / q > n` maps
to `G`, then `G` is persistent. For `q = 1` this is the case of a clique of size `χ(G)`. -/
theorem persistent_of_circularClique {V : Type u} {G : SimpleGraph V}
    (hG : G.chromaticNumber = (n + 1 : ℕ)) (hq : 0 < q) (h2 : 2 * q ≤ p) (h : n * q < p)
    (f : circularClique p q →g G) : Persistent G :=
  (persistent_iff_colorable hG).2 fun _ _ _ hH ↦
    colorable_of_product_circularClique hq h2 h (hH.of_hom (Categorical.map f Hom.id))

theorem chromaticNumber_circularClique (hq : 0 < q) (h2 : 2 * q ≤ p) (h : n * q < p)
    (h' : p ≤ (n + 1) * q) : (circularClique p q).chromaticNumber = (n + 1 : ℕ) := by
  have : NeZero p := ⟨by omega⟩
  refine chromaticNumber_eq_succ_iff.2 ⟨⟨Coloring.mk
    (fun x ↦ ⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).2 ((ZMod.val_lt x).trans_le h')⟩) ?_⟩,
    not_colorable_circularClique hq h2 h⟩
  rintro x y ⟨-, d, h3, h4, rfl⟩ he
  have he : x.val / q = (x + d).val / q := congrArg Fin.val he
  have hx := ZMod.val_lt x
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod] at he
  have h5 := Nat.div_add_mod x.val q
  have h6 := Nat.mod_lt x.val hq
  rcases Nat.lt_or_ge (x.val + d) p with h7 | h7
  · rw [Nat.mod_eq_of_lt h7] at he
    have h8 := Nat.div_add_mod (x.val + d) q
    have h9 := Nat.mod_lt (x.val + d) hq
    rw [← he] at h8
    omega
  · rw [Nat.mod_eq_sub_mod h7, Nat.mod_eq_of_lt (by omega)] at he
    have h8 := Nat.div_add_mod (x.val + d - p) q
    have h9 := Nat.mod_lt (x.val + d - p) hq
    rw [← he] at h8
    omega

/-- All circular cliques are persistent. -/
theorem persistent_circularClique (hq : 0 < q) (h2 : 2 * q ≤ p) :
    Persistent (circularClique p q) := by
  obtain ⟨n, h, h'⟩ : ∃ n, n * q < p ∧ p ≤ (n + 1) * q := by
    refine ⟨(p - 1) / q, ?_, ?_⟩
    · have := Nat.div_mul_le_self (p - 1) q
      omega
    · have := Nat.lt_div_mul_add (a := p - 1) hq
      rw [Nat.succ_mul]
      omega
  exact persistent_of_circularClique (chromaticNumber_circularClique hq h2 h h') hq h2 h Hom.id

end Circular

/-! ### Line graphs -/

section Line

variable {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {Δ : ℕ}

/-- The edges at a vertex, as vertices of the line graph. -/
def star (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) : Finset H.edgeSet :=
  Finset.univ.filter fun e ↦ x ∈ e.1

theorem isNClique_star (x : V) : H.lineGraph.IsNClique (H.degree x) (star H x) := by
  refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
  · simp only [star, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact lineGraph_adj_iff_exists.2 ⟨hab, x, ha, hb⟩
  · rw [← card_incidenceFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext e
    simp only [star, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop,
      mem_incidenceFinset, incidenceSet, Set.mem_sep_iff]
    constructor
    · rintro ⟨e', h1, h2, rfl⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨e, h2, h1, rfl⟩

/-- The degree of `xy` in the line graph is at most `deg x + deg y - 2`. -/
theorem degree_lineGraph_add_two_le [DecidableRel H.lineGraph.Adj] {x y : V} (h : H.Adj x y) :
    H.lineGraph.degree ⟨s(x, y), h⟩ + 2 ≤ H.degree x + H.degree y := by
  let e : H.edgeSet := ⟨s(x, y), h⟩
  have hx : e ∈ star H x := by simp [star, e]
  have hy : e ∈ star H y := by simp [star, e]
  have h1 : H.lineGraph.neighborFinset e ⊆ (star H x).erase e ∪ (star H y).erase e := by
    intro f hf
    rw [mem_neighborFinset, lineGraph_adj_iff_exists] at hf
    obtain ⟨hne, v, hv, hvf⟩ := hf
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne.symm, by simpa [star] using hvf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne.symm, by simpa [star] using hvf⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy,
    (isNClique_star x).2, (isNClique_star y).2] at h2
  have h3 := Finset.card_pos.2 ⟨e, hx⟩
  have h4 := Finset.card_pos.2 ⟨e, hy⟩
  rw [(isNClique_star x).2] at h3
  rw [(isNClique_star y).2] at h4
  change H.lineGraph.degree e + 2 ≤ _
  omega

/-- **Line graphs.** Let `H` have a vertex of degree `Δ`, and let the edges of `H` be colourable with
`Δ + 1` colours (by Vizing's theorem this holds if `Δ` is the maximum degree). Suppose that each edge
`xy` has an end of degree `Δ`, or satisfies `deg x + deg y ≤ Δ + 2`. Then the line graph of `H` is
persistent. -/
theorem persistent_lineGraph (hV : H.lineGraph.Colorable (Δ + 1)) {z : V} (hz : H.degree z = Δ)
    (h : ∀ x y, H.Adj x y → H.degree x = Δ ∨ H.degree y = Δ ∨ H.degree x + H.degree y ≤ Δ + 2) :
    Persistent H.lineGraph := by
  classical
  by_cases hc : H.lineGraph.Colorable Δ
  · refine persistent_of_isClique (isNClique_star z).1 ?_
    rw [(isNClique_star z).2, hz]
    exact hc.chromaticNumber_le
  · refine persistent_of_degree (n := Δ) (chromaticNumber_eq_succ_iff.2 ⟨hV, hc⟩) ?_
    rintro ⟨e, he⟩ hd
    induction e using Sym2.ind with | _ x y
    have h1 : H.lineGraph.degree ⟨s(x, y), he⟩ + 2 ≤ H.degree x + H.degree y :=
      degree_lineGraph_add_two_le he
    rcases h x y he with hx | hx | hx
    · exact ⟨star H x, hx ▸ isNClique_star x, by simp [star]⟩
    · exact ⟨star H y, hx ▸ isNClique_star y, by simp [star]⟩
    · omega

/-- The line graph of a regular graph is persistent (given Vizing's theorem for this graph). -/
theorem persistent_lineGraph_of_regular [Nonempty V] (h : H.IsRegularOfDegree Δ)
    (hV : H.lineGraph.Colorable (Δ + 1)) : Persistent H.lineGraph :=
  persistent_lineGraph hV (h (Classical.arbitrary V)) fun x _ _ ↦ .inl (h x)

end Line

/-! ### Products and disjoint unions -/

section Operations

variable {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'} {n q : ℕ}

/-- A product is persistent at `q` iff both factors are. -/
theorem persistentAt_product_iff [Finite V'] :
    Persistence.Persistent (product G G') q ↔
      Persistence.Persistent G q ∧ Persistence.Persistent G' q := by
  refine ⟨fun h ↦ ⟨h.of_hom (fst _ _), h.of_hom (snd _ _)⟩, fun ⟨h, h'⟩ W _ H hH ↦ ?_⟩
  exact h' W H (h (V' × W) _ (hH.of_hom (assoc G G' H).symm.toHom))

/-- Let `χ(G) = χ(G') = n + 1`. The product is persistent with chromatic number `n + 1` iff `G` and
`G'` are both persistent. -/
theorem persistent_product_iff [Finite V'] (hG : G.chromaticNumber = (n + 1 : ℕ))
    (hG' : G'.chromaticNumber = (n + 1 : ℕ)) :
    (product G G').chromaticNumber = (n + 1 : ℕ) ∧ Persistent (product G G') ↔
      Persistent G ∧ Persistent G' := by
  rw [persistent_iff_persistentAt hG, persistent_iff_persistentAt hG', ← persistentAt_product_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact (persistent_iff_persistentAt h1).1 h2
  · intro h
    have h1 : (product G G').chromaticNumber = (n + 1 : ℕ) := chromaticNumber_eq_succ_iff.2
      ⟨(chromaticNumber_eq_succ_iff.1 hG).1.of_hom (fst _ _), h.not_colorable⟩
    exact ⟨h1, (persistent_iff_persistentAt h1).2 h⟩

/-- A disjoint union is persistent at `q` iff the product of the two graphs of `q`-colourings is
`q`-colourable. -/
theorem persistentAt_sum_iff [Finite V] [Finite V'] (hG : ¬ G.Colorable q)
    (hG' : ¬ G'.Colorable q) : Persistence.Persistent (G ⊕g G') q ↔
      (product (colorGraph q G) (colorGraph q G')).Colorable q := by
  constructor
  · intro h
    refine h _ _ ?_
    obtain ⟨a⟩ := product_colorGraph_colorable q G
    obtain ⟨b⟩ := product_colorGraph_colorable q G'
    refine ⟨Coloring.mk (fun x ↦ x.1.elim (fun v ↦ a (v, x.2.1)) (fun v ↦ b (v, x.2.2))) ?_⟩
    rintro ⟨v | v, x⟩ ⟨w | w, y⟩ ⟨h1, h2⟩
    · exact a.valid ⟨by simpa using h1, h2.1⟩
    · simp at h1
    · simp at h1
    · exact b.valid ⟨by simpa using h1, h2.2⟩
  · intro h W _ H hH
    obtain ⟨ψ⟩ := (product_colorable_iff hG).1
      (hH.of_hom (Categorical.map (Embedding.sumInl (H := G')).toHom Hom.id))
    obtain ⟨ψ'⟩ := (product_colorable_iff hG').1
      (hH.of_hom (Categorical.map (Embedding.sumInr (G := G)).toHom Hom.id))
    exact h.of_hom (lift ψ ψ')

end Operations

/-! ### Conditions on subgraphs -/

/-- **Excluding a subgraph.** Let `F` contain a cycle. For every `n ≥ 5` there is a nonpersistent
graph with chromatic number `n` which does not contain `F`. -/
theorem exists_not_persistent_free {U : Type*} {F : SimpleGraph U} (hF : ¬ F.IsAcyclic) {n : ℕ}
    (hn : 5 ≤ n) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ Persistent G ∧
      G.chromaticNumber = n ∧ F.Free G := by
  simp only [IsAcyclic, not_forall, not_not] at hF
  obtain ⟨x, p, hp⟩ := hF
  obtain ⟨V, hV, G, h1, h2, h3⟩ := exists_not_persistent_large_girth hn p.length
  refine ⟨V, hV, G, h1, h2, fun ⟨f⟩ ↦ ?_⟩
  have h4 := h3 _ (p.map f.toHom) (hp.map f.injective)
  rw [Walk.length_map] at h4
  exact lt_irrefl _ h4

/-- **Requiring a subgraph.** For all large `n` and every finite `n`-colourable graph `F` there is a
nonpersistent graph with chromatic number `n + 1` which contains `F` as an induced subgraph. -/
theorem exists_not_persistent_isIndContained : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {U : Type u} [Finite U]
    (F : SimpleGraph U), F.Colorable n → ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
      ¬ Persistent G ∧ G.chromaticNumber = (n + 1 : ℕ) ∧ F.IsIndContained G := by
  classical
  obtain ⟨n₀, h⟩ := exists_critical_not_persistent_clique.{u}
  refine ⟨n₀, fun n hn U _ F ⟨c⟩ ↦ ?_⟩
  obtain ⟨V, _, A, -, hA, hA', ⟨Q, hQ⟩, -⟩ := h n hn
  let e : Fin n ≃ Q := (Fintype.equivFinOfCardEq (by simpa using hQ.2)).symm
  let f : F →g A := ⟨fun x ↦ (e (c x)).1, fun {x y} hxy ↦
    hQ.1 (e (c x)).2 (e (c y)).2 fun he ↦ c.valid hxy (e.injective (Subtype.ext he))⟩
  let g : A ⊕g F →g A := ⟨Sum.elim id f, by
    rintro (x | x) (y | y) hxy
    · simpa using hxy
    · simp at hxy
    · simp at hxy
    · exact f.map_adj (by simpa using hxy)⟩
  let i : A →g A ⊕g F := (Embedding.sumInl (H := F)).toHom
  refine ⟨V ⊕ U, inferInstance, A ⊕g F, fun hc ↦ hA' ((persistent_congr i g).2 hc), ?_,
    ⟨Embedding.sumInr⟩⟩
  rw [← hA]
  exact le_antisymm (chromaticNumber_mono_of_hom g) (chromaticNumber_mono_of_hom i)

end HedetniemiCompatible
