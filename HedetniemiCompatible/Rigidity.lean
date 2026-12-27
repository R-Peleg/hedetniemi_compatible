/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Sufficient

/-!
# Frozen vertices: rigidity beyond cliques

Fix `n`. A set `T` of vertices of `G` is *frozen* if, in every proper `n`-colouring `φ` of a product
`G × H` with `H` connected and not `n`-colourable, `φ (x, w)` does not depend on `w` for `x ∈ T`.

* `frozen_cliqueVertices`: vertices of `n`-cliques are frozen (Burr–Erdős–Lovász,
  Duffus–Sands–Woodrow).
* `frozen_hubVertices`: let `u` be an odd closed walk and `Q` a clique of size `n - 3` completely
  joined to `u`. Then `Q` is frozen. For `u` a triangle this is part of the previous statement. For
  longer odd cycles the vertices of `Q` need not lie in any `n`-clique.
* `Frozen.insert`: a vertex which sees `n - 1` colours of `T` in every `n`-colouring of `G[T]` can
  be added to `T`.

The proof of `frozen_hubVertices` combines safe colours with the winding numbers of
`ElZaharSauer.lean`. The human-readable proof is in `docs/theorems.md`.
-/

namespace HedetniemiCompatible

open SimpleGraph GraphCity GraphCity.Categorical Finset

universe u

section hub

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ} {φ : V → W → Fin n}
  {Q : Finset V} {u : ℕ → V}

/-- In `ℤ/3`, steps avoiding the value `z` are differences of a potential. -/
theorem step_eq_sub : ∀ {z x y : ZMod 3}, x ≠ z → y ≠ z → ElZaharSauer.step x y =
    ElZaharSauer.step (z + 1) y - ElZaharSauer.step (z + 1) x := by decide

/-- A closed walk whose colours avoid some value has winding number zero. -/
theorem wind_eq_zero_of_avoid {V W : Type*} {ψ : V → W → ZMod 3} {u : ℕ → V}
    (hu : ∀ i, u (i + m) = u i) {w : W} {z : ZMod 3} (h : ∀ i, ψ (u i) w ≠ z) :
    ElZaharSauer.wind ψ m u w = 0 := by
  let F : ℕ → ℤ := fun i ↦ ElZaharSauer.step (z + 1) (ψ (u i) w)
  have h0 : F m = F 0 := by
    simpa [F] using congrArg (fun v ↦ ElZaharSauer.step (z + 1) (ψ v w)) (hu 0)
  have h1 : F (m + 1) = F 1 := by
    simpa [F, Nat.add_comm] using congrArg (fun v ↦ ElZaharSauer.step (z + 1) (ψ v w)) (hu 1)
  have e1 := sum_range_shift (n := m) (F := F) h0
  have e2 := sum_range_shift (n := m) (F := fun i ↦ F (i + 1)) (by simpa using h1)
  simp only [ElZaharSauer.wind]
  rw [Finset.sum_congr rfl fun i _ ↦ step_eq_sub (h i) (h (i + 2)), Finset.sum_sub_distrib,
    sub_eq_zero]
  exact e2.trans e1

/-- The colour `c` is seen at `w` by every vertex of the wheel with rim `u` and hub `Q`, and it is
used on the wheel. -/
def WheelSafe (G : SimpleGraph V) (φ : V → W → Fin n) (Q : Finset V) (u : ℕ → V) (w : W)
    (c : Fin n) : Prop :=
  (∃ i, φ (u i) w = c ∨ ∃ q ∈ Q, φ q w = c) ∧ (∀ i, ∃ y, G.Adj (u i) y ∧ φ y w = c) ∧
    ∀ q ∈ Q, ∃ y, G.Adj q y ∧ φ y w = c

theorem WheelSafe.rim_ne (hφ : IsProper G H φ) {w w' : W} {c : Fin n}
    (h : WheelSafe G φ Q u w c) (hw : H.Adj w w') (i : ℕ) : φ (u i) w' ≠ c := by
  obtain ⟨y, hy, rfl⟩ := h.2.1 i
  exact hφ hy hw.symm

theorem WheelSafe.hub_ne (hφ : IsProper G H φ) {w w' : W} {c : Fin n}
    (h : WheelSafe G φ Q u w c) (hw : H.Adj w w') {q : V} (hq : q ∈ Q) : φ q w' ≠ c := by
  obtain ⟨y, hy, rfl⟩ := h.2.2 q hq
  exact hφ hy hw.symm

/-- Without a safe colour the hub is rainbow. -/
theorem injOn_of_not_safe (hQ : G.IsClique Q)
    (hadj : ∀ i, ∀ q ∈ Q, G.Adj (u i) q) {w : W} (h : ¬ ∃ c, WheelSafe G φ Q u w c) :
    Set.InjOn (φ · w) Q := by
  intro q hq r hr hqr
  by_contra hne
  refine h ⟨φ q w, ⟨0, Or.inr ⟨q, hq, rfl⟩⟩, fun i ↦ ⟨q, hadj i q hq, rfl⟩, fun s hs ↦ ?_⟩
  by_cases hsq : s = q
  · exact ⟨r, hQ hs hr (hsq ▸ hne), hqr.symm⟩
  · exact ⟨q, hQ hs hq hsq, rfl⟩

/-- Without a safe colour the rim avoids the colours of the hub. -/
theorem rim_notMem_of_not_safe (hadj : ∀ i, ∀ q ∈ Q, G.Adj (u i) q) {w : W}
    (h : ¬ ∃ c, WheelSafe G φ Q u w c) (i : ℕ)
    {q : V} (hq : q ∈ Q) : φ (u i) w ≠ φ q w := by
  intro he
  exact h ⟨φ q w, ⟨0, Or.inr ⟨q, hq, rfl⟩⟩, fun j ↦ ⟨q, hadj j q hq, rfl⟩,
    fun s hs ↦ ⟨u i, (hadj i s hs).symm, he⟩⟩

/-- Without a safe colour the rim is not monochromatic. -/
theorem not_const_of_not_safe (hu : IsPeriodicWalk G m u)
    (hadj : ∀ i, ∀ q ∈ Q, G.Adj (u i) q) {w : W} (h : ¬ ∃ c, WheelSafe G φ Q u w c) :
    ¬ ∀ i, φ (u i) w = φ (u 0) w := by
  intro hc
  exact h ⟨φ (u 0) w, ⟨0, Or.inl rfl⟩, fun i ↦ ⟨u (i + 1), hu.adj i, hc _⟩,
    fun q hq ↦ ⟨u 0, (hadj 0 q hq).symm, rfl⟩⟩

/-- On an odd closed walk, co-proper maps with at most two colours in total are constant. -/
theorem const_of_two_colors (hu : IsPeriodicWalk G m u) (hm : Odd m) (hφ : IsProper G H φ)
    {w w' : W} (hw : H.Adj w w') {S : Finset (Fin n)} (hS : S.card ≤ 2)
    (h : ∀ i, φ (u i) w ∈ S) (h' : ∀ i, φ (u i) w' ∈ S) (i : ℕ) : φ (u i) w = φ (u 0) w := by
  classical
  have h2 : ∀ i, φ (u (i + 2)) w = φ (u i) w := by
    intro i
    by_contra hne
    have h1 := hφ (hu.adj i) hw
    have h3 := hφ (hu.adj (i + 1)).symm hw
    have : ({φ (u (i + 2)) w, φ (u i) w, φ (u (i + 1)) w'} : Finset (Fin n)).card ≤ S.card :=
      Finset.card_le_card (by simp [Finset.insert_subset_iff, h, h'])
    rw [Finset.card_eq_three.2 ⟨_, _, _, hne, h3, h1, rfl⟩] at this
    omega
  have heven : ∀ k i, φ (u (i + 2 * k)) w = φ (u i) w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [Nat.mul_succ, ← Nat.add_assoc, h2, ih]
  obtain ⟨l, rfl⟩ := hm
  have hper : ∀ i, φ (u (i + (2 * l + 1))) w = φ (u i) w := fun i ↦ by rw [hu.periodic]
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · simpa using heven k 0
  · rw [← hper, show 2 * k + 1 + (2 * l + 1) = 0 + 2 * (k + l + 1) by ring]
    exact heven _ 0

/-- Between layers without a safe colour, the hub keeps its colours. -/
theorem hub_eq_of_adj (hφ : IsProper G H φ) (hu : IsPeriodicWalk G m u) (hm : Odd m)
    (hQ : G.IsClique Q) (hcard : Q.card + 3 = n) (hadj : ∀ i, ∀ q ∈ Q, G.Adj (u i) q)
    {w w' : W} (hw : H.Adj w w') (h : ¬ ∃ c, WheelSafe G φ Q u w c)
    (h' : ¬ ∃ c, WheelSafe G φ Q u w' c) {q : V} (hq : q ∈ Q) : φ q w = φ q w' := by
  classical
  let P := Q.image (φ · w)
  let P' := Q.image (φ · w')
  have hP : P.card = Q.card := Finset.card_image_of_injOn (injOn_of_not_safe hQ hadj h)
  have hP' : P'.card = Q.card := Finset.card_image_of_injOn (injOn_of_not_safe hQ hadj h')
  have hPP : P = P' := by
    by_contra hne
    have hlt : P.card < (P ∪ P').card := by
      refine Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub ↦ hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans hsub)
        (by rw [hP, hP'])).symm
    refine not_const_of_not_safe hu hadj h
      (const_of_two_colors hu hm hφ hw (S := (P ∪ P')ᶜ) ?_ ?_ ?_)
    · rw [Finset.card_compl, Fintype.card_fin]
      omega
    · intro i
      simp only [P, P', Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_exists,
        not_and]
      exact ⟨fun r hr ↦ (rim_notMem_of_not_safe hadj h i hr).symm,
        fun r hr ↦ (hφ (hadj i r hr) hw).symm⟩
    · intro i
      simp only [P, P', Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_exists,
        not_and]
      exact ⟨fun r hr ↦ (hφ (hadj i r hr) hw.symm).symm,
        fun r hr ↦ (rim_notMem_of_not_safe hadj h' i hr).symm⟩
  have hmem : φ q w ∈ P' := hPP ▸ Finset.mem_image_of_mem _ hq
  obtain ⟨r, hr, hr'⟩ := Finset.mem_image.1 hmem
  by_cases hrq : r = q
  · rw [← hr', hrq]
  · exact absurd hr' (hφ (hQ hr hq hrq) hw.symm)

/-- **Odd wheel rigidity.** Let `u` be a closed walk of odd length in `G` and let `Q` be a clique of
size `n - 3` completely joined to `u`. In every proper `n`-colouring of `G × H`, with `H` connected
and not `n`-colourable, the colours on `Q` do not depend on the second coordinate. -/
theorem hub_eq (hφ : IsProper G H φ) (hH : H.Preconnected) (hHn : ¬ H.Colorable n)
    (hu : IsPeriodicWalk G m u) (hm : Odd m) (hQ : G.IsClique Q) (hcard : Q.card + 3 = n)
    (hadj : ∀ i, ∀ q ∈ Q, G.Adj (u i) q) {q : V} (hq : q ∈ Q) (w w' : W) :
    φ q w = φ q w' := by
  classical
  let unsafeAt : W → Prop := fun w ↦ ¬ ∃ c, WheelSafe G φ Q u w c
  -- identify the three colours outside a palette `P` of size `n - 3` with `ℤ/3`
  have hE : ∀ P : Finset (Fin n), ∃ e : Fin n → ZMod 3, P.card = Q.card →
      ∀ a ∉ P, ∀ b ∉ P, e a = e b → a = b := by
    intro P
    by_cases hP : P.card = Q.card
    · have hc : Fintype.card (Pᶜ : Finset (Fin n)) ≤ Fintype.card (ZMod 3) := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ZMod.card]
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
      refine ⟨fun a ↦ if ha : a ∈ Pᶜ then e ⟨a, ha⟩ else 0, fun _ a ha b hb hab ↦ ?_⟩
      have ha' := Finset.mem_compl.2 ha
      have hb' := Finset.mem_compl.2 hb
      simp only [ha', hb', dite_true] at hab
      exact congrArg Subtype.val (e.injective hab)
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hP⟩
  choose e he using hE
  let P : W → Finset (Fin n) := fun w ↦ Q.image (φ · w)
  have hPcard : ∀ {w}, unsafeAt w → (P w).card = Q.card := fun h ↦
    Finset.card_image_of_injOn (injOn_of_not_safe hQ hadj h)
  have hPrim : ∀ {w}, unsafeAt w → ∀ i, φ (u i) w ∉ P w := by
    intro w h i hmem
    obtain ⟨r, hr, hr'⟩ := Finset.mem_image.1 hmem
    exact rim_notMem_of_not_safe hadj h i hr hr'.symm
  have hPadj : ∀ {w w'}, H.Adj w w' → unsafeAt w → unsafeAt w' → P w = P w' := by
    intro w w' hw h h'
    exact Finset.image_congr fun r hr ↦ hub_eq_of_adj hφ hu hm hQ hcard hadj hw h h' hr
  -- the rim as a graph, and the colouring of rim × (unsafe layers) in three colours
  let R := G.induce (Set.range u)
  let u' : ℕ → Set.range u := fun i ↦ ⟨u i, i, rfl⟩
  have hu' : IsPeriodicWalk R m u' :=
    ⟨fun i ↦ hu.adj i, fun i ↦ Subtype.ext (hu.periodic i)⟩
  let ψ : Set.range u → {w // unsafeAt w} → ZMod 3 := fun v w ↦ e (P w) (φ v w)
  have hψ' : ∀ {x y : Set.range u} {w w' : {w // unsafeAt w}}, H.Adj w.1 w'.1 → R.Adj x y →
      ψ x w ≠ ψ y w' := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ w w' hw hxy hE
    have hPP := hPadj hw w.2 w'.2
    simp only [ψ, ← hPP] at hE
    exact hφ hxy hw (he _ (hPcard w.2) _ (hPrim w.2 i) _ (hPP ▸ hPrim w'.2 j) hE)
  have hψ : IsProper R (H.induce {w | unsafeAt w}) ψ := fun _ _ hx _ _ hw ↦ hψ' hw hx
  -- "good" layers: safe, or with even winding number
  let good : W → Prop := fun w ↦ ∀ h : unsafeAt w, Even (ElZaharSauer.wind ψ m u' ⟨w, h⟩)
  have hgood : ∀ {w w'}, H.Adj w w' → good w → good w' := by
    intro w w' hw hg h'
    by_cases h : unsafeAt w
    · have := ElZaharSauer.wind_eq_of_adj hψ hu' (w := ⟨w, h⟩) (w' := ⟨w', h'⟩) hw
      rw [← this]
      exact hg h
    · obtain ⟨c, hc⟩ := not_not.1 h
      have hcP : c ∉ P w' := by
        intro hmem
        obtain ⟨r, hr, hr'⟩ := Finset.mem_image.1 hmem
        exact hc.hub_ne hφ hw hr hr'
      rw [wind_eq_zero_of_avoid (z := e (P w') c) hu'.periodic fun i hi ↦
        hc.rim_ne hφ hw i (he _ (hPcard h') _ (hPrim h' i) _ hcP hi)]
      exact Even.zero
  -- one good layer makes `H` `n`-colourable
  have hnone : ∀ w, ¬ good w := by
    intro w₀ h₀
    have hall : ∀ w, good w := by
      intro w
      obtain ⟨p⟩ := hH w₀ w
      induction p with
      | nil => exact h₀
      | cons h _ ih => exact ih (hgood h h₀)
    obtain ⟨s, hs⟩ := ElZaharSauer.exists_section_of_even hψ hu' hm fun w ↦ hall w.1 w.2
    let c : W → Fin n := fun w ↦
      if h : ∃ c, WheelSafe G φ Q u w c then h.choose else φ (s ⟨w, h⟩) w
    -- a safe colour differs from the colour chosen at a neighbour
    have key : ∀ {w w'}, H.Adj w w' → (∃ c, WheelSafe G φ Q u w c) → c w ≠ c w' := by
      intro w w' hw h hcc
      have hsafe := h.choose_spec
      have hcw : c w = h.choose := by simp only [c, h, dite_true]
      rw [hcw] at hcc
      by_cases h' : ∃ c, WheelSafe G φ Q u w' c
      · have hcw' : c w' = h'.choose := by simp only [c, h', dite_true]
        obtain ⟨i, hi | ⟨r, hr, hr'⟩⟩ := h'.choose_spec.1
        · exact hsafe.rim_ne hφ hw i (hi.trans (hcw'.symm.trans hcc.symm))
        · exact hsafe.hub_ne hφ hw hr (hr'.trans (hcw'.symm.trans hcc.symm))
      · have hcw' : c w' = φ (s ⟨w', h'⟩) w' := by simp only [c, h', dite_false]
        obtain ⟨i, hi⟩ := (s ⟨w', h'⟩).2
        exact hsafe.rim_ne hφ hw i (by rw [hi, ← hcw', ← hcc])
    refine hHn ⟨Coloring.mk c fun {w w'} hw ↦ ?_⟩
    by_cases h : ∃ c, WheelSafe G φ Q u w c
    · exact key hw h
    by_cases h' : ∃ c, WheelSafe G φ Q u w' c
    · exact (key hw.symm h').symm
    have hcw : c w = φ (s ⟨w, h⟩) w := by simp only [c, h, dite_false]
    have hcw' : c w' = φ (s ⟨w', h'⟩) w' := by simp only [c, h', dite_false]
    rw [hcw, hcw']
    intro hE
    have hE' := hs (w := ⟨w, h⟩) (w' := ⟨w', h'⟩) hw
    simp only [ψ, hPadj hw h h'] at hE'
    exact hE' (congrArg _ hE)
  have hunsafe : ∀ w, unsafeAt w := fun w h ↦ hnone w fun h' ↦ absurd h h'
  obtain ⟨p⟩ := hH w w'
  induction p with
  | nil => rfl
  | cons h _ ih =>
    exact (hub_eq_of_adj hφ hu hm hQ hcard hadj h (hunsafe _) (hunsafe _) hq).trans ih

end hub

section frozen

variable {V : Type u} {G : SimpleGraph V} {n : ℕ} {S T : Set V}

/-- `T` is frozen: in proper `n`-colourings of `G × H`, with `H` connected and not `n`-colourable,
the colours over `T` do not depend on the second coordinate. -/
def Frozen (G : SimpleGraph V) (n : ℕ) (T : Set V) : Prop :=
  ∀ ⦃W : Type u⦄ (H : SimpleGraph W) (φ : V → W → Fin n), H.Preconnected → ¬ H.Colorable n →
    IsProper G H φ → ∀ x ∈ T, ∀ w w', φ x w = φ x w'

theorem frozen_empty : Frozen G n ∅ := fun _ _ _ _ _ _ _ hx ↦ absurd hx (Set.notMem_empty _)

theorem Frozen.mono (h : Frozen G n T) (hST : S ⊆ T) : Frozen G n S :=
  fun _ H φ h1 h2 h3 x hx ↦ h H φ h1 h2 h3 x (hST hx)

theorem Frozen.union (hS : Frozen G n S) (hT : Frozen G n T) : Frozen G n (S ∪ T) :=
  fun _ H φ h1 h2 h3 x hx ↦ hx.elim (hS H φ h1 h2 h3 x) (hT H φ h1 h2 h3 x)

/-- Vertices of `n`-cliques are frozen. -/
theorem frozen_cliqueVertices : Frozen G n (cliqueVertices G n) := by
  rintro W H φ h1 h2 h3 x ⟨Q, hQ, hx⟩
  exact CliqueRigidity.eq_of_mem_clique h3 h1 h2 hQ hx

/-- The hubs of odd wheels: vertices of `(n - 3)`-cliques which are completely joined to a
non-bipartite subgraph. -/
def hubVertices (G : SimpleGraph V) (n : ℕ) : Set V :=
  {x | ∃ (Q : Finset V) (R : Set V), G.IsClique Q ∧ Q.card + 3 = n ∧ x ∈ Q ∧
    (∀ r ∈ R, ∀ q ∈ Q, G.Adj r q) ∧ ¬ (G.induce R).Colorable 2}

/-- Hubs of odd wheels are frozen. -/
theorem frozen_hubVertices : Frozen G n (hubVertices G n) := by
  rintro W H φ h1 h2 h3 x ⟨Q, R, hQ, hcard, hx, hR, hR2⟩
  obtain ⟨m, u, hm, hu⟩ := not_colorable_two_iff.1 hR2
  exact hub_eq h3 h1 h2 (hu.map (Embedding.induce R).toHom) hm hQ hcard
    (fun i ↦ hR _ (u i).2) hx

/-- A vertex which sees at least `n - 1` colours of `T` in every proper `n`-colouring of `G[T]` is
frozen along with `T`. -/
theorem Frozen.insert (hT : Frozen G n T) {x : V}
    (hx : ∀ c : (G.induce T).Coloring (Fin n), ∃ S : Finset (Fin n), n ≤ S.card + 1 ∧
      ∀ a ∈ S, ∃ t : T, G.Adj x t ∧ c t = a) : Frozen G n (Insert.insert x T) := by
  classical
  intro W H φ h1 h2 h3 y hy w w'
  have hTc := hT H φ h1 h2 h3
  rcases hy with rfl | hy
  swap
  · exact hTc y hy w w'
  have hnb := exists_adj_of_not_colorable h1 (φ y w).pos h2
  obtain ⟨w₁, hw₁⟩ := hnb w
  obtain ⟨S, hS, hS'⟩ := hx (Coloring.mk (fun t ↦ φ t w) fun {s t} hst ↦ by
    rw [hTc t t.2 w w₁]
    exact h3 hst hw₁)
  have havoid : ∀ z, φ y z ∈ Sᶜ := by
    intro z
    rw [Finset.mem_compl]
    intro hmem
    obtain ⟨t, ht, ht'⟩ := hS' _ hmem
    obtain ⟨z', hz'⟩ := hnb z
    have h4 : φ t w = φ y z := ht'
    rw [hTc t t.2 w z'] at h4
    exact h3 ht hz' h4.symm
  have hcard : Sᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact Finset.card_le_one.1 hcard _ (havoid w) _ (havoid w')

end frozen

end HedetniemiCompatible
