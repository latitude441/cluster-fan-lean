/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base024.Dual

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace JiAnti

attribute [local instance high] Finset.decidableDforallFinset

open F1

section InternalForm

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(u, v) = ∑_{i ∈ supp u} u_i B(α_i, v)`, a `Finsupp.sum` over the support of `u`. -/
theorem form_eq_sum (M : CoxeterMatrix B) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v =
      u.sum (fun i a => a * CoxeterMatrix.geometricForm M (simpleRoot i) v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.sum_add_index']
    all_goals intros; ring
  | single i a =>
    rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rfl

theorem eq_zero_of_forall_simpleRoot [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ)
    (h : ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) v = 0) : v = 0 := by
  by_contra hv
  have hpos := Glue.geometricForm_pos cs v hv
  rw [form_eq_sum M v v] at hpos
  simp [h] at hpos

end InternalForm

section InternalJoin

/-- The vertices of `K` are the `v` with `{v} ∈ K`. -/
theorem mem_verts_iff {U : Type*} [LinearOrder U] (K : Finset (Finset U)) (v : U) :
    v ∈ verts K ↔ ({v} : Finset U) ∈ K := by
  simp only [verts, Finset.mem_filter, Finset.mem_biUnion, id]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

/-- A complex `Y ≠ {∅}` has a vertex. -/
theorem exists_vertex_of_ne {U : Type*} [LinearOrder U] {Y : Finset (Finset U)} (hY : IsComplex Y)
    (h : Y ≠ {∅}) : ∃ y, ({y} : Finset U) ∈ Y := by
  by_contra hno
  push Not at hno
  apply h
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hY.1, fun s hs => ?_⟩
  by_contra hs0
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hs0
  exact hno y (hY.2 s hs {y} (Finset.singleton_subset_iff.2 hy))

/-- Every point of `U₁ ⊕ₗ U₂` is `toLex (inl a)` or `toLex (inr b)`. -/
theorem lex_cases {U₁ U₂ : Type*} (x : U₁ ⊕ₗ U₂) :
    (∃ a, x = toLex (Sum.inl a)) ∨ (∃ b, x = toLex (Sum.inr b)) := by
  rcases h : ofLex x with a | b
  · exact Or.inl ⟨a, by rw [← h, toLex_ofLex]⟩
  · exact Or.inr ⟨b, by rw [← h, toLex_ofLex]⟩

theorem toLex_inl_mem_joinFace {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂] (s : Finset U₁)
    (t : Finset U₂) (a : U₁) : toLex (Sum.inl a) ∈ joinFace s t ↔ a ∈ s := by
  unfold joinFace
  rw [show (toLex (Sum.inl a) : U₁ ⊕ₗ U₂) = toLex.toEmbedding (Sum.inl a) from rfl, Finset.mem_map']
  exact Finset.inl_mem_disjSum

theorem toLex_inr_mem_joinFace {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂] (s : Finset U₁)
    (t : Finset U₂) (b : U₂) : toLex (Sum.inr b) ∈ joinFace s t ↔ b ∈ t := by
  unfold joinFace
  rw [show (toLex (Sum.inr b) : U₁ ⊕ₗ U₂) = toLex.toEmbedding (Sum.inr b) from rfl, Finset.mem_map']
  exact Finset.inr_mem_disjSum

theorem mem_join_iff {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂] (K : Finset (Finset U₁))
    (L : Finset (Finset U₂)) (f : Finset (U₁ ⊕ₗ U₂)) :
    f ∈ join K L ↔ ∃ s ∈ K, ∃ t ∈ L, joinFace s t = f := by
  simp only [join, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, h⟩
    exact ⟨s, hs, t, ht, h⟩
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨s, t, ⟨hs, ht⟩, h⟩

theorem joinFace_singleton_empty {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂] (y : U₁) :
    joinFace ({y} : Finset U₁) (∅ : Finset U₂) = {toLex (Sum.inl y)} := by
  ext x
  rcases lex_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [toLex_inl_mem_joinFace, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact Sum.inl_injective (toLex.injective h)
  · rw [toLex_inr_mem_joinFace, Finset.mem_singleton]
    constructor
    · intro h
      exact absurd h (Finset.notMem_empty b)
    · intro h
      exact absurd (toLex.injective h) Sum.inr_ne_inl

theorem joinFace_empty_singleton {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂] (z : U₂) :
    joinFace (∅ : Finset U₁) ({z} : Finset U₂) = {toLex (Sum.inr z)} := by
  ext x
  rcases lex_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [toLex_inl_mem_joinFace, Finset.mem_singleton]
    constructor
    · intro h
      exact absurd h (Finset.notMem_empty a)
    · intro h
      exact absurd (toLex.injective h) Sum.inl_ne_inr
  · rw [toLex_inr_mem_joinFace, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact Sum.inr_injective (toLex.injective h)

/-- A vertex `toLex (inl y)` of a join `Y * Z` of complexes comes from a vertex `y` of `Y`. -/
theorem singleton_mem_of_inl_mem_verts {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂]
    {Y : Finset (Finset U₁)} {Z : Finset (Finset U₂)} (hY : IsComplex Y) {y : U₁}
    (h : toLex (Sum.inl y) ∈ verts (join Y Z)) : ({y} : Finset U₁) ∈ Y := by
  rw [mem_verts_iff, mem_join_iff] at h
  obtain ⟨s, hs, t, _, hst⟩ := h
  have hy : toLex (Sum.inl y) ∈ joinFace s t := by
    rw [hst]
    exact Finset.mem_singleton_self _
  rw [toLex_inl_mem_joinFace] at hy
  exact hY.2 s hs {y} (Finset.singleton_subset_iff.2 hy)

/-- A vertex `toLex (inr z)` of a join `Y * Z` of complexes comes from a vertex `z` of `Z`. -/
theorem singleton_mem_of_inr_mem_verts {U₁ U₂ : Type*} [LinearOrder U₁] [LinearOrder U₂]
    {Y : Finset (Finset U₁)} {Z : Finset (Finset U₂)} (hZ : IsComplex Z) {z : U₂}
    (h : toLex (Sum.inr z) ∈ verts (join Y Z)) : ({z} : Finset U₂) ∈ Z := by
  rw [mem_verts_iff, mem_join_iff] at h
  obtain ⟨s, _, t, ht, hst⟩ := h
  have hz : toLex (Sum.inr z) ∈ joinFace s t := by
    rw [hst]
    exact Finset.mem_singleton_self _
  rw [toLex_inr_mem_joinFace] at hz
  exact hZ.2 t ht {z} (Finset.singleton_subset_iff.2 hz)

/-- under a simplicial isomorphism `e : X ≅ Y * Z`, a vertex of `X` sent to the
`Y` side and a vertex sent to the `Z` side span an edge of `X` (`{y} ⊔ {z}` is a face of the join). -/
theorem pair_mem_of_sides {V U₁ U₂ : Type*} [LinearOrder V] [LinearOrder U₁] [LinearOrder U₂]
    {X : Finset (Finset V)} {Y : Finset (Finset U₁)} {Z : Finset (Finset U₂)}
    (hY : IsComplex Y) (hZ : IsComplex Z) (e : verts X ≃ verts (join Y Z))
    (hiff : ∀ s : Finset (verts X), s.map (Function.Embedding.subtype (· ∈ verts X)) ∈ X ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts (join Y Z))) ∈ join Y Z)
    (A A' : verts X) {y : U₁} {z : U₂} (hA : (e A).1 = toLex (Sum.inl y))
    (hA' : (e A').1 = toLex (Sum.inr z)) : ({A.1, A'.1} : Finset V) ∈ X := by
  have hyY : ({y} : Finset U₁) ∈ Y := by
    have h1 := (e A).2
    rw [hA] at h1
    exact singleton_mem_of_inl_mem_verts hY h1
  have hzZ : ({z} : Finset U₂) ∈ Z := by
    have h1 := (e A').2
    rw [hA'] at h1
    exact singleton_mem_of_inr_mem_verts hZ h1
  have hjoin : joinFace ({y} : Finset U₁) ({z} : Finset U₂) ∈ join Y Z :=
    (mem_join_iff Y Z _).2 ⟨{y}, hyY, {z}, hzZ, rfl⟩
  have hl : ({A, A'} : Finset (verts X)).map (Function.Embedding.subtype (· ∈ verts X)) =
      ({A.1, A'.1} : Finset V) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl (by rw [ha])
      · exact Or.inr (by rw [ha])
    · rintro (hx | hx)
      · exact ⟨A, Or.inl rfl, hx.symm⟩
      · exact ⟨A', Or.inr rfl, hx.symm⟩
  have hr : (({A, A'} : Finset (verts X)).map e.toEmbedding).map
      (Function.Embedding.subtype (· ∈ verts (join Y Z))) = joinFace ({y} : Finset U₁) ({z} : Finset U₂) := by
    ext x
    have hmem : x ∈ (({A, A'} : Finset (verts X)).map e.toEmbedding).map
        (Function.Embedding.subtype (· ∈ verts (join Y Z))) ↔
        x = toLex (Sum.inl y) ∨ x = toLex (Sum.inr z) := by
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coe_subtype,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨b, ⟨a, ha | ha, rfl⟩, rfl⟩
        · exact Or.inl (by rw [ha, hA])
        · exact Or.inr (by rw [ha, hA'])
      · rintro (hx | hx)
        · exact ⟨e A, ⟨A, Or.inl rfl, rfl⟩, by rw [hA, hx]⟩
        · exact ⟨e A', ⟨A', Or.inr rfl, rfl⟩, by rw [hA', hx]⟩
    rw [hmem]
    rcases lex_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [toLex_inl_mem_joinFace, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Sum.inl_injective (toLex.injective h)
        · exact absurd (toLex.injective h) Sum.inl_ne_inr
      · rintro rfl
        exact Or.inl rfl
    · rw [toLex_inr_mem_joinFace, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact absurd (toLex.injective h) Sum.inr_ne_inl
        · exact Sum.inr_injective (toLex.injective h)
      · rintro rfl
        exact Or.inr rfl
  have h := (hiff {A, A'}).2
  rw [hl, hr] at h
  exact h hjoin

end InternalJoin

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every edge `{x, x'}` and every root `α`, `B(α, r x) B(α, r x') ≥ 0`. Then no face `{x, x̄}` has
`r x̄ = -r x`. (Irreducibility and (N) are not used.) -/
theorem jiAnti_no_antipodal_edge [Finite W] (cs : CoxeterSystem M W) {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (hX : IsComplex X) (r : V → B →₀ ℝ)
    (hr : ∀ x, ({x} : Finset V) ∈ X → r x ≠ 0)
    (hE : ∀ x x', ({x, x'} : Finset V) ∈ X → ∀ α ∈ roots cs,
      0 ≤ CoxeterMatrix.geometricForm M α (r x) * CoxeterMatrix.geometricForm M α (r x')) :
    ∀ x xbar : V, r xbar = -r x → ({x, xbar} : Finset V) ∉ X := by
  intro x xbar hbar hmem
  have hx : ({x} : Finset V) ∈ X :=
    hX.2 _ hmem _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {xbar}))
  apply hr x hx
  apply eq_zero_of_forall_simpleRoot cs (r x)
  intro i
  have h := hE x xbar hmem (simpleRoot i) (Glue.simpleRoot_mem_roots cs i)
  rw [hbar, map_neg, mul_neg] at h
  exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))

/-- `X` a complex, `r`
nonzero at its vertices, (E) and (N) as in `jiAnti`: if every two nonzero vectors have a common root non-orthogonal
to both, `X` is join-irreducible. -/
theorem joinIrreducible_of_noSquare [Finite W] (cs : CoxeterSystem M W)
    (hNS : ∀ r z : B →₀ ℝ, r ≠ 0 → z ≠ 0 →
      ∃ α ∈ roots cs, CoxeterMatrix.geometricForm M α r ≠ 0 ∧ CoxeterMatrix.geometricForm M α z ≠ 0)
    {V : Type} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) (r : V → B →₀ ℝ)
    (hr : ∀ x, ({x} : Finset V) ∈ X → r x ≠ 0)
    (hE : ∀ x x', ({x, x'} : Finset V) ∈ X → ∀ α ∈ roots cs,
      0 ≤ CoxeterMatrix.geometricForm M α (r x) * CoxeterMatrix.geometricForm M α (r x'))
    (hN : ∀ x, ({x} : Finset V) ∈ X → ∃ xbar, ({xbar} : Finset V) ∈ X ∧ r xbar = -r x) :
    JoinIrreducible X := by
  refine ⟨hX, ?_⟩
  intro U₁ U₂ _ _ _ _ Y Z hY hZ hY0 hZ0 hiso
  obtain ⟨e, -, -, hiff⟩ := hiso
  obtain ⟨y, hy⟩ := exists_vertex_of_ne hY hY0
  obtain ⟨z, hz⟩ := exists_vertex_of_ne hZ hZ0
  have hyv : toLex (Sum.inl y) ∈ verts (join Y Z) := by
    rw [mem_verts_iff, mem_join_iff]
    exact ⟨{y}, hy, ∅, hZ.1, joinFace_singleton_empty y⟩
  have hzv : toLex (Sum.inr z) ∈ verts (join Y Z) := by
    rw [mem_verts_iff, mem_join_iff]
    exact ⟨∅, hY.1, {z}, hz, joinFace_empty_singleton z⟩
  -- `a` on the `Y` side, `b` on the `Z` side
  set A : verts X := e.symm ⟨toLex (Sum.inl y), hyv⟩ with hAdef
  set Bv : verts X := e.symm ⟨toLex (Sum.inr z), hzv⟩ with hBdef
  have hA : (e A).1 = toLex (Sum.inl y) := by rw [hAdef, Equiv.apply_symm_apply]
  have hB : (e Bv).1 = toLex (Sum.inr z) := by rw [hBdef, Equiv.apply_symm_apply]
  have hAv : ({A.1} : Finset V) ∈ X := (mem_verts_iff X A.1).1 A.2
  have hBv : ({Bv.1} : Finset V) ∈ X := (mem_verts_iff X Bv.1).1 Bv.2
  have hAB : ({A.1, Bv.1} : Finset V) ∈ X := pair_mem_of_sides hY hZ e hiff A Bv hA hB
  -- (N): the antipode `abar` of `a`
  obtain ⟨abar, habar, hrbar⟩ := hN A.1 hAv
  let Abar : verts X := ⟨abar, (mem_verts_iff X abar).2 habar⟩
  rcases lex_cases (e Abar).1 with ⟨y', hy'⟩ | ⟨z', hz'⟩
  · -- `abar` on the `Y` side: `{a, b}` and `{abar, b}` are edges, so `B(α, r a) B(α, r b) = 0` for every root
    have h2 : ({abar, Bv.1} : Finset V) ∈ X := pair_mem_of_sides hY hZ e hiff Abar Bv hy' hB
    obtain ⟨α, hα, h1, h3⟩ := hNS (r A.1) (r Bv.1) (hr _ hAv) (hr _ hBv)
    have e1 := hE A.1 Bv.1 hAB α hα
    have e2 := hE abar Bv.1 h2 α hα
    rw [hrbar, map_neg, neg_mul] at e2
    exact mul_ne_zero h1 h3 (le_antisymm (by linarith) e1)
  · -- `abar` on the `Z` side: `{a, abar}` is an edge, so `B(α, r a) = 0` for every root
    have h2 : ({A.1, abar} : Finset V) ∈ X := pair_mem_of_sides hY hZ e hiff A Abar hA hz'
    obtain ⟨α, hα, h1, -⟩ := hNS (r A.1) (r A.1) (hr _ hAv) (hr _ hAv)
    have e2 := hE A.1 abar h2 α hα
    rw [hrbar, map_neg, mul_neg] at e2
    exact h1 (mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _)))

end Exports

end JiAnti

end F24
