/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The construction `cwSub` and the theorem `hep_lib` are adapted from the PaperLib library:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The PaperLib contributors.
Source: github.com/google-deepmind/formal-papers, file PaperLib/AlgebraicTopology/SimplicialComplex/ShellableHomotopy.lean, commit 91adefe6461210c45db016e24d90cbff62062886.
Changed: a general subcomplex takes the place of the complex of the faces that are not spanning.
-/
module

public import Library.Steps.P7c55s
public import Library.Steps.P5c511s
public import Library.ThirdParty.TauCeti.Topology.Homotopy.Extension.Collapse
public import Library.ThirdParty.TauCeti.Topology.Homotopy.Extension.CWComplex
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Homotopy tools for finite complexes, part A: the coordinate model of the realization, and the removal of a vertex with
contractible link. -/

namespace S9Top

open Finset F1 Topology
open scoped ContinuousMap

variable {V : Type} [DecidableEq V]

/-- The realization in coordinates. -/
abbrev R {V : Type} (K : Finset (Finset V)) : Type := ↥(P5C511S.Realization K)

theorem mem_R_iff {K : Finset (Finset V)} (hK : IsComplex K) (t : V → ℝ) :
    t ∈ P5C511S.Realization K ↔ (∀ a, 0 ≤ t a) ∧ ∃ s ∈ K, (∀ a, t a ≠ 0 ↔ a ∈ s) ∧ ∑ a ∈ s, t a = 1 := by
  constructor
  · rintro ⟨h0, s, hs, hz, h1⟩
    refine ⟨h0, s.filter (fun a => t a ≠ 0), hK.2 s hs _ (Finset.filter_subset _ _), fun a => ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨fun h => ⟨by by_contra h'; exact h (hz a h'), h⟩, fun h => h.2⟩
    · rw [Finset.sum_filter_ne_zero, h1]
  · rintro ⟨h0, s, hs, hz, h1⟩
    exact ⟨h0, s, hs, fun a ha => by by_contra h; exact ha ((hz a).1 h), h1⟩

/-- The coordinates of a point of the library realization, extended by zero. -/
noncomputable def crd (K : Finset (Finset V)) (x : P7C55S.Realization K) : V → ℝ :=
  fun v => if h : v ∈ K.biUnion id then x.val ⟨v, h⟩ else 0

theorem crd_cont (K : Finset (Finset V)) : Continuous (crd K) := by
  refine continuous_pi fun v => ?_
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp only [h, dite_true]
    exact (continuous_apply (⟨v, h⟩ : {v // v ∈ K.biUnion id})).comp
      (AbstractSimplicialComplex.continuous_realization_coe (P7C55S.complexOf K))
  · simp only [h, dite_false]
    exact continuous_const

theorem crd_inj (K : Finset (Finset V)) : Function.Injective (crd K) := by
  intro x y h
  refine Subtype.ext (Finsupp.ext fun v => ?_)
  have := congrFun h v.1
  simpa [crd, v.2] using this

theorem crd_supp (K : Finset (Finset V)) (x : P7C55S.Realization K) (v : V) :
    crd K x v ≠ 0 ↔ ∃ h : v ∈ K.biUnion id, (⟨v, h⟩ : {v // v ∈ K.biUnion id}) ∈ x.val.support := by
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp [h]
  · simp [h]

theorem crd_range {K : Finset (Finset V)} (hK : IsComplex K) : Set.range (crd K) = P5C511S.Realization K := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨-, σ, hσ, h⟩ := AbstractSimplicialComplex.support_mem _ x
    refine ⟨fun a => ?_, σ, hσ, fun a ha => ?_, ?_⟩
    · unfold crd
      split_ifs with ha
      · exact AbstractSimplicialComplex.Realization.nonneg _ x _
      · exact le_rfl
    · by_contra hne
      obtain ⟨h1, h2⟩ := (crd_supp K x a).1 hne
      exact ha (h _ h2)
    · have e1 : ∑ v ∈ σ.subtype (· ∈ K.biUnion id), x.val v = 1 := by
        rw [← AbstractSimplicialComplex.Realization.sum_eq_one _ x]
        exact (Finsupp.sum_of_support_subset x.val (s := σ.subtype (· ∈ K.biUnion id))
          (fun v hv => Finset.mem_subtype.2 (h v hv)) (fun _ r => r) (fun _ _ => rfl)).symm
      have e2 := Finset.sum_subtype_of_mem (s := σ) (p := (· ∈ K.biUnion id)) (crd K x)
        (fun a ha => Finset.mem_biUnion.2 ⟨σ, hσ, ha⟩)
      rw [← e2, ← e1]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [crd, v.2, dite_true]
  · intro ht
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK t).1 ht
    let f : {v // v ∈ K.biUnion id} →₀ ℝ := Finsupp.equivFunOnFinite.symm fun w => t w.1
    have hfs : f.support = s.subtype (· ∈ K.biUnion id) := by
      ext w
      simp [f, hz]
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at h1
    have hface : s.subtype (· ∈ K.biUnion id) ∈ P7C55S.complexOf K := by
      refine ⟨?_, s, hs, fun v hv => Finset.mem_subtype.1 hv⟩
      obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, Finset.mem_biUnion.2 ⟨s, hs, ha⟩⟩, Finset.mem_subtype.2 ha⟩
    have hf : f ∈ (AbstractSimplicialComplex.standardGeometricComplex (P7C55S.complexOf K)).space := by
      refine AbstractSimplicialComplex.mem_realization_iff.2 ⟨_, hface, ?_⟩
      have e2 := Finset.sum_subtype_of_mem (s := s) (p := (· ∈ K.biUnion id)) t
        (fun a ha => Finset.mem_biUnion.2 ⟨s, hs, ha⟩)
      have e3 : f.sum (fun _ r => r) = 1 := by
        rw [Finsupp.sum, hfs, ← h1, ← e2]
        rfl
      have := (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := s.subtype (· ∈ K.biUnion id)) (x := f)).2
        ⟨fun w => h0 w.1, e3, hfs.le⟩
      convert this using 2
      ext w
      simp
    refine ⟨⟨f, hf⟩, funext fun v => ?_⟩
    unfold crd
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_biUnion.2 ⟨s, hs, (hz v).1 (Ne.symm hne)⟩)

/-- The library realization of a finite complex is the coordinate model. -/
noncomputable def realHomeo {K : Finset (Finset V)} (hK : IsComplex K) : P7C55S.Realization K ≃ₜ R K :=
  ((crd_cont K).isClosedEmbedding (crd_inj K)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (crd_range hK))

theorem realHomeo_val {K : Finset (Finset V)} (hK : IsComplex K) (x : P7C55S.Realization K) :
    (realHomeo hK x : V → ℝ) = crd K x := rfl

theorem R_compact {K : Finset (Finset V)} (hK : IsComplex K) : CompactSpace (R K) :=
  (realHomeo hK).compactSpace

section HEP

open TauCeti AbstractSimplicialComplex Topology

/-- The subcomplex `L` as a CW subcomplex of the realization. -/
noncomputable def cwSub {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (hL : L ≤ K.toPreAbstractSimplicialComplex) :
    let _ : CWComplex (Set.univ : Set K.Realization) := realizationCWComplex K
    CWComplex.Subcomplex (Set.univ : Set K.Realization) :=
  let _ : CWComplex (Set.univ : Set K.Realization) := realizationCWComplex K
  { carrier := {x : K.Realization | x.val.support ∈ L}
    I := fun n ↦ {c | (realizationCellEquiv K n c).val.val ∈ L}
    closed' := isClosed_setOf_support_mem hL
    union' := by
      ext x
      simp only [Set.empty_union, Set.mem_iUnion]
      constructor
      · rintro ⟨n, ⟨c, hcL⟩, hxc⟩
        have hxsupp : x.val.support = (realizationCellEquiv K n c).val.val := by
          have := openCell_realizationCellEquiv_symm K (realizationCellEquiv K n c)
          rw [Equiv.symm_apply_apply] at this
          simpa only [this, Set.mem_ofPred_eq] using hxc
        change x.val.support ∈ L
        rwa [hxsupp]
      · intro hxL
        have hface : x.val.support ∈ K := support_mem K x
        have hne : x.val.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem hface
        let n := x.val.support.card - 1
        have hcard : x.val.support.card = n + 1 :=
          (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
        let cell_x : RealizationCell K n := ⟨⟨x.val.support, hface⟩, hcard⟩
        refine ⟨n, ⟨(realizationCellEquiv K n).symm cell_x, ?_⟩, ?_⟩
        · change (realizationCellEquiv K n ((realizationCellEquiv K n).symm cell_x)).val.val ∈ L
          rw [Equiv.apply_symm_apply]
          exact hxL
        · rw [openCell_realizationCellEquiv_symm]
          rfl }

theorem hep_lib {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (hL : L ≤ K.toPreAbstractSimplicialComplex) :
    HasHomotopyExtensionProperty ({x : K.Realization | x.val.support ∈ L}) := by
  let _ : CWComplex (Set.univ : Set K.Realization) := realizationCWComplex K
  let E := cwSub K L hL
  let A : Set K.Realization := E
  have hHEP_univ : HasHomotopyExtensionProperty (Subtype.val ⁻¹' A : Set (Set.univ : Set K.Realization)) := by
    let _ : RelCWComplex (Set.univ : Set K.Realization) E := E.relCWComplex
    apply @hasHomotopyExtensionProperty_base
  have himg : (Homeomorph.Set.univ K.Realization) ''
      (Subtype.val ⁻¹' A : Set (Set.univ : Set K.Realization)) = A := by
    ext x
    simp [Homeomorph.Set.univ]
  change HasHomotopyExtensionProperty A
  rw [← himg]
  exact HasHomotopyExtensionProperty.image @hHEP_univ (Homeomorph.Set.univ K.Realization)

/-- The part of `R K` in a subcomplex `L` has the homotopy extension property. -/
theorem hep {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) (hLK : L ⊆ K) :
    HasHomotopyExtensionProperty ({x : R K | x.1 ∈ P5C511S.Realization L}) := by
  classical
  let _ : LinearOrder {v // v ∈ K.biUnion id} := linearOrderOfSTO WellOrderingRel
  let L' : PreAbstractSimplicialComplex {v // v ∈ K.biUnion id} :=
    { faces := {s | s.Nonempty ∧ s.map (Function.Embedding.subtype _) ∈ L}
      isRelLowerSet_faces := fun s ⟨hs, h⟩ => ⟨hs, fun t hts ht => ⟨ht, hL.2 _ h _ (Finset.map_subset_map.2 hts)⟩⟩ }
  have hL' : L' ≤ (P7C55S.complexOf K).toPreAbstractSimplicialComplex := fun s ⟨hs, h⟩ =>
    ⟨hs, _, hLK h, fun v hv => Finset.mem_map.2 ⟨v, hv, rfl⟩⟩
  have h0 := @hep_lib _ _ (P7C55S.complexOf K) L' hL'
  have h := @HasHomotopyExtensionProperty.image _ _ _ _ _ @h0 (realHomeo hK)
  have hset : ({x : R K | x.1 ∈ P5C511S.Realization L} : Set (R K)) =
      (realHomeo hK) '' {x : P7C55S.Realization K | x.val.support ∈ L'} := by
    ext x
    obtain ⟨y, rfl⟩ := (realHomeo hK).surjective x
    rw [(realHomeo hK).injective.mem_set_image]
    change crd K y ∈ P5C511S.Realization L ↔ y.val.support ∈ L'
    rw [mem_R_iff hL]
    have hx := (mem_R_iff hK _).1 (realHomeo hK y).2
    rw [realHomeo_val] at hx
    obtain ⟨h0, s, hs, hz, h1⟩ := hx
    have hsupp : y.val.support.map (Function.Embedding.subtype _) = s := by
      ext a
      rw [← hz, crd_supp, Finset.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, hw⟩
      · rintro ⟨h2, h3⟩
        exact ⟨_, h3, rfl⟩
    constructor
    · rintro ⟨-, s', hs', hz', -⟩
      have : s' = s := by ext a; rw [← hz, ← hz']
      refine ⟨(P7C55S.complexOf K).isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem _ y), ?_⟩
      rw [hsupp, ← this]
      exact hs'
    · rintro ⟨-, h2⟩
      rw [hsupp] at h2
      exact ⟨h0, s, h2, hz, h1⟩
  rw [hset]
  exact @h

end HEP

theorem R_closed {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) :
    IsClosed ({x : R K | x.1 ∈ P5C511S.Realization L}) := by
  have := R_compact hL
  have h : IsClosed (P5C511S.Realization L) := (isCompact_iff_compactSpace.2 this).isClosed
  exact h.preimage continuous_subtype_val

theorem R_mono {K L : Finset (Finset V)} (hLK : L ⊆ K) : P5C511S.Realization L ⊆ P5C511S.Realization K :=
  fun _ ⟨h0, s, hs, h⟩ => ⟨h0, s, hLK hs, h⟩

/-- The part of `R K` in `L` is `R L`. -/
noncomputable def subHomeo {K L : Finset (Finset V)} (hLK : L ⊆ K) :
    ({x : R K | x.1 ∈ P5C511S.Realization L} : Set (R K)) ≃ₜ R L where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, R_mono hLK x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A complex with a cone vertex is contractible. -/
theorem cone_contr {K : Finset (Finset V)} (hK : IsComplex K) (v : V) (hv : ∀ s ∈ K, insert v s ∈ K) :
    ContractibleSpace (R K) := by
  have hmem : (Pi.single v 1 : V → ℝ) ∈ P5C511S.Realization K := by
    refine ⟨fun a => ?_, {v}, by simpa using hv ∅ hK.1, fun a ha => ?_, by simp⟩
    · by_cases h : a = v
      · subst h; simp
      · simp [h]
    · simp [Finset.mem_singleton.not.1 ha]
  have hstar : StarConvex ℝ (Pi.single v 1 : V → ℝ) (P5C511S.Realization K) := by
    intro y hy a b ha hb hab
    obtain ⟨h0, s, hs, hz, h1⟩ := hy
    refine ⟨fun c => ?_, insert v s, hv s hs, fun c hc => ?_, ?_⟩
    · have := hmem.1 c
      have := h0 c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · rw [Finset.mem_insert, not_or] at hc
      simp [hc.1, hz c hc.2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have e1 : ∑ i ∈ insert v s, (Pi.single v 1 : V → ℝ) i = 1 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_insert_self v s) h
      have e2 : ∑ i ∈ insert v s, y i = 1 := by
        rw [← h1]
        refine (Finset.sum_subset (Finset.subset_insert v s) fun x _ hx => hz x hx).symm
      rw [e1, e2, mul_one, mul_one, hab]
  exact hstar.contractibleSpace ⟨_, hmem⟩

/-- **A vertex with contractible link can be removed.** -/
theorem removal {K : Finset (Finset V)} (hK : IsComplex K) (v : V)
    (hc : ContractibleSpace (R (K.filter fun s => v ∉ s ∧ insert v s ∈ K))) :
    Nonempty (R K ≃ₕ R (K.filter fun s => v ∉ s)) := by
  classical
  let D := K.filter fun s => v ∉ s
  let Lk := K.filter fun s => v ∉ s ∧ insert v s ∈ K
  let St := K.filter fun s => insert v s ∈ K
  obtain ⟨⟨p, hp⟩⟩ : Nonempty (R Lk) := (inferInstance : Nonempty _)
  have hvK : {v} ∈ K := by
    obtain ⟨-, s, hs, -⟩ := hp
    exact hK.2 _ (Finset.mem_filter.1 hs).2.2 _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s))
  have hD : IsComplex D := ⟨Finset.mem_filter.2 ⟨hK.1, Finset.notMem_empty v⟩, fun s hs t hts =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t hts, fun h => (Finset.mem_filter.1 hs).2 (hts h)⟩⟩
  have hLk : IsComplex Lk := ⟨Finset.mem_filter.2 ⟨hK.1, Finset.notMem_empty v, by simpa using hvK⟩, fun s hs t hts =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t hts, fun h => (Finset.mem_filter.1 hs).2.1 (hts h),
      hK.2 _ (Finset.mem_filter.1 hs).2.2 _ (Finset.insert_subset_insert v hts)⟩⟩
  have hSt : IsComplex St := ⟨Finset.mem_filter.2 ⟨hK.1, by simpa using hvK⟩, fun s hs t hts =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t hts,
      hK.2 _ (Finset.mem_filter.1 hs).2 _ (Finset.insert_subset_insert v hts)⟩⟩
  have hDK : D ⊆ K := Finset.filter_subset _ _
  have hSK : St ⊆ K := Finset.filter_subset _ _
  have hLD : Lk ⊆ D := fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.1⟩
  have hLS : Lk ⊆ St := fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.2⟩
  let A : Set (R K) := {x | x.1 ∈ P5C511S.Realization St}
  let A' : Set (R D) := {x | x.1 ∈ P5C511S.Realization Lk}
  have cSt : ContractibleSpace (R St) := cone_contr hSt v fun s hs => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hs).2, by simpa using (Finset.mem_filter.1 hs).2⟩
  have cA : ContractibleSpace A := (subHomeo hSK).contractibleSpace
  have cA' : ContractibleSpace A' := (subHomeo hLD).contractibleSpace
  have hA : TauCeti.HasHomotopyExtensionProperty A := hep hK hSt hSK
  have hA' : TauCeti.HasHomotopyExtensionProperty A' := hep hD hLk hLD
  let S : Setoid (R K) :=
    { r := fun x y => x = y ∨ x ∈ A ∧ y ∈ A
      iseqv := ⟨fun x => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm, fun {x y z} h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr ⟨h1.1, h2.2⟩⟩ }
  let q : C(R K, Quotient S) := ⟨Quotient.mk S, continuous_quotient_mk'⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqA : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A := fun x y => Quotient.eq (r := S)
  let j : C(R D, R K) := ⟨fun x => ⟨x.1, R_mono hDK x.2⟩, by fun_prop⟩
  have hjA : ∀ x, j x ∈ A ↔ x ∈ A' := by
    intro x
    change x.1 ∈ P5C511S.Realization St ↔ x.1 ∈ P5C511S.Realization Lk
    refine ⟨fun h => ?_, fun h => R_mono hLS h⟩
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hSt _).1 h
    obtain ⟨-, s', hs', hz', -⟩ := (mem_R_iff hD _).1 x.2
    have e : s = s' := by ext a; rw [← hz, ← hz']
    exact (mem_R_iff hLk _).2 ⟨h0, s, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, e ▸ (Finset.mem_filter.1 hs').2,
      (Finset.mem_filter.1 hs).2⟩, hz, h1⟩
  have hjinj : Function.Injective j := fun x y h => Subtype.ext (congrArg (fun z : R K => z.1) h)
  have cD := R_compact hD
  let q' : C(R D, Quotient S) := q.comp j
  have hsurj : Function.Surjective q' := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    by_cases hx : x ∈ A
    · refine ⟨⟨p, R_mono hLD hp⟩, (hqA _ _).2 (Or.inr ⟨(hjA _).2 hp, hx⟩)⟩
    · obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK _).1 x.2
      have hvs : v ∉ s := fun h => hx ((mem_R_iff hSt _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, by rwa [Finset.insert_eq_of_mem h]⟩, hz, h1⟩)
      exact ⟨⟨x.1, (mem_R_iff hD _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, hvs⟩, hz, h1⟩⟩, rfl⟩
  have hclosed : IsClosedMap q' := by
    intro C hC
    rw [← hq.isClosed_preimage]
    have hjC : IsClosed (j '' C) := (hC.isCompact.image j.continuous).isClosed
    have hAc : IsClosed A := R_closed hK hSt
    by_cases hne : (C ∩ A').Nonempty
    · have : q ⁻¹' (q' '' C) = j '' C ∪ A := by
        ext x
        constructor
        · rintro ⟨c, hc, h⟩
          rcases (hqA _ _).1 h with h | h
          · exact Or.inl ⟨c, hc, h⟩
          · exact Or.inr h.2
        · rintro (⟨c, hc, rfl⟩ | hx)
          · exact ⟨c, hc, rfl⟩
          · obtain ⟨c, hc, hc'⟩ := hne
            exact ⟨c, hc, (hqA _ _).2 (Or.inr ⟨(hjA c).2 hc', hx⟩)⟩
      rw [this]
      exact hjC.union hAc
    · have : q ⁻¹' (q' '' C) = j '' C := by
        ext x
        constructor
        · rintro ⟨c, hc, h⟩
          rcases (hqA _ _).1 h with h | h
          · exact ⟨c, hc, h⟩
          · exact absurd ⟨c, hc, (hjA c).1 h.1⟩ hne
        · rintro ⟨c, hc, rfl⟩
          exact ⟨c, hc, rfl⟩
      rw [this]
      exact hjC
  have hq' : IsQuotientMap q' := hclosed.isQuotientMap q'.continuous hsurj
  have hqA' : ∀ x y, q' x = q' y ↔ x = y ∨ x ∈ A' ∧ y ∈ A' := by
    intro x y
    change q (j x) = q (j y) ↔ _
    rw [hqA, hjinj.eq_iff, hjA, hjA]
  exact ⟨(TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv hA hq hqA).trans
    (TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv hA' hq' hqA').symm⟩

end S9Top

/-! Homotopy tools for finite complexes, part B: the fibre lemma of Quillen for a monotone map from the faces of a finite complex
to a finite poset. -/

namespace S9Top

open Finset F1 Topology
open scoped ContinuousMap

section Relabel

variable {V U : Type} [DecidableEq V] [DecidableEq U]

theorem relabel_mem {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) (t : U → ℝ)
    (ht : t ∈ P5C511S.Realization (K.image fun s => s.image f)) :
    (fun v => t (f v)) ∈ P5C511S.Realization K ∧ ∀ u, u ∉ Set.range f → t u = 0 := by
  obtain ⟨h0, s', hs', hz, h1⟩ := ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
  refine ⟨⟨fun v => h0 _, s, hs, fun v hv => hz _ fun h => ?_, ?_⟩, fun u hu => hz u fun h => ?_⟩
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
    exact hv (hf e ▸ hw)
  · rw [← h1, Finset.sum_image fun a _ b _ h => hf h]
  · obtain ⟨w, -, e⟩ := Finset.mem_image.1 h
    exact hu ⟨w, e⟩

theorem relabel_ext {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) (t : V → ℝ) (ht : t ∈ P5C511S.Realization K) :
    Function.extend f t 0 ∈ P5C511S.Realization (K.image fun s => s.image f) := by
  obtain ⟨h0, s, hs, hz, h1⟩ := ht
  refine ⟨fun u => ?_, s.image f, Finset.mem_image_of_mem _ hs, fun u hu => ?_, ?_⟩
  · by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hf.extend_apply]; exact h0 v
    · rw [Function.extend_apply' _ _ _ h]; exact le_rfl
  · by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hf.extend_apply]
      exact hz v fun h => hu (Finset.mem_image_of_mem _ h)
    · rw [Function.extend_apply' _ _ _ h]; rfl
  · rw [Finset.sum_image fun a _ b _ h => hf h, ← h1]
    exact Finset.sum_congr rfl fun v _ => hf.extend_apply _ _ _

/-- Renaming the vertices does not change the realization. -/
noncomputable def relabel {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) :
    R (K.image fun s => s.image f) ≃ₜ R K where
  toFun t := ⟨fun v => t.1 (f v), (relabel_mem hf K t.1 t.2).1⟩
  invFun t := ⟨Function.extend f t.1 0, relabel_ext hf K t.1 t.2⟩
  left_inv t := by
    refine Subtype.ext (funext fun u => ?_)
    by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      exact hf.extend_apply _ _ _
    · refine (Function.extend_apply' _ _ _ h).trans ?_
      exact ((relabel_mem hf K t.1 t.2).2 u h).symm
  right_inv t := Subtype.ext (funext fun v => hf.extend_apply _ _ _)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply (f v)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      simp only [hf.extend_apply]
      exact (continuous_apply v).comp continuous_subtype_val
    · simp only [Function.extend_apply' _ _ _ h]
      exact continuous_const

end Relabel

section Fibre

variable {V Q : Type} [DecidableEq V] [DecidableEq Q] [PartialOrder Q]

open Classical in
/-- The mixed complex: a set `σ ⊆ A` and a chain of `S`, with `σ ∪ T` a face whose value is below the chain. -/
noncomputable def N (K : Finset (Finset V)) (g : Finset V → Q) (A : Finset V) (S : Finset Q) (T : Finset V) : Finset (Finset (V ⊕ Q)) :=
  (A.disjSum S).powerset.filter fun s => s.toLeft ∪ T ∈ K ∧ IsChain (· ≤ ·) (s.toRight : Set Q) ∧
    ((s.toLeft ∪ T).Nonempty → ∀ q ∈ s.toRight, g (s.toLeft ∪ T) ≤ q)

theorem mem_N {K : Finset (Finset V)} {g : Finset V → Q} {A : Finset V} {S : Finset Q} {T : Finset V} {s : Finset (V ⊕ Q)} :
    s ∈ N K g A S T ↔ (s.toLeft ⊆ A ∧ s.toRight ⊆ S) ∧ s.toLeft ∪ T ∈ K ∧ IsChain (· ≤ ·) (s.toRight : Set Q) ∧
      ((s.toLeft ∪ T).Nonempty → ∀ q ∈ s.toRight, g (s.toLeft ∪ T) ≤ q) := by
  classical
  unfold N
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun v hv => ?_, fun q hq => ?_⟩, fun h x hx => ?_⟩
  · simpa using h (Finset.mem_toLeft.1 hv)
  · simpa using h (Finset.mem_toRight.1 hq)
  · rcases x with v | q
    · simpa using h.1 (Finset.mem_toLeft.2 hx)
    · simpa using h.2 (Finset.mem_toRight.2 hx)

/-- `g` is monotone on the nonempty faces. -/
def Mono (K : Finset (Finset V)) (g : Finset V → Q) : Prop := ∀ σ τ, σ ⊆ τ → τ ∈ K → σ.Nonempty → g σ ≤ g τ

theorem N_cx {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (A : Finset V) (S : Finset Q) {T : Finset V}
    (hT : T ∈ K) : IsComplex (N K g A S T) := by
  have e1 : (∅ : Finset (V ⊕ Q)).toLeft = ∅ := by ext; simp
  have e2 : (∅ : Finset (V ⊕ Q)).toRight = ∅ := by ext; simp
  refine ⟨mem_N.2 ⟨by rw [e1, e2]; simp, by rw [e1]; simpa using hT, by rw [e2]; simp, by rw [e2]; simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mem_N.1 hs
  have hl : t.toLeft ⊆ s.toLeft := fun v hv => Finset.mem_toLeft.2 (hts (Finset.mem_toLeft.1 hv))
  have hr : t.toRight ⊆ s.toRight := fun v hv => Finset.mem_toRight.2 (hts (Finset.mem_toRight.1 hv))
  have hu : t.toLeft ∪ T ⊆ s.toLeft ∪ T := Finset.union_subset_union_left hl
  exact mem_N.2 ⟨⟨hl.trans h1, hr.trans h2⟩, hK.2 _ h3 _ hu, h4.mono (by exact_mod_cast hr), fun hne q hq =>
    (hg _ _ hu h3 hne).trans (h5 (hne.mono hu) q (hr hq))⟩

theorem toLeft_ins_inl (w : V) (s : Finset (V ⊕ Q)) : (insert (Sum.inl w) s).toLeft = insert w s.toLeft := by
  ext; simp
theorem toRight_ins_inl (w : V) (s : Finset (V ⊕ Q)) : (insert (Sum.inl w) s).toRight = s.toRight := by
  ext; simp
theorem toLeft_ins_inr (w : Q) (s : Finset (V ⊕ Q)) : (insert (Sum.inr w) s).toLeft = s.toLeft := by
  ext; simp
theorem toRight_ins_inr (w : Q) (s : Finset (V ⊕ Q)) : (insert (Sum.inr w) s).toRight = insert w s.toRight := by
  ext; simp

theorem N_del_left {K : Finset (Finset V)} {g : Finset V → Q} {A : Finset V} {S : Finset Q} {T : Finset V} {w : V} (hw : w ∉ A) :
    ((N K g (insert w A) S T).filter fun s => Sum.inl w ∉ s) = N K g A S T := by
  ext s
  rw [Finset.mem_filter, mem_N, mem_N]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, h3⟩
    rcases Finset.mem_insert.1 (h1 hv) with rfl | h
    · exact absurd (Finset.mem_toLeft.1 hv) h4
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1.trans (Finset.subset_insert _ _), h2⟩, h3⟩, fun h => hw (h1 (Finset.mem_toLeft.2 h))⟩

theorem N_link_left {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) {A : Finset V} {S : Finset Q} {T : Finset V}
    {w : V} (hw : w ∉ A) :
    ((N K g (insert w A) S T).filter fun s => Sum.inl w ∉ s ∧ insert (Sum.inl w) s ∈ N K g (insert w A) S T) = N K g A S (insert w T) := by
  ext s
  have e : insert w s.toLeft ∪ T = s.toLeft ∪ insert w T := by ext; simp <;> tauto
  rw [Finset.mem_filter, mem_N, mem_N, mem_N, toLeft_ins_inl, toRight_ins_inl, e]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, -⟩, h4, -, h5⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, h5⟩
    rcases Finset.mem_insert.1 (h1 hv) with rfl | h
    · exact absurd (Finset.mem_toLeft.1 hv) h4
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have hu : s.toLeft ∪ T ⊆ s.toLeft ∪ insert w T := Finset.union_subset_union_right (Finset.subset_insert _ _)
    exact ⟨⟨⟨h1.trans (Finset.subset_insert _ _), h2⟩, hK.2 _ h3 _ hu, h4, fun hne q hq =>
      (hg _ _ hu h3 hne).trans (h5 (hne.mono hu) q hq)⟩, fun h => hw (h1 (Finset.mem_toLeft.2 h)),
      ⟨Finset.insert_subset_insert _ h1, h2⟩, h3, h4, h5⟩

theorem N_skip {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} {A : Finset V} {S : Finset Q} {T : Finset V}
    {w : V} (hw : insert w T ∉ K) : N K g (insert w A) S T = N K g A S T := by
  ext s
  rw [mem_N, mem_N]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, h3, h4⟩
    rcases Finset.mem_insert.1 (h1 hv) with rfl | h
    · exact absurd (hK.2 _ h3 _ (Finset.insert_subset (Finset.mem_union_left _ hv) Finset.subset_union_right)) hw
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1.trans (Finset.subset_insert _ _), h2⟩, h3⟩

theorem contr_left [Fintype Q] {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (A : Finset V) :
    ∀ T ∈ K, T.Nonempty → ContractibleSpace (R (N K g A Finset.univ T)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro T hT hne
    refine cone_contr (N_cx hK hg _ _ hT) (Sum.inr (g T)) fun s hs => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mem_N.1 hs
    have e : s.toLeft = ∅ := Finset.subset_empty.1 h1
    rw [e, Finset.empty_union] at h3 h5
    rw [mem_N, toLeft_ins_inr, toRight_ins_inr, e, Finset.empty_union]
    refine ⟨⟨by simp, Finset.subset_univ _⟩, h3, ?_, fun _ q hq => ?_⟩
    · rw [Finset.coe_insert]
      exact h4.insert fun b hb _ => Or.inl (h5 hne b hb)
    · rcases Finset.mem_insert.1 hq with rfl | h
      · exact le_rfl
      · exact h5 hne q h
  | insert w A hw ih =>
    intro T hT hne
    by_cases h : insert w T ∈ K
    · obtain ⟨e⟩ := removal (N_cx hK hg (insert w A) Finset.univ hT) (Sum.inl w)
        (by rw [N_link_left hK hg hw]; exact ih _ h (Finset.insert_nonempty _ _))
      rw [N_del_left hw] at e
      have := ih T hT hne
      exact e.contractibleSpace
    · rw [N_skip hK h]
      exact ih T hT hne

theorem left_equiv [Fintype Q] {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (A : Finset V) :
    Nonempty (R (N K g A Finset.univ ∅) ≃ₕ R (N K g ∅ Finset.univ ∅)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | insert w A hw ih =>
    obtain ⟨e'⟩ := ih
    by_cases h : insert w ∅ ∈ K
    · obtain ⟨e⟩ := removal (N_cx hK hg (insert w A) Finset.univ hK.1) (Sum.inl w)
        (by rw [N_link_left hK hg hw]; exact contr_left hK hg A _ h (Finset.insert_nonempty _ _))
      rw [N_del_left hw] at e
      exact ⟨e.trans e'⟩
    · rw [N_skip hK h]
      exact ⟨e'⟩

open Classical in
/-- The faces with value at most `q`. -/
noncomputable def below (K : Finset (Finset V)) (g : Finset V → Q) (q : Q) : Finset (Finset V) := K.filter fun σ => σ.Nonempty → g σ ≤ q

theorem mem_below {K : Finset (Finset V)} {g : Finset V → Q} {q : Q} {σ : Finset V} :
    σ ∈ below K g q ↔ σ ∈ K ∧ (σ.Nonempty → g σ ≤ q) := by
  classical
  unfold below; rw [Finset.mem_filter]

theorem below_cx {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (q : Q) : IsComplex (below K g q) :=
  ⟨mem_below.2 ⟨hK.1, by simp⟩, fun s hs t hts => mem_below.2 ⟨hK.2 s (mem_below.1 hs).1 t hts, fun hne =>
    (hg t s hts (mem_below.1 hs).1 hne).trans ((mem_below.1 hs).2 (hne.mono hts))⟩⟩

theorem N_bot {K : Finset (Finset V)} {g : Finset V → Q} {A : Finset V} (hA : ∀ σ ∈ K, σ ⊆ A) :
    N K g A ∅ ∅ = K.image fun s => s.image Sum.inl := by
  ext s
  rw [mem_N, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    rw [Finset.union_empty] at h3
    refine ⟨_, h3, ?_⟩
    ext x
    rcases x with v | q
    · simp
    · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
      intro h
      exact Finset.notMem_empty q (h2 (Finset.mem_toRight.2 h))
  · rintro ⟨σ, hσ, rfl⟩
    have e1 : (σ.image (Sum.inl : V → V ⊕ Q)).toLeft = σ := by ext; simp
    have e2 : (σ.image (Sum.inl : V → V ⊕ Q)).toRight = ∅ := by ext; simp
    rw [e1, e2]
    exact ⟨⟨hA σ hσ, subset_rfl⟩, by simpa using hσ, by simp, by simp⟩

theorem right_equiv (n : ℕ) : ∀ {K : Finset (Finset V)} (_ : IsComplex K) {g : Finset V → Q} (_ : Mono K g) {A : Finset V}
    (_ : ∀ σ ∈ K, σ ⊆ A) (S : Finset Q), S.card = n → (∀ q ∈ S, ContractibleSpace (R (below K g q))) →
      Nonempty (R (N K g A S ∅) ≃ₕ R (N K g A ∅ ∅)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hK g hg A hA S hn hc
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    obtain ⟨q, hq, hmax⟩ := S.exists_maximal hS
    have hmax' : ∀ p ∈ S, q ≤ p → p = q := fun p hp h => le_antisymm (hmax hp h) h
    have hdel : ((N K g A S ∅).filter fun s => Sum.inr q ∉ s) = N K g A (S.erase q) ∅ := by
      ext s
      rw [Finset.mem_filter, mem_N, mem_N]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, fun p hp => Finset.mem_erase.2 ⟨fun h => h4 (h ▸ Finset.mem_toRight.1 hp), h2 hp⟩⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨h1, h2.trans (Finset.erase_subset _ _)⟩, h3⟩, fun h => (Finset.mem_erase.1 (h2 (Finset.mem_toRight.2 h))).1 rfl⟩
    have hlink : ((N K g A S ∅).filter fun s => Sum.inr q ∉ s ∧ insert (Sum.inr q) s ∈ N K g A S ∅) =
        N (below K g q) g A (S.filter fun p => p < q) ∅ := by
      ext s
      rw [Finset.mem_filter, mem_N, mem_N, mem_N, toLeft_ins_inr, toRight_ins_inr, mem_below]
      simp only [Finset.union_empty]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, h6, -, -, h7, h8⟩
        refine ⟨⟨h1, fun p hp => Finset.mem_filter.2 ⟨h2 hp, ?_⟩⟩, ⟨h3, fun hne => h8 hne q (Finset.mem_insert_self _ _)⟩, h4, h5⟩
        have hne : p ≠ q := fun h => h6 (h ▸ Finset.mem_toRight.1 hp)
        rcases h7 (Finset.mem_coe.2 (Finset.mem_insert_of_mem hp)) (Finset.mem_coe.2 (Finset.mem_insert_self q _)) hne with h | h
        · exact lt_of_le_of_ne h hne
        · exact absurd (hmax' p (h2 hp) h) hne
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h3'⟩, h4, h5⟩
        refine ⟨⟨⟨h1, h2.trans (Finset.filter_subset _ _)⟩, h3, h4, h5⟩, fun h => ?_,
          ⟨h1, Finset.insert_subset hq (h2.trans (Finset.filter_subset _ _))⟩, h3, ?_, fun hne p hp => ?_⟩
        · exact lt_irrefl q (Finset.mem_filter.1 (h2 (Finset.mem_toRight.2 h))).2
        · rw [Finset.coe_insert]
          exact h4.insert fun b hb _ => Or.inr (Finset.mem_filter.1 (h2 hb)).2.le
        · rcases Finset.mem_insert.1 hp with rfl | h
          · exact h3' hne
          · exact h5 hne p h
    have hlt : (S.filter fun p => p < q).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨q, hq, lt_irrefl q⟩)
    have hgq : Mono (below K g q) g := fun σ τ h hτ => hg σ τ h (mem_below.1 hτ).1
    have hAq : ∀ σ ∈ below K g q, σ ⊆ A := fun σ hσ => hA σ (mem_below.1 hσ).1
    obtain ⟨e⟩ := ih _ hlt (below_cx hK hg q) hgq hAq (S.filter fun p => p < q) rfl (by
      intro p hp
      have e : below (below K g q) g p = below K g p := by
        ext σ
        rw [mem_below, mem_below, mem_below]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hne => (h.2 hne).trans (Finset.mem_filter.1 hp).2.le⟩, h.2⟩⟩
      rw [e]
      exact hc p (Finset.mem_filter.1 hp).1)
    have hcl : ContractibleSpace (R (N (below K g q) g A (S.filter fun p => p < q) ∅)) := by
      have h1 := hc q hq
      have h2 : ContractibleSpace (R (N (below K g q) g A ∅ ∅)) := by
        rw [N_bot hAq]
        exact (relabel Sum.inl_injective _).contractibleSpace
      exact e.contractibleSpace
    obtain ⟨e1⟩ := removal (N_cx hK hg A S hK.1) (Sum.inr q) (by rw [hlink]; exact hcl)
    rw [hdel] at e1
    obtain ⟨e2⟩ := ih _ (by rw [← hn]; exact Finset.card_lt_card (Finset.erase_ssubset hq)) hK hg hA (S.erase q) rfl
      fun p hp => hc p (Finset.mem_of_mem_erase hp)
    exact ⟨e1.trans e2⟩

open Classical in
/-- The order complex: the finite chains. -/
noncomputable def chains (Q : Type) [PartialOrder Q] [Fintype Q] : Finset (Finset Q) :=
  Finset.univ.powerset.filter fun s => IsChain (· ≤ ·) (s : Set Q)

/-- a monotone map `g` from the nonempty faces of a finite complex to a finite poset, such that for every
`q` the subcomplex of the faces with value at most `q` is contractible, is a homotopy equivalence onto the order complex. -/
theorem fibre [Fintype Q] {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g)
    (hc : ∀ q, ContractibleSpace (R (below K g q))) : Nonempty (R K ≃ₕ R (chains Q)) := by
  classical
  have hA : ∀ σ ∈ K, σ ⊆ K.biUnion id := fun σ hσ v hv => Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩
  obtain ⟨e1⟩ := right_equiv _ hK hg hA Finset.univ rfl fun q _ => hc q
  obtain ⟨e2⟩ := left_equiv hK hg (K.biUnion id)
  have e3 : N K g ∅ Finset.univ ∅ = (chains Q).image fun s => s.image Sum.inr := by
    ext s
    rw [mem_N, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h4, -⟩
      refine ⟨s.toRight, Finset.mem_filter.2 ⟨by simp, h4⟩, ?_⟩
      ext x
      rcases x with v | q
      · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
        intro h
        exact Finset.notMem_empty v (h1 (Finset.mem_toLeft.2 h))
      · simp
    · rintro ⟨σ, hσ, rfl⟩
      have e1 : (σ.image (Sum.inr : Q → V ⊕ Q)).toRight = σ := by ext; simp
      have e2 : (σ.image (Sum.inr : Q → V ⊕ Q)).toLeft = ∅ := by ext; simp
      rw [e1, e2]
      exact ⟨by simp, by simpa using hK.1, (Finset.mem_filter.1 hσ).2, by simp⟩
  rw [N_bot hA] at e1
  rw [e3] at e2
  exact ⟨(relabel Sum.inl_injective K).symm.toHomotopyEquiv.trans (e1.symm.trans (e2.trans (relabel Sum.inr_injective _).toHomotopyEquiv))⟩

end Fibre

end S9Top

/-! A finite complex whose simplicial fan has a convex support inside an open half space is contractible. -/

namespace S9Top

open Finset F1 Topology
open scoped ContinuousMap

variable {V B : Type} [DecidableEq V] [Fintype B]

theorem conv_contr {K : Finset (Finset V)} (hK : IsComplex K) (p : V → (B →₀ ℝ)) (φ : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ σ ∈ K, ∀ v ∈ σ, 0 < φ (p v))
    (huniq : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∑ v ∈ σ, t v • p v = ∑ v ∈ τ, t' v • p v → t = t')
    (hadd : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∃ ρ ∈ K, ∃ r : V → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ ρ → r v = 0) ∧ ∑ v ∈ ρ, r v • p v = ∑ v ∈ σ, t v • p v + ∑ v ∈ τ, t' v • p v)
    (hne : ∃ v, {v} ∈ K) : ContractibleSpace (R K) := by
  classical
  set U := K.biUnion id with hU
  have hsub : ∀ σ ∈ K, σ ⊆ U := fun σ hσ v hv => Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩
  let S : (V → ℝ) → (B →₀ ℝ) := fun t => ∑ v ∈ U, t v • p v
  have hS : ∀ σ ∈ K, ∀ t : V → ℝ, (∀ v, v ∉ σ → t v = 0) → S t = ∑ v ∈ σ, t v • p v := by
    intro σ hσ t ht
    exact (Finset.sum_subset (hsub σ hσ) fun v _ hv => by rw [ht v hv, zero_smul]).symm
  have hSs : ∀ (a : ℝ) t, S (fun v => a * t v) = a • S t := by
    intro a t
    change ∑ v ∈ U, (a * t v) • p v = a • ∑ v ∈ U, t v • p v
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_smul _ _ _
  have hpos : ∀ t ∈ P5C511S.Realization K, 0 < φ (S t) := by
    rintro t ⟨h0, σ, hσ, hz, h1⟩
    rw [hS σ hσ t hz, map_sum]
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ σ, 0 < t v := by
      by_contra h
      push Not at h
      have : ∑ v ∈ σ, t v ≤ 0 := Finset.sum_nonpos h
      linarith
    refine Finset.sum_pos' (fun w hw => ?_) ⟨v, hv, ?_⟩
    · rw [map_smul, smul_eq_mul]; exact mul_nonneg (h0 w) (hφ σ hσ w hw).le
    · rw [map_smul, smul_eq_mul]; exact mul_pos hv' (hφ σ hσ v hv)
  let C : Set (B → ℝ) := {x | ∃ σ ∈ K, ∃ t : V → ℝ, (∀ v, 0 ≤ t v) ∧ (∀ v, v ∉ σ → t v = 0) ∧ x = ⇑(S t) ∧ φ (S t) = 1}
  have hmem : ∀ t ∈ P5C511S.Realization K, ⇑((φ (S t))⁻¹ • S t) ∈ C := by
    intro t ht
    have hp := hpos t ht
    obtain ⟨h0, σ, hσ, hz, h1⟩ := ht
    refine ⟨σ, hσ, fun v => (φ (S t))⁻¹ * t v, fun v => mul_nonneg (inv_nonneg.2 hp.le) (h0 v), fun v hv => by simp only [hz v hv, mul_zero], ?_, ?_⟩
    · exact congrArg _ (hSs _ _).symm
    · rw [hSs, map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  have hCc : Convex ℝ C := by
    rintro x ⟨σ, hσ, t, h0, hz, rfl, h1⟩ y ⟨τ, hτ, t', h0', hz', rfl, h1'⟩ a b ha hb hab
    obtain ⟨ρ, hρ, r, k0, kz, ke⟩ := hadd σ hσ τ hτ (fun v => a * t v) (fun v => b * t' v) (fun v => mul_nonneg ha (h0 v))
      (fun v => mul_nonneg hb (h0' v)) (fun v hv => by simp only [hz v hv, mul_zero]) (fun v hv => by simp only [hz' v hv, mul_zero])
    have e : S r = a • S t + b • S t' := by
      rw [hS ρ hρ r kz, ke, ← hSs, ← hSs, hS σ hσ _ fun v hv => by simp only [hz v hv, mul_zero], hS τ hτ _ fun v hv => by simp only [hz' v hv, mul_zero]]
    refine ⟨ρ, hρ, r, k0, kz, ?_, ?_⟩
    · rw [e]; rfl
    · rw [e, map_add, map_smul, map_smul, h1, h1', smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  let F : R K → C := fun t => ⟨_, hmem t.1 t.2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i, Continuous fun t : R K => (S t.1) i := by
      intro i
      have e : (fun t : R K => (S t.1) i) = fun t : R K => ∑ v ∈ U, t.1 v * p v i := by
        funext t
        change (∑ v ∈ U, t.1 v • p v) i = _
        rw [Finsupp.finsetSum_apply]
        rfl
      rw [e]
      exact continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).mul continuous_const
    have hc' : Continuous fun t : R K => φ (S t.1) := by
      have e : (fun t : R K => φ (S t.1)) = fun t : R K => ∑ v ∈ U, t.1 v * φ (p v) := by
        funext t
        change φ (∑ v ∈ U, t.1 v • p v) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
      rw [e]
      exact continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).mul continuous_const
    refine continuous_pi fun i => ?_
    exact (hc'.inv₀ fun t => (hpos t.1 t.2).ne').mul (hc i)
  have hinj : Function.Injective F := by
    intro s t h
    have hs := hpos s.1 s.2
    have ht := hpos t.1 t.2
    have h' : (φ (S s.1))⁻¹ • S s.1 = (φ (S t.1))⁻¹ • S t.1 := DFunLike.coe_injective (congrArg Subtype.val h)
    obtain ⟨h0, σ, hσ, hz, h1⟩ := s.2
    obtain ⟨h0', τ, hτ, hz', h1'⟩ := t.2
    have hq := huniq σ hσ τ hτ (fun v => (φ (S s.1))⁻¹ * s.1 v) (fun v => (φ (S t.1))⁻¹ * t.1 v)
      (fun v => mul_nonneg (inv_nonneg.2 hs.le) (h0 v)) (fun v => mul_nonneg (inv_nonneg.2 ht.le) (h0' v))
      (fun v hv => by simp only [hz v hv, mul_zero]) (fun v hv => by simp only [hz' v hv, mul_zero])
      (by rw [← hS σ hσ _ fun v hv => by simp only [hz v hv, mul_zero], ← hS τ hτ _ fun v hv => by simp only [hz' v hv, mul_zero], hSs, hSs, h'])
    have hsum : ∀ (x : R K), ∑ v ∈ U, x.1 v = 1 := by
      intro x
      obtain ⟨-, ρ, hρ, kz, k1⟩ := x.2
      rw [← k1]
      exact (Finset.sum_subset (hsub ρ hρ) fun v _ hv => kz v hv).symm
    have hc : (φ (S s.1))⁻¹ = (φ (S t.1))⁻¹ := by
      have e := congrArg (fun f : V → ℝ => ∑ v ∈ U, f v) hq
      simp only [← Finset.mul_sum, hsum, mul_one] at e
      exact e
    refine Subtype.ext (funext fun v => ?_)
    have e := congrFun hq v
    simp only [hc] at e
    exact mul_left_cancel₀ (inv_ne_zero ht.ne') e
  have hsurj : Function.Surjective F := by
    rintro ⟨x, σ, hσ, t, h0, hz, rfl, h1⟩
    have hT : 0 < ∑ v ∈ σ, t v := by
      rcases (Finset.sum_nonneg fun v (_ : v ∈ σ) => h0 v).lt_or_eq with h | h
      · exact h
      · exfalso
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h0 v).1 h.symm
        rw [hS σ hσ t hz, Finset.sum_eq_zero fun v hv => by rw [h2 v hv, zero_smul], map_zero] at h1
        exact zero_ne_one h1
    set T := ∑ v ∈ σ, t v
    refine ⟨⟨fun v => T⁻¹ * t v, fun v => mul_nonneg (inv_nonneg.2 hT.le) (h0 v), σ, hσ, fun v hv => by simp only [hz v hv, mul_zero], ?_⟩, ?_⟩
    · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hT.ne'
    · refine Subtype.ext ?_
      change ⇑((φ (S fun v => T⁻¹ * t v))⁻¹ • S fun v => T⁻¹ * t v) = ⇑(S t)
      rw [hSs, map_smul, h1, smul_eq_mul, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have := R_compact hK
  have hh := hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)
  have hCn : C.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    refine ⟨_, hmem (fun w => if w = v then 1 else 0) ⟨fun w => by dsimp only; split_ifs <;> norm_num, {v}, hv, fun w hw => if_neg fun h => hw (by simp [h]), by simp⟩⟩
  have := hCc.contractibleSpace hCn
  exact hh.contractibleSpace

end S9Top

/-! The part of a convex fan near a face and below a hyperplane through the face: the faces with all vertices below form a contractible complex. -/

namespace S9Top

open Finset F1 Topology
open scoped ContinuousMap

variable {V B : Type} [DecidableEq V] [Fintype B]

theorem conv_homeo {K : Finset (Finset V)} (hK : IsComplex K) (p : V → (B →₀ ℝ)) (φ : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ σ ∈ K, ∀ v ∈ σ, 0 < φ (p v))
    (huniq : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∑ v ∈ σ, t v • p v = ∑ v ∈ τ, t' v • p v → t = t')
    (hadd : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∃ ρ ∈ K, ∃ r : V → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ ρ → r v = 0) ∧ ∑ v ∈ ρ, r v • p v = ∑ v ∈ σ, t v • p v + ∑ v ∈ τ, t' v • p v) :
    ∃ C : Set (B → ℝ), Convex ℝ C ∧ ∃ h : R K ≃ₜ C, ∀ t : R K, (h t).1 =
      ⇑((φ (∑ v ∈ K.biUnion id, t.1 v • p v))⁻¹ • ∑ v ∈ K.biUnion id, t.1 v • p v) := by
  classical
  set U := K.biUnion id with hU
  have hsub : ∀ σ ∈ K, σ ⊆ U := fun σ hσ v hv => Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩
  let S : (V → ℝ) → (B →₀ ℝ) := fun t => ∑ v ∈ U, t v • p v
  have hS : ∀ σ ∈ K, ∀ t : V → ℝ, (∀ v, v ∉ σ → t v = 0) → S t = ∑ v ∈ σ, t v • p v := by
    intro σ hσ t ht
    exact (Finset.sum_subset (hsub σ hσ) fun v _ hv => by rw [ht v hv, zero_smul]).symm
  have hSs : ∀ (a : ℝ) t, S (fun v => a * t v) = a • S t := by
    intro a t
    change ∑ v ∈ U, (a * t v) • p v = a • ∑ v ∈ U, t v • p v
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_smul _ _ _
  have hpos : ∀ t ∈ P5C511S.Realization K, 0 < φ (S t) := by
    rintro t ⟨h0, σ, hσ, hz, h1⟩
    rw [hS σ hσ t hz, map_sum]
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ σ, 0 < t v := by
      by_contra h
      push Not at h
      have : ∑ v ∈ σ, t v ≤ 0 := Finset.sum_nonpos h
      linarith
    refine Finset.sum_pos' (fun w hw => ?_) ⟨v, hv, ?_⟩
    · rw [map_smul, smul_eq_mul]; exact mul_nonneg (h0 w) (hφ σ hσ w hw).le
    · rw [map_smul, smul_eq_mul]; exact mul_pos hv' (hφ σ hσ v hv)
  let C : Set (B → ℝ) := {x | ∃ σ ∈ K, ∃ t : V → ℝ, (∀ v, 0 ≤ t v) ∧ (∀ v, v ∉ σ → t v = 0) ∧ x = ⇑(S t) ∧ φ (S t) = 1}
  have hmem : ∀ t ∈ P5C511S.Realization K, ⇑((φ (S t))⁻¹ • S t) ∈ C := by
    intro t ht
    have hp := hpos t ht
    obtain ⟨h0, σ, hσ, hz, h1⟩ := ht
    refine ⟨σ, hσ, fun v => (φ (S t))⁻¹ * t v, fun v => mul_nonneg (inv_nonneg.2 hp.le) (h0 v), fun v hv => by simp only [hz v hv, mul_zero], ?_, ?_⟩
    · exact congrArg _ (hSs _ _).symm
    · rw [hSs, map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  have hCc : Convex ℝ C := by
    rintro x ⟨σ, hσ, t, h0, hz, rfl, h1⟩ y ⟨τ, hτ, t', h0', hz', rfl, h1'⟩ a b ha hb hab
    obtain ⟨ρ, hρ, r, k0, kz, ke⟩ := hadd σ hσ τ hτ (fun v => a * t v) (fun v => b * t' v) (fun v => mul_nonneg ha (h0 v))
      (fun v => mul_nonneg hb (h0' v)) (fun v hv => by simp only [hz v hv, mul_zero]) (fun v hv => by simp only [hz' v hv, mul_zero])
    have e : S r = a • S t + b • S t' := by
      rw [hS ρ hρ r kz, ke, ← hSs, ← hSs, hS σ hσ _ fun v hv => by simp only [hz v hv, mul_zero], hS τ hτ _ fun v hv => by simp only [hz' v hv, mul_zero]]
    refine ⟨ρ, hρ, r, k0, kz, ?_, ?_⟩
    · rw [e]; rfl
    · rw [e, map_add, map_smul, map_smul, h1, h1', smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  let F : R K → C := fun t => ⟨_, hmem t.1 t.2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i, Continuous fun t : R K => (S t.1) i := by
      intro i
      have e : (fun t : R K => (S t.1) i) = fun t : R K => ∑ v ∈ U, t.1 v * p v i := by
        funext t
        change (∑ v ∈ U, t.1 v • p v) i = _
        rw [Finsupp.finsetSum_apply]
        rfl
      rw [e]
      exact continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).mul continuous_const
    have hc' : Continuous fun t : R K => φ (S t.1) := by
      have e : (fun t : R K => φ (S t.1)) = fun t : R K => ∑ v ∈ U, t.1 v * φ (p v) := by
        funext t
        change φ (∑ v ∈ U, t.1 v • p v) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
      rw [e]
      exact continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).mul continuous_const
    refine continuous_pi fun i => ?_
    exact (hc'.inv₀ fun t => (hpos t.1 t.2).ne').mul (hc i)
  have hinj : Function.Injective F := by
    intro s t h
    have hs := hpos s.1 s.2
    have ht := hpos t.1 t.2
    have h' : (φ (S s.1))⁻¹ • S s.1 = (φ (S t.1))⁻¹ • S t.1 := DFunLike.coe_injective (congrArg Subtype.val h)
    obtain ⟨h0, σ, hσ, hz, h1⟩ := s.2
    obtain ⟨h0', τ, hτ, hz', h1'⟩ := t.2
    have hq := huniq σ hσ τ hτ (fun v => (φ (S s.1))⁻¹ * s.1 v) (fun v => (φ (S t.1))⁻¹ * t.1 v)
      (fun v => mul_nonneg (inv_nonneg.2 hs.le) (h0 v)) (fun v => mul_nonneg (inv_nonneg.2 ht.le) (h0' v))
      (fun v hv => by simp only [hz v hv, mul_zero]) (fun v hv => by simp only [hz' v hv, mul_zero])
      (by rw [← hS σ hσ _ fun v hv => by simp only [hz v hv, mul_zero], ← hS τ hτ _ fun v hv => by simp only [hz' v hv, mul_zero], hSs, hSs, h'])
    have hsum : ∀ (x : R K), ∑ v ∈ U, x.1 v = 1 := by
      intro x
      obtain ⟨-, ρ, hρ, kz, k1⟩ := x.2
      rw [← k1]
      exact (Finset.sum_subset (hsub ρ hρ) fun v _ hv => kz v hv).symm
    have hc : (φ (S s.1))⁻¹ = (φ (S t.1))⁻¹ := by
      have e := congrArg (fun f : V → ℝ => ∑ v ∈ U, f v) hq
      simp only [← Finset.mul_sum, hsum, mul_one] at e
      exact e
    refine Subtype.ext (funext fun v => ?_)
    have e := congrFun hq v
    simp only [hc] at e
    exact mul_left_cancel₀ (inv_ne_zero ht.ne') e
  have hsurj : Function.Surjective F := by
    rintro ⟨x, σ, hσ, t, h0, hz, rfl, h1⟩
    have hT : 0 < ∑ v ∈ σ, t v := by
      rcases (Finset.sum_nonneg fun v (_ : v ∈ σ) => h0 v).lt_or_eq with h | h
      · exact h
      · exfalso
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h0 v).1 h.symm
        rw [hS σ hσ t hz, Finset.sum_eq_zero fun v hv => by rw [h2 v hv, zero_smul], map_zero] at h1
        exact zero_ne_one h1
    set T := ∑ v ∈ σ, t v
    refine ⟨⟨fun v => T⁻¹ * t v, fun v => mul_nonneg (inv_nonneg.2 hT.le) (h0 v), σ, hσ, fun v hv => by simp only [hz v hv, mul_zero], ?_⟩, ?_⟩
    · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hT.ne'
    · refine Subtype.ext ?_
      change ⇑((φ (S fun v => T⁻¹ * t v))⁻¹ • S fun v => T⁻¹ * t v) = ⇑(S t)
      rw [hSs, map_smul, h1, smul_eq_mul, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have := R_compact hK
  exact ⟨C, hCc, hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), fun t => rfl⟩

theorem retract_contr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y] (s : C(X, Y)) (r : C(Y, X))
    (h : ∀ x, r (s x) = x) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic Y).1 inferInstance
  refine ⟨r y, ?_⟩
  have h1 := (ContinuousMap.Homotopic.refl r).comp (hy.comp (ContinuousMap.Homotopic.refl s))
  have e : r.comp ((ContinuousMap.id Y).comp s) = ContinuousMap.id X := ContinuousMap.ext h
  rw [e] at h1
  exact h1

/-- `K` is a complex whose fan (rays `p v`) has a convex support in the half space `φ > 0`, `f0` a face in the hyperplane `ψ = 0`. The faces `f` with
`ψ < 0` on all vertices and `f ∪ f0 ∈ K` form a contractible complex, if some vertex of `K` has `ψ < 0`. -/
theorem side_contr {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) (p : V → (B →₀ ℝ)) (φ ψ : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ σ ∈ K, ∀ v ∈ σ, 0 < φ (p v))
    (huniq : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∑ v ∈ σ, t v • p v = ∑ v ∈ τ, t' v • p v → t = t')
    (hadd : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∃ ρ ∈ K, ∃ r : V → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ ρ → r v = 0) ∧ ∑ v ∈ ρ, r v • p v = ∑ v ∈ σ, t v • p v + ∑ v ∈ τ, t' v • p v)
    {f0 : Finset V} (hf0 : f0 ∈ K) (h0ne : f0.Nonempty) (h0 : ∀ v ∈ f0, ψ (p v) = 0)
    (hLK : ∀ f, f ∈ L ↔ f ∪ f0 ∈ K ∧ ∀ v ∈ f, ψ (p v) < 0) (hv0 : ∃ v, {v} ∈ K ∧ ψ (p v) < 0) : ContractibleSpace (R L) := by
  classical
  obtain ⟨C, hC, h, hh⟩ := conv_homeo hK p φ hφ huniq hadd
  set U := K.biUnion id with hU
  have hsub : ∀ σ ∈ K, σ ⊆ U := fun σ hσ v hv => Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩
  let ψ' : (B → ℝ) →ₗ[ℝ] ℝ := ψ.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap
  have hψ' : ∀ x : B →₀ ℝ, ψ' ⇑x = ψ x := fun x => congrArg ψ ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm_apply_apply x)
  have hψc : Continuous ψ' := ψ'.continuous_of_finiteDimensional
  -- values of `φ`, `ψ` at the image of a point
  have hφS : ∀ t : R K, 0 < φ (∑ v ∈ U, t.1 v • p v) := by
    rintro ⟨t, k0, σ, hσ, hz, h1⟩
    rw [map_sum]
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ σ, 0 < t v := by
      by_contra hcon
      push Not at hcon
      have : ∑ v ∈ σ, t v ≤ 0 := Finset.sum_nonpos hcon
      linarith
    refine Finset.sum_pos' (fun w hw => ?_) ⟨v, hsub σ hσ hv, ?_⟩
    · rw [map_smul, smul_eq_mul]
      by_cases hw' : w ∈ σ
      · exact mul_nonneg (k0 w) (hφ σ hσ w hw').le
      · change 0 ≤ t w * _; rw [hz w hw', zero_mul]
    · rw [map_smul, smul_eq_mul]; exact mul_pos hv' (hφ σ hσ v hv)
  have hψh : ∀ t : R K, ψ' (h t).1 = (φ (∑ v ∈ U, t.1 v • p v))⁻¹ * ∑ v ∈ U, t.1 v * ψ (p v) := by
    intro t
    have e : ψ (∑ v ∈ U, t.1 v • p v) = ∑ v ∈ U, t.1 v * ψ (p v) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    rw [hh, hψ', map_smul, smul_eq_mul, e]
  have hneg : ∀ t : R K, ψ' (h t).1 < 0 ↔ ∑ v ∈ U, t.1 v * ψ (p v) < 0 := by
    intro t
    rw [hψh]
    have := inv_pos.2 (hφS t)
    constructor
    · intro hlt; by_contra hcon; exact absurd hlt (not_lt.2 (mul_nonneg this.le (not_lt.1 hcon)))
    · exact fun hlt => mul_neg_of_pos_of_neg this hlt
  -- the barycentre of `f0` and the open star
  have hcard : (0 : ℝ) < f0.card := by exact_mod_cast h0ne.card_pos
  let b0 : V → ℝ := fun v => if v ∈ f0 then (f0.card : ℝ)⁻¹ else 0
  have hb0 : ∀ v, 0 ≤ b0 v := fun v => by dsimp only [b0]; split_ifs; exacts [(inv_pos.2 hcard).le, le_rfl]
  have hb1 : ∑ v ∈ f0, b0 v = 1 := by
    rw [Finset.sum_congr rfl fun v hv => if_pos hv, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  let b : R K := ⟨b0, hb0, f0, hf0, fun v hv => if_neg hv, hb1⟩
  let O : Set (R K) := {t | ∀ v ∈ f0, 0 < t.1 v}
  have hO : IsOpen O := by
    have e : O = ⋂ v ∈ f0, {t : R K | 0 < t.1 v} := by ext t; simp [O]
    rw [e]
    exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have hbO : b ∈ O := fun v hv => by change 0 < b0 v; dsimp only [b0]; rw [if_pos hv]; exact inv_pos.2 hcard
  have hO' : h '' O ∈ 𝓝 (h b) := (h.isOpenMap O hO).mem_nhds ⟨b, hbO, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO'
  let D : Set (B → ℝ) := (C ∩ Metric.ball (h b).1 ε) ∩ {y | ψ' y < 0}
  have hDc : Convex ℝ D := (hC.inter (convex_ball _ _)).inter (convex_halfSpace_lt ψ'.isLinear 0)
  have hψb : ψ' (h b).1 = 0 := by
    refine (?_ : ∑ v ∈ U, b.1 v * ψ (p v) = 0 → _) ?_
    · intro e; rw [hψh, e, mul_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    change b0 v * _ = 0
    dsimp only [b0]
    split_ifs with hv
    · rw [h0 v hv, mul_zero]
    · rw [zero_mul]
  -- a point of `D`
  have hDn : D.Nonempty := by
    obtain ⟨v, hv, hvn⟩ := hv0
    let e : R K := ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, {v}, hv,
      fun w hw => if_neg fun h => hw (by simp [h]), by simp⟩
    have he : ψ' (h e).1 < 0 := by
      rw [hneg, Finset.sum_eq_single v]
      · simpa [e] using hvn
      · intro w _ hw; simp [e, hw]
      · exact fun h => absurd (hsub _ hv (Finset.mem_singleton_self v)) h
    have hc : Filter.Tendsto (fun s : ℝ => (1 - s) • (h b).1 + s • (h e).1) (𝓝[>] 0) (𝓝 (h b).1) := by
      have : Continuous fun s : ℝ => (1 - s) • (h b).1 + s • (h e).1 := by fun_prop
      have h2 := this.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h1 := hc.eventually (Metric.ball_mem_nhds _ hε)
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hs0 : (0 : ℝ) < s := hs3
    refine ⟨_, ⟨hC (h b).2 (h e).2 (by linarith) hs0.le (by ring), hs1⟩, ?_⟩
    change ψ' _ < 0
    rw [map_add, map_smul, map_smul, hψb, smul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hs0 he
  have hDcon : ContractibleSpace D := hDc.contractibleSpace hDn
  -- the retraction
  let inv : D → R K := fun y => h.symm ⟨y.1, y.2.1.1⟩
  have hinvc : Continuous inv := h.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hhi : ∀ y : D, (h (inv y)).1 = y.1 := fun y => congrArg Subtype.val (h.apply_symm_apply _)
  have hiO : ∀ y : D, inv y ∈ O := by
    intro y
    obtain ⟨t, ht, e⟩ := hball (show (⟨y.1, y.2.1.1⟩ : C) ∈ Metric.ball (h b) ε from y.2.1.2)
    have : inv y = t := by change h.symm _ = t; rw [← e, h.symm_apply_apply]
    rw [this]; exact ht
  let ν : V → Prop := fun v => ψ (p v) < 0
  let T : (V → ℝ) → ℝ := fun t => ∑ v ∈ U with ν v, t v
  have hTpos : ∀ y : D, 0 < T (inv y).1 := by
    intro y
    have h1 : ψ' (h (inv y)).1 < 0 := by rw [hhi]; exact y.2.2
    rw [hneg] at h1
    by_contra hcon
    have hk0 := (inv y).2.1
    have h2 : ∀ v ∈ U.filter ν, (inv y).1 v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hk0 v).1
      (le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg fun v _ => hk0 v))
    refine absurd h1 (not_lt.2 (Finset.sum_nonneg fun v hv => ?_))
    by_cases hn : ν v
    · rw [h2 v (Finset.mem_filter.2 ⟨hv, hn⟩), zero_mul]
    · exact mul_nonneg (hk0 v) (not_lt.1 hn)
  let rf : (V → ℝ) → V → ℝ := fun t v => if ν v then (T t)⁻¹ * t v else 0
  have hr : ∀ y : D, rf (inv y).1 ∈ P5C511S.Realization L := by
    intro y
    have hT := hTpos y
    have hO1 := hiO y
    obtain ⟨k0, σ, hσ, hz, h1⟩ := (inv y).2
    refine ⟨fun v => ?_, σ.filter ν, (hLK _).2 ⟨hK.2 σ hσ _ ?_, fun v hv => (Finset.mem_filter.1 hv).2⟩, fun v hv => ?_, ?_⟩
    · dsimp only [rf]; split_ifs; exacts [mul_nonneg (inv_pos.2 hT).le (k0 v), le_rfl]
    · refine Finset.union_subset (Finset.filter_subset _ _) fun v hv => ?_
      by_contra hv'
      exact absurd (hO1 v hv) (by rw [hz v hv']; exact lt_irrefl _)
    · dsimp only [rf]
      split_ifs with hn
      · rw [hz v fun h => hv (Finset.mem_filter.2 ⟨h, hn⟩), mul_zero]
      · rfl
    · rw [Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).2, ← Finset.mul_sum]
      have e : ∑ v ∈ σ.filter ν, (inv y).1 v = T (inv y).1 :=
        Finset.sum_subset (Finset.filter_subset_filter _ (hsub σ hσ)) fun v hv hv' =>
          hz v fun h => hv' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hv).2⟩)
      rw [e, inv_mul_cancel₀ hT.ne']
  have hcoord : ∀ v, Continuous fun y : D => (inv y).1 v := fun v => (continuous_apply v).comp (continuous_subtype_val.comp hinvc)
  have hTc : Continuous fun y : D => T (inv y).1 := continuous_finsetSum _ fun v _ => hcoord v
  let r : C(D, R L) := ⟨fun y => ⟨rf (inv y).1, hr y⟩, Continuous.subtype_mk (continuous_pi fun v => by
    dsimp only [rf]
    by_cases hn : ν v
    · simp only [if_pos hn]; exact (hTc.inv₀ fun y => (hTpos y).ne').mul (hcoord v)
    · simp only [if_neg hn]; exact continuous_const) _⟩
  -- the section
  have hν0 : ∀ v ∈ f0, ¬ ν v := fun v hv h => by change ψ (p v) < 0 at h; rw [h0 v hv] at h; exact lt_irrefl _ h
  have hmix : ∀ (d : Set.Icc (0 : ℝ) 1) (u : R L), (fun v => (1 - d.1) * b0 v + d.1 * u.1 v) ∈ P5C511S.Realization K := by
    rintro ⟨d, hd0, hd1⟩ ⟨u, k0, τ, hτ, hz, h1⟩
    have hτ' := (hLK τ).1 hτ
    have hdis : Disjoint τ f0 := Finset.disjoint_left.2 fun v hv hv' => hν0 v hv' (hτ'.2 v hv)
    refine ⟨fun v => add_nonneg (mul_nonneg (by linarith) (hb0 v)) (mul_nonneg hd0 (k0 v)), τ ∪ f0, hτ'.1, fun v hv => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hv
      change (1 - d) * b0 v + d * u v = 0
      rw [hz v hv.1, show b0 v = 0 from if_neg hv.2]; ring
    · change ∑ v ∈ τ ∪ f0, ((1 - d) * b0 v + d * u v) = 1
      have e1 : ∑ v ∈ τ, b0 v = 0 := Finset.sum_eq_zero fun v hv => if_neg (Finset.disjoint_left.1 hdis hv)
      have e2 : ∑ v ∈ f0, u v = 0 := Finset.sum_eq_zero fun v hv => hz v (Finset.disjoint_right.1 hdis hv)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_union hdis, Finset.sum_union hdis, hb1, e1, e2]
      have h1' : ∑ v ∈ τ, u v = 1 := h1
      rw [h1']; ring
  let mix : Set.Icc (0 : ℝ) 1 × R L → R K := fun x => ⟨_, hmix x.1 x.2⟩
  have hmixc : Continuous mix := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    have a1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × R L => x.1.1 := continuous_subtype_val.comp continuous_fst
    have a2 : Continuous fun x : Set.Icc (0 : ℝ) 1 × R L => x.2.1 v := (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub a1).mul continuous_const).add (a1.mul a2)
  have := R_compact hL
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hev : ∀ᶠ d in 𝓝 z, ∀ u ∈ (Set.univ : Set (R L)), (h (mix (d, u))).1 ∈ Metric.ball (h b).1 ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have hc : Continuous fun x : Set.Icc (0 : ℝ) 1 × R L => (h (mix x)).1 := continuous_subtype_val.comp (h.continuous.comp hmixc)
    have e : mix (z, u) = b := Subtype.ext (funext fun v => by change (1 - (0 : ℝ)) * b0 v + 0 * u.1 v = b0 v; ring)
    refine hc.continuousAt.eventually_mem ?_
    rw [e]; exact Metric.ball_mem_nhds _ hε
  obtain ⟨d, hd, hd0⟩ : ∃ d : Set.Icc (0 : ℝ) 1, (∀ u ∈ (Set.univ : Set (R L)), (h (mix (d, u))).1 ∈ Metric.ball (h b).1 ε) ∧ 0 < d.1 := by
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨⟨min (η / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩, hη' ?_, lt_min (by linarith) one_pos⟩
    change dist (min (η / 2) 1) 0 < η
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs : ∀ u : R L, (h (mix (d, u))).1 ∈ D := by
    intro u
    refine ⟨⟨(h _).2, hd u (Set.mem_univ u)⟩, ?_⟩
    change ψ' _ < 0
    rw [hneg]
    obtain ⟨k0, τ, hτ, hz, h1⟩ := u.2
    have hτ' := (hLK τ).1 hτ
    have e : ∑ v ∈ U, (mix (d, u)).1 v * ψ (p v) = d.1 * ∑ v ∈ τ, u.1 v * ψ (p v) := by
      rw [Finset.mul_sum]
      symm
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (fun v hv => hsub _ hτ'.1 (Finset.mem_union_left _ hv)) fun v _ hv => ?_)
      · change _ = ((1 - d.1) * b0 v + d.1 * u.1 v) * ψ (p v)
        rw [show b0 v = 0 from if_neg fun h => hν0 v h (hτ'.2 v hv)]; ring
      · change ((1 - d.1) * b0 v + d.1 * u.1 v) * ψ (p v) = 0
        rw [hz v hv]
        by_cases hv' : v ∈ f0
        · rw [h0 v hv', mul_zero]
        · rw [show b0 v = 0 from if_neg hv']; ring
    rw [e]
    refine mul_neg_of_pos_of_neg hd0 ?_
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ τ, 0 < u.1 v := by
      by_contra hcon
      push Not at hcon
      have : ∑ v ∈ τ, u.1 v ≤ 0 := Finset.sum_nonpos hcon
      linarith
    exact Finset.sum_neg' (fun w hw => mul_nonpos_of_nonneg_of_nonpos (k0 w) (hτ'.2 w hw).le) ⟨v, hv, mul_neg_of_pos_of_neg hv' (hτ'.2 v hv)⟩
  let s : C(R L, D) := ⟨fun u => ⟨_, hs u⟩, Continuous.subtype_mk (continuous_subtype_val.comp (h.continuous.comp (hmixc.comp (continuous_const.prodMk continuous_id)))) _⟩
  refine retract_contr s r fun u => Subtype.ext (funext fun v => ?_)
  have hi : inv (s u) = mix (d, u) := by
    change h.symm ⟨(h (mix (d, u))).1, _⟩ = _
    exact h.symm_apply_apply _
  change rf (inv (s u)).1 v = u.1 v
  rw [hi]
  obtain ⟨k0, τ, hτ, hz, h1⟩ := u.2
  have hτ' := (hLK τ).1 hτ
  have hval : ∀ w, ν w → (mix (d, u)).1 w = d.1 * u.1 w := by
    intro w hw
    change (1 - d.1) * b0 w + d.1 * u.1 w = _
    rw [show b0 w = 0 from if_neg fun h => hν0 w h hw]; ring
  have hTv : T (mix (d, u)).1 = d.1 := by
    change ∑ v ∈ U with ν v, (mix (d, u)).1 v = _
    rw [Finset.sum_congr rfl fun w hw => hval w (Finset.mem_filter.1 hw).2, ← Finset.mul_sum]
    have e : ∑ w ∈ U.filter ν, u.1 w = 1 := by
      rw [← h1]
      exact (Finset.sum_subset (fun w hw => Finset.mem_filter.2 ⟨hsub _ hτ'.1 (Finset.mem_union_left _ hw), hτ'.2 w hw⟩) fun w _ hw => hz w hw).symm
    rw [e, mul_one]
  dsimp only [rf]
  split_ifs with hn
  · rw [hTv, hval v hn, inv_mul_cancel_left₀ hd0.ne']
  · exact (hz v fun h => hn (hτ'.2 v h)).symm

/-- `K` is a complex whose fan (rays `p v`) has a convex support in the half space `φ > 0`, `f0` a face in the hyperplane `ψ = 0`. The faces `f` with
`ψ < 0` on all vertices and `f ∪ f0 ∈ K` form a contractible complex, if some vertex of `K` has `ψ < 0`. -/
theorem side_contr0 {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) (p : V → (B →₀ ℝ)) (φ ψ : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ σ ∈ K, ∀ v ∈ σ, 0 < φ (p v))
    (huniq : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∑ v ∈ σ, t v • p v = ∑ v ∈ τ, t' v • p v → t = t')
    (hadd : ∀ σ ∈ K, ∀ τ ∈ K, ∀ t t' : V → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∃ ρ ∈ K, ∃ r : V → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ ρ → r v = 0) ∧ ∑ v ∈ ρ, r v • p v = ∑ v ∈ σ, t v • p v + ∑ v ∈ τ, t' v • p v)
    (hLK : ∀ f, f ∈ L ↔ f ∈ K ∧ ∀ v ∈ f, ψ (p v) < 0) (hv0 : ∃ v, {v} ∈ K ∧ ψ (p v) < 0) : ContractibleSpace (R L) := by
  classical
  obtain ⟨C, hC, h, hh⟩ := conv_homeo hK p φ hφ huniq hadd
  set U := K.biUnion id with hU
  have hsub : ∀ σ ∈ K, σ ⊆ U := fun σ hσ v hv => Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩
  let ψ' : (B → ℝ) →ₗ[ℝ] ℝ := ψ.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap
  have hψ' : ∀ x : B →₀ ℝ, ψ' ⇑x = ψ x := fun x => congrArg ψ ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm_apply_apply x)
  have hψc : Continuous ψ' := ψ'.continuous_of_finiteDimensional
  -- values of `φ`, `ψ` at the image of a point
  have hφS : ∀ t : R K, 0 < φ (∑ v ∈ U, t.1 v • p v) := by
    rintro ⟨t, k0, σ, hσ, hz, h1⟩
    rw [map_sum]
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ σ, 0 < t v := by
      by_contra hcon
      push Not at hcon
      have : ∑ v ∈ σ, t v ≤ 0 := Finset.sum_nonpos hcon
      linarith
    refine Finset.sum_pos' (fun w hw => ?_) ⟨v, hsub σ hσ hv, ?_⟩
    · rw [map_smul, smul_eq_mul]
      by_cases hw' : w ∈ σ
      · exact mul_nonneg (k0 w) (hφ σ hσ w hw').le
      · change 0 ≤ t w * _; rw [hz w hw', zero_mul]
    · rw [map_smul, smul_eq_mul]; exact mul_pos hv' (hφ σ hσ v hv)
  have hψh : ∀ t : R K, ψ' (h t).1 = (φ (∑ v ∈ U, t.1 v • p v))⁻¹ * ∑ v ∈ U, t.1 v * ψ (p v) := by
    intro t
    have e : ψ (∑ v ∈ U, t.1 v • p v) = ∑ v ∈ U, t.1 v * ψ (p v) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    rw [hh, hψ', map_smul, smul_eq_mul, e]
  have hneg : ∀ t : R K, ψ' (h t).1 < 0 ↔ ∑ v ∈ U, t.1 v * ψ (p v) < 0 := by
    intro t
    rw [hψh]
    have := inv_pos.2 (hφS t)
    constructor
    · intro hlt; by_contra hcon; exact absurd hlt (not_lt.2 (mul_nonneg this.le (not_lt.1 hcon)))
    · exact fun hlt => mul_neg_of_pos_of_neg this hlt
  let D : Set (B → ℝ) := C ∩ {y | ψ' y < 0}
  have hDc : Convex ℝ D := hC.inter (convex_halfSpace_lt ψ'.isLinear 0)
  -- a point of `D`
  have hDn : D.Nonempty := by
    obtain ⟨v, hv, hvn⟩ := hv0
    let e : R K := ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, {v}, hv,
      fun w hw => if_neg fun h => hw (by simp [h]), by simp⟩
    have he : ψ' (h e).1 < 0 := by
      rw [hneg, Finset.sum_eq_single v]
      · simpa [e] using hvn
      · intro w _ hw; simp [e, hw]
      · exact fun h => absurd (hsub _ hv (Finset.mem_singleton_self v)) h
    exact ⟨_, (h e).2, he⟩
  have hDcon : ContractibleSpace D := hDc.contractibleSpace hDn
  -- the retraction
  let inv : D → R K := fun y => h.symm ⟨y.1, y.2.1⟩
  have hinvc : Continuous inv := h.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hhi : ∀ y : D, (h (inv y)).1 = y.1 := fun y => congrArg Subtype.val (h.apply_symm_apply _)
  let ν : V → Prop := fun v => ψ (p v) < 0
  let T : (V → ℝ) → ℝ := fun t => ∑ v ∈ U with ν v, t v
  have hTpos : ∀ y : D, 0 < T (inv y).1 := by
    intro y
    have h1 : ψ' (h (inv y)).1 < 0 := by rw [hhi]; exact y.2.2
    rw [hneg] at h1
    by_contra hcon
    have hk0 := (inv y).2.1
    have h2 : ∀ v ∈ U.filter ν, (inv y).1 v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hk0 v).1
      (le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg fun v _ => hk0 v))
    refine absurd h1 (not_lt.2 (Finset.sum_nonneg fun v hv => ?_))
    by_cases hn : ν v
    · rw [h2 v (Finset.mem_filter.2 ⟨hv, hn⟩), zero_mul]
    · exact mul_nonneg (hk0 v) (not_lt.1 hn)
  let rf : (V → ℝ) → V → ℝ := fun t v => if ν v then (T t)⁻¹ * t v else 0
  have hr : ∀ y : D, rf (inv y).1 ∈ P5C511S.Realization L := by
    intro y
    have hT := hTpos y
    obtain ⟨k0, σ, hσ, hz, h1⟩ := (inv y).2
    refine ⟨fun v => ?_, σ.filter ν, (hLK _).2 ⟨hK.2 σ hσ _ ?_, fun v hv => (Finset.mem_filter.1 hv).2⟩, fun v hv => ?_, ?_⟩
    · dsimp only [rf]; split_ifs; exacts [mul_nonneg (inv_pos.2 hT).le (k0 v), le_rfl]
    · exact Finset.filter_subset _ _
    · dsimp only [rf]
      split_ifs with hn
      · rw [hz v fun h => hv (Finset.mem_filter.2 ⟨h, hn⟩), mul_zero]
      · rfl
    · rw [Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).2, ← Finset.mul_sum]
      have e : ∑ v ∈ σ.filter ν, (inv y).1 v = T (inv y).1 :=
        Finset.sum_subset (Finset.filter_subset_filter _ (hsub σ hσ)) fun v hv hv' =>
          hz v fun h => hv' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hv).2⟩)
      rw [e, inv_mul_cancel₀ hT.ne']
  have hcoord : ∀ v, Continuous fun y : D => (inv y).1 v := fun v => (continuous_apply v).comp (continuous_subtype_val.comp hinvc)
  have hTc : Continuous fun y : D => T (inv y).1 := continuous_finsetSum _ fun v _ => hcoord v
  let r : C(D, R L) := ⟨fun y => ⟨rf (inv y).1, hr y⟩, Continuous.subtype_mk (continuous_pi fun v => by
    dsimp only [rf]
    by_cases hn : ν v
    · simp only [if_pos hn]; exact (hTc.inv₀ fun y => (hTpos y).ne').mul (hcoord v)
    · simp only [if_neg hn]; exact continuous_const) _⟩
  -- the section
  let mix : R L → R K := fun u => ⟨u.1, by
    obtain ⟨k0, τ, hτ, hz, h1⟩ := u.2
    exact ⟨k0, τ, ((hLK τ).1 hτ).1, hz, h1⟩⟩
  have hmixc : Continuous mix := Continuous.subtype_mk continuous_subtype_val _
  have hs : ∀ u : R L, (h (mix u)).1 ∈ D := by
    intro u
    refine ⟨(h _).2, ?_⟩
    change ψ' _ < 0
    rw [hneg]
    obtain ⟨k0, τ, hτ, hz, h1⟩ := u.2
    have hτ' := (hLK τ).1 hτ
    have e : ∑ v ∈ U, (mix u).1 v * ψ (p v) = ∑ v ∈ τ, u.1 v * ψ (p v) :=
      (Finset.sum_subset (hsub _ hτ'.1) fun v _ hv => by rw [hz v hv, zero_mul]).symm
    rw [e]
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ τ, 0 < u.1 v := by
      by_contra hcon
      push Not at hcon
      have : ∑ v ∈ τ, u.1 v ≤ 0 := Finset.sum_nonpos hcon
      linarith
    exact Finset.sum_neg' (fun w hw => mul_nonpos_of_nonneg_of_nonpos (k0 w) (hτ'.2 w hw).le) ⟨v, hv, mul_neg_of_pos_of_neg hv' (hτ'.2 v hv)⟩
  let s : C(R L, D) := ⟨fun u => ⟨_, hs u⟩, Continuous.subtype_mk (continuous_subtype_val.comp (h.continuous.comp hmixc)) _⟩
  refine retract_contr s r fun u => Subtype.ext (funext fun v => ?_)
  have hi : inv (s u) = mix u := by
    change h.symm ⟨(h (mix u)).1, _⟩ = _
    exact h.symm_apply_apply _
  change rf (inv (s u)).1 v = u.1 v
  rw [hi]
  obtain ⟨k0, τ, hτ, hz, h1⟩ := u.2
  have hτ' := (hLK τ).1 hτ
  have hTv : T (mix u).1 = 1 := by
    rw [← h1]
    exact (Finset.sum_subset (fun w hw => Finset.mem_filter.2 ⟨hsub _ hτ'.1 hw, hτ'.2 w hw⟩) fun w _ hw => hz w hw).symm
  dsimp only [rf]
  split_ifs with hn
  · rw [hTv, inv_one, one_mul]
  · exact (hz v fun h => hn (hτ'.2 v h)).symm

end S9Top
