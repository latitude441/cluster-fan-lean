/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.RelChain
public import Library.Base044.MainOpt
public import Library.Base048.Main
public import Library.Base053.StabApi
public import Library.Base060.Gamma
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Logic.Equiv.Set

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace TopParkingHomology

open F1 F16 F18

attribute [local instance] CPFVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq
  CoxFactor.instGroup CoxFactor.instFinite

section Chains

variable {V : Type} [LinearOrder V]

/-- Integral cycles in degree `d`, with their inclusion given by subtype coercion. -/
abbrev cycles (X : Finset (Finset V)) (d : ℤ) :=
  LinearMap.ker (bd X d (d - 1))

abbrev boundaries (X : Finset (Finset V)) (d : ℤ) :
    Submodule ℤ (cycles X d) :=
  (LinearMap.range (bd X (d + 1) d)).comap (cycles X d).subtype

/-- The homology class of the chain underlying a cycle. -/
abbrev cycleClass (X : Finset (Finset V)) (d : ℤ) :
    cycles X d →ₗ[ℤ] homology X d :=
  (boundaries X d).mkQ

/-- The map on oriented chains induced by relabelling vertices. -/
def relabelChains (g : Equiv.Perm V) {X Y : Finset (Finset V)}
    (h : F4.relabel g X = Y) (d : ℤ) : Chains X d ≃ₗ[ℤ] Chains Y d :=
  h ▸ F4.RelChain.chainEquiv g X d

end Chains

/-- The degree-`n - 1` cycle class is an equivariant integral isomorphism,
and there are no faces of dimension `n`. -/
def Statement : Prop :=
  ∀ (Q : CoxFactor), 2 ≤ Fintype.card Q.B →
    let X := cpf Q.cs Q.chi
    let n : ℤ := Fintype.card Q.B
    IsEmpty (faces X n) ∧
      ∀ (F : Refl) (w : Q.G),
        ∃ (g : Equiv.Perm (CPFVtx Q.B)) (hg : F4.relabel g X = X),
          (∀ v ∈ verts X, g v = Tmap Q.chi F w v) ∧
          ∃ (gCycles : cycles X (n - 1) ≃ₗ[ℤ] cycles X (n - 1))
            (gHomology : homology X (n - 1) ≃ₗ[ℤ] homology X (n - 1))
            (toHomology : cycles X (n - 1) ≃ₗ[ℤ] homology X (n - 1)),
            (∀ z, (gCycles z).val = relabelChains g hg (n - 1) z.val) ∧
            (∀ z, toHomology z = cycleClass X (n - 1) z) ∧
            ∀ z, toHomology (gCycles z) = gHomology (toHomology z)

section Chains

variable {V : Type} [LinearOrder V]

private theorem relabelChains_commutes (g : Equiv.Perm V)
    {X Y : Finset (Finset V)} (h : F4.relabel g X = Y) (i j : ℤ)
    (c : Chains X i) :
    bd Y i j (relabelChains g h i c) = relabelChains g h j (bd X i j c) := by
  subst Y
  exact F4.RelChain.bd_chainEquiv g X i j c

private theorem boundaries_eq_bot (X : Finset (Finset V)) (d : ℤ)
    [IsEmpty (faces X (d + 1))] : boundaries X d = ⊥ := by
  have h : bd X (d + 1) d = 0 := by
    apply LinearMap.ext
    intro c
    have hc : c = 0 := funext fun a => isEmptyElim a
    rw [hc, map_zero, LinearMap.zero_apply]
  simp [boundaries, h, Submodule.comap_bot]

private theorem cycles_map_eq (X : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : F4.relabel g X = X) (d : ℤ) :
    (cycles X d).map (relabelChains g hg d).toLinearMap = cycles X d := by
  ext y
  simp only [Submodule.mem_map, cycles, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [relabelChains_commutes, hx, map_zero]
  · intro hy
    let e := relabelChains g hg d
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (relabelChains g hg (d - 1)).injective
    rw [← relabelChains_commutes g hg d (d - 1)]
    change bd X d (d - 1) (e (e.symm y)) = _
    rw [e.apply_symm_apply, hy, map_zero]

end Chains

private theorem no_rank_face (Q : CoxFactor) :
    IsEmpty (faces (cpf Q.cs Q.chi) (Fintype.card Q.B : ℤ)) := by
  classical
  refine ⟨fun s => ?_⟩
  have hs := Finset.mem_filter.mp s.property
  have hn := hs.2
  obtain ⟨f, hf, u, hmem⟩ := (CpfApi.mem_cpf_iff Q.cs Q.chi _).mp hs.1
  have hset : s.val = f.image (fun a => (⟨a,
    F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a)⟩ : CPFVtx Q.B)) :=
    Finset.ext fun v => (hmem v).trans Finset.mem_image.symm
  have hcard : s.val.card ≤ Fintype.card Q.B := by
    rw [hset]
    exact Finset.card_image_le.trans (F60.Gamma.gamma_pure Q.cs Q.chi f hf).1
  omega

private theorem exists_parking_relabelling (Q : CoxFactor) (F : Refl) (w : Q.G) :
    ∃ g : Equiv.Perm (CPFVtx Q.B),
      F4.relabel g (cpf Q.cs Q.chi) = cpf Q.cs Q.chi ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), g v = Tmap Q.chi F w v := by
  classical
  let X := cpf Q.cs Q.chi
  let T := Tmap Q.chi F w
  have hF := (F44.jvtgt Q F).1
  have hw := F18.OptApi.isSimpAut_act Q.cs Q.chi w
  have hbij : Set.BijOn T (↑(verts X) : Set (CPFVtx Q.B)) ↑(verts X) :=
    hF.1.comp hw.1
  let e := hbij.equiv T
  let g := Equiv.Perm.ofSubtype e
  have hv : ∀ v ∈ verts X, g v = T v := by
    intro v h
    rw [Equiv.Perm.ofSubtype_apply_of_mem e (show v ∈ (↑(verts X) : Set _) from h)]
    rfl
  refine ⟨g, ?_, hv⟩
  change F4.relabel g X = X
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have hsV := F16.cpf_face_subset_verts Q.cs Q.chi s hs
    have hsw : s.image (act Q.cs w) ∈ X := (hw.2 s hsV).mp hs
    have hswV := F16.cpf_face_subset_verts Q.cs Q.chi _ hsw
    have hmap : s.map g.toEmbedding = s.image T := by
      rw [Finset.map_eq_image]
      apply Finset.image_congr
      intro v h
      exact hv v (hsV h)
    rw [hmap, show T = Fx Q.chi F ∘ act Q.cs w from rfl, ← Finset.image_image]
    exact (hF.2 _ hswV).mp hsw
  · rw [F4.relabel, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding)]

theorem topParkingHomology : Statement := by
  intro Q _
  let X := cpf Q.cs Q.chi
  let n : ℤ := Fintype.card Q.B
  let d := n - 1
  have hEmpty : IsEmpty (faces X n) := no_rank_face Q
  refine ⟨hEmpty, ?_⟩
  intro F w
  obtain ⟨g, hg, hv⟩ := exists_parking_relabelling Q F w
  have hNext : d + 1 = n := by dsimp [d]; omega
  let hAbove : IsEmpty (faces X (d + 1)) := hNext.symm ▸ hEmpty
  have hB : boundaries X d = ⊥ := @boundaries_eq_bot _ _ X d hAbove
  let gCycles := (relabelChains g hg d).ofSubmodules (cycles X d) (cycles X d)
    (cycles_map_eq X g hg d)
  have hPres : (boundaries X d).map gCycles.toLinearMap = boundaries X d := by
    rw [hB, Submodule.map_bot]
  let gHomology := Submodule.Quotient.equiv (boundaries X d) (boundaries X d) gCycles hPres
  let toHomology := ((boundaries X d).quotEquivOfEqBot hB).symm
  exact ⟨g, hg, hv, gCycles, gHomology, toHomology, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

section CosetFaces

open scoped Pointwise

private noncomputable abbrev representation (Q : CoxFactor) :=
  F16.CoxeterSystem.geometricRepresentation Q.cs

private noncomputable abbrev coxeterElement (Q : CoxFactor) := Q.chi.prod true * Q.chi.prod false

private noncomputable abbrev fixedSpace (Q : CoxFactor) (u : Q.G) :=
  LinearMap.ker (representation Q u - LinearMap.id)

private theorem mem_fixedSpace (Q : CoxFactor) (u : Q.G) (x : Q.B →₀ ℝ) :
    x ∈ fixedSpace Q u ↔ representation Q u x = x := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The right Kreweras complement of the ordered reflection product of the face. -/
noncomputable def facePartition (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) : Q.G :=
  (F48.jvProd Q.chi f)⁻¹ * coxeterElement Q

/-- The parabolic subgroup of the partition, as pointwise stabilizer of its fixed flat. -/
def partitionSubgroup (Q : CoxFactor) (p : Q.G) : Subgroup Q.G where
  carrier := {u | ∀ x ∈ fixedSpace Q p, representation Q u x = x}
  one_mem' := fun x _ => F16.Glue.geometricRepresentation_one_apply Q.cs x
  mul_mem' := by
    intro u v hu hv x hx
    rw [F16.Glue.geometricRepresentation_mul_apply, hv x hx, hu x hx]
  inv_mem' := by
    intro u hu x hx
    have h := congrArg (representation Q u⁻¹) (hu x hx)
    rw [F16.Glue.geometricRepresentation_inv_apply_apply] at h
    exact h.symm

/-- The face partition lies in the noncrossing interval and has the indicated fixed flat. -/
theorem facePartition_spec (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) :
    F48.absLe Q.cs (facePartition Q f) (coxeterElement Q) ∧
      fixedSpace Q (facePartition Q f) = Submodule.span ℝ (xv Q.chi '' (f : Set _)) := by
  classical
  have hlevels := F44.levels_L1 Q
  have hRoots := ((CpfApi.mem_gammaC_iff Q.chi f).mp hf).1
  have hJV : f ∈ F48.gammaJV Q.chi := by
    rwa [F48.gammaJV_eq Q.cs Q.irr Q.chi hlevels (F49.compat_c1 Q.cs Q.chi)]
  have hProduct : F48.absLe Q.cs (F48.jvProd Q.chi f) (coxeterElement Q) ∧
      F48.reflLength Q.cs (F48.jvProd Q.chi f) = f.card :=
    (Finset.mem_filter.mp hJV).2
  have hSum : F48.reflLength Q.cs (F48.jvProd Q.chi f) +
        F48.reflLength Q.cs (facePartition Q f) = F48.reflLength Q.cs (coxeterElement Q) :=
    (F48.RlApi.absLe_iff Q.cs _ _).mp hProduct.1
  constructor
  · apply (F48.RlApi.absLe_iff Q.cs _ _).mpr
    have hConj : (facePartition Q f)⁻¹ * coxeterElement Q =
        (coxeterElement Q)⁻¹ * F48.jvProd Q.chi f * coxeterElement Q := by
      simp only [facePartition, mul_inv_rev, inv_inv]
    have hLength : F48.reflLength Q.cs ((coxeterElement Q)⁻¹ * F48.jvProd Q.chi f *
        coxeterElement Q) = F48.reflLength Q.cs (F48.jvProd Q.chi f) := by
      simpa only [inv_inv] using
        F48.RlApi.reflLength_conj Q.cs (coxeterElement Q)⁻¹ (F48.jvProd Q.chi f)
    rw [hConj, hLength]
    exact (Nat.add_comm _ _).trans hSum
  · let L := F48.JvList.jvList Q.chi f
    have hmem : ∀ a, a ∈ L ↔ a ∈ f := F48.JvList.mem_jvList Q.cs Q.chi hlevels hRoots
    have hpair := F48.Fc.pairwise_form_of_clique Q.cs Q.chi hlevels f hRoots
      ((F48.lemma_fc Q.cs Q.chi hlevels f hRoots).mp hProduct)
    have hroot : ∀ a ∈ L, a ∈ roots Q.cs := fun a ha =>
      F48.RootApi.mem_roots_of_mem_aPos Q.cs (hRoots ((hmem a).mp ha))
    have hFix := F48.Bw39.fix_xv Q.cs Q.chi L hroot hpair
    rw [← F48.JvList.jvProd_eq Q.cs Q.chi f] at hFix
    let U := Submodule.span ℝ (Set.range fun i : Fin L.length => xv Q.chi L[i])
    have hU : U ≤ fixedSpace Q (facePartition Q f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply (mem_fixedSpace Q _ (xv Q.chi L[i])).mpr
      apply F16.Glue.geometricRepresentation_apply_injective Q.cs (F48.jvProd Q.chi f)
      have hCancel : F48.jvProd Q.chi f * facePartition Q f = coxeterElement Q :=
        mul_inv_cancel_left _ _
      rw [← F16.Glue.geometricRepresentation_mul_apply, hCancel]
      exact (hFix _ (List.getElem_mem i.isLt)).symm
    have hDimU : Module.finrank ℝ U = f.card := by
      have hlin := F48.Bw39.linearIndependent_xv Q.cs Q.chi L hroot hpair
      rw [show Module.finrank ℝ U = Fintype.card (Fin L.length) from
        finrank_span_eq_card hlin, Fintype.card_fin]
      exact F48.JvList.length_jvList Q.cs Q.chi hlevels hRoots
    have hDimFlat : Module.finrank ℝ (fixedSpace Q (facePartition Q f)) = f.card := by
      have hC := F48.Ncc.reflLength_cox Q.cs Q.chi
      have hRank := F48.RlApi.reflLength_add_finrank_ker Q.cs (facePartition Q f)
      change _ + Module.finrank ℝ (fixedSpace Q (facePartition Q f)) = _ at hRank
      have hLength := hProduct.2
      change F48.reflLength Q.cs (coxeterElement Q) = _ at hC
      omega
    rw [← Submodule.eq_of_le_of_finrank_eq hU (hDimU.trans hDimFlat.symm)]
    change Submodule.span ℝ _ = Submodule.span ℝ _
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨L[i], (hmem _).mp (List.getElem_mem i.isLt), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp ((hmem a).mpr ha)
      exact ⟨⟨i, hi⟩, congrArg (xv Q.chi) h⟩

theorem mem_faceParabolic (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (u : Q.G) :
    u ∈ partitionSubgroup Q (facePartition Q f) ↔
      ∀ a ∈ f, representation Q u (xv Q.chi a) = xv Q.chi a := by
  change (∀ x ∈ fixedSpace Q (facePartition Q f), representation Q u x = x) ↔ _
  rw [(facePartition_spec Q f hf).2]
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h
    have hspan : Submodule.span ℝ (xv Q.chi '' (f : Set _)) ≤ fixedSpace Q u := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (mem_fixedSpace Q u _).mpr (h a ha)
    intro x hx
    exact (mem_fixedSpace Q u x).mp (hspan hx)

theorem faceParabolic_isParabolic (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ))
    (hf : f ∈ gammaC Q.chi) :
    ∃ (z : Q.G) (K : Finset Q.B), partitionSubgroup Q (facePartition Q f) =
      (parabolic Q.cs (K : Set Q.B)).map (MulAut.conj z).toMonoidHom := by
  classical
  obtain ⟨z, K, h⟩ := F53.StabApi.fix_parabolic Q.cs (f.image (xv Q.chi))
  refine ⟨z, K, Subgroup.ext fun u => ?_⟩
  rw [mem_faceParabolic Q f hf, ← h u, Finset.forall_mem_image]

/-- The finite vertex set representing the face `(u W_{f̄}, f)`. -/
noncomputable def realizeFace (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (u : Q.G) :
    Finset (CPFVtx Q.B) :=
  f.image fun a => ⟨a, representation Q u (xv Q.chi a)⟩

theorem realizeFace_card (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (u : Q.G) :
    (realizeFace Q f u).card = f.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact congrArg CPFVtx.root h

/-- The left coset `u W_{f̄}`. -/
noncomputable def faceCoset (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (u : Q.G) : Set Q.G :=
  u • (partitionSubgroup Q (facePartition Q f) : Set Q.G)

private theorem mem_faceCoset (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (u v : Q.G) :
    v ∈ faceCoset Q f u ↔
      ∀ a ∈ f, representation Q v (xv Q.chi a) = representation Q u (xv Q.chi a) := by
  rw [faceCoset, mem_leftCoset_iff, SetLike.mem_coe, mem_faceParabolic Q f hf]
  simp only [F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h a ha
    have h' := congrArg (representation Q u) (h a ha)
    rwa [F16.Glue.geometricRepresentation_apply_inv_apply] at h'
  · intro h a ha
    rw [h a ha, F16.Glue.geometricRepresentation_inv_apply_apply]

/-- Every face is represented by a cluster face and a left coset representative. -/
theorem mem_parking_iff_realizeFace (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ ∃ f ∈ gammaC Q.chi, ∃ u : Q.G, s = realizeFace Q f u := by
  classical
  rw [CpfApi.mem_cpf_iff Q.cs Q.chi]
  constructor
  · rintro ⟨f, hf, u, h⟩
    exact ⟨f, hf, u, Finset.ext fun v => (h v).trans Finset.mem_image.symm⟩
  · rintro ⟨f, hf, u, rfl⟩
    exact ⟨f, hf, u, fun _ => Finset.mem_image⟩

/-- Vector face inclusion gives exactly cluster face inclusion and reverse coset inclusion. -/
theorem realizeFace_subset_iff (Q : CoxFactor) {f' f : Finset (Q.B →₀ ℝ)}
    (hf' : f' ∈ gammaC Q.chi) (hf : f ∈ gammaC Q.chi) (u' u : Q.G) :
    realizeFace Q f' u' ⊆ realizeFace Q f u ↔
      f' ⊆ f ∧ faceCoset Q f u ⊆ faceCoset Q f' u' := by
  classical
  constructor
  · intro h
    have hpoint : ∀ a ∈ f', a ∈ f ∧
        representation Q u' (xv Q.chi a) = representation Q u (xv Q.chi a) := by
      intro a ha
      have ha' : (⟨a, representation Q u' (xv Q.chi a)⟩ : CPFVtx Q.B) ∈ realizeFace Q f' u' :=
        Finset.mem_image_of_mem _ ha
      have hv := h ha'
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hv
      have he : b = a := congrArg CPFVtx.root hba
      subst b
      exact ⟨hb, (congrArg CPFVtx.pt hba).symm⟩
    refine ⟨fun a ha => (hpoint a ha).1, fun v hv => (mem_faceCoset Q f' hf' u' v).mpr ?_⟩
    intro a ha
    exact ((mem_faceCoset Q f hf u v).mp hv a (hpoint a ha).1).trans (hpoint a ha).2.symm
  · rintro ⟨hsub, hcoset⟩ v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have hu : u ∈ faceCoset Q f u :=
      mem_own_leftCoset (partitionSubgroup Q (facePartition Q f)).toSubmonoid u
    have hp := (mem_faceCoset Q f' hf' u' u).mp (hcoset hu) a ha
    exact Finset.mem_image.mpr ⟨a, hsub ha, by rw [hp]⟩

/-- Equality of vector faces recovers the pair of a cluster face and its coset. -/
theorem realizeFace_eq_iff (Q : CoxFactor) {f' f : Finset (Q.B →₀ ℝ)}
    (hf' : f' ∈ gammaC Q.chi) (hf : f ∈ gammaC Q.chi) (u' u : Q.G) :
    realizeFace Q f' u' = realizeFace Q f u ↔ f' = f ∧ faceCoset Q f' u' = faceCoset Q f u := by
  rw [le_antisymm_iff, realizeFace_subset_iff Q hf' hf, realizeFace_subset_iff Q hf hf']
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨le_antisymm h₁ h₃, le_antisymm h₄ h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨⟨h₁.le, h₂.ge⟩, h₁.ge, h₂.le⟩⟩

end CosetFaces

end TopParkingHomology
