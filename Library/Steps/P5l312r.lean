/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.Bt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5L312R

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `SR` on labels: -/
noncomputable def SRphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  Sphi χ (Rphi χ a)

/-- The twisting element for `F = SR`: `c⁻¹ u''_T c`, `u''_T` the product of the `s_j` with `j` black (colour `true`)
and `-α_j ∉ T` (they commute). -/
noncomputable def uTR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : W :=
  (LFNBT.cox χ)⁻¹ * (((Finset.univ : Finset B).filter fun j => χ.colour j = true ∧ -simpleRoot j ∉ T).toList.map cs.simple).prod *
    LFNBT.cox χ

/-- The face `[T, g] = {(a, g x_a) : a ∈ T}` of `CPF(W)`. -/
noncomputable def faceTg [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) (g : W) :
    Finset (CPFVtx B) :=
  T.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ : CPFVtx B)

/-- `P_T`: the elements of `W` fixing `x_a` for every `a ∈ T`. -/
def PT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Set W :=
  {g | ∀ a ∈ T, CoxeterSystem.geometricRepresentation cs g (xv χ a) = xv χ a}

/-- The set `v_T P_T` for `F = SR`. -/
def uPTR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Set W :=
  {x | ∃ p ∈ PT χ T, x = uTR χ T * p}

/-- Lemma 4.1 (night) for `F = SR`: the vertex and face formulas. -/
def L31R : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w g : W), ∀ T ∈ gammaC χ,
      (∀ b ∈ T, Tmap χ Refl.SR w (⟨b, CoxeterSystem.geometricRepresentation cs g (xv χ b)⟩ : CPFVtx B) =
          ⟨SRphi χ b, CoxeterSystem.geometricRepresentation cs (w * g * uTR χ T) (xv χ (SRphi χ b))⟩) ∧
      (faceTg χ T g).image (Tmap χ Refl.SR w) = faceTg χ (T.image (SRphi χ)) (w * g * uTR χ T)

/-- Lemma 4.1 (night) for `F = SR`, "in particular": `SR ∘ w` is an automorphism of `CPF(W)`. -/
def L31AUTR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W),
      (∀ s ∈ cpf cs χ, s.image (Tmap χ Refl.SR w) ∈ cpf cs χ) ∧
      (∀ s ∈ cpf cs χ, ∃ s' ∈ cpf cs χ, s'.image (Tmap χ Refl.SR w) = s) ∧
      Set.InjOn (Tmap χ Refl.SR w) {v | ∃ s ∈ cpf cs χ, v ∈ s}

/-- Lemma 4.2 (night) for `F = SR`, every sentence. -/
def L32R : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ T ∈ gammaC χ, T.image (SRphi χ) = T →
      (∀ b ∈ T, ((¬ ∃ j, χ.colour j = true ∧ b = -simpleRoot j) →
          CoxeterSystem.geometricRepresentation cs (uTR χ T) (xv χ b) = -xv χ (SRphi χ b)) ∧
        ((∃ j, χ.colour j = true ∧ b = -simpleRoot j) → CoxeterSystem.geometricRepresentation cs (uTR χ T) (xv χ b) = xv χ b)) ∧
      uTR χ T * uTR χ T = 1 ∧ (∀ p ∈ PT χ T, uTR χ T * p * (uTR χ T)⁻¹ ∈ PT χ T) ∧
      ∃ L : Subgroup W, (L : Set W) = PT χ T ∪ uPTR χ T ∧
        (Set.ncard (L : Set W) = Set.ncard (PT χ T) ∨ Set.ncard (L : Set W) = 2 * Set.ncard (PT χ T))

def UNIT_P5L312R : Prop := L31R ∧ L31AUTR ∧ L32R

end P5L312R

namespace HXP5L312RAux

open F16 P5L312R

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [Fintype B]

theorem twist_sq (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) :
    uTR χ T * uTR χ T = 1 := by
  classical
  let K := Finset.univ.filter (fun j : B => χ.colour j = true ∧ -simpleRoot j ∉ T)
  let z := (K.toList.map cs.simple).prod
  let c := LFNBT.cox χ
  have hz : z * z = 1 := F58.BaseApi.zJ0_mul_self cs χ K true
    (fun _ hj => (Finset.mem_filter.mp hj).2.1)
  change (c⁻¹ * z * c) * (c⁻¹ * z * c) = 1
  calc
    _ = c⁻¹ * (z * z) * c := by group
    _ = 1 := by simp [hz]

variable [Finite W]

/-- The black simple-root pairing in the coordinates transported by the Coxeter element. -/
theorem form_cox_xv_black (χ : Bicolouring cs) (b : B →₀ ℝ) {j : B} (hj : χ.colour j = true) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ρ cs (LFNBT.cox χ) (xv χ b)) =
      -(b j / 2) := by
  have hroot : ρ cs (χ.prod true) (simpleRoot j) = -simpleRoot j :=
    F20.TauApi.TauInt.prod_simpleRoot_self cs (F44.Bridge.to20 χ) hj
  rw [LFNBT.cox, F16.Glue.geometricRepresentation_mul_apply,
    ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ true), hroot,
    map_neg, LinearMap.neg_apply,
    ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false),
    (F44.Orth.orth cs χ b).2 j hj]

/-- On a face, the conjugated partial black product sends each point to the signed image point. -/
theorem twist_point (χ : Bicolouring cs) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    {b : B →₀ ℝ} (hb : b ∈ T) :
    ρ cs (uTR χ T) (xv χ b) = F44.JvSR.signSR χ b • xv χ (SRphi χ b) := by
  classical
  let K := Finset.univ.filter (fun j : B => χ.colour j = true ∧ -simpleRoot j ∉ T)
  let z := (K.toList.map cs.simple).prod
  let c := LFNBT.cox χ
  let y := ρ cs c (xv χ b)
  have hK (j : B) (hj : j ∈ K) : χ.colour j = true := (Finset.mem_filter.mp hj).2.1
  have hform (j : B) (hj : χ.colour j = true) :
      F16.CoxeterMatrix.geometricForm M (simpleRoot j) y = -(b j / 2) :=
    form_cox_xv_black χ b hj
  have hfactor : ρ cs (uTR χ T) (xv χ b) = ρ cs c⁻¹ (ρ cs z y) := by
    change ρ cs (c⁻¹ * z * c) (xv χ b) = _
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  rw [hfactor]
  by_cases hblack : ∃ i, χ.colour i = true ∧ b = -simpleRoot i
  · obtain ⟨i, hi, hbi⟩ := hblack
    have hlabel : SRphi χ b = b := by
      rw [hbi]
      exact F44.Vert.srphi_neg_black χ hi
    have hzfix : ρ cs z y = y := by
      change ρ cs (K.toList.map cs.simple).prod y = y
      rw [F58.BaseApi.zJ0_apply cs χ K true hK, Finset.sum_eq_zero, sub_zero]
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact (Finset.mem_filter.mp hj).2.2 (hbi ▸ hb)
      have hzero : b j = 0 := by
        rw [hbi]
        exact F44.JvSR.neg_simpleRoot_apply_ne hji
      simp [hform j (hK j hj), hzero]
    rw [hzfix, F44.JvSR.signSR, ite_eq_left ⟨i, hi, hbi⟩, one_smul, hlabel]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs c _
  · have hface := (F16.CpfApi.mem_gammaC_iff χ T).mp hT
    have hmatch : ρ cs z y = ρ cs (χ.prod true) y := by
      change ρ cs (K.toList.map cs.simple).prod y = _
      rw [F58.BaseApi.zJ0_apply cs χ K true hK, F44.Bridge.prod_apply cs χ true y]
      congr 1
      apply Finset.sum_subset
      · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK j hj⟩
      · intro j hj hjK
        have hjb := (Finset.mem_filter.mp hj).2
        have hjT : -simpleRoot j ∈ T := by
          by_contra hout
          exact hjK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb, hout⟩)
        have hne : -simpleRoot j ≠ b := fun h => hblack ⟨j, hjb, h.symm⟩
        have hzero := (F49.C1Api.compat_neg_simple cs χ j b (hface.1 hb)).mp
          (hface.2 _ hjT b hb hne)
        simp [hform j hjb, hzero]
    have hcox : c⁻¹ * χ.prod true * c = χ.prod false * χ.prod true * χ.prod false := by
      simp [c, LFNBT.cox, mul_inv_rev, mul_assoc,
        inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)]
    have hlabel : SRphi χ b = ρ cs (χ.prod false) b := F44.Vert.srphi_other cs χ (hface.1 hb) hblack
    rw [F44.JvSR.signSR, ite_eq_right hblack, neg_one_smul, hlabel, (F44.Bridge.x_comm cs χ b).2,
      neg_neg, hmatch]
    change ρ cs c⁻¹ (ρ cs (χ.prod true) (ρ cs c (xv χ b))) = _
    rw [← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true) c,
      ← F16.Glue.geometricRepresentation_mul_apply, ← mul_assoc, hcox]

theorem twist_image_point (χ : Bicolouring cs) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    {b : B →₀ ℝ} (hb : b ∈ T) :
    ρ cs (uTR χ T) (xv χ (SRphi χ b)) = F44.JvSR.signSR χ b • xv χ b := by
  have h := congrArg (fun x => ρ cs (uTR χ T) x) (twist_point χ hT hb)
  change ρ cs (uTR χ T) (ρ cs (uTR χ T) (xv χ b)) =
    ρ cs (uTR χ T) (F44.JvSR.signSR χ b • xv χ (SRphi χ b)) at h
  rw [← F16.Glue.geometricRepresentation_mul_apply, twist_sq,
    F16.Glue.geometricRepresentation_one_apply, map_smul] at h
  rcases F44.JvSR.signSR_cases χ b with hs | hs
  · simpa only [hs, one_smul] using h.symm
  · rw [hs, neg_one_smul] at h ⊢
    simpa only [neg_neg] using (congrArg Neg.neg h).symm

theorem face_action : L31R := by
  classical
  intro B W _ _ M _ _ cs hirr χ w g T hT
  have hv : ∀ b ∈ T, Tmap χ Refl.SR w (⟨b, ρ cs g (xv χ b)⟩ : CPFVtx B) =
      ⟨SRphi χ b, ρ cs (w * g * uTR χ T) (xv χ (SRphi χ b))⟩ := by
    intro b hb
    have hroot := ((F16.CpfApi.mem_gammaC_iff χ T).mp hT).1 hb
    change SRx χ ⟨b, ρ cs w (ρ cs g (xv χ b))⟩ = _
    rw [← F16.Glue.geometricRepresentation_mul_apply cs w g,
      (F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs hirr χ) _
        (F44.Vert.mk_mem_verts cs χ hroot (w * g))).2,
      F16.Glue.geometricRepresentation_mul_apply cs (w * g) (uTR χ T),
      twist_image_point χ hT hb, map_smul]
    by_cases h : ∃ i, χ.colour i = true ∧ b = -simpleRoot i <;> simp [SRphi, F44.JvSR.signSR, h]
  refine ⟨hv, ?_⟩
  unfold faceTg
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun b hb => hv b hb

theorem automorphism : L31AUTR := by
  classical
  intro B W _ _ M _ _ cs hirr χ w
  have haut : F18.IsSimpAut (cpf cs χ) (Tmap χ Refl.SR w) :=
    F18.OptApi.isSimpAut_comp _ _ _
      (F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)).1
      (F18.OptApi.isSimpAut_act cs χ w)
  obtain ⟨hmap, honto⟩ := F18.isSimpAut_faces _ _ (F44.Bridge.cpf_isComplex cs χ) haut
  refine ⟨hmap, honto, haut.1.injOn.mono ?_⟩
  rintro v ⟨s, hs, hv⟩
  exact F44.Vert.mem_verts_of_mem_face cs χ hs hv

theorem twist_normalizes [DecidableEq B] (χ : Bicolouring cs) {T : Finset (B →₀ ℝ)}
    (hT : T ∈ gammaC χ) (hST : T.image (SRphi χ) = T) :
    ∀ p ∈ PT χ T, uTR χ T * p * (uTR χ T)⁻¹ ∈ PT χ T := by
  classical
  intro p hp a ha
  have ha' : SRphi χ a ∈ T := hST ▸ Finset.mem_image_of_mem (SRphi χ) ha
  have hfix : ρ cs p (ρ cs (uTR χ T) (xv χ a)) = ρ cs (uTR χ T) (xv χ a) := by
    rw [twist_point χ hT ha, map_smul, hp _ ha']
  rw [inv_eq_of_mul_eq_one_right (twist_sq χ T), mul_assoc,
    F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    hfix, ← F16.Glue.geometricRepresentation_mul_apply, twist_sq,
    F16.Glue.geometricRepresentation_one_apply]

theorem twisting_subgroup : L32R := by
  classical
  intro B W _ _ M _ _ cs _ χ T hT hST
  have hsq := twist_sq χ T
  have hn := twist_normalizes χ hT hST
  refine ⟨?_, hsq, hn, ?_⟩
  · intro b hb
    have h := twist_point χ hT hb
    constructor
    · intro hne
      simpa only [F44.JvSR.signSR, ite_eq_right hne, neg_one_smul] using h
    · rintro ⟨j, hj, rfl⟩
      have he : ∃ i, χ.colour i = true ∧ -simpleRoot j = -simpleRoot i := ⟨j, hj, rfl⟩
      simpa only [SRphi, F44.Vert.srphi_neg_black χ hj, F44.JvSR.signSR, ite_eq_left he, one_smul] using h
  · let H : Subgroup W :=
      { carrier := PT χ T
        one_mem' := fun a _ => F16.Glue.geometricRepresentation_one_apply cs (xv χ a)
        mul_mem' := by
          intro p q hp hq a ha
          rw [F16.Glue.geometricRepresentation_mul_apply, hq a ha, hp a ha]
        inv_mem' := by
          intro p hp a ha
          calc ρ cs p⁻¹ (xv χ a) = ρ cs p⁻¹ (ρ cs p (xv χ a)) := congrArg _ (hp a ha).symm
               _ = xv χ a := F16.Glue.geometricRepresentation_inv_apply_apply cs p _ }
    let u := uTR χ T
    have hconj (p : W) (hp : p ∈ H) : u * p * u ∈ H := by
      change uTR χ T * p * uTR χ T ∈ PT χ T
      simpa only [inv_eq_of_mul_eq_one_right hsq] using hn p hp
    have across (p : W) : u * (u * p * u) = p * u := by
      calc u * (u * p * u) = (u * u) * (p * u) := by simp only [mul_assoc]
           _ = p * u := by rw [show u * u = 1 from hsq, one_mul]
    let C : Set W := {x | ∃ p ∈ H, x = u * p}
    let L : Subgroup W :=
      { carrier := (H : Set W) ∪ C
        one_mem' := Or.inl H.one_mem
        mul_mem' := by
          rintro a b (ha | ⟨p, hp, rfl⟩) (hb | ⟨q, hq, rfl⟩)
          · exact Or.inl (H.mul_mem ha hb)
          · refine Or.inr ⟨(u * a * u) * q, H.mul_mem (hconj a ha) hq, ?_⟩
            rw [← mul_assoc u (u * a * u), across, mul_assoc]
          · exact Or.inr ⟨p * b, H.mul_mem hp hb, mul_assoc u p b⟩
          · apply Or.inl
            change (u * p) * (u * q) ∈ H
            rw [← mul_assoc]
            exact H.mul_mem (hconj p hp) hq
        inv_mem' := by
          rintro a (ha | ⟨p, hp, rfl⟩)
          · exact Or.inl (H.inv_mem ha)
          · refine Or.inr ⟨u * p⁻¹ * u, hconj _ (H.inv_mem hp), ?_⟩
            rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (show u * u = 1 from hsq), across] }
    refine ⟨L, rfl, ?_⟩
    change ((H : Set W) ∪ C).ncard = (H : Set W).ncard ∨ ((H : Set W) ∪ C).ncard = 2 * (H : Set W).ncard
    by_cases hu : u ∈ H
    · left
      have hsub : C ⊆ (H : Set W) := by
        rintro _ ⟨p, hp, rfl⟩
        exact H.mul_mem hu hp
      rw [Set.union_eq_left.mpr hsub]
    · right
      have hd : Disjoint (H : Set W) C := Set.disjoint_left.mpr (by
        rintro _ hx ⟨p, hp, rfl⟩
        exact hu (by simpa using H.mul_mem hx (H.inv_mem hp)))
      have hC : C = (fun p => u * p) '' (H : Set W) := by
        ext x
        exact ⟨fun ⟨p, hp, he⟩ => ⟨p, hp, he.symm⟩, fun ⟨p, hp, he⟩ => ⟨p, hp, he.symm⟩⟩
      rw [Set.ncard_union_eq hd, hC, Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h),
        two_mul]

end HXP5L312RAux

theorem P5L312R.unitProof_P5L312R : P5L312R.UNIT_P5L312R := by
  exact ⟨HXP5L312RAux.face_action, HXP5L312RAux.automorphism, HXP5L312RAux.twisting_subgroup⟩
