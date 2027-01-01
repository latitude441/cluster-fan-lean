/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Carter
public import Library.Steps.Ltj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace COR153

open F1 F16 F18 HXRF RHOP DIMC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- (A) length form: for every `w`, `2 r_J(w) + 2 r_J'(w) = 2 (n - l_T(w^2))` (`J` white for `S`, black for `S R`). -/
def C153_A : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    twoR Q Refl.S w + twoR Q Refl.SR w = 2 * ((Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ))

/-- (B) length form: for every `w`, `dim K(S, w) + dim K(S R, w) = n - l_T(w^2) - 2`. -/
def C153_B : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    dim (Kfw Q.cs Q.chi Refl.S w) + dim (Kfw Q.cs Q.chi Refl.SR w) =
      (Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - 2

/-- (C) the involution clause: if `w^2 = 1`, then `Z(w)` is empty, and for both colourings `corr_J(w) = 0`,
`2 r_J(w) = 2 |J|` and `dim K(F, w) = |J| - 1`; so `dim K(S, w) + 1` is the number of white nodes (colour `false`) and
`dim K(S R, w) + 1` the number of black nodes (colour `true`). -/
def C153_C : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), w * w = 1 →
    Zs Q w = ∅ ∧
    (∀ F : F16.Refl, corrJ Q F w = 0 ∧ twoR Q F w = 2 * sizeJ Q F ∧ dim (Kfw Q.cs Q.chi F w) + 1 = sizeJ Q F) ∧
    dim (Kfw Q.cs Q.chi Refl.S w) + 1 = ((Finset.univ.filter (fun j => Q.chi.colour j = false)).card : ℤ) ∧
    dim (Kfw Q.cs Q.chi Refl.SR w) + 1 = ((Finset.univ.filter (fun j => Q.chi.colour j = true)).card : ℤ)

def UNIT_C153 : Prop := C153_A ∧ C153_B ∧ C153_C

end COR153

namespace COR153Aux

open F1 F16 F18 HXRF RHOP DIMC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem g_mul (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) : grp Q (a * b) x = grp Q a (grp Q b x) := by
  unfold grp
  rw [map_mul]
  rfl

theorem g_one (Q : CoxFactor) (x : Q.B →₀ ℝ) : grp Q 1 x = x := by
  unfold grp
  rw [map_one]
  rfl

theorem g_inv_g (Q : CoxFactor) (t : Q.G) (x : Q.B →₀ ℝ) : grp Q t⁻¹ (grp Q t x) = x := by
  rw [← g_mul, inv_mul_cancel, g_one]

theorem g_g_inv (Q : CoxFactor) (t : Q.G) (x : Q.B →₀ ℝ) : grp Q t (grp Q t⁻¹ x) = x := by
  rw [← g_mul, mul_inv_cancel, g_one]

theorem g_conj (Q : CoxFactor) (t w : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (t * w * t⁻¹) x = grp Q t (grp Q w (grp Q t⁻¹ x)) := by
  rw [g_mul, g_mul]

theorem fin_conj (Q : CoxFactor) (t : Q.G) (A B : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
    (h : ∀ x, x ∈ LinearMap.ker A ↔ grp Q t⁻¹ x ∈ LinearMap.ker B) :
    Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ (LinearMap.ker B) := by
  let e : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ) :=
    LinearEquiv.ofLinear (grp Q t) (grp Q t⁻¹) (LinearMap.ext fun x => g_g_inv Q t x)
      (LinearMap.ext fun x => g_inv_g Q t x)
  have hm : LinearMap.ker A = (LinearMap.ker B).map ((e : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)) :
      (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := by
    ext x
    rw [h, Submodule.mem_map_equiv]
    exact Iff.rfl
  rw [hm, LinearEquiv.finrank_map_eq]

theorem fixP_conj (Q : CoxFactor) (t w : Q.G) : fixP Q (t * w * t⁻¹) = fixP Q w := by
  unfold fixP
  congr 1
  apply fin_conj Q t
  intro x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rw [g_conj]
  constructor
  · intro h
    have h2 := congrArg (grp Q t⁻¹) h
    rwa [g_inv_g] at h2
  · intro h
    rw [h, g_g_inv]

theorem fixN_conj (Q : CoxFactor) (t w : Q.G) : fixN Q (t * w * t⁻¹) = fixN Q w := by
  unfold fixN
  congr 1
  apply fin_conj Q t
  intro x
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  rw [g_conj]
  constructor
  · intro h
    have h2 := congrArg (grp Q t⁻¹) h
    rwa [g_inv_g, map_neg] at h2
  · intro h
    rw [h, map_neg, g_g_inv]

theorem dim_conj (Q : CoxFactor) (F : F16.Refl) (t w : Q.G) :
    dim (Kfw Q.cs Q.chi F (t * w * t⁻¹)) = dim (Kfw Q.cs Q.chi F w) := by
  have h := HXRF.U04Aux.Extreme.conjugate_piece Q F w t
  rw [L65CT.piece_eq_Kfw, L65CT.piece_eq_Kfw] at h
  exact ((F16.Glue.simpIso_homIso _ _ h).1).symm

theorem sJ (Q : CoxFactor) : sizeJ Q Refl.S = sizeJ' Q Refl.SR := by
  unfold sizeJ sizeJ'
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [InJ]
  cases Q.chi.colour j <;> simp

theorem sJ' (Q : CoxFactor) : sizeJ' Q Refl.S = sizeJ Q Refl.SR := by
  unfold sizeJ sizeJ'
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [InJ]
  cases Q.chi.colour j <;> simp

theorem sJsum (Q : CoxFactor) (F : F16.Refl) : sizeJ Q F + sizeJ' Q F = (Fintype.card Q.B : ℤ) := by
  unfold sizeJ sizeJ'
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem sJ_white (Q : CoxFactor) :
    sizeJ Q Refl.S = ((Finset.univ.filter (fun j => Q.chi.colour j = false)).card : ℤ) := by
  unfold sizeJ
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [InJ]

theorem sJ_black (Q : CoxFactor) :
    sizeJ Q Refl.SR = ((Finset.univ.filter (fun j => Q.chi.colour j = true)).card : ℤ) := by
  unfold sizeJ
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [InJ]

/-- `dim Fix(w) + dim Fix(-w) = dim ker(w^2 - 1)`. -/
theorem fixsum (Q : CoxFactor) (w : Q.G) :
    fixP Q w + fixN Q w =
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) := by
  have hsq : ∀ x, (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1) x = grp Q w (grp Q w x) - x := by
    intro x
    rw [LinearMap.sub_apply, ← g_mul]
    rfl
  set A := LinearMap.ker (grp Q w - LinearMap.id) with hA
  set B := LinearMap.ker (grp Q w + LinearMap.id) with hB
  have mA : ∀ x, x ∈ A ↔ grp Q w x = x := by
    intro x
    simp only [hA, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have mB : ∀ x, x ∈ B ↔ grp Q w x = -x := by
    intro x
    simp only [hB, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have hinf : A ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have ha := (mA x).1 (Submodule.mem_inf.1 hx).1
    have hb := (mB x).1 (Submodule.mem_inf.1 hx).2
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← ha]
      rw [hb, neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hsup : A ⊔ B = LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1) := by
    apply le_antisymm
    · apply sup_le
      · intro x hx
        rw [LinearMap.mem_ker, hsq, (mA x).1 hx, (mA x).1 hx, sub_self]
      · intro x hx
        rw [LinearMap.mem_ker, hsq, (mB x).1 hx, map_neg, (mB x).1 hx, neg_neg, sub_self]
    · intro x hx
      rw [LinearMap.mem_ker, hsq, sub_eq_zero] at hx
      refine Submodule.mem_sup.2 ⟨(1/2 : ℝ) • (x + grp Q w x), ?_, (1/2 : ℝ) • (x - grp Q w x), ?_, ?_⟩
      · rw [mA, map_smul, map_add, hx, add_comm]
      · rw [mB, map_smul, map_sub, hx, ← smul_neg, neg_sub]
      · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
        norm_num
  have key := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hinf, finrank_bot, add_zero, hsup] at key
  unfold fixP fixN
  rw [key]
  push_cast
  rfl

/-- Carter's lemma at `w^2`: `l_T(w^2) = n - dim Fix(w) - dim Fix(-w)`. -/
theorem len_sq (Q : CoxFactor) (w : Q.G) :
    (PRINTBR.reflLen Q.cs (w * w) : ℤ) = (Fintype.card Q.B : ℤ) - fixP Q w - fixN Q w := by
  have h := CARTER.unitProof_CARTER.2.1 Q.B Q.G Q.M Q.cs (w * w)
  have e : Module.finrank ℝ (PRINTBR.fixSp Q.cs (w * w)) =
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) := rfl
  rw [e] at h
  have h' : (PRINTBR.reflLen Q.cs (w * w) : ℤ) +
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) =
      (Fintype.card Q.B : ℤ) := by exact_mod_cast h
  have hs := fixsum Q w
  linarith

theorem c153_partA : COR153.C153_A := by
  intro Q w
  have hc := (RHOP.unitProof_RHOP.2.1 Q w).2.1
  have h1 := sJ Q
  have h2 := sJ' Q
  have hl := len_sq Q w
  unfold twoR
  linarith

theorem at_nf (Q : CoxFactor) (u : Q.G) (L : Finset Q.B) (hnf : IsNF Q L u 1) :
    dim (Kfw Q.cs Q.chi Refl.S u) + dim (Kfw Q.cs Q.chi Refl.SR u) = fixP Q u + fixN Q u - 2 := by
  have hS := (RHOP.unitProof_RHOP.1 Q Refl.S u L hnf).2
  have hR := (RHOP.unitProof_RHOP.1 Q Refl.SR u L hnf).2
  have hc := (RHOP.unitProof_RHOP.2.1 Q u).2.1
  have h1 := sJ Q
  have h2 := sJ' Q
  unfold twoR at hS hR
  linarith

theorem c153_partB : COR153.C153_B := by
  intro Q w
  obtain ⟨t, L, hnf⟩ := HXRF.U02Aux.normal_form Q w
  have h := at_nf Q _ L hnf
  rw [dim_conj, dim_conj, fixP_conj, fixN_conj] at h
  have hl := len_sq Q w
  linarith

/-- If `w^2 = 1`, no root is orthogonal to both `Fix(w)` and `Fix(-w)`: `Z(w)` is empty. -/
theorem zs_empty (Q : CoxFactor) (w : Q.G) (hw : w * w = 1) : Zs Q w = ∅ := by
  have ww : ∀ x, grp Q w (grp Q w x) = x := by
    intro x
    rw [← g_mul, hw, g_one]
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  have hR : g ∈ RP Q {x | grp Q w x = x ∨ grp Q w x = -x} := hg.1.1
  obtain ⟨groot, horth⟩ := hR
  have norm : bf Q g g = 1 := HXRF.LD3BAux.unit_root_norm Q groot
  have ha : bf Q g ((1/2 : ℝ) • (g + grp Q w g)) = 0 := by
    apply horth
    left
    rw [map_smul, map_add, ww, add_comm]
  have hb : bf Q g ((1/2 : ℝ) • (g - grp Q w g)) = 0 := by
    apply horth
    right
    rw [map_smul, map_sub, ww, ← smul_neg, neg_sub]
  have hsum : (1/2 : ℝ) • (g + grp Q w g) + (1/2 : ℝ) • (g - grp Q w g) = g := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ g, smul_smul]
    norm_num
  have hadd : bf Q g g = bf Q g ((1/2 : ℝ) • (g + grp Q w g)) + bf Q g ((1/2 : ℝ) • (g - grp Q w g)) := by
    have e : bf Q g ((1/2 : ℝ) • (g + grp Q w g) + (1/2 : ℝ) • (g - grp Q w g)) =
        bf Q g ((1/2 : ℝ) • (g + grp Q w g)) + bf Q g ((1/2 : ℝ) • (g - grp Q w g)) := by
      unfold bf
      rw [map_add]
    rw [hsum] at e
    exact e
  rw [ha, hb, norm] at hadd
  norm_num at hadd

theorem corr_zero (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (hw : w * w = 1) : corrJ Q F w = 0 := by
  have hz := zs_empty Q w hw
  have ho : oddComps Q w = ∅ := by
    ext C
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨b, hb⟩
    obtain ⟨hsub, hne, -⟩ := hb.1.1
    rw [hz] at hsub
    obtain ⟨x, hx⟩ := hne
    exact hsub hx
  unfold corrJ bw
  rw [ho, Set.ncard_empty]
  simp

theorem len_one (Q : CoxFactor) : PRINTBR.reflLen Q.cs (1 : Q.G) = 0 := by
  unfold PRINTBR.reflLen
  apply Nat.sInf_eq_zero.mpr
  left
  exact ⟨[], rfl, by simp, rfl⟩

theorem twoR_inv (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (hw : w * w = 1) : twoR Q F w = 2 * sizeJ Q F := by
  have hl := len_sq Q w
  rw [hw, len_one] at hl
  have hc := corr_zero Q F w hw
  have hs := sJsum Q F
  unfold twoR
  push_cast at hl
  linarith

theorem c153_partC : COR153.C153_C := by
  intro Q w hw
  have hF : ∀ F : F16.Refl, corrJ Q F w = 0 ∧ twoR Q F w = 2 * sizeJ Q F ∧
      dim (Kfw Q.cs Q.chi F w) + 1 = sizeJ Q F := by
    intro F
    refine ⟨corr_zero Q F w hw, twoR_inv Q F w hw, ?_⟩
    obtain ⟨t, L, hnf⟩ := HXRF.U02Aux.normal_form Q w
    have hu : t * w * t⁻¹ * (t * w * t⁻¹) = 1 := by
      have : t * w * t⁻¹ * (t * w * t⁻¹) = t * (w * w) * t⁻¹ := by group
      rw [this, hw, mul_one, mul_inv_cancel]
    have h := (RHOP.unitProof_RHOP.1 Q F _ L hnf).2
    rw [twoR_inv Q F _ hu, dim_conj] at h
    linarith
  refine ⟨zs_empty Q w hw, hF, ?_, ?_⟩
  · rw [(hF Refl.S).2.2, sJ_white]
  · rw [(hF Refl.SR).2.2, sJ_black]

end COR153Aux

theorem COR153.unitProof_C153 : COR153.UNIT_C153 :=
  ⟨COR153Aux.c153_partA, COR153Aux.c153_partB, COR153Aux.c153_partC⟩
