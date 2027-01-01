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

namespace COR152

open F1 F16 F18 HXRF RHOP

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- (A) For every `w`: `Fix(w) ∩ Fix(-w) = 0` and `Fix(w) + Fix(-w) = ker(w^2 - 1)` (internal direct sum). -/
def C152_A : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    LinearMap.ker (grp Q w - LinearMap.id) ⊓ LinearMap.ker (grp Q w + LinearMap.id) = ⊥ ∧
    LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id) =
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)

/-- (B) For every `w`: `l_T(w^2) = n - dim Fix(w) - dim Fix(-w)`, `l_T(w^2)` = the number of non-real eigenvalues of `w`, this
number is even, and `l_T(w^2) = 2 p(w)` with `p(w)` = half the number of non-real eigenvalues. -/
def C152_B : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (PRINTBR.reflLen Q.cs (w * w) : ℤ) = (Fintype.card Q.B : ℤ) - fixP Q w - fixN Q w ∧
    (PRINTBR.reflLen Q.cs (w * w) : ℤ) = (nonreal Q w : ℤ) ∧
    Even (nonreal Q w) ∧
    (PRINTBR.reflLen Q.cs (w * w) : ℤ) = 2 * ((nonreal Q w / 2 : ℕ) : ℤ)

/-- (C) For every `w` and both colourings: `2 r_J(w) = 2|J| - l_T(w^2) - corr_J(w)`. -/
def C152_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    twoR Q F w = 2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - corrJ Q F w

/-- (D) At every normal form `(L, u)`: `2 (dim K(F, u) + 1) = 2|J| - l_T(u^2) - corr_J(u)`. -/
def C152_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    2 * (dim (Kfw Q.cs Q.chi F u) + 1) = 2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (u * u) : ℤ) - corrJ Q F u

/-- (E) For every `w`: there is a conjugate `u = t w t⁻¹` of `w` which is a normal form, and for every such `u`,
`2 (dim K(F, w) + 1) = 2|J| - l_T(w^2) - corr_J(u)` (the correction read at the normal form `u`). -/
def C152_E : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (∃ (t : Q.G) (L : Finset Q.B), IsNF Q L (t * w * t⁻¹) 1) ∧
    ∀ (F : F16.Refl) (t : Q.G) (L : Finset Q.B), IsNF Q L (t * w * t⁻¹) 1 →
      2 * (dim (Kfw Q.cs Q.chi F w) + 1) =
        2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - corrJ Q F (t * w * t⁻¹)

def UNIT_C152 : Prop := C152_A ∧ C152_B ∧ C152_C ∧ C152_D ∧ C152_E

end COR152

namespace COR152Aux

open F1 F16 F18 HXRF RHOP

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

theorem sJsum (Q : CoxFactor) (F : F16.Refl) : sizeJ Q F + sizeJ' Q F = (Fintype.card Q.B : ℤ) := by
  unfold sizeJ sizeJ'
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Part (A): the internal direct sum. -/
theorem c152_partA : COR152.C152_A := by
  intro Q w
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
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    have ha := (mA x).1 (Submodule.mem_inf.1 hx).1
    have hb := (mB x).1 (Submodule.mem_inf.1 hx).2
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← ha]
      rw [hb, neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · apply le_antisymm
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

/-- `dim Fix(w) + dim Fix(-w) = dim ker(w^2 - 1)` (from part (A)). -/
theorem fixsum (Q : CoxFactor) (w : Q.G) :
    fixP Q w + fixN Q w =
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) := by
  obtain ⟨hinf, hsup⟩ := c152_partA Q w
  have key := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (grp Q w - LinearMap.id))
    (LinearMap.ker (grp Q w + LinearMap.id))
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

theorem c152_partB : COR152.C152_B := by
  intro Q w
  have h1 := len_sq Q w
  have hb := (RHOP.unitProof_RHOP.2.1 Q w).2.2
  have h2 : (PRINTBR.reflLen Q.cs (w * w) : ℤ) = (nonreal Q w : ℤ) := by linarith
  have hev : Even (nonreal Q w) := by
    obtain ⟨t, L, hnf⟩ := HXRF.U02Aux.normal_form Q w
    have hc := (RHOP.unitProof_RHOP.2.2 Q Refl.S _ L hnf).2.1
    have hbu := (RHOP.unitProof_RHOP.2.1 Q (t * w * t⁻¹)).2.2
    rw [fixP_conj, fixN_conj] at hbu
    have : (nonreal Q (t * w * t⁻¹) : ℤ) = (nonreal Q w : ℤ) := by linarith
    have : nonreal Q (t * w * t⁻¹) = nonreal Q w := by exact_mod_cast this
    rwa [this] at hc
  refine ⟨h1, h2, hev, ?_⟩
  rw [h2]
  obtain ⟨k, hk⟩ := hev
  rw [hk]
  have : (k + k) / 2 = k := by omega
  rw [this]
  push_cast
  ring

theorem c152_partC : COR152.C152_C := by
  intro Q F w
  have h1 := len_sq Q w
  have hs := sJsum Q F
  unfold twoR
  linarith

theorem c152_partD : COR152.C152_D := by
  intro Q F u L hnf
  have h := (RHOP.unitProof_RHOP.1 Q F u L hnf).2
  rw [h]
  exact c152_partC Q F u

theorem c152_partE : COR152.C152_E := by
  intro Q w
  refine ⟨HXRF.U02Aux.normal_form Q w, ?_⟩
  intro F t L hnf
  have h := c152_partD Q F _ L hnf
  rw [dim_conj] at h
  have h1 := len_sq Q w
  have h2 := len_sq Q (t * w * t⁻¹)
  rw [fixP_conj, fixN_conj] at h2
  rw [h]
  linarith

end COR152Aux

theorem COR152.unitProof_C152 : COR152.UNIT_C152 :=
  ⟨COR152Aux.c152_partA, COR152Aux.c152_partB, COR152Aux.c152_partC, COR152Aux.c152_partD, COR152Aux.c152_partE⟩
