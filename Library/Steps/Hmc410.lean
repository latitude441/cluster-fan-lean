/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Dc13

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HM410
open Finset P4TR MvPolynomial DC13
open scoped Classical

variable {N : ℕ}

/-- `∏ k, (T - x_(j,k))` -/
noncomputable def cpol (N : ℕ) (j : Fin 2) : Polynomial (Pol N) :=
  ∏ k : Fin N, (Polynomial.X - Polynomial.C (X (j, k) : Pol N))

theorem cpol_monic (j : Fin 2) : (cpol N j).Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _

theorem cpol_natDegree (j : Fin 2) : (cpol N j).natDegree = N := by
  unfold cpol
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
  simp

theorem cpol_coeff_mem (j : Fin 2) {m : ℕ} (hm : m < N) : (cpol N j).coeff m ∈ coinvI N := by
  refine Ideal.subset_span ⟨fun τ => ?_, ?_⟩
  · have h : (cpol N j).map (pact (1 : Matrix (Fin 2) (Fin 2) ℂ) τ).toRingHom = cpol N j := by
      unfold cpol
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv τ _ _ fun k => ?_
      have : pact (1 : Matrix (Fin 2) (Fin 2) ℂ) τ (X (j, k)) = X (j, τ k) := by
        rw [pact_X]; fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun a => Polynomial.X - Polynomial.C a) this
    have h2 := congrArg (fun p => Polynomial.coeff p m) h
    simp only [Polynomial.coeff_map] at h2
    exact h2
  · have h : (cpol N j).map (constantCoeff : Pol N →+* ℂ) = Polynomial.X ^ N := by
      unfold cpol
      rw [Polynomial.map_prod]
      simp
    have h2 := congrArg (fun p => Polynomial.coeff p m) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at h2
    rw [h2, if_neg hm.ne]

/-- every variable has `N`-th power zero in the ring -/
theorem var_pow (p : Fin 2 × Fin N) : (Ideal.Quotient.mk (coinvI N) (X p)) ^ N = 0 := by
  obtain ⟨j, i⟩ := p
  have h : (cpol N j).map (Ideal.Quotient.mk (coinvI N)) = Polynomial.X ^ N := by
    ext m
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy m N with h | h | h
    · rw [if_neg h.ne]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (cpol_coeff_mem j h)
    · rw [if_pos h, h]
      have := cpol_monic (N := N) j
      rw [Polynomial.Monic, Polynomial.leadingCoeff, cpol_natDegree] at this
      rw [this, map_one]
    · rw [if_neg h.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [cpol_natDegree]; exact h), map_zero]
  have h2 := congrArg (Polynomial.eval (Ideal.Quotient.mk (coinvI N) (X (j, i)))) h
  rw [Polynomial.eval_pow, Polynomial.eval_X] at h2
  rw [← h2]
  unfold cpol
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

/-- **The diagonal coinvariant ring is finite dimensional**, so that the trace `Dl` is the trace of a matrix. -/
theorem DC_finite (N : ℕ) : Module.Finite ℂ (DC N) := by
  have : Algebra.IsIntegral ℂ (DC N) := ⟨fun a => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction f using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (R := ℂ) (A := DC N) (x := a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p n hp =>
      rw [map_mul]
      refine hp.mul ⟨Polynomial.X ^ N, Polynomial.monic_X_pow N, ?_⟩
      rw [Polynomial.eval₂_X_pow]; exact var_pow n⟩
  have : Algebra.FiniteType ℂ (DC N) := inferInstance
  exact Algebra.IsIntegral.finite

end HM410

namespace HM410
open Finset P4TR DC13 F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {N : ℕ}

/-- The value of Haiman's Proposition 3.13 at the one point `q = -1` (the other variable is 1). -/
def HaimanMinus (N : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), Dl !![1, 0; 0, -1] σ =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, (-1 : ℂ) ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ))

theorem minus_of_one (h : HaimanOne N) : HaimanMinus N := fun σ => h σ (-1)

/-- the closed value of 4.10 -/
noncomputable def val410 (σ : Equiv.Perm (Fin N)) : ℚ := (-1) ^ (eN σ + (N - oN σ) / 2) * reflVal σ

/-- the parking side at `-1` is the closed value (no premise) -/
theorem park_val (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, (-1 : ℂ) ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) = ((val410 σ : ℚ) : ℂ) := by
  have h1 : ∀ f ∈ PFix N σ, (-1 : ℂ) ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) =
      (((-1 : ℚ) ^ (N * (N - 1) / 2) * (-1) ^ (∑ i, (f i : ℕ)) : ℚ) : ℂ) := by
    intro f hf
    have h2 := park_le hf
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    rw [hd, Nat.add_sub_cancel_left, pow_add]
    push_cast
    have : ((-1 : ℂ) ^ (∑ i, (f i : ℕ))) * (-1) ^ (∑ i, (f i : ℕ)) = 1 := by rw [← mul_pow]; simp
    linear_combination (-(-1 : ℂ) ^ d) * this
  rw [Finset.sum_congr rfl h1, ← Rat.cast_sum, ← Finset.mul_sum, park_signed]
  have h3 : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (((Equiv.Perm.sign σ : ℤ) : ℚ) : ℂ) := by push_cast; rfl
  rw [h3, sign_eN, ← Rat.cast_mul]
  congr 1
  unfold val410 reflVal
  rw [pow_add, ← sign_exp]; ring

/-- the premise at `-1` says exactly that one reflection has the closed value -/
theorem minus_iff_val (k : ℕ) :
    HaimanMinus N ↔ ∀ σ : Equiv.Perm (Fin N), Dl (Sm * Rm N k) σ = ((val410 σ : ℚ) : ℂ) := by
  unfold HaimanMinus
  refine forall_congr' fun σ => ?_
  rw [park_val, Dl_refl]

/-- the homology side of 4.10 is the closed value (no premise) -/
theorem hom_val {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = Tmap χ F w v.1) ∧
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = Tmap χ F w v.1) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧
      ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * LTJ.sg (LTJ.nJ' (QA hn cs χ) F) = val410 w := by
  have hS := SG4F.unitProof_SG4F (n + 1) (by omega) (QA hn cs χ) (MulEquiv.refl _)
    (fun i => ⟨i.castSucc, i.succ, (Fin.castSucc_lt_succ).ne, hcs i⟩) F w
  refine ⟨hS.1, fun g hg => ⟨(hS.2 g hg).1, fun φ hφ => ?_⟩⟩
  have h1 := (hS.2 g hg).2 φ hφ
  rw [h1]
  have h3 : SG3N.NF (QA hn cs χ) F ((MulEquiv.refl (Equiv.Perm (Fin (n + 1)))).symm w) = reflVal w := by
    have := NF_typeA hn cs hcs χ F w
    refine Eq.trans this ?_
    unfold reflVal
    push_cast
    rw [show ((n : ℚ) + 1 + 1) = (n : ℚ) + 2 by ring]
    rfl
  have h4 : SG4BR.le w = eN w := by rw [eN_eq]; unfold SG4BR.le; congr
  have h5 : SG4BR.lo w = oN w := by rw [oN_eq]; unfold SG4BR.lo; congr
  rw [h4, h5]
  unfold val410
  refine congrArg₂ _ ?_ h3
  unfold LTJ.sg
  rw [← Nat.cast_add, zpow_natCast]
  push_cast; rfl

/-- the equality of 4.10 for one `F` and all `w`: homology trace times sign = trace on the diagonal coinvariants -/
def Eq410 {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (χ : Bicolouring cs) (F : Refl) : Prop :=
  ∀ (w : Equiv.Perm (Fin (n + 1))) (g : Equiv.Perm (LTJ.Vt (QA hn cs χ))), (∀ v, (g v).1 = Tmap χ F w v.1) →
    ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
      ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * LTJ.sg (LTJ.nJ' (QA hn cs χ) F) : ℚ) : ℂ) = Dl (Fm (n + 1) F) w

/-- `S = S R^0`, `S R = S R^1` -/
def kF : Refl → ℕ
  | Refl.S => 0
  | Refl.SR => 1

theorem Fm_eq (N : ℕ) (F : Refl) : Fm N F = Sm * Rm N (kF F) := by
  cases F
  · simp only [Fm, kF, Rm_zero, mul_one]
  · rfl

/-- **What 4.10 uses is what 4.10 says.** For `F = S` and for `F = SR`, the equality of 4.10 for all permutations of `n + 1` letters
is equivalent to the value of Haiman's Proposition 3.13 at `q = -1`. -/
theorem eq410_iff {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : Refl) :
    Eq410 hn cs χ F ↔ HaimanMinus (n + 1) := by
  rw [minus_iff_val (kF F), ← Fm_eq]
  constructor
  · intro h w
    obtain ⟨⟨g, hg⟩, h3⟩ := hom_val hn cs hcs χ F w
    obtain ⟨⟨φ, hφ⟩, h4⟩ := h3 g hg
    rw [← h w g hg φ hφ, h4 φ hφ]
  · intro h w g hg φ hφ
    rw [((hom_val hn cs hcs χ F w).2 g hg).2 φ hφ, h w]

end HM410

namespace HM410
open Finset P4TR DC13 MvPolynomial
open scoped Classical

/-- The arXiv text prints the weight of `f` as `∑ (f i - i)`, the negative of the degree. At `q = -1` the sign of the exponent
has no effect. -/
theorem minus_iff_printed (N : ℕ) : HaimanMinus N ↔ ∀ σ : Equiv.Perm (Fin N), Dl !![1, 0; 0, -1] σ =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, (-1 : ℂ) ^ (∑ i, (((f i : ℕ) : ℤ) - ((i : ℕ) : ℤ))) := by
  unfold HaimanMinus
  refine forall_congr' fun σ => ?_
  have h : ∀ f ∈ PFix N σ, (-1 : ℂ) ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) =
      (-1 : ℂ) ^ (∑ i, (((f i : ℕ) : ℤ) - ((i : ℕ) : ℤ))) := by
    intro f hf
    have h1 := park_le hf
    have h2 : ∑ i : Fin N, (i : ℕ) = N * (N - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) N, Finset.sum_range_id]
    have h3 : (∑ i, (((f i : ℕ) : ℤ) - ((i : ℕ) : ℤ))) = -((N * (N - 1) / 2 - ∑ i, (f i : ℕ) : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h2, Nat.cast_sub h1]; ring
    rw [h3, zpow_neg, zpow_natCast, ← inv_pow]
    norm_num
  rw [Finset.sum_congr rfl h]

section two

/-- `C ⊕ C x ⊕ C y` with `x x = x y = y y = 0` -/
abbrev T2 := TrivSqZeroExt ℂ (Fin 2 → ℂ)

/-- `x_(j,0) ↦ e_j`, `x_(j,1) ↦ - e_j` -/
noncomputable def ph : Pol 2 →ₐ[ℂ] T2 :=
  aeval fun p => (if p.2 = 0 then (1 : ℂ) else -1) • TrivSqZeroExt.inr (Pi.single p.1 1)

theorem ph_X (p : Fin 2 × Fin 2) :
    ph (X p) = (if p.2 = 0 then (1 : ℂ) else -1) • TrivSqZeroExt.inr (Pi.single p.1 1) := by simp [ph]

theorem ph_fst (f : Pol 2) : (ph f).fst = constantCoeff f := by
  have h : ((TrivSqZeroExt.fstHom ℂ ℂ (Fin 2 → ℂ)).comp ph).toRingHom = (constantCoeff : Pol 2 →+* ℂ) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ph]) fun p => ?_
    simp [ph_X]
    split_ifs <;> simp
  exact congrArg (fun φ : Pol 2 →+* ℂ => φ f) h

theorem ph_swap (f : Pol 2) :
    ph (pact 1 (Equiv.swap 0 1) f) = TrivSqZeroExt.map (-LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (ph f) := by
  have h : ph.comp (pact 1 (Equiv.swap 0 1)) = (TrivSqZeroExt.map (-LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))).comp ph := by
    refine MvPolynomial.algHom_ext fun p => ?_
    obtain ⟨j, i⟩ := p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, pact_X]
    fin_cases j <;> fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply, ph_X]
  exact congrArg (fun φ : Pol 2 →ₐ[ℂ] T2 => φ f) h

theorem ph_I (f : Pol 2) (hf : f ∈ coinvI 2) : ph f = 0 := by
  have h : coinvI 2 ≤ RingHom.ker ph.toRingHom := by
    unfold coinvI
    rw [Ideal.span_le]
    rintro g ⟨h1, h2⟩
    change ph g = 0
    have h3 := ph_swap g
    rw [h1] at h3
    have h4 := congrArg TrivSqZeroExt.snd h3
    rw [TrivSqZeroExt.snd_map] at h4
    refine TrivSqZeroExt.ext (by rw [ph_fst, h2]; rfl) ?_
    funext j
    have h5 := congrFun h4 j
    simp only [LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply] at h5
    rw [TrivSqZeroExt.snd_zero, Pi.zero_apply]
    linear_combination h5 / 2
  exact h hf

noncomputable def Ph : DC 2 →ₐ[ℂ] T2 := Ideal.Quotient.liftₐ (coinvI 2) ph ph_I

theorem Ph_mk (f : Pol 2) : Ph (Ideal.Quotient.mk _ f) = ph f := rfl

/-- the class of `x_(j,i)` -/
noncomputable def cl (j i : Fin 2) : DC 2 := Ideal.Quotient.mk (coinvI 2) (X (j, i))

theorem cl_one (j : Fin 2) : cl j 1 = - cl j 0 := by
  have h : (X (j, 0) + X (j, 1) : Pol 2) ∈ coinvI 2 := by
    refine Ideal.subset_span ⟨fun τ => ?_, by simp⟩
    have h1 : ∀ i, pact (1 : Matrix (Fin 2) (Fin 2) ℂ) τ (X (j, i)) = X (j, τ i) := fun i => by
      rw [pact_X]; fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply]
    have h2 := Equiv.sum_comp τ (fun i => (X (j, i) : Pol 2))
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
    rw [map_add, h1, h1, h2]
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_add] at h3
  exact eq_neg_of_add_eq_zero_right h3

theorem cl_mul (j k : Fin 2) : cl j 0 * cl k 0 = 0 := by
  have h : (X (j, 0) * X (k, 0) + X (j, 1) * X (k, 1) : Pol 2) ∈ coinvI 2 := by
    refine Ideal.subset_span ⟨fun τ => ?_, by simp⟩
    have h1 : ∀ j i, pact (1 : Matrix (Fin 2) (Fin 2) ℂ) τ (X (j, i)) = X (j, τ i) := fun j i => by
      rw [pact_X]; fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply]
    have h2 := Equiv.sum_comp τ (fun i => (X (j, i) * X (k, i) : Pol 2))
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
    rw [map_add, map_mul, map_mul, h1, h1, h1, h1, h2]
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_add, map_mul, map_mul] at h3
  change cl j 0 * cl k 0 + cl j 1 * cl k 1 = 0 at h3
  rw [cl_one, cl_one] at h3
  have h3 := (congrArg (cl j 0 * cl k 0 + ·) (neg_mul_neg (cl j 0) (cl k 0))).symm.trans h3
  change cl j 0 * cl k 0 + cl j 0 * cl k 0 = 0 at h3
  rw [← two_smul ℂ] at h3
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- the coordinates -/
noncomputable def co : DC 2 →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun a := ![(Ph a).fst, (Ph a).snd 0, (Ph a).snd 1]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

noncomputable def ba : (Fin 3 → ℂ) →ₗ[ℂ] DC 2 where
  toFun v := v 0 • (1 : DC 2) + v 1 • cl 0 0 + v 2 • cl 1 0
  map_add' v w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

theorem Ph_cl (j i : Fin 2) : Ph (cl j i) = (if i = 0 then (1 : ℂ) else -1) • TrivSqZeroExt.inr (Pi.single j 1) := ph_X (j, i)

theorem co_ba (v : Fin 3 → ℂ) : co (ba v) = v := by
  ext i
  fin_cases i <;> simp [co, ba, Ph_cl]

theorem ba_surj (a : DC 2) : ∃ v, ba v = a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨![a, 0, 0], ?_⟩
    simp only [ba, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
    rw [← Algebra.algebraMap_eq_smul_one]; rfl
  | add p q hp hq =>
    obtain ⟨v, hv⟩ := hp; obtain ⟨w, hw⟩ := hq
    exact ⟨v + w, by rw [map_add, hv, hw, map_add]⟩
  | mul_X p n hp =>
    obtain ⟨v, hv⟩ := hp
    obtain ⟨j, i⟩ := n
    have h0 : ∀ j, ba v * cl j 0 = v 0 • cl j 0 := fun j => by
      simp only [ba, LinearMap.coe_mk, AddHom.coe_mk, add_mul, smul_mul_assoc, cl_mul, one_mul, smul_zero, add_zero]
    have h1 : ∀ j : Fin 2, ∀ c : ℂ, ∃ w, ba w = c • cl j 0 := fun j c => by
      fin_cases j
      · exact ⟨![0, c, 0], by simp [ba]⟩
      · exact ⟨![0, 0, c], by simp [ba]⟩
    rw [map_mul, ← hv]
    change ∃ w, ba w = ba v * cl j i
    fin_cases i
    · obtain ⟨w, hw⟩ := h1 j (v 0)
      exact ⟨w, by rw [hw]; exact (h0 j).symm⟩
    · obtain ⟨w, hw⟩ := h1 j (-v 0)
      refine ⟨w, ?_⟩
      rw [hw]; change _ = ba v * cl j 1
      rw [cl_one, neg_smul, ← h0]
      exact (mul_neg (ba v) (cl j 0)).symm

noncomputable def eq2 : DC 2 ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.ofLinear co ba (LinearMap.ext co_ba) (LinearMap.ext fun a => by
    obtain ⟨v, rfl⟩ := ba_surj a
    change ba (co (ba v)) = ba v
    rw [co_ba])

/-- the ring of `S_2` has dimension 3 -/
theorem finrank_DC2 : Module.finrank ℂ (DC 2) = 3 := by rw [eq2.finrank_eq]; simp

theorem Dl2 (t : ℂ) (σ : Equiv.Perm (Fin 2)) :
    Dl !![1, 0; 0, t] σ = 1 + (if σ 0 = 0 then 1 else -1) * (1 + t) := by
  have h1 : dact !![1, 0; 0, t] σ (1 : DC 2) = 1 := by
    change Ideal.Quotient.mk _ (pact _ σ 1) = _
    rw [map_one, map_one]
  have h2 : dact !![1, 0; 0, t] σ (cl 0 0) = cl 0 (σ 0) := by
    unfold cl; rw [dact_mk, pact_X]; simp [Fin.sum_univ_two]
  have h3 : dact !![1, 0; 0, t] σ (cl 1 0) = t • cl 1 (σ 0) := by
    unfold cl; rw [dact_mk, pact_X]; simp only [Fin.sum_univ_two]
    simp; rfl
  unfold Dl
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun eq2), Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  have e0 : eq2.symm (Pi.single 0 1) = 1 := by change ba _ = _; simp [ba]
  have e1 : eq2.symm (Pi.single 1 1) = cl 0 0 := by change ba _ = _; simp [ba]
  have e2 : eq2.symm (Pi.single 2 1) = cl 1 0 := by change ba _ = _; simp [ba]
  rw [e0, e1, e2, h1, h2, h3]
  change co 1 0 + co (cl 0 (σ 0)) 1 + co (t • cl 1 (σ 0)) 2 = _
  simp only [co, LinearMap.coe_mk, AddHom.coe_mk, map_one, map_smul, Ph_cl]
  split_ifs <;> simp
  ring

theorem PFix2 (σ : Equiv.Perm (Fin 2)) : PFix 2 σ =
    if σ 0 = 0 then {![0, 0], ![0, 1], ![1, 0]} else {![0, 0]} := by
  have h : ∀ σ : Equiv.Perm (Fin 2), (∀ f : Fin 2 → Fin 2,
      ((∀ u < 3, u ≤ ∑ i, if (f i : ℕ) < u then 1 else 0) ∧ ∀ i, f (σ i) = f i) ↔
        f ∈ (if σ 0 = 0 then ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) else {![0, 0]})) := by decide
  ext f
  have := h σ f
  unfold PFix
  rw [mem_filter]
  simp only [mem_univ, true_and, Finset.card_filter, ← Nat.lt_succ_iff (n := 2)]
  convert this

/-- **The premise of 4.10 holds for `N = 2`** (all of `HaimanOne`, not only the value at `-1`). -/
theorem haimanOne_two : HaimanOne 2 := by
  intro σ t
  rw [Dl2, PFix2]
  have h : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ Equiv.Perm.sign σ = 1) ∨ (σ 0 ≠ 0 ∧ Equiv.Perm.sign σ = -1) := by decide
  rcases h σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_pos h1, h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [Fin.sum_univ_two]; ring
  · rw [if_neg h1, if_neg h1, h2, Finset.sum_singleton]
    simp [Fin.sum_univ_two]

/-- with the weight as the arXiv text prints it, the identity for all `t` is false at `N = 2`. -/
theorem printed_false : ¬ ∀ (σ : Equiv.Perm (Fin 2)) (t : ℂ), Dl !![1, 0; 0, t] σ =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix 2 σ, t ^ (∑ i, (((f i : ℕ) : ℤ) - ((i : ℕ) : ℤ))) := by
  intro h
  have h1 := h 1 2
  rw [Dl2, PFix2, if_pos (by simp), if_pos (by simp), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  simp [Fin.sum_univ_two] at h1
  norm_num at h1

end two
end HM410
