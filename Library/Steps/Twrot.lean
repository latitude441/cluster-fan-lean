/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Conj86full
public import Library.Steps.Rothom
public import Library.Base059.BaseApi
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section
open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder
namespace NCL
variable {σ : Type} [Fintype σ] [DecidableEq σ]
namespace Dat
variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

/-- a symmetry of the datum: a real orthogonal matrix that normalises `W`, fixes `c` and the regular eigenvector -/
structure Sym where
  A : Matrix σ σ ℝ
  orth : Aᵀ * A = 1
  φ : W ≃* W
  comm : ∀ w, A * D.ρ w = D.ρ (φ w) * A
  fc : φ D.c = D.c
  fv : A.map (algebraMap ℝ ℂ) *ᵥ D.v1 = D.v1

/-- the weight of the monomials of a weighted homogeneous polynomial -/
theorem wt_of (f : MvPolynomial σ ℂ) (N : ℕ) (hf : ∀ z, eval (D.sc 2 z) f = 2 ^ N * eval z f) :
    ∀ m ∈ f.support, ∑ k, D.d k * m k = N := by
  intro m hm
  let wt : (σ →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : MvPolynomial σ ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ((2 : ℂ) ^ wt m - 2 ^ N))
  have hg : g = 0 := by
    refine pext fun z => ?_
    have h1 : eval (D.sc 2 z) f = 2 ^ N * eval z f := hf z
    rw [eval_eq', eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this]; ring
  have h2 := congrArg (fun q : MvPolynomial σ ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ wt m = 2 ^ N := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)

namespace Sym
variable {D} (S : D.Sym)

noncomputable def AC : Matrix σ σ ℂ := S.A.map (algebraMap ℝ ℂ)
noncomputable def ap : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := S.AC.mulVecLin
theorem ap_apply (x : σ → ℂ) : S.ap x = S.AC *ᵥ x := rfl
theorem AC_orth : S.ACᵀ * S.AC = 1 := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix S.orth
  rw [map_mul, map_one] at this
  exact this
theorem AC_orth' : S.AC * S.ACᵀ = 1 := mul_eq_one_comm.mp S.AC_orth
theorem ap_act (w : W) (x : σ → ℂ) : S.ap (D.act w x) = D.act (S.φ w) (S.ap x) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (S.comm w)
  rw [map_mul, map_mul] at this
  rw [ap_apply, ap_apply, act_apply, act_apply, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ x) this
theorem ap_inj : Function.Injective S.ap := fun x y h => by
  have := congrArg (S.ACᵀ *ᵥ ·) h
  simpa [ap_apply, mulVec_mulVec, AC_orth] using this
theorem ap_v1 : S.ap D.v1 = D.v1 := S.fv

theorem exists_q : ∃ q : σ → MvPolynomial σ ℂ, ∀ j, sub S.AC (D.p j) = aeval D.p (q j) := by
  have : ∀ j, ∃ q, sub S.AC (D.p j) = aeval D.p q := fun j => D.gen _ fun w x => by
    rw [eval_sub, eval_sub]
    exact (congrArg (fun y => eval y (D.p j)) (S.ap_act w x)).trans (D.inv (S.φ w) _ j)
  choose q hq using this
  exact ⟨q, hq⟩
noncomputable def q : σ → MvPolynomial σ ℂ := S.exists_q.choose
theorem q_spec (j : σ) : sub S.AC (D.p j) = aeval D.p (S.q j) := S.exists_q.choose_spec j
/-- the map on the quotient -/
noncomputable def qq (z : σ → ℂ) : σ → ℂ := fun j => eval z (S.q j)
theorem P_ap (x : σ → ℂ) : D.P (S.ap x) = S.qq (D.P x) := by
  funext j
  have := congrArg (eval x) (S.q_spec j)
  rw [eval_sub, eval_aeval] at this
  exact this

theorem qq_sc (t : ℂ) (z : σ → ℂ) : S.qq (D.sc t z) = D.sc t (S.qq z) := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← D.P_smul, ← P_ap, map_smul, D.P_smul, P_ap]

theorem q_last (j : σ) : ∀ m ∈ (S.q j).support, m D.last ≤ 1 := by
  intro m hm
  have h1 := D.wt_of (S.q j) (D.d j) (fun z => congrFun (S.qq_sc 2 z) j) m hm
  have h2 : D.d D.last * m D.last ≤ ∑ k, D.d k * m k :=
    Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hle : D.d j ≤ D.h := by
    by_cases hk : j = D.last
    · rw [hk, D.d_last]
    · exact (D.d_lt j hk).le
  have h8 := D.d_ge D.last
  rw [h1, D.d_last] at h2
  rw [D.d_last] at h8
  by_contra hc
  have : D.h * 2 ≤ D.h * m D.last := Nat.mul_le_mul_left _ (by omega)
  omega

theorem sc_zero (z : σ → ℂ) : D.sc 0 z = 0 := by
  funext k; have := D.d_ge k; simp [sc]; omega

theorem qq_e : S.qq (-D.e) = -D.e := by rw [← D.P_v1, ← P_ap, ap_v1]
theorem qq_zero : S.qq 0 = 0 := by
  have := S.qq_sc 0 0
  rwa [sc_zero, sc_zero] at this

theorem q_diff (j : σ) (z : σ → ℂ) : eval (z + D.e) (S.q j) - eval z (S.q j) = D.e j := by
  set g : (σ → ℂ) → ℂ := fun z => eval (z + D.e) (S.q j) - eval z (S.q j) with hg
  have hd : D.d j ≤ D.h := by
    by_cases hk : j = D.last
    · rw [hk, D.d_last]
    · exact (D.d_lt j hk).le
  have key : ∀ z (t : ℂ), t ≠ 0 → t ^ (D.h - D.d j) * g (D.sc t z) = g z := by
    intro z t ht
    have h1 := D.affine (S.q j) (S.q_last j) (D.sc t z) (t ^ D.h * 1)
    rw [← D.sc_line] at h1
    have h2 : ∀ z, eval (D.sc t z) (S.q j) = t ^ D.d j * eval z (S.q j) := fun z => congrFun (S.qq_sc t z) j
    rw [h2, h2, one_smul, mul_one] at h1
    have h3 : t ^ D.d j * (t ^ (D.h - D.d j) * g (D.sc t z)) = t ^ D.d j * g z := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hd]
      simp only [hg]; rw [h2]
      linear_combination -h1
    exact mul_left_cancel₀ (pow_ne_zero _ ht) h3
  have hgc : Continuous g := by
    simp only [hg]
    exact ((MvPolynomial.continuous_eval _).comp (continuous_id.add continuous_const)).sub (MvPolynomial.continuous_eval _)
  have hsc : ∀ z, Continuous fun t : ℂ => D.sc t z := fun z => by unfold sc; fun_prop
  have h0 : ∀ z, (0 : ℂ) ^ (D.h - D.d j) * g 0 = g z := by
    intro z
    have h1 : (fun t : ℂ => t ^ (D.h - D.d j) * g (D.sc t z)) = fun _ => g z :=
      Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ((continuous_pow _).mul (hgc.comp (hsc z))) continuous_const fun t ht => key z t ht
    have := congrFun h1 0
    rwa [sc_zero] at this
  change g z = _
  by_cases hj : j = D.last
  · have h2 : g (-D.e) = 1 := by
      simp only [hg]
      rw [neg_add_cancel]
      have h3 := congrFun S.qq_e j
      have h4 := congrFun S.qq_zero j
      change eval _ (S.q j) = _ at h3 h4
      rw [h3, h4, hj]; simp [e]
    rw [← h0 z, h0 (-D.e), h2, hj]; simp [e]
  · have h2 : D.h - D.d j ≠ 0 := by have := D.d_lt j hj; omega
    rw [← h0 z, zero_pow h2, zero_mul]; simp [e, Pi.single_eq_of_ne hj]

theorem qq_line (z : σ → ℂ) (s : ℂ) : S.qq (z + s • D.e) = S.qq z + s • D.e := by
  funext j
  have := D.affine (S.q j) (S.q_last j) z s
  rw [S.q_diff j z] at this
  exact this
theorem qq_sub (z : σ → ℂ) (s : ℂ) : S.qq (z - s • D.e) = S.qq z - s • D.e := by
  rw [sub_eq_add_neg, ← neg_smul, qq_line, neg_smul, ← sub_eq_add_neg]

theorem qq_Q (z : σ → ℂ) : S.qq z ∈ D.Q ↔ z ∈ D.Q := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← P_ap, D.mem_Q, D.mem_Q]
  constructor
  · intro h w hw
    have := h (S.φ w) (by rw [← ap_act, hw])
    exact S.φ.injective (this.trans (map_one _).symm)
  · intro h w hw
    have := h (S.φ.symm w) (S.ap_inj (by rw [ap_act, MulEquiv.apply_symm_apply, hw]))
    rw [← S.φ.apply_symm_apply w, this, map_one]
theorem rts {M : ℕ} {p : σ → ℂ} (h : D.Rts M p) : D.Rts M (S.qq p) := by
  intro u hu
  refine h u fun h' => hu ?_
  have := (S.qq_Q (p - u • D.e)).mpr h'
  rwa [qq_sub] at this

noncomputable def apL : (σ → ℂ) →L[ℂ] (σ → ℂ) := LinearMap.toContinuousLinearMap S.ap
theorem apL_apply (x : σ → ℂ) : S.apL x = S.ap x := rfl

theorem WLs {M : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) :
    D.WL M (fun j => S.φ (a j)) (S.qq p) (fun w => S.ap (f w)) where
  an1 w hw := (S.apL.analyticAt _).comp (h.an1 w hw)
  an2 w hw := (S.apL.analyticAt _).comp (h.an2 w hw)
  an3 j w h1 h2 := by
    have := (S.apL.analyticAt _).comp (h.an3 j w h1 h2)
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    change S.ap (if u.im < st M j then f u else D.act (a j) (f u)) = if u.im < st M j then S.ap (f u) else D.act (S.φ (a j)) (S.ap (f u))
    split_ifs
    · rfl
    · exact S.ap_act _ _
  per w := by rw [h.per, ap_act, S.fc]
  lift w hw := by rw [P_ap, h.lift w hw, qe, qe, qq_sub]
  asym := by
    have h1 := (S.apL.continuous.tendsto 0).comp h.asym
    rw [map_zero] at h1
    refine h1.congr fun w => ?_
    change S.ap (f w - Complex.exp (w / D.h) • D.v1) = _
    rw [map_sub, map_smul, ap_v1]

theorem lab_s {M : ℕ} (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : D.lab hM (fun i => S.φ (y i)) j = S.φ (D.lab hM y j) := by
  simp only [lab, xt, map_inv, map_mul, map_zpow, S.fc]
theorem isB {M : ℕ} (hM : 1 ≤ M) {y : Fin M → W} {z : σ → ℂ} (h : D.IsB hM y z) : D.IsB hM (fun i => S.φ (y i)) (S.ap z) := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  refine ⟨S.qq p, fun w => S.ap (f w), ?_, S.rts h2, (S.apL.continuous.tendsto z).comp h3⟩
  have := S.WLs h1
  rwa [show (fun j => S.φ (D.lab hM y j)) = D.lab hM (fun i => S.φ (y i)) from funext fun j => (S.lab_s hM y j).symm] at this
/-- the labels: `Psi (δ a) = δ Psi a` -/
theorem rel {M : ℕ} (hM : 1 ≤ M) {a : Set W × (Fin M → W)} {v : σ → ℂ} (h : D.Rel hM a v) :
    D.Rel hM (S.φ '' a.1, fun i => S.φ (a.2 i)) (S.ap v) := by
  obtain ⟨z, u, hu, hz, rfl⟩ := h
  exact ⟨S.ap z, S.φ u, ⟨u, hu, rfl⟩, S.isB hM hz, S.ap_act u z⟩

/-- the Jacobian matrix of the map on the quotient -/
noncomputable def Jq (z : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun i k => eval z (pderiv k (S.q i))

theorem grad_ap (i : σ) (x : σ → ℂ) :
    Dat.grad (D.p i) (S.ap x) = S.AC *ᵥ ((D.J x)ᵀ *ᵥ Dat.grad (S.q i) (D.P x)) := by
  have h1 := Dat.grad_sub S.AC (D.p i) x
  rw [S.q_spec, D.grad_comp] at h1
  rw [h1, mulVec_mulVec, AC_orth', one_mulVec, ap_apply]
theorem Jt_ap (x : σ → ℂ) : (D.J (S.ap x))ᵀ = S.AC * ((D.J x)ᵀ * (S.Jq (D.P x))ᵀ) := by
  ext s i
  have h2 : (D.J (S.ap x))ᵀ s i = Dat.grad (D.p i) (S.ap x) s := rfl
  rw [h2, grad_ap, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]; rfl
theorem J_ap (x : σ → ℂ) : D.J (S.ap x) = S.Jq (D.P x) * D.J x * S.ACᵀ := by
  rw [← transpose_transpose (D.J (S.ap x)), Jt_ap, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]

theorem Jq_line (z : σ → ℂ) (s : ℂ) : S.Jq (z + s • D.e) = S.Jq z := by
  ext i k
  have h1 : tr (s • D.e) (S.q i) = S.q i + C (s * D.e i) := pext fun z => by
    rw [eval_tr, map_add, eval_C]
    exact congrFun (S.qq_line z s) i
  have h2 := congrArg (pderiv k) h1
  rw [pderiv_tr, map_add, pderiv_C, add_zero] at h2
  have h3 := congrArg (eval z) h2
  rw [eval_tr] at h3
  exact h3

theorem B_qq (z : σ → ℂ) : D.B (S.qq z) = S.Jq z * D.B z * (S.Jq z)ᵀ := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← P_ap, D.B_P, D.B_P, J_ap]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S.ACᵀ) S.AC, AC_orth, Matrix.one_mul]
theorem eta_qq (z : σ → ℂ) : D.eta (S.qq z) = S.Jq z * D.eta z * (S.Jq z)ᵀ := by
  have h1 : S.qq z + D.e = S.qq (z + D.e) := by have := S.qq_line z 1; rw [one_smul] at this; exact this.symm
  have h2 : S.Jq (z + D.e) = S.Jq z := by have := S.Jq_line z 1; rwa [one_smul] at this
  rw [eta, h1, B_qq, B_qq, h2, eta, Matrix.mul_sub, Matrix.sub_mul]
theorem Jq_unit (z : σ → ℂ) : IsUnit (S.Jq z).det := by
  have h := D.det_eta_unit (S.qq z)
  rw [eta_qq, det_mul, det_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)
theorem U_qq (z : σ → ℂ) : (S.Jq z)ᵀ * D.U (S.qq z) = D.U z * (S.Jq z)ᵀ := by
  have h1 := D.eta_U (S.qq z)
  rw [eta_qq, B_qq, ← D.eta_U z] at h1
  have hu : IsUnit (S.Jq z * D.eta z).det := by rw [det_mul]; exact (S.Jq_unit z).mul (D.det_eta_unit z)
  have h2 : (S.Jq z * D.eta z) * ((S.Jq z)ᵀ * D.U (S.qq z)) = (S.Jq z * D.eta z) * (D.U z * (S.Jq z)ᵀ) := by
    simpa only [Matrix.mul_assoc] using h1
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr hu).mul_left_cancel h2
theorem U_pow (z : σ → ℂ) (M : ℕ) : (S.Jq z)ᵀ * D.U (S.qq z) ^ M = D.U z ^ M * (S.Jq z)ᵀ := by
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, U_qq, ← Matrix.mul_assoc, ← pow_succ]
theorem Jq_e1 (z : σ → ℂ) : (S.Jq z)ᵀ *ᵥ D.e1 = D.e1 := by
  have h1 : S.q D.one = X D.one := pext fun z => by
    obtain ⟨x, rfl⟩ := D.P_surj z
    have h2 : eval (S.ap x) (D.p D.one) = eval (D.P x) (S.q D.one) := congrFun (S.P_ap x) D.one
    rw [← h2, D.p_one, eval_X]
    change _ = eval x (D.p D.one)
    rw [D.p_one, ap_apply, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, AC_orth, one_mulVec]
  funext k
  rw [e1, mulVec_single_one]
  change eval z (pderiv k (S.q D.one)) = _
  rw [h1]
  by_cases hk : k = D.one
  · subst hk; simp
  · rw [pderiv_X_of_ne (Ne.symm hk)]; simp [Pi.single_eq_of_ne hk]
/-- `Theta (δ x) = δ Theta x` -/
theorem Th_ap (M : ℕ) (x : σ → ℂ) : D.Th M (S.ap x) = S.ap (D.Th M x) := by
  have h1 := S.Jt_ap x
  have h2 := S.U_pow (D.P x) M
  rw [D.Th_eq, D.Th_eq, P_ap, h1, ap_apply]
  calc (S.AC * ((D.J x)ᵀ * (S.Jq (D.P x))ᵀ)) *ᵥ (D.U (S.qq (D.P x)) ^ M *ᵥ D.e1)
      = S.AC *ᵥ ((D.J x)ᵀ *ᵥ (((S.Jq (D.P x))ᵀ * D.U (S.qq (D.P x)) ^ M) *ᵥ D.e1)) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by rw [h2, ← mulVec_mulVec, Jq_e1]

end Sym
end Dat
end NCL
end

section
open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder
namespace NCL
variable {σ : Type} [Fintype σ] [DecidableEq σ]
namespace Dat
variable {W : Type} [Group W] [Fintype W] {D : Dat σ W}
namespace Sym
variable (S : D.Sym)

noncomputable def apE : (σ → ℂ) ≃ₗ[ℂ] (σ → ℂ) :=
  LinearEquiv.ofInjectiveEndo S.ap S.ap_inj
theorem apE_apply (x : σ → ℂ) : S.apE x = S.ap x := rfl

theorem fixS_map (x : W) : D.fixS (S.φ x) = (D.fixS x).map S.apE.toLinearMap := by
  ext y
  obtain ⟨z, rfl⟩ := S.apE.surjective y
  rw [mem_fixS, apE_apply, ← ap_act, Submodule.mem_map]
  constructor
  · intro h; exact ⟨z, D.mem_fixS.mpr (S.ap_inj h), rfl⟩
  · rintro ⟨z', h, h'⟩
    have : z' = z := S.apE.injective h'
    subst this; rw [D.mem_fixS.mp h]
theorem fix_le (x t : W) : D.fixS (S.φ x) ≤ D.fixS (S.φ t) ↔ D.fixS x ≤ D.fixS t := by
  rw [fixS_map, fixS_map]
  exact Submodule.map_le_map_iff_of_injective S.apE.injective _ _
theorem cod_s (x : W) : D.cod (S.φ x) = D.cod x := by
  unfold cod; rw [fixS_map, LinearEquiv.finrank_map_eq]
theorem rp_s {M : ℕ} (y : Fin M → W) : rp (fun i => S.φ (y i)) = S.φ (rp y) := by
  unfold rp
  rw [map_list_prod, List.map_reverse, List.map_ofFn]; rfl

/-- the action on the parking functions -/
def sy {M : ℕ} (a : Set W × (Fin M → W)) : Set W × (Fin M → W) := (S.φ '' a.1, fun i => S.φ (a.2 i))

theorem sy_mem {M : ℕ} {a : Set W × (Fin M → W)} (h : a ∈ D.PkD M) : S.sy a ∈ D.PkD M := by
  obtain ⟨⟨u, hu⟩, hl⟩ := h
  have hx : (rp (S.sy a).2)⁻¹ * D.c = S.φ ((rp a.2)⁻¹ * D.c) := by
    change (rp (fun i => S.φ (a.2 i)))⁻¹ * D.c = _
    rw [rp_s, map_mul, map_inv, S.fc]
  refine ⟨⟨S.φ u, ?_⟩, ?_⟩
  · rw [hx]
    change S.φ '' a.1 = _
    rw [hu]; ext g; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨S.φ t, (S.fix_le _ _).mpr ht, map_mul _ _ _⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t, rfl⟩ := S.φ.surjective t
      exact ⟨u * t, ⟨t, (S.fix_le _ _).mp ht, rfl⟩, map_mul _ _ _⟩
  · unfold Len at hl ⊢
    rw [hx, cod_s, ← hl]
    congr 1
    exact Finset.sum_congr rfl fun i _ => S.cod_s _

end Sym
end Dat
end NCL
end

section
open MvPolynomial Module Matrix Topology Filter NCCount
open scoped ComplexOrder TensorProduct RealInnerProductSpace
namespace NCL
variable {n : ℕ}

/-- the eigenspace of `w δ` -/
noncomputable def Dat.Sym.eig {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} (S : D.Sym) (w : W) (μ : ℂ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (D.act w ∘ₗ S.ap - μ • LinearMap.id)
theorem Dat.Sym.mem_eig {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} (S : D.Sym) (w : W) (μ : ℂ) (x : Fin n → ℂ) :
    x ∈ S.eig w μ ↔ D.act w (S.ap x) = μ • x := by
  simp [Dat.Sym.eig, sub_eq_zero]

theorem tw_count (hBG : BGSplit) {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Fintype W] (D : Dat (Fin n) W) (hρ : D.ρ = matH W) {c : W} (hc : D.c = c)
    (S : D.Sym) (m : ℕ) (w : W) (v : ℕ) :
    Set.ncard {a | a ∈ Park W c (m + 1) ∧ act W w (S.sy ((rho W c)^[v] a)) = a} =
      ((m + 1) * orderOf c + 1) ^ finrank ℂ (S.eig w (theta (m + 1) (orderOf c) ^ v)) := by
  classical
  have hM : 1 ≤ m + 1 := by omega
  have hh : D.h = orderOf c := by rw [← D.c_ord, hc]
  have hth : theta (m + 1) (orderOf c) = D.th (m + 1) := by rw [theta, Dat.th, hh]
  have hP := park_iff D hρ hc (m + 1)
  have hsy : ∀ a ∈ Park W c (m + 1), S.sy a ∈ Park W c (m + 1) := fun a ha => by rw [hP] at ha ⊢; exact S.sy_mem ha
  let ψ : PreP W (m + 1) → Fin n → ℂ := fun a => if h : ∃ v, D.Rel hM a v then h.choose else 0
  have hψ : ∀ a ∈ Park W c (m + 1), ∀ v, D.Rel hM a v → ψ a = v := by
    intro a ha v hv
    have h : ∃ v, D.Rel hM a v := ⟨v, hv⟩
    simp only [ψ, dif_pos h]
    exact Dat.R2 hM (hP ▸ ha) h.choose_spec hv
  have hψ' : ∀ a ∈ Park W c (m + 1), D.Rel hM a (ψ a) := by
    intro a ha
    obtain ⟨v, hv⟩ := Dat.R1 hBG hM (hP ▸ ha)
    rw [hψ a ha v hv]; exact hv
  set θ := D.th (m + 1) with hθ
  have hθ0 : θ ≠ 0 := Dat.th_ne
  have hθ1 : θ ^ ((m + 1) * D.h) = 1 := by
    rw [hθ, Dat.th, ← Complex.exp_nat_mul]
    have h1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have h2 : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
    rw [show (((m + 1) * D.h : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * D.h)) = 2 * Real.pi * Complex.I by push_cast at h1 ⊢; field_simp]
    exact Complex.exp_two_pi_mul_I
  have hmem : ∀ (k : ℕ) (a), a ∈ Park W c (m + 1) →
      (rho W c)^[k] a ∈ Park W c (m + 1) ∧ ψ ((rho W c)^[k] a) = (θ ^ k)⁻¹ • ψ a := by
    intro k
    induction k with
    | zero => intro a ha; simp [ha]
    | succ k ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [Function.iterate_succ_apply']
      refine ⟨rho_mem W c h1, ?_⟩
      have h3 : ψ (rho W c ((rho W c)^[k] a)) = θ⁻¹ • ψ ((rho W c)^[k] a) := by
        refine hψ _ (rho_mem W c h1) _ ?_
        have := Dat.R4 hM (hψ' _ h1)
        rw [hc] at this; exact this
      rw [h3, h2, smul_smul, pow_succ, _root_.mul_inv_rev]
  have hT : ∀ a ∈ Park W c (m + 1), act W w (S.sy ((rho W c)^[v] a)) ∈ Park W c (m + 1) ∧
      ψ (act W w (S.sy ((rho W c)^[v] a))) = (θ ^ v)⁻¹ • D.act w (S.ap (ψ a)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hmem v a ha
    have h3 := hsy _ h1
    refine ⟨act_mem W c w h3, ?_⟩
    have h4 := hψ _ (act_mem W c w h3) _ (Dat.R3 hM w (S.rel hM (hψ' _ h1)))
    rw [h2, map_smul, map_smul] at h4
    exact h4
  have hstab : ∀ x ∈ S.eig w (θ ^ v), D.Th (m + 1) x ∈ S.eig w (θ ^ v) := by
    intro x hx
    rw [S.mem_eig] at hx ⊢
    rw [← S.Th_ap, ← Dat.Th_act, hx, D.Th_smul _ _ (pow_ne_zero v hθ0)]
    congr 1
    rw [← pow_mul, mul_add, mul_one, pow_add, mul_comm v, pow_mul, hθ1, one_pow, one_mul]
  have h1 := D.Th_count (m + 1) hM (S.eig w (θ ^ v)) hstab
  have hinj : Set.InjOn ψ (Park W c (m + 1)) := by
    intro a ha a' ha' h
    exact Dat.R5 hM (hP ▸ ha) (hP ▸ ha') (hψ' a ha) (h ▸ hψ' a' ha')
  have hfix : ∀ a ∈ Park W c (m + 1), act W w (S.sy ((rho W c)^[v] a)) = a ↔ ψ a ∈ S.eig w (θ ^ v) := by
    intro a ha
    obtain ⟨h2, h3⟩ := hT a ha
    rw [S.mem_eig]
    constructor
    · intro h; rw [h] at h3
      conv_rhs => rw [h3]
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero v hθ0), one_smul]
    · intro h
      apply hinj h2 ha
      rw [h3, h, smul_smul, inv_mul_cancel₀ (pow_ne_zero v hθ0), one_smul]
  rw [hth, ← hh, ← h1, ← (hinj.mono (fun a ha => ha.1 : {a | a ∈ Park W c (m + 1) ∧ act W w (S.sy ((rho W c)^[v] a)) = a} ⊆ Park W c (m + 1))).ncard_image]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ⟨ha, hf⟩, rfl⟩
    exact ⟨(hfix a ha).mp hf, Dat.R6 hM (hψ' a ha)⟩
  · rintro ⟨hx, hf⟩
    obtain ⟨a, ha, h2⟩ := Dat.R7 hM hf
    have ha' : a ∈ Park W c (m + 1) := hP ▸ ha
    have h3 := hψ a ha' _ h2
    exact ⟨a, ⟨ha', (hfix a ha').mpr (h3 ▸ hx)⟩, h3⟩

end NCL
end

section
open Module F16 NCCount Matrix
open scoped RealInnerProductSpace TensorProduct
namespace C86
open NCL
section Tr
variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem exists_order' (χ : Bicolouring cs) (k : ℕ) (hk : k = Fintype.card B) :
    ∃ e : Fin k ≃ B, (List.ofFn fun i => cs.simple (e i)).prod = χ.prod true * χ.prod false ∧
      ∀ i j, i < j → χ.colour (e i) = false → χ.colour (e j) = false := by
  set l1 := (Finset.univ.filter fun i => χ.colour i = true).toList with h1
  set l2 := (Finset.univ.filter fun i => χ.colour i = false).toList with h2
  have nd : (l1 ++ l2).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [h1, h2, Finset.mem_toList, Finset.mem_filter] at ha hb
    rw [ha.2] at hb; exact absurd hb.2 (by decide)
  have hall : ∀ x, x ∈ l1 ++ l2 := by
    intro x; simp only [h1, h2, List.mem_append, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    cases χ.colour x <;> simp
  let e0 : Fin (l1 ++ l2).length ≃ B := List.Nodup.getEquivOfForallMemList _ nd hall
  have hc : k = (l1 ++ l2).length := by rw [hk, ← Fintype.card_congr e0, Fintype.card_fin]
  refine ⟨(finCongr hc).trans e0, ?_, ?_⟩
  · have h3 := ofFn_get cs.simple (l1 ++ l2) k hc
    refine Eq.trans (congrArg List.prod h3) ?_
    rw [List.map_append, List.prod_append]
    have a1 : χ.prod true = (l1.map cs.simple).prod := ncp cs.simple l1 (Finset.nodup_toList _) _ (Finset.toList_toFinset _) _
    have a2 : χ.prod false = (l2.map cs.simple).prod := ncp cs.simple l2 (Finset.nodup_toList _) _ (Finset.toList_toFinset _) _
    rw [a1, a2]
  · intro i j hij hi
    have he : ∀ i : Fin k, ((finCongr hc).trans e0) i = (l1 ++ l2)[(i : ℕ)]'(by rw [← hc]; exact i.2) := fun i => rfl
    have hm1 : ∀ x ∈ l1, χ.colour x = true := fun x hx => by rw [h1, Finset.mem_toList, Finset.mem_filter] at hx; exact hx.2
    have hm2 : ∀ x ∈ l2, χ.colour x = false := fun x hx => by rw [h2, Finset.mem_toList, Finset.mem_filter] at hx; exact hx.2
    have hi1 : l1.length ≤ (i : ℕ) := by
      by_contra h
      push Not at h
      have h3 := he i
      rw [List.getElem_append_left h] at h3
      have h4 := hm1 _ (List.getElem_mem h)
      rw [← h3, hi] at h4; exact absurd h4 (by decide)
    have h3 := he j
    have hj1 : l1.length ≤ (j : ℕ) := hi1.trans (le_of_lt hij)
    rw [List.getElem_append_right hj1] at h3
    rw [h3]; exact hm2 _ (List.getElem_mem _)

variable {n : ℕ} (R : Rlz cs n)

/-- the isometry of a diagram automorphism -/
theorem Rlz.exists_iso {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i') :
    ∃ a : EV n ≃ₗᵢ[ℝ] EV n, ∀ v, a (R.φ v) = R.φ (Finsupp.mapDomain δ v) := by
  let l : EV n ≃ₗ[ℝ] EV n := (R.φ.symm.trans (Finsupp.domLCongr δ : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ))).trans R.φ
  have hl : ∀ v, l (R.φ v) = R.φ (Finsupp.mapDomain δ v) := fun v => by
    simp only [l, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  refine ⟨l.isometryOfInner fun x y => ?_, hl⟩
  obtain ⟨x, rfl⟩ := R.φ.surjective x
  obtain ⟨y, rfl⟩ := R.φ.surjective y
  rw [hl, hl, R.inner, R.inner]
  exact F59.BaseApi.form_mapDomain_mapDomain δ hδM x y

/-- the isometry normalises the group -/
theorem iso_f {δ : Equiv.Perm B} {a : EV n ≃ₗᵢ[ℝ] EV n} (ha : ∀ v, a (R.φ v) = R.φ (Finsupp.mapDomain δ v)) {φ : W ≃* W}
    (hφ : ∀ w (y : B →₀ ℝ), Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs w y) = F16.CoxeterSystem.geometricRepresentation cs (φ w) (Finsupp.mapDomain δ y))
    (w : W) (x : EV n) : a (R.f w x) = R.f (φ w) (a x) := by
  obtain ⟨v, rfl⟩ := R.φ.surjective x
  rw [R.apply, ha, ha, R.apply, hφ]

theorem cmat_iso_cr (a : EV n ≃ₗᵢ[ℝ] EV n) (x : EV n) : cmat a *ᵥ cr x.ofLp = cr (a x).ofLp := by rw [cmat_cr, mat_ofLp]

/-- **the Perron eigenvector is fixed** (Lemma 3 (i)) -/
theorem exists_fixed_vec (hI : IsIrreducible M) (hn : n = Fintype.card B) (χ : Bicolouring cs) {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {a : EV n ≃ₗᵢ[ℝ] EV n} (ha : ∀ v, a (R.φ v) = R.φ (Finsupp.mapDomain δ v)) :
    ∃ y : Fin n → ℂ, y ≠ 0 ∧ cmat (R.e (χ.prod true * χ.prod false)).1 *ᵥ y =
      Complex.exp (2 * Real.pi * Complex.I / orderOf (R.e (χ.prod true * χ.prod false))) • y ∧ cmat a *ᵥ y = y := by
  haveI : Finite R.G := Finite.of_surjective R.e R.e.surjective
  have hW := R.irr hI
  obtain ⟨e, he, ho⟩ := exists_order' χ n hn
  let α : Basis (Fin n) ℝ (EV n) := ((Finsupp.basisSingleOne (R := ℝ) (ι := B)).map R.φ).reindex e.symm
  have hα : ∀ i, α i = R.φ (simpleRoot (e i)) := fun i => by simp [α, simpleRoot]
  let s : Fin n → R.G := fun i => R.e (cs.simple (e i))
  have h : Sys R.G α s := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
    · rw [hα, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, R.inner, F16.Glue.geometricForm_simpleRoot_self]; norm_num
    · rw [hα]; exact R.simple (e i)
    · rw [hα, hα, R.inner, F16.Glue.geometricForm_simpleRoot_simpleRoot, ← map_mul, MulEquiv.orderOf_eq, F16.Glue.orderOf_simple_mul_simple]
    · rw [eq_top_iff]; intro g _
      obtain ⟨w, rfl⟩ := R.e.surjective g
      have h1 : w ∈ Subgroup.closure (Set.range cs.simple) := by rw [cs.subgroup_closure_range_simple]; trivial
      have h2 := Subgroup.mem_map_of_mem R.e.toMonoidHom h1
      rw [MonoidHom.map_closure] at h2
      refine Subgroup.closure_mono ?_ h2
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨e.symm i, by simp [s]⟩
  have hprod : (List.ofFn s).prod = R.e (χ.prod true * χ.prod false) := by rw [← he, map_list_prod, List.map_ofFn]; rfl
  rw [← hprod]
  have hn0 : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    haveI := hW.nontriv
    exact (not_nontrivial_iff_subsingleton.mpr inferInstance) this
  obtain ⟨u, μ, hu, he', hs⟩ := pf hn0 h.A_symm h.A_nonneg (h.A_irr hW)
  let f : Fin n → ℤ := fun i => if χ.colour (e i) = true then 1 else 0
  -- the potential of the colours
  have hf : ∀ i j, i < j → h.A i j ≠ 0 → f i = f j + 1 := by
    intro i j hij hne
    have h1 : χ.colour (e i) ≠ χ.colour (e j) := by
      intro hc
      apply hne
      rw [h.A_ne hij.ne, hα, hα, R.inner, F16.Glue.geometricForm_simpleRoot_simpleRoot]
      have : M (e i) (e j) = 2 := by
        have h2 := χ.comm _ _ hc
        have h3 : M (e i) (e j) ∣ 2 := by
          rw [← F16.Glue.orderOf_simple_mul_simple cs, orderOf_dvd_iff_pow_eq_one, h2.mul_pow]
          simp [pow_two]
        have h4 : M (e i) (e j) ≠ 1 := M.off_diagonal _ _ (fun h5 => hij.ne (e.injective h5))
        exact ((Nat.dvd_prime Nat.prime_two).mp h3).resolve_left h4
      rw [this]; simp
    simp only [f]
    cases hi : χ.colour (e i) with
    | false => exact absurd (hi.trans (ho i j hij hi).symm) h1
    | true =>
      cases hj : χ.colour (e j) with
      | true => rw [hi, hj] at h1; exact absurd rfl h1
      | false => simp
  have hf' : ∀ i j, h.A i j ≠ 0 → i ≠ j → f i ≠ f j := fun i j hne hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [hf i j h1 hne]; omega
    · rw [hf j i h1 (by rwa [show h.A j i = h.A i j from congrFun (congrFun h.A_symm i) j])]; omega
  -- the numbers of the Perron eigenvalue (as in `Sys.zeta`)
  have i0 : Fin n := ⟨0, hn0⟩
  have hμ0 : 0 ≤ μ := by
    have h1 : ∑ j, h.A i0 j * u j = μ * u i0 := congrFun he' i0
    have h2 : 0 ≤ ∑ j, h.A i0 j * u j := Finset.sum_nonneg fun j _ => mul_nonneg (h.A_nonneg _ _) (hu j).le
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 (hu i0)
  have huu : 0 < u ⬝ᵥ u := Finset.sum_pos (fun i _ => mul_pos (hu i) (hu i)) ⟨i0, Finset.mem_univ _⟩
  have hμ2 : μ < 2 := by
    have h1 := h.quad u
    rw [he', dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < ‖∑ i, u i • α i‖ ^ 2 := by
      have : ∑ i, u i • α i ≠ 0 := fun h0 => (hu i0).ne' (Fintype.linearIndependent_iff.mp α.linearIndependent u h0 i0)
      have := norm_pos_iff.mpr this
      positivity
    nlinarith
  set ph := Real.arccos (μ / 2) with hph
  have hcos : Real.cos ph = μ / 2 := Real.cos_arccos (by linarith) (by linarith)
  have h0 : 0 < ph := Real.arccos_pos.mpr (by linarith)
  have h1 : ph ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  set κ := Complex.exp (ph * Complex.I) with hκ
  have k0 : κ ≠ 0 := Complex.exp_ne_zero _
  have kk : κ + κ⁻¹ = μ := by
    have h2 := Complex.two_cos (ph : ℂ)
    rw [hκ, ← Complex.exp_neg, ← neg_mul, ← h2, ← Complex.ofReal_cos, hcos]; push_cast; ring
  have k1 : κ ^ 2 ≠ 1 := by
    rw [hκ, ← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have h2 := congrArg Complex.im hm
    simp at h2
    have h3 : ph = m * Real.pi := by linarith
    have hpi := Real.pi_pos
    have h4 : (0 : ℝ) < m := by by_contra hc; push Not at hc; nlinarith
    have h5 : (m : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
    have h6 : 0 < m := by exact_mod_cast h4
    have h7 : m < 1 := by exact_mod_cast h5
    omega
  have hA : Ang h f u μ κ := ⟨hf, hu, he', hs, kk, k0, k1⟩
  have h2 := hA.angle hn0 (fun i => by simp only [f]; split_ifs <;> simp) hκ h0 h1
  have hk : κ ^ 2 = Complex.exp (2 * Real.pi * Complex.I / orderOf (List.ofFn s).prod) := by
    rw [hκ, ← Complex.exp_nat_mul]; congr 1; rw [h2]; push_cast; ring
  refine ⟨ve α f u κ, hA.ve_ne hn0, by rw [hA.ve_eig, hk], ?_⟩
  -- the automorphism on the indices
  let d : Fin n ≃ Fin n := (e.trans δ).trans e.symm
  have hd : ∀ i, e (d i) = δ (e i) := fun i => by simp [d]
  have had : ∀ i, a (α i) = α (d i) := fun i => by rw [hα, hα, ha, hd, F47.Shared.mapDomain_simpleRoot]
  have hfd : ∀ i, f (d i) = f i := fun i => by simp only [f]; rw [hd, hδc]
  have hAd : ∀ i j, h.A (d i) (d j) = h.A i j := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [h.A_self, h.A_self]
    · rw [h.A_ne hij, h.A_ne (fun h' => hij (d.injective h')), ← had, ← had, a.inner_map_map]
  have hud : ∀ i, u (d i) = u i := by
    obtain ⟨t, ht⟩ := hs (u ∘ d) (funext fun i => by
      have h3 : (h.A *ᵥ u) (d i) = μ * u (d i) := congrFun he' (d i)
      have h4 : (h.A *ᵥ (u ∘ d)) i = (h.A *ᵥ u) (d i) := by
        simp only [mulVec, dotProduct, Function.comp]
        rw [← Equiv.sum_comp d fun j => h.A (d i) j * u j]
        exact Finset.sum_congr rfl fun j _ => by rw [hAd]
      rw [h4, h3]; rfl)
    have h5 : ∑ i, u i = t * ∑ i, u i := by
      conv_lhs => rw [← Equiv.sum_comp d u]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => congrFun ht i
    have h6 : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) ⟨i0, Finset.mem_univ _⟩
    have h7 : t = 1 := by
      have : (t - 1) * ∑ i, u i = 0 := by linarith
      rcases mul_eq_zero.mp this with h8 | h8
      · linarith
      · exact absurd h8 h6.ne'
    intro i
    have := congrFun ht i
    rw [h7, one_smul] at this; exact this
  have hac : ∀ i, cmat a *ᵥ ac α i = ac α (d i) := fun i => by rw [ac, cmat_iso_cr, had]; rfl
  unfold ve
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hac]
  rw [← Equiv.sum_comp d fun i => xe f u κ i • ac α i]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold xe; rw [hfd, hud]

end Tr
end C86
end

section
open Module F16 NCCount Matrix
open scoped RealInnerProductSpace TensorProduct
namespace C86
open NCL
section Tr
variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B}

/-- the action of the automorphism on the tuples -/
def dpk (φ : W ≃* W) {m : ℕ} (p : (Fin m → W) × Set W) : (Fin m → W) × Set W := (fun i => φ (p.1 i), φ '' p.2)

/-- the number of parking functions fixed by `w δ ρ^v` -/
noncomputable def parkFixT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (φ : W ≃* W) (m : ℕ) [NeZero m] (v : ℕ) (w : W) : ℕ :=
  Nat.card {p : (Fin m → W) × Set W // RT.IsPark cs χ p ∧ RT.wact w (dpk φ ((RT.prot χ)^[v] p)) = p}

/-- the dimension of an eigenspace of a real linear map on the complexification -/
noncomputable def eigT (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (μ : ℂ) : ℕ :=
  finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ T) μ)

/-- the linear map of `w δ` -/
noncomputable def lT (cs : CoxeterSystem M W) (δ : Equiv.Perm B) (w : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  (F16.CoxeterSystem.geometricRepresentation cs w : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ Finsupp.lmapDomain ℝ ℝ δ

theorem EE_iso {n : ℕ} (g : EV n ≃ₗᵢ[ℝ] EV n) (x : ℂ ⊗[ℝ] EV n) :
    EE n (LinearMap.baseChange ℂ (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) x) = cmat g *ᵥ EE n x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, mulVec_add, hx, hy]
  | tmul z x =>
    have h1 : EE n (z ⊗ₜ x) = z • cr x.ofLp := by funext i; rw [EE_tmul]; rfl
    have h2 : LinearMap.baseChange ℂ (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) (z ⊗ₜ x) = z ⊗ₜ (g x) := LinearMap.baseChange_tmul ..
    have h3 : EE n (z ⊗ₜ (g x)) = z • cr (g x).ofLp := by funext i; rw [EE_tmul]; rfl
    rw [h1, h2, h3, mulVec_smul, cmat_cr, mat_ofLp]

variable {cs : CoxeterSystem M W}

theorem phi_cox (χ : Bicolouring cs) {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : W ≃* W} (hφ : ∀ i, φ (cs.simple i) = cs.simple (δ i)) : φ (RT.cox χ) = RT.cox χ := by
  apply F16.Glue.geometricRepresentation_injective cs
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ : ∃ z, Finsupp.mapDomain δ z = y := ⟨Finsupp.mapDomain δ.symm y, by
    rw [← Finsupp.mapDomain_comp]; simp⟩
  have h1 := F47.CpfDiagApi.dc_mapDomain_sigma cs χ δ hδM hδc φ.toMonoidHom hφ (RT.cox χ) z
  have h2 := F47.Shared.l0_c cs χ δ hδM hδc z
  exact h1.symm.trans h2

/-- the parking count with a colour-keeping diagram automorphism -/
theorem ncT (hI : IsIrreducible M) (χ : Bicolouring cs) {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : W ≃* W} (hφ : ∀ i, φ (cs.simple i) = cs.simple (δ i)) (m : ℕ) [hm : NeZero m] (v : ℕ) (w : W) :
    parkFixT cs χ φ m v w = (m * χ.order + 1) ^ eigT (lT cs δ w) (Complex.exp (2 * Real.pi * Complex.I * v / (m * χ.order))) := by
  obtain ⟨R⟩ := exists_real cs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.out
  have : Finite R.G := Finite.of_surjective R.e R.e.surjective
  let _ : Fintype R.G := Fintype.ofFinite _
  set c := R.e (RT.cox χ) with hc
  have hW := R.irr hI
  have hcx : IsCoxeterElt R.G c := R.cox rfl χ
  have hord : orderOf c = χ.order := MulEquiv.orderOf_eq R.e _
  obtain ⟨D, hD1, hD2⟩ := exists_dat chevalleyThm coxeterThm R.G c (fun y g hg h => steinbergW hW hcx y g hg h) hW hcx
  obtain ⟨a, ha⟩ := R.exists_iso hδM
  have hσ : ∀ w (y : B →₀ ℝ), Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs w y) = F16.CoxeterSystem.geometricRepresentation cs (φ w) (Finsupp.mapDomain δ y) :=
    fun w y => F47.CpfDiagApi.dc_mapDomain_sigma cs χ δ hδM hδc φ.toMonoidHom hφ w y
  obtain ⟨y, y0, y1, y2⟩ := exists_fixed_vec R hI rfl χ hδM hδc ha
  let φ' : R.G ≃* R.G := (R.e.symm.trans φ).trans R.e
  have hφ' : ∀ w, φ' (R.e w) = R.e (φ w) := fun w => by simp [φ']
  have hact : ∀ (g : R.G) x, D.act g x = cmat g.1 *ᵥ x := fun g x => by rw [Dat.act_apply, Dat.R, hD2]; rfl
  let S : D.Sym := {
    A := mat a
    orth := by
      refine mext fun x => ?_
      refine dotProduct_eq _ _ fun y => ?_
      rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
      change mat a *ᵥ x.ofLp ⬝ᵥ mat a *ᵥ y = _
      rw [show y = (WithLp.toLp 2 y).ofLp from rfl, mat_ofLp, mat_ofLp, ← inner_dot, ← inner_dot, LinearIsometryEquiv.inner_map_map]
    φ := φ'
    comm := fun g => by
      obtain ⟨w, rfl⟩ := R.e.surjective g
      rw [hD2, hφ']
      refine mext fun x => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      change mat a *ᵥ (mat (R.f w) *ᵥ x.ofLp) = mat (R.f (φ w)) *ᵥ (mat a *ᵥ x.ofLp)
      rw [mat_ofLp, mat_ofLp, mat_ofLp, mat_ofLp, iso_f R ha hσ]
    fc := by rw [hD1, hc, hφ', phi_cox χ hδM hδc hφ]
    fv := by
      have h1 : D.act D.c y = D.ze • y := by
        rw [hact, hD1]
        refine y1.trans ?_
        rw [Dat.ze, ← D.c_ord, hD1]
      obtain ⟨b, hb⟩ := D.v1_mult y h1
      have hb0 : b ≠ 0 := fun h => y0 (by rw [hb, h, zero_smul])
      have h2 : cmat a *ᵥ (b • D.v1) = b • D.v1 := by rw [← hb]; exact y2
      rw [mulVec_smul] at h2
      exact smul_right_injective _ hb0 h2 }
  have h1 := tw_count bgSplit D hD2 hD1 S k (R.e w) v
  rw [hord] at h1
  have hE : finrank ℂ (S.eig (R.e w) (theta (k + 1) χ.order ^ v)) =
      eigT (lT cs δ w) (Complex.exp (2 * Real.pi * Complex.I * v / ((k + 1 : ℕ) * χ.order))) := by
    let Φ : (ℂ ⊗[ℝ] (B →₀ ℝ)) ≃ₗ[ℂ] (Fin (Fintype.card B) → ℂ) := (LinearEquiv.baseChange ℝ ℂ _ _ R.φ).trans (EE _)
    have hΦ : ∀ x, D.act (R.e w) (S.ap (Φ x)) = Φ (LinearMap.baseChange ℂ (lT cs δ w) x) := by
      intro x
      rw [hact]
      change cmat (R.f w) *ᵥ (cmat a *ᵥ EE _ (LinearEquiv.baseChange ℝ ℂ _ _ R.φ x)) = _
      rw [← EE_iso, ← EE_iso]
      change EE _ _ = EE _ _
      congr 1
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
      | tmul z x =>
        change z ⊗ₜ[ℝ] (R.f w (a (R.φ x))) = z ⊗ₜ[ℝ] (R.φ _)
        rw [ha, R.apply]; rfl
    have h2 : theta (k + 1) χ.order ^ v = Complex.exp (2 * Real.pi * Complex.I * v / ((k + 1 : ℕ) * χ.order)) := by
      rw [theta, ← Complex.exp_nat_mul]; congr 1; ring
    rw [h2]
    unfold eigT
    rw [← LinearEquiv.finrank_map_eq Φ]
    suffices he : S.eig (R.e w) (Complex.exp (2 * Real.pi * Complex.I * v / ((k + 1 : ℕ) * χ.order))) = Submodule.map (Φ : (ℂ ⊗[ℝ] (B →₀ ℝ)) →ₗ[ℂ] _)
        (Module.End.eigenspace (LinearMap.baseChange ℂ (lT cs δ w)) (Complex.exp (2 * Real.pi * Complex.I * v / ((k + 1 : ℕ) * χ.order)))) by
      rw [he]
    ext y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [S.mem_eig, hΦ, ← map_smul, Φ.injective.eq_iff]
    constructor
    · intro h; exact ⟨x, Module.End.mem_eigenspace_iff.mpr h, rfl⟩
    · rintro ⟨x', hx', h⟩
      have : x' = x := Φ.injective h
      subst this; exact Module.End.mem_eigenspace_iff.mp hx'
  rw [hE] at h1
  refine Eq.trans ?_ h1
  unfold parkFixT
  refine Nat.card_congr ((R.pk (k + 1)).subtypeEquiv fun p => ?_)
  refine and_congr (R.park rfl χ (k + 1) p).symm ?_
  have h3 : ∀ j : ℕ, R.pk (k + 1) ((RT.prot χ)^[j] p) = (rho R.G (R.e (RT.cox χ)))^[j] (R.pk (k + 1) p) := fun j =>
    Function.Semiconj.iterate_right (f := R.pk (k + 1)) (fun q => R.rot χ k q) j p
  have h4 : ∀ q : (Fin (k + 1) → W) × Set W, R.pk (k + 1) (dpk φ q) = S.sy (R.pk (k + 1) q) := by
    intro q
    refine Prod.ext ?_ (funext fun i => ?_)
    · change R.e '' (φ '' q.2) = φ' '' (R.e '' q.2)
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun x _ => (hφ' x).symm
    · exact (hφ' _).symm
  rw [← h3, ← h4, ← R.wact]
  exact (R.pk (k + 1)).injective.eq_iff.symm

end Tr
end C86
end

section
namespace RT
open Finset F16 F48 Conj86
open scoped Classical

section Gen
variable {G H : Type} [Group G] [Group H]

theorem pi_eq {G : Type} [Group G] {X : Finset G} (hc : ∀ s ∈ X, ∀ t ∈ X, Commute s t) (l : List G) (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ X) :
    l.prod = pi X := by
  have : Finite X := inferInstance
  unfold pi
  have hp : l.Perm X.toList := (List.perm_ext_iff_of_nodup hl (nodup_toList _)).mpr fun x => by rw [h, mem_toList]
  exact hp.prod_eq' (List.Pairwise.imp_of_mem (fun {a b} ha hb _ => hc a ((h a).mp ha) b ((h b).mp hb)) hl)

theorem pi_map (f : G →* H) (hf : Function.Injective f) {X : Finset G} (hc : ∀ s ∈ X, ∀ t ∈ X, Commute s t) :
    pi (X.image f) = f (pi X) := by
  have h1 : (X.toList.map f).prod = pi (X.image f) := by
    refine pi_eq ?_ _ ((List.nodup_map_iff hf).mpr (nodup_toList _)) fun x => by simp
    intro s hs t ht
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hs
    obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
    exact (hc s hs' t ht').map f
  rw [← h1, ← map_list_prod]; rfl

theorem rpr_map (f : G →* H) {m : ℕ} (y : Fin m → G) : f (rpr y) = rpr fun j => f (y j) := by
  unfold rpr; rw [map_list_prod, List.map_reverse, List.map_ofFn]; rfl

theorem PP_map (f : G →* H) (F : ℕ → G) (n : ℕ) : f (PP F n) = PP (fun i => f (F i)) n := by
  induction n with
  | zero => simp [PP]
  | succ n ih => rw [PP, map_mul, ih, PP]

noncomputable def tN {m : ℕ} (y : Fin m → G) (i : ℕ) : G := if h : i < m then y ⟨i, h⟩ else 1
theorem tN_fin {m : ℕ} (y : Fin m → G) (i : Fin m) : tN y i = y i := by unfold tN; rw [dif_pos i.2]

/-- the multiplier commutes with the Kreweras part -/
theorem mult_commG {a τ p C : G} {r : ℕ} (hac : Commute a C) (hr : a ^ r = C * τ⁻¹) (hp : τ * p * τ⁻¹ = p) :
    Commute (a⁻¹ * p) ((qprod a r p)⁻¹ * C) := by
  have h1 := qprod_succ' a p r
  have h2 : a ^ r * p * (a ^ r)⁻¹ = C * p * C⁻¹ := by
    have h3 : τ⁻¹ * p * τ = p := by
      calc τ⁻¹ * p * τ = τ⁻¹ * (τ * p * τ⁻¹) * τ := by rw [hp]
        _ = p := by group
    rw [hr]
    calc _ = C * (τ⁻¹ * p * τ) * C⁻¹ := by group
      _ = _ := by rw [h3]
  rw [h2] at h1
  set q := qprod a r p
  have h4 : p * q⁻¹ * C * p⁻¹ = a * q⁻¹ * a⁻¹ * C := by
    have h5 : a * q * a⁻¹ = C * p * C⁻¹ * q * p⁻¹ := by rw [← h1]; group
    calc p * q⁻¹ * C * p⁻¹ = (C * p * C⁻¹ * q * p⁻¹)⁻¹ * C := by group
      _ = (a * q * a⁻¹)⁻¹ * C := by rw [h5]
      _ = _ := by group
  unfold Commute SemiconjBy
  calc a⁻¹ * p * (q⁻¹ * C) = a⁻¹ * (p * q⁻¹ * C * p⁻¹) * p := by group
    _ = q⁻¹ * (a⁻¹ * C) * p := by rw [h4]; group
    _ = q⁻¹ * (C * a⁻¹) * p := by rw [hac.inv_left.eq]
    _ = _ := by group

theorem len_iffG (ℓ : G → ℕ) (hconj : ∀ g x, ℓ (g * x * g⁻¹) = ℓ x) (htri : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hone : ℓ 1 = 0) (C : G)
    {a : G} {r t : ℕ} (hr : 0 < r) (z : Fin t → G) :
    r * ∑ j, ℓ (z j) + ℓ ((qprod a r (rpr z))⁻¹ * C) = ℓ C ↔
      ∑ j, ℓ (z j) = ℓ (rpr z) ∧ ℓ (qprod a r (rpr z)) = r * ℓ (rpr z) ∧
        ℓ (qprod a r (rpr z)) + ℓ ((qprod a r (rpr z))⁻¹ * C) = ℓ C := by
  have h1 : ℓ (qprod a r (rpr z)) ≤ r * ℓ (rpr z) := qprod_len ℓ hconj htri hone a _ r
  have h2 : ℓ (rpr z) ≤ ∑ j, ℓ (z j) := by
    unfold rpr
    have : ∀ l : List G, ℓ l.prod ≤ (l.map ℓ).sum := by
      intro l; induction l with
      | nil => simp [hone]
      | cons b l ih => rw [List.prod_cons, List.map_cons, List.sum_cons]; have := htri b l.prod; omega
    refine (this _).trans (le_of_eq ?_)
    rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]; rfl
  have h3 : ℓ C ≤ ℓ (qprod a r (rpr z)) + ℓ ((qprod a r (rpr z))⁻¹ * C) := by
    have := htri (qprod a r (rpr z)) ((qprod a r (rpr z))⁻¹ * C); rwa [mul_inv_cancel_left] at this
  have h4 : r * ℓ (rpr z) ≤ r * ∑ j, ℓ (z j) := Nat.mul_le_mul_left r h2
  constructor
  · intro h
    have h5 : r * ∑ j, ℓ (z j) = r * ℓ (rpr z) := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left hr h5, by omega, by omega⟩
  · rintro ⟨e1, e2, e3⟩; rw [e1, ← e2]; exact e3
end Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the data of an extension of `W` by an automorphism -/
structure TD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Γ : Type) [Group Γ] where
  ι : W →* Γ
  inj : Function.Injective ι
  d : Γ
  φ : W ≃* W
  dι : ∀ w, d * ι w * d⁻¹ = ι (φ w)
  φc : φ (cox χ) = cox χ
  φP : ∀ x y, y ∈ Par cs x ↔ φ y ∈ Par cs (φ x)
  φT : ∀ i, (Ts χ i).image φ = Ts χ i
  len : Γ → ℕ
  lι : ∀ w, len (ι w) = reflLength cs w
  l_zero : ∀ x, len x = 0 → x = 1
  tri : ∀ x y, len (x * y) ≤ len x + len y
  lconj : ∀ g x, len (g * x * g⁻¹) = len x

namespace TD
variable {Γ : Type} [Group Γ] [Fintype Γ] (S : TD cs χ Γ)

theorem l_one : S.len 1 = 0 := by rw [← map_one S.ι, S.lι]; exact RlApi.reflLength_one cs

theorem symm_ι (z : W) : S.ι (S.φ.symm z) = S.d⁻¹ * S.ι z * S.d := by
  have := S.dι (S.φ.symm z); rw [MulEquiv.apply_symm_apply] at this; rw [← this]; group

theorem comm_dc : Commute S.d (S.ι (cox χ)) := by
  have := S.dι (cox χ); rw [S.φc] at this
  exact mul_inv_eq_iff_eq_mul.mp this

/-- the interval data in the extension -/
noncomputable def DG (τ : Γ) : Dat Γ where
  l := S.len
  P p := (∃ w, S.ι w = p ∧ absLe cs w (cox χ)) ∧ τ * p * τ⁻¹ = p
  l_one := S.l_one
  l_zero := S.l_zero
  tri := S.tri
  P_one := ⟨⟨1, map_one _, RlApi.absLe_one_left cs _⟩, by group⟩
  clR p v hv hp h := by
    obtain ⟨⟨v, rfl, hv1⟩, hv2⟩ := hv
    obtain ⟨⟨p, rfl, hp1⟩, hp2⟩ := hp
    rw [← map_inv, ← map_mul, S.lι, S.lι, S.lι] at h
    refine ⟨⟨v * p⁻¹, by rw [map_mul, map_inv], RlApi.absLe_trans cs ?_ hv1⟩, ?_⟩
    · rw [RlApi.absLe_iff, show (v * p⁻¹)⁻¹ * v = p by group]; omega
    · calc τ * (S.ι v * (S.ι p)⁻¹) * τ⁻¹ = (τ * S.ι v * τ⁻¹) * (τ * S.ι p * τ⁻¹)⁻¹ := by group
        _ = _ := by rw [hv2, hp2]
  clL p v hv hp h := by
    obtain ⟨⟨v, rfl, hv1⟩, hv2⟩ := hv
    obtain ⟨⟨p, rfl, hp1⟩, hp2⟩ := hp
    rw [← map_inv, ← map_mul, S.lι, S.lι, S.lι] at h
    refine ⟨⟨p⁻¹ * v, by rw [map_mul, map_inv], RlApi.absLe_trans cs ?_ hv1⟩, ?_⟩
    · rw [RlApi.absLe_iff, show (p⁻¹ * v)⁻¹ * v = v⁻¹ * p * v⁻¹⁻¹ by group, RlApi.reflLength_conj]; omega
    · calc τ * ((S.ι p)⁻¹ * S.ι v) * τ⁻¹ = (τ * S.ι p * τ⁻¹)⁻¹ * (τ * S.ι v * τ⁻¹) := by group
        _ = _ := by rw [hv2, hp2]

/-- the slices in the extension -/
noncomputable def TG (i : ℕ) : Finset Γ := (Ts χ i).image S.ι

theorem isSliceG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (τ : Γ) (i : ℕ) : IsSlice (S.DG τ) τ (S.TG i) where
  comm := by
    intro s hs t ht
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hs
    obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
    exact (slice_comm hL h2 i s hs' t ht').map S.ι
  sq := by
    intro t ht
    obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
    rw [← map_mul, slice_sq hL h2 i t ht', map_one]
  len X hX := by
    obtain ⟨Y, hY, rfl⟩ := Finset.subset_image_iff.mp hX
    rw [pi_map S.ι S.inj fun s hs t ht => slice_comm hL h2 i s (hY hs) t (hY ht), card_image_of_injective _ S.inj]
    change S.len _ = _
    rw [S.lι]; exact (slice_basic hL h2 i hY).2
  mem X hX hst := by
    obtain ⟨Y, hY, rfl⟩ := Finset.subset_image_iff.mp hX
    have hcY : ∀ s ∈ Y, ∀ t ∈ Y, Commute s t := fun s hs t ht => slice_comm hL h2 i s (hY hs) t (hY ht)
    refine ⟨⟨pi Y, (pi_map S.ι S.inj hcY).symm, (slice_basic hL h2 i hY).1⟩, ?_⟩
    rw [← pi_conj (Y.image S.ι) _ τ, (stab_iff τ _).mp hst]
    intro s hs t ht
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hs
    obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
    exact (hcY s hs' t ht').map S.ι

theorem risingG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {v : W} (hv : absLe cs v (cox χ)) :
    ∃! Y : Fin χ.order → Finset Γ, (∀ j : Fin χ.order, Y j ⊆ S.TG (χ.order - j)) ∧ rpr (fun j => pi (Y j)) = S.ι v ∧
      ∑ j, (Y j).card = reflLength cs v := by
  obtain ⟨Y, ⟨h1, h3, h4⟩, hu⟩ := rising_family hL h2 hv
  have hp : ∀ Y : Fin χ.order → Finset W, (∀ j : Fin χ.order, Y j ⊆ Ts χ (χ.order - j)) →
      rpr (fun j => pi ((Y j).image S.ι)) = S.ι (rpr fun j => pi (Y j)) := by
    intro Y hY
    rw [rpr_map]; congr 1; funext j
    exact pi_map S.ι S.inj fun s hs t ht => slice_comm hL h2 _ s (hY j hs) t (hY j ht)
  refine ⟨fun j => (Y j).image S.ι, ⟨fun j => image_subset_image (h1 j), ?_, ?_⟩, ?_⟩
  · dsimp only; rw [hp Y h1, h3]
  · dsimp only; rw [← h4]; exact Finset.sum_congr rfl fun j _ => card_image_of_injective _ S.inj
  · rintro Y' ⟨b1, b2, b3⟩
    choose Y'' b4 b5 using fun j => Finset.subset_image_iff.mp (b1 j)
    have b6 : (fun j => (Y'' j).image S.ι) = Y' := funext b5
    have := hu Y'' ⟨b4, S.inj (by rw [← hp Y'' b4, ← b2]; congr 1; funext j; rw [b5]), by
      rw [← b3]; exact Finset.sum_congr rfl fun j _ => by rw [← b5, card_image_of_injective _ S.inj]⟩
    rw [← b6, this]

theorem rising_stabG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (τ : Γ) (hτ : ∀ i, (S.TG i).image (fun t => τ * t * τ⁻¹) = S.TG i)
    {v : Γ} (hv : (S.DG τ).P v) :
    ∃! Y : Fin χ.order → Finset Γ, (∀ j : Fin χ.order, Y j ∈ Ss τ (S.TG (χ.order - j))) ∧ rpr (fun j => pi (Y j)) = v ∧
      ∑ j, (Y j).card = (S.DG τ).l v := by
  obtain ⟨⟨v, rfl, hv1⟩, hv2⟩ := hv
  change ∃! Y : Fin χ.order → Finset Γ, _ ∧ _ ∧ _ = S.len _
  rw [S.lι]
  obtain ⟨Y, ⟨h1, h3, h4⟩, hu⟩ := S.risingG hL h2 hv1
  refine ⟨Y, ⟨?_, h3, h4⟩, ?_⟩
  · have h5 := hu (fun j => (Y j).image fun t => τ * t * τ⁻¹) ⟨?_, ?_, ?_⟩
    · intro j
      rw [Ss, mem_filter, mem_powerset, stab_iff]
      exact ⟨h1 j, congrFun h5 j⟩
    · intro j; dsimp only; rw [← hτ]; exact image_subset_image (h1 j)
    · have : (fun j => pi ((Y j).image fun t => τ * t * τ⁻¹)) = fun j => τ * pi (Y j) * τ⁻¹ := by
        funext j; exact pi_conj _ (fun s hs t ht => (S.isSliceG hL h2 τ _).comm s (h1 j hs) t (h1 j ht)) τ
      rw [this, rpr_conj, h3]; exact hv2
    · rw [← h4]; exact Finset.sum_congr rfl fun j _ => card_image_of_injective _ (conj_inj τ)
  · rintro Y' ⟨b1, b2, b3⟩
    refine hu Y' ⟨fun j => ?_, b2, b3⟩
    have := b1 j; rw [Ss, mem_filter, mem_powerset] at this; exact this.1

/-! ### The count -/

/-- the pointwise stabiliser of `Fix(x)` in the extension -/
def PG (x : W) : Subgroup Γ := (Par cs x).map S.ι

theorem mem_PG_ι {x y : W} : S.ι y ∈ S.PG x ↔ y ∈ Par cs x := by
  unfold PG; rw [Subgroup.mem_map]
  exact ⟨fun ⟨z, hz, h⟩ => by rwa [← S.inj h], fun h => ⟨y, h, rfl⟩⟩

theorem PG_conj (Q x : W) (z : Γ) : z ∈ S.PG x ↔ S.ι Q * z * (S.ι Q)⁻¹ ∈ S.PG (Q * x * Q⁻¹) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul, mem_PG_ι]; exact (Par_conj cs Q x y).mp hy
  · rintro ⟨y, hy, h⟩
    have h1 : z = S.ι (Q⁻¹ * y * Q) := by
      change S.ι y = _ at h
      rw [map_mul, map_mul, map_inv, h]; group
    rw [h1, mem_PG_ι, Par_conj cs Q, show Q * (Q⁻¹ * y * Q) * Q⁻¹ = y by group]; exact hy

/-- the number of the `u ∈ W` with `u⁻¹ g u Bi⁻¹ ∈ W_x` -/
noncomputable def cnt (g Bi : Γ) (x : W) : ℕ := (univ.filter fun u : W => (S.ι u)⁻¹ * g * S.ι u * Bi⁻¹ ∈ S.PG x).card

theorem cnt_conj (g Bi : Γ) (x Q : W) : S.cnt g (S.ι Q * Bi * (S.ι Q)⁻¹) (Q * x * Q⁻¹) = S.cnt g Bi x := by
  unfold cnt
  refine Finset.card_bij (fun u _ => u * Q) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [S.PG_conj Q]
    convert hu using 1; rw [map_mul]; group
  · intro a _ b _ h; simpa using h
  · intro u hu
    refine ⟨u * Q⁻¹, ?_, by group⟩
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [S.PG_conj Q] at hu
    convert hu using 1; rw [map_mul, map_inv]; group

/-- a left inverse of the embedding -/
noncomputable def lf (z : Γ) : W := Function.invFun S.ι z
theorem lf_ι (w : W) : S.lf (S.ι w) = w := Function.leftInverse_invFun S.inj w
theorem ι_lf {z : Γ} (h : z ∈ S.ι.range) : S.ι (S.lf z) = z := by obtain ⟨w, rfl⟩ := h; rw [lf_ι]

/-- the number of the fixed cosets of a sector element -/
noncomputable def NG (a : Γ) (r : ℕ) (g p : Γ) : ℚ :=
  if S.len (qprod a r p) = r * S.len p ∧ S.len (qprod a r p) + S.len ((qprod a r p)⁻¹ * S.ι (cox χ)) = S.len (S.ι (cox χ)) then
    (S.cnt g (a⁻¹ * p) (S.lf ((qprod a r p)⁻¹ * S.ι (cox χ))) : ℚ) / Nat.card (Par cs (S.lf ((qprod a r p)⁻¹ * S.ι (cox χ)))) else 0

theorem coset_countG (g Bi H : Γ) (x : W) (l : ℕ) (hBx : ∀ y, y ∈ Par cs x ↔ Bi * S.ι y * Bi⁻¹ ∈ S.PG x) (hH : H = Bi * ((S.ι x)⁻¹) ^ l) :
    ((univ.filter fun C : Set W => (∃ u : W, C = {v | u⁻¹ * v ∈ Par cs x}) ∧ {v | g⁻¹ * S.ι v * H ∈ S.ι '' C} = C).card : ℚ) =
      (S.cnt g Bi x : ℚ) / Nat.card (Par cs x) := by
  have hBx' : ∀ z : Γ, z ∈ S.PG x → Bi * z * Bi⁻¹ ∈ S.PG x := by rintro _ ⟨y, hy, rfl⟩; exact (hBx y).mp hy
  have hBx2 : ∀ z : Γ, Bi * z * Bi⁻¹ ∈ S.PG x → z ∈ S.PG x := by
    -- the conjugation by `Bi` maps the finite group `PG x` into itself, so onto itself
    have hfin : (S.PG x : Set Γ).Finite := by
      have : (S.PG x : Set Γ) = S.ι '' (Par cs x : Set W) := by unfold PG; exact Subgroup.coe_map _ _
      rw [this]; exact (Set.toFinite _).image _
    have h1 : Set.MapsTo (fun z => Bi * z * Bi⁻¹) (S.PG x : Set Γ) (S.PG x : Set Γ) := fun z hz => hBx' z hz
    have h2 := ((conj_inj Bi).injOn (s := (S.PG x : Set Γ))).bijOn_image
    have h3 : (fun z => Bi * z * Bi⁻¹) '' (S.PG x : Set Γ) = (S.PG x : Set Γ) :=
      Set.eq_of_subset_of_ncard_le h1.image_subset (by rw [Set.ncard_image_of_injective _ (conj_inj Bi)]) hfin
    intro z hz
    have h4 : Bi * z * Bi⁻¹ ∈ (S.PG x : Set Γ) := hz
    rw [← h3] at h4
    obtain ⟨z', hz', h⟩ := h4
    rw [← conj_inj Bi h]; exact hz'
  have hx : ∀ k : ℕ, ((S.ι x)⁻¹) ^ k ∈ S.PG x := fun k => Subgroup.pow_mem _ (Subgroup.inv_mem _ (S.mem_PG_ι.mpr (self_mem_Par cs x))) k
  have himg : ∀ (u : W) (z : Γ), z ∈ S.ι '' {v : W | u⁻¹ * v ∈ Par cs x} ↔ (S.ι u)⁻¹ * z ∈ S.PG x := by
    intro u z
    constructor
    · rintro ⟨v, hv, rfl⟩; rw [← map_inv, ← map_mul, mem_PG_ι]; exact hv
    · rintro ⟨y, hy, h⟩
      change S.ι y = _ at h
      refine ⟨u * y, by change u⁻¹ * (u * y) ∈ Par cs x; rw [inv_mul_cancel_left]; exact hy, ?_⟩
      rw [map_mul, h, mul_inv_cancel_left]
  have hcond : ∀ u : W, {v | g⁻¹ * S.ι v * H ∈ S.ι '' {v : W | u⁻¹ * v ∈ Par cs x}} = {v | u⁻¹ * v ∈ Par cs x} ↔
      (S.ι u)⁻¹ * g * S.ι u * Bi⁻¹ ∈ S.PG x := by
    intro u
    have e1 : ∀ v, g⁻¹ * S.ι v * H ∈ S.ι '' {v : W | u⁻¹ * v ∈ Par cs x} ↔ (S.ι u)⁻¹ * g⁻¹ * S.ι v * Bi ∈ S.PG x := by
      intro v
      rw [himg, hH, show (S.ι u)⁻¹ * (g⁻¹ * S.ι v * (Bi * (S.ι x)⁻¹ ^ l)) = (S.ι u)⁻¹ * g⁻¹ * S.ι v * Bi * (S.ι x)⁻¹ ^ l by group]
      exact Subgroup.mul_mem_cancel_right _ (hx l)
    have e2 : (S.ι u)⁻¹ * g * S.ι u * Bi⁻¹ ∈ S.PG x ↔ (S.ι u)⁻¹ * g⁻¹ * S.ι u * Bi ∈ S.PG x := by
      rw [← Subgroup.inv_mem_iff]
      have h5 : ((S.ι u)⁻¹ * g * S.ι u * Bi⁻¹)⁻¹ = Bi * ((S.ι u)⁻¹ * g⁻¹ * S.ι u * Bi) * Bi⁻¹ := by group
      rw [h5]; exact ⟨hBx2 _, hBx' _⟩
    rw [e2]
    constructor
    · intro h
      have : u ∈ {v | u⁻¹ * v ∈ Par cs x} := by simp [Subgroup.one_mem]
      rw [← h] at this
      exact (e1 u).mp this
    · intro h
      ext v
      rw [Set.mem_setOf_eq, e1]
      have e3 : (S.ι u)⁻¹ * g⁻¹ * S.ι v * Bi = ((S.ι u)⁻¹ * g⁻¹ * S.ι u * Bi) * (Bi⁻¹ * S.ι (u⁻¹ * v) * Bi) := by
        rw [map_mul, map_inv]; group
      rw [e3, Subgroup.mul_mem_cancel_left _ h, Set.mem_setOf_eq, ← S.mem_PG_ι]
      have e4 : Bi * (Bi⁻¹ * S.ι (u⁻¹ * v) * Bi) * Bi⁻¹ = S.ι (u⁻¹ * v) := by group
      exact ⟨fun h => by rw [← e4]; exact hBx' _ h, fun h => hBx2 _ (by rw [e4]; exact h)⟩
  set T : Finset W := univ.filter fun u => (S.ι u)⁻¹ * g * S.ι u * Bi⁻¹ ∈ S.PG x with hT
  have hf : ∀ u v : W, ({z | v⁻¹ * z ∈ Par cs x} : Set W) = {z | u⁻¹ * z ∈ Par cs x} ↔ u⁻¹ * v ∈ Par cs x := by
    intro u v
    constructor
    · intro h
      have : v ∈ ({z | v⁻¹ * z ∈ Par cs x} : Set W) := by simp [Subgroup.one_mem]
      rwa [h] at this
    · intro h; ext z
      simp only [Set.mem_setOf_eq]
      rw [show u⁻¹ * z = (u⁻¹ * v) * (v⁻¹ * z) by group, Subgroup.mul_mem_cancel_left _ h]
  have h1 := card_coset (Par cs x) T (fun u => ({v | u⁻¹ * v ∈ Par cs x} : Set W)) (fun u _ v => hf u v) (by
    intro u hu v hv
    rw [hT, mem_filter] at hu ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [← hcond, (hf u v).mpr hv, hcond]; exact hu.2)
  have h2 : (univ.filter fun C : Set W => (∃ u : W, C = {v | u⁻¹ * v ∈ Par cs x}) ∧ {v | g⁻¹ * S.ι v * H ∈ S.ι '' C} = C) =
      T.image (fun u => ({v | u⁻¹ * v ∈ Par cs x} : Set W)) := by
    ext C
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, h⟩; exact ⟨u, by rw [hT, mem_filter]; exact ⟨mem_univ _, (hcond u).mp h⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩; rw [hT, mem_filter] at hu; exact ⟨mem_univ _, ⟨u, rfl⟩, (hcond u).mpr hu.2⟩
  have h3 : (Nat.card (Par cs x) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [h2, eq_div_iff h3]
  unfold cnt
  rw [← hT]
  exact_mod_cast h1.symm

end TD
end RT
end

section
namespace RT
open Finset F16 F48 Conj86
open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}

namespace TD
variable {Γ : Type} [Group Γ] [Fintype Γ] (S : TD cs χ Γ)

/-- the shape of the sector element: `a⁻¹ = c^l d` -/
structure IsA (l : ℕ) (a : Γ) : Prop where
  inv : a⁻¹ = S.ι (cox χ ^ l) * S.d

variable {S} {l : ℕ} {a : Γ}

theorem IsA.dc (h : S.IsA l a) : S.d * S.ι (cox χ ^ l) = a⁻¹ := by
  rw [h.inv, map_pow]; exact (S.comm_dc.pow_right l).eq

theorem IsA.comm (h : S.IsA l a) : Commute a (S.ι (cox χ)) := by
  have h1 : Commute a⁻¹ (S.ι (cox χ)) := by
    rw [h.inv, map_pow]; exact ((Commute.refl _).pow_left l).mul_left S.comm_dc
  have := h1.inv_left; rwa [inv_inv] at this

/-- the automorphism of `W` that is conjugation by `a⁻¹` -/
theorem IsA.conj_inv (h : S.IsA l a) (w : W) : a⁻¹ * S.ι w * a = S.ι (cox χ ^ l * S.φ w * (cox χ ^ l)⁻¹) := by
  rw [map_mul, map_mul, map_inv, ← S.dι, show a = (a⁻¹)⁻¹ by group, h.inv]; group

theorem IsA.conj (h : S.IsA l a) (w : W) : a * S.ι w * a⁻¹ = S.ι (S.φ.symm ((cox χ ^ l)⁻¹ * w * cox χ ^ l)) := by
  have h1 := h.conj_inv (S.φ.symm ((cox χ ^ l)⁻¹ * w * cox χ ^ l))
  rw [MulEquiv.apply_symm_apply, show cox χ ^ l * ((cox χ ^ l)⁻¹ * w * cox χ ^ l) * (cox χ ^ l)⁻¹ = w by group] at h1
  rw [← h1]; group

theorem IsA.range (h : S.IsA l a) : ∀ z ∈ S.ι.range, a * z * a⁻¹ ∈ S.ι.range := by
  rintro _ ⟨w, rfl⟩; exact ⟨_, (h.conj w).symm⟩

theorem IsA.range_pow (h : S.IsA l a) (k : ℕ) : ∀ z ∈ S.ι.range, a ^ k * z * (a ^ k)⁻¹ ∈ S.ι.range := by
  induction k with
  | zero => intro z hz; simpa using hz
  | succ k ih =>
    intro z hz
    have := h.range _ (ih z hz)
    rwa [show a * (a ^ k * z * (a ^ k)⁻¹) * a⁻¹ = a ^ (k + 1) * z * (a ^ (k + 1))⁻¹ by rw [pow_succ']; group] at this

theorem IsA.qprod_range (h : S.IsA l a) (r : ℕ) (p : W) : ∃ q, S.ι q = qprod a r (S.ι p) := by
  induction r with
  | zero => exact ⟨1, by simp [qprod]⟩
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', hq'⟩ := h.range_pow r _ ⟨p, rfl⟩
    exact ⟨q' * q, by rw [map_mul, hq, qprod]; congr 1⟩

/-- the multiplier `a⁻¹ p` normalises the parabolic subgroup of an element that commutes with it -/
theorem IsA.norm (h : S.IsA l a) {p x : W} (hc : Commute (a⁻¹ * S.ι p) (S.ι x)) (y : W) :
    y ∈ Par cs x ↔ (a⁻¹ * S.ι p) * S.ι y * (a⁻¹ * S.ι p)⁻¹ ∈ S.PG x := by
  have key : ∀ z : W, (a⁻¹ * S.ι p) * S.ι z * (a⁻¹ * S.ι p)⁻¹ = S.ι ((cox χ ^ l * S.φ p) * S.φ z * (cox χ ^ l * S.φ p)⁻¹) := by
    intro z
    calc _ = a⁻¹ * S.ι (p * z * p⁻¹) * a := by rw [map_mul, map_mul, map_inv]; group
      _ = _ := by rw [h.conj_inv]; congr 1; rw [map_mul, map_mul, map_inv]; group
  have h1 : (cox χ ^ l * S.φ p) * S.φ x * (cox χ ^ l * S.φ p)⁻¹ = x := by
    apply S.inj; rw [← key, hc.eq, mul_inv_cancel_right]
  rw [key, mem_PG_ι, S.φP, Par_conj cs (cox χ ^ l * S.φ p), h1]

variable (S)

theorem park_sumG {τ : Γ} {r t : ℕ} [NeZero (r * t)] (hr : 0 < r) (ht : 0 < t) (ha : S.IsA l a)
    (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) (haτ : Commute a τ) (w : W) :
    (C86.parkFixT cs χ S.φ (r * t) (l * (r * t) + t) w : ℚ) =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin t => univ.filter (S.DG τ).P),
        (if ∑ j, S.len (y j) = S.len (rpr y) then S.NG a r (S.ι w * S.d) (rpr y) else 0) := by
  have hac := ha.comm
  have hda := ha.dc
  have hM : 0 < r * t := Nat.mul_pos hr ht
  let yW : (Fin (r * t) → W) → ℕ → W := fun y => ext (cox χ) (r * t) (tN y)
  let y2 : (Fin (r * t) → W) → ℕ → Γ := fun y i => S.ι (yW y i)
  let z2 : (Fin t → Γ) → ℕ → Γ := fun z => ext a t (tN z)
  have yWper : ∀ y i, yW y (i + r * t) = cox χ * yW y i * (cox χ)⁻¹ := fun y i => ext_add _ hM _ i
  have y2per : ∀ y i, y2 y (i + r * t) = S.ι (cox χ) * y2 y i * (S.ι (cox χ))⁻¹ := fun y i => by
    simp only [y2]; rw [yWper, map_mul, map_mul, map_inv]
  have z2per : ∀ z i, z2 z (i + t) = a * z2 z i * a⁻¹ := fun z i => ext_add _ ht _ i
  have yW0 : ∀ y (i : Fin (r * t)), yW y i = y i := fun y i => by simp only [yW]; rw [ext_lt _ _ i.2, tN_fin]
  have z20 : ∀ z (i : Fin t), z2 z i = z i := fun z i => by simp only [z2]; rw [ext_lt _ _ i.2, tN_fin]
  have z2r : ∀ z : Fin t → Γ, (∀ j, z j ∈ S.ι.range) → ∀ i, z2 z i ∈ S.ι.range := by
    intro z hz i
    simp only [z2]; unfold ext
    refine ha.range_pow _ _ ?_
    unfold tN; split_ifs
    · exact hz _
    · exact ⟨1, map_one _⟩
  -- fixed sequences
  have hF1 : ∀ y, (∀ i : Fin (r * t), S.φ (yW y (i + (l * (r * t) + t))) = y i) ↔ ∀ i, y2 y (i + t) = a * y2 y i * a⁻¹ := by
    intro y
    have e1 : ∀ i, S.ι (S.φ (yW y (i + (l * (r * t) + t)))) = a⁻¹ * y2 y (i + t) * a := by
      intro i
      rw [show i + (l * (r * t) + t) = (i + t) + l * (r * t) by ring, per_mul (yWper y), ← S.dι, map_mul, map_mul, map_inv,
        show a = (a⁻¹)⁻¹ by group, ← hda]
      simp only [y2]; group
    have e2 : ∀ i, S.φ (yW y (i + (l * (r * t) + t))) = yW y i ↔ y2 y (i + t) = a * y2 y i * a⁻¹ := by
      intro i; rw [← S.inj.eq_iff, e1]
      constructor
      · intro h; change _ = a * S.ι (yW y i) * a⁻¹; rw [← h]; group
      · intro h; rw [h]; simp only [y2]; group
    constructor
    · intro h i
      rw [← e2]
      refine per_ext (F := fun i => S.φ (yW y (i + (l * (r * t) + t)))) hM (fun i => ?_) (yWper y) (fun i hi => ?_) i
      · rw [show i + r * t + (l * (r * t) + t) = i + (l * (r * t) + t) + r * t by ring, yWper, map_mul, map_mul, map_inv, S.φc]
      · have := h ⟨i, hi⟩; dsimp only at this ⊢; rw [this]; exact (yW0 y ⟨i, hi⟩).symm
    · intro h i; rw [(e2 i).mpr (h i), yW0]
  have key : ∀ z : Fin t → Γ, (∀ j, τ * z j * τ⁻¹ = z j) → ∀ i, z2 z (i + r * t) = S.ι (cox χ) * z2 z i * (S.ι (cox χ))⁻¹ := by
    intro z hz i
    rw [per_mul (z2per z), hτ]
    have h1 : τ * z2 z i * τ⁻¹ = z2 z i := by
      refine per_ext (F := fun i => τ * z2 z i * τ⁻¹) ht (fun i => ?_) (z2per z) (fun i hi => ?_) i
      · rw [z2per]
        calc τ * (a * z2 z i * a⁻¹) * τ⁻¹ = (τ * a) * z2 z i * (τ * a)⁻¹ := by group
          _ = (a * τ) * z2 z i * (a * τ)⁻¹ := by rw [haτ.eq]
          _ = _ := by group
      · have := z20 z ⟨i, hi⟩; dsimp only at this ⊢; rw [this]; exact hz _
    calc S.ι (cox χ) * τ⁻¹ * z2 z i * (S.ι (cox χ) * τ⁻¹)⁻¹ = S.ι (cox χ) * (τ⁻¹ * z2 z i * τ) * (S.ι (cox χ))⁻¹ := by group
      _ = S.ι (cox χ) * (τ⁻¹ * (τ * z2 z i * τ⁻¹) * τ) * (S.ι (cox χ))⁻¹ := by rw [h1]
      _ = _ := by group
  -- the values
  let S1 : (Fin (r * t) → W) → ℚ := fun y => ((univ.filter fun C : Set W => IsPark cs χ (y, C) ∧
    wact w (C86.dpk S.φ ((prot χ)^[l * (r * t) + t] (y, C))) = (y, C)).card : ℚ)
  have hstart : (C86.parkFixT cs χ S.φ (r * t) (l * (r * t) + t) w : ℚ) = ∑ y, S1 y := by
    unfold C86.parkFixT
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    push_cast
    exact Finset.sum_congr rfl fun y _ => by simp only [S1]; rw [Finset.card_filter]; push_cast; rfl
  have hS1 : ∀ y C, wact w (C86.dpk S.φ ((prot χ)^[l * (r * t) + t] (y, C))) = (y, C) ↔
      (∀ i, y2 y (i + t) = a * y2 y i * a⁻¹) ∧
        {v | (S.ι w * S.d)⁻¹ * S.ι v * (S.d * S.ι (PP (yW y) (l * (r * t) + t))) ∈ S.ι '' C} = C := by
    intro y C
    rw [prot_iter y C (yW y) (yWper y) (yW0 y)]
    unfold wact C86.dpk
    rw [Prod.mk.injEq, ← hF1]
    refine and_congr ⟨fun h i => congrFun h i, fun h => funext h⟩ ?_
    have : {v | w⁻¹ * v ∈ S.φ '' {g | g * PP (yW y) (l * (r * t) + t) ∈ C}} =
        {v | (S.ι w * S.d)⁻¹ * S.ι v * (S.d * S.ι (PP (yW y) (l * (r * t) + t))) ∈ S.ι '' C} := by
      ext v
      change (w⁻¹ * v ∈ S.φ '' {g | g * PP (yW y) (l * (r * t) + t) ∈ C}) ↔
        ((S.ι w * S.d)⁻¹ * S.ι v * (S.d * S.ι (PP (yW y) (l * (r * t) + t))) ∈ S.ι '' C)
      have e : (S.ι w * S.d)⁻¹ * S.ι v * (S.d * S.ι (PP (yW y) (l * (r * t) + t))) =
          S.ι (S.φ.symm (w⁻¹ * v) * PP (yW y) (l * (r * t) + t)) := by
        rw [map_mul, S.symm_ι, map_mul, map_inv]; group
      rw [e, S.inj.mem_set_image]
      constructor
      · rintro ⟨g, hg, h⟩; rw [← h, MulEquiv.symm_apply_apply]; exact hg
      · intro h; exact ⟨_, h, S.φ.apply_symm_apply _⟩
    rw [← this]
  let bk : (Fin t → Γ) → Fin (r * t) → W := fun z i => S.lf (z2 z i)
  let fw : (Fin (r * t) → W) → Fin t → Γ := fun y j => y2 y j
  have hb : ∀ z : Fin t → Γ, (∀ j, z j ∈ S.ι.range) → ∀ i : Fin (r * t), S.ι (bk z i) = z2 z i := fun z hz i => S.ι_lf (z2r z hz i)
  have hval : ∀ z : Fin t → Γ, (∀ j, z j ∈ S.ι.range) → (∀ j, τ * z j * τ⁻¹ = z j) → S1 (bk z) =
      if ∑ j, S.len (z j) = S.len (rpr z) then S.NG a r (S.ι w * S.d) (rpr z) else 0 := by
    intro z hzr hz
    have hb := hb z hzr
    have e1 : ∀ i, y2 (bk z) i = z2 z i := per_ext hM (y2per _) (key z hz) (fun i hi => by
      simp only [y2]; rw [yW0 (bk z) ⟨i, hi⟩]; exact hb ⟨i, hi⟩)
    have e1' : y2 (bk z) = z2 z := funext e1
    have e2 : PP (z2 z) t = rpr z := (rpr_eq_PP z _ (z20 z)).symm
    have e3 : S.ι (rpr (bk z)) = qprod a r (rpr z) := by
      rw [rpr_map, rpr_eq_PP (fun i => S.ι (bk z i)) (z2 z) (fun i => (hb i).symm), PP_per (z2per z), e2]
    have hpτ : τ * rpr z * τ⁻¹ = rpr z := by rw [← rpr_conj]; congr 1; exact funext hz
    have hPPι : S.ι (PP (yW (bk z)) (l * (r * t) + t)) = PP (z2 z) (l * (r * t) + t) := by rw [PP_map, ← e1']
    have hx : S.ι (Kx χ (bk z)) = (qprod a r (rpr z))⁻¹ * S.ι (cox χ) := by unfold Kx; rw [map_mul, map_inv, e3]
    have e4 : S.d * S.ι (PP (yW (bk z)) (l * (r * t) + t)) = a⁻¹ * rpr z * ((S.ι (Kx χ (bk z)))⁻¹) ^ l := by
      rw [hx, hPPι, PP_add, PP_per (key z hz), qprod_pow, PP_per (z2per z), e2]
      have : PP (fun i => z2 z (l * (r * t) + i)) t = S.ι (cox χ) ^ l * rpr z * (S.ι (cox χ) ^ l)⁻¹ := by
        rw [← e2, ← PP_conj]; exact PP_congr fun i _ => by rw [add_comm, per_mul (key z hz)]
      rw [this, ← hda, map_pow]
      simp only [mul_inv_rev, inv_inv]; group
    have e5 : ∑ i, reflLength cs (bk z i) = r * ∑ j, S.len (z j) := by
      have h1 : ∀ k : ℕ, ∑ i ∈ range (k * t), S.len (z2 z i) = k * ∑ j, S.len (z j) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun i => S.len (z2 z (k * t + i)))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm (k * t), per_mul (z2per z), S.lconj, z20]
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun i => S.len (z2 z i))]
      exact Finset.sum_congr rfl fun i _ => by rw [← S.lι, hb]
    have hxl : S.lf ((qprod a r (rpr z))⁻¹ * S.ι (cox χ)) = Kx χ (bk z) := by rw [← hx, S.lf_ι]
    have hxlen : reflLength cs (Kx χ (bk z)) = S.len ((qprod a r (rpr z))⁻¹ * S.ι (cox χ)) := by rw [← hx, S.lι]
    obtain ⟨p', hp'⟩ : ∃ p', S.ι p' = rpr z := ⟨rpr fun j => S.lf (z j), by rw [rpr_map]; congr 1; funext j; exact S.ι_lf (hzr j)⟩
    have hcm : Commute (a⁻¹ * S.ι p') (S.ι (Kx χ (bk z))) := by rw [hx, hp']; exact mult_commG hac hτ hpτ
    have hiff := len_iffG S.len S.lconj S.tri S.l_one (S.ι (cox χ)) (a := a) hr z
    by_cases hc : ∑ j, S.len (z j) = S.len (rpr z) ∧ S.len (qprod a r (rpr z)) = r * S.len (rpr z) ∧
        S.len (qprod a r (rpr z)) + S.len ((qprod a r (rpr z))⁻¹ * S.ι (cox χ)) = S.len (S.ι (cox χ))
    · rw [if_pos hc.1]
      unfold NG
      rw [if_pos hc.2, hxl, ← S.coset_countG (S.ι w * S.d) (a⁻¹ * rpr z) _ (Kx χ (bk z)) l (by rw [← hp']; exact ha.norm hcm) e4]
      simp only [S1]
      congr 2
      ext C
      rw [mem_filter, mem_filter, hS1, e1']
      unfold IsPark
      dsimp only
      rw [e5, hxlen, ← S.lι (cox χ)]
      constructor
      · rintro ⟨_, ⟨_, h2⟩, _, h3⟩; exact ⟨mem_univ _, h2, h3⟩
      · rintro ⟨_, h2, h3⟩; exact ⟨mem_univ _, ⟨hiff.mpr hc, h2⟩, z2per z, h3⟩
    · have h0 : (univ.filter fun C : Set W => IsPark cs χ (bk z, C) ∧
          wact w (C86.dpk S.φ ((prot χ)^[l * (r * t) + t] (bk z, C))) = (bk z, C)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro C _ ⟨⟨h1, _⟩, _⟩
        dsimp only at h1
        rw [e5, hxlen, ← S.lι (cox χ)] at h1
        exact hc (hiff.mp h1)
      simp only [S1]
      rw [h0, card_empty, Nat.cast_zero]
      split_ifs with h1
      · unfold NG; rw [if_neg fun h2 => hc ⟨h1, h2⟩]
      · rfl
  rw [hstart]
  symm
  have hmemP : ∀ z ∈ Fintype.piFinset (fun _ : Fin t => univ.filter (S.DG τ).P), (∀ j, z j ∈ S.ι.range) ∧ ∀ j, τ * z j * τ⁻¹ = z j := by
    intro z hz
    rw [Fintype.mem_piFinset] at hz
    have h1 : ∀ j, (S.DG τ).P (z j) := fun j => (mem_filter.mp (hz j)).2
    exact ⟨fun j => by obtain ⟨⟨w, hw, _⟩, _⟩ := h1 j; exact ⟨w, hw⟩, fun j => (h1 j).2⟩
  refine Finset.sum_bij_ne_zero (fun z _ _ => bk z) (fun z _ _ => mem_univ _) ?_ ?_ ?_
  · intro z hz1 _ z' hz2 _ h
    funext j
    have hj : (j : ℕ) < r * t := lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left t hr)
    have h3 := congrArg S.ι (congrFun h ⟨j, hj⟩)
    rw [hb z (hmemP z hz1).1, hb z' (hmemP z' hz2).1] at h3
    rw [← z20 z j, ← z20 z' j]; exact h3
  · intro y _ hy
    have hne : (univ.filter fun C : Set W => IsPark cs χ (y, C) ∧ wact w (C86.dpk S.φ ((prot χ)^[l * (r * t) + t] (y, C))) = (y, C)).Nonempty := by
      rw [← card_pos]
      by_contra h
      apply hy; simp only [S1]; rw [show (Finset.card _) = 0 by omega]; simp
    obtain ⟨C, hC⟩ := hne
    rw [mem_filter, hS1] at hC
    obtain ⟨_, ⟨hlen, _⟩, hper, _⟩ := hC
    have hzy : ∀ i, z2 (fw y) i = y2 y i := per_ext ht (z2per _) hper (fun i hi => z20 (fw y) ⟨i, hi⟩)
    have hbk : bk (fw y) = y := by funext i; simp only [bk]; rw [hzy]; simp only [y2]; rw [S.lf_ι, yW0]
    have hzτ : ∀ j, τ * fw y j * τ⁻¹ = fw y j := by
      intro j
      have h1 := per_mul hper r j
      rw [y2per, hτ] at h1
      simp only [fw]
      have h2 : y2 y j = τ⁻¹ * y2 y j * τ := by
        calc y2 y j = (S.ι (cox χ))⁻¹ * (S.ι (cox χ) * y2 y j * (S.ι (cox χ))⁻¹) * S.ι (cox χ) := by group
          _ = (S.ι (cox χ))⁻¹ * (S.ι (cox χ) * τ⁻¹ * y2 y j * (S.ι (cox χ) * τ⁻¹)⁻¹) * S.ι (cox χ) := by rw [h1]
          _ = _ := by group
      conv_lhs => rw [h2]
      group
    have hv := hval (fw y) (fun j => ⟨_, rfl⟩) hzτ
    rw [hbk] at hv
    refine ⟨fw y, ?_, by rw [← hv]; exact hy, hbk⟩
    rw [Fintype.mem_piFinset]
    intro j
    refine mem_filter.mpr ⟨mem_univ _, ⟨yW y j, rfl, ?_⟩, hzτ j⟩
    -- each entry is below `c`
    have hj : (j : ℕ) < r * t := lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left t hr)
    dsimp only at hlen
    have hyj : yW y j = y ⟨j, hj⟩ := yW0 y ⟨j, hj⟩
    rw [hyj]
    set jj : Fin (r * t) := ⟨j, hj⟩
    have hl2 : ((List.ofFn y).reverse.map (reflLength cs)).sum = ∑ i, reflLength cs (y i) := by
      rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]; rfl
    have hmem : y jj ∈ (List.ofFn y).reverse := by rw [List.mem_reverse, List.mem_ofFn]; exact ⟨jj, rfl⟩
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
    have hprod : cox χ = l1.prod * (y jj * l2.prod) * Kx χ y := by
      unfold Kx rpr; rw [hl, List.prod_append, List.prod_cons]; group
    have hle : ∀ l : List W, reflLength cs l.prod ≤ (l.map (reflLength cs)).sum := by
      intro l; induction l with
      | nil => simp [RlApi.reflLength_one]
      | cons b l ih => rw [List.prod_cons, List.map_cons, List.sum_cons]; have := RlApi.reflLength_mul_le cs b l.prod; omega
    rw [hl, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hl2
    rw [RlApi.absLe_iff]
    have h5 : (y jj)⁻¹ * cox χ = ((y jj)⁻¹ * l1.prod * (y jj)⁻¹⁻¹) * (l2.prod * Kx χ y) := by
      conv_lhs => rw [hprod]
      group
    have h6 := RlApi.reflLength_mul_le cs ((y jj)⁻¹ * l1.prod * (y jj)⁻¹⁻¹) (l2.prod * Kx χ y)
    have h7 := RlApi.reflLength_mul_le cs l2.prod (Kx χ y)
    have h8 := hle l1
    have h9 := hle l2
    have h10 := RlApi.reflLength_mul_le cs (y jj) ((y jj)⁻¹ * cox χ)
    rw [mul_inv_cancel_left] at h10
    rw [← h5, RlApi.reflLength_conj] at h6
    omega
  · intro z hz _
    exact (hval z (hmemP z hz).1 (hmemP z hz).2).symm

variable {S}

theorem NG_P (ha : S.IsA l a) {r : ℕ} (hr : 0 < r) {g : Γ} {p : W} (h : S.NG a r g (S.ι p) ≠ 0) : absLe cs p (cox χ) := by
  unfold NG at h
  by_cases hc : S.len (qprod a r (S.ι p)) = r * S.len (S.ι p) ∧
      S.len (qprod a r (S.ι p)) + S.len ((qprod a r (S.ι p))⁻¹ * S.ι (cox χ)) = S.len (S.ι (cox χ))
  swap
  · rw [if_neg hc] at h; exact absurd rfl h
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨q', hq'⟩ := ha.qprod_range (k + 1) p
  rw [← hq', ← map_inv, ← map_mul, S.lι, S.lι, S.lι, S.lι] at hc
  refine RlApi.absLe_trans cs (absLe_right ?_) ((RlApi.absLe_iff cs _ _).mpr hc.2)
  have e : ∀ k, qprod a (k + 1) (S.ι p) = qprod a k (a * S.ι p * a⁻¹) * S.ι p := by
    intro k
    induction k with
    | zero => simp [qprod]
    | succ k ih => rw [qprod, ih, qprod, pow_succ]; group
  have h1 : S.len (qprod a k (a * S.ι p * a⁻¹)) ≤ k * S.len (a * S.ι p * a⁻¹) := qprod_len S.len S.lconj S.tri S.l_one a _ k
  rw [S.lconj, S.lι] at h1
  have h5 : S.ι (q' * p⁻¹) = qprod a k (a * S.ι p * a⁻¹) := by rw [map_mul, hq', e, map_inv, mul_inv_cancel_right]
  have h6 : reflLength cs (q' * p⁻¹) ≤ k * reflLength cs p := by rw [← S.lι, h5]; exact h1
  have h2 := RlApi.reflLength_mul_le cs (q' * p⁻¹) p
  rw [inv_mul_cancel_right] at h2
  have h3 := hc.1
  have h4 : (k + 1) * reflLength cs p = k * reflLength cs p + reflLength cs p := by ring
  omega

theorem NG_twist (ha : S.IsA l a) {τ : Γ} {r : ℕ} (hr : 0 < r) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) (g : Γ) (p q : W)
    (hp : τ * S.ι p * τ⁻¹ = S.ι p) :
    (if S.len (S.ι p) + S.len (S.ι q) = S.len (S.ι q * S.ι p) then S.NG a r g (S.ι q * S.ι p) else 0) =
      if S.len (S.ι p) + S.len (S.ι q) = S.len (a * S.ι p * a⁻¹ * S.ι q) then S.NG a r g (a * S.ι p * a⁻¹ * S.ι q) else 0 := by
  have hw : a ^ r * S.ι p * (a ^ r)⁻¹ = S.ι (cox χ) * S.ι p * (S.ι (cox χ))⁻¹ := by
    have h3 : τ⁻¹ * S.ι p * τ = S.ι p := by
      calc τ⁻¹ * S.ι p * τ = τ⁻¹ * (τ * S.ι p * τ⁻¹) * τ := by rw [hp]
        _ = S.ι p := by group
    rw [hτ]
    calc _ = S.ι (cox χ) * (τ⁻¹ * S.ι p * τ) * (S.ι (cox χ))⁻¹ := by group
      _ = _ := by rw [h3]
  have h1 := cond_twist S.len S.lconj S.tri S.l_one (S.ι (cox χ)) (S.len (S.ι (cox χ))) r hr rfl a (S.ι q) (S.ι p) hw
  have h3 := kreweras_conj a (S.ι (cox χ)) (S.ι q) (S.ι p) r hw
  obtain ⟨x, hx⟩ : ∃ x, S.ι x = (qprod a r (S.ι q * S.ι p))⁻¹ * S.ι (cox χ) := by
    obtain ⟨q', hq'⟩ := ha.qprod_range r (q * p)
    exact ⟨q'⁻¹ * cox χ, by rw [map_mul, map_inv, hq', map_mul S.ι q p]⟩
  have h5 : S.lf ((qprod a r (a * S.ι p * a⁻¹ * S.ι q))⁻¹ * S.ι (cox χ)) = p * x * p⁻¹ := by
    rw [h3, ← hx, ← map_inv, ← map_mul, ← map_mul, S.lf_ι]
  have h6 : S.lf ((qprod a r (S.ι q * S.ι p))⁻¹ * S.ι (cox χ)) = x := by rw [← hx, S.lf_ι]
  have h7 : a⁻¹ * (a * S.ι p * a⁻¹ * S.ι q) = S.ι p * (a⁻¹ * (S.ι q * S.ι p)) * (S.ι p)⁻¹ := mult_conj a (S.ι q) (S.ι p)
  have h4 : ∀ x : W, Nat.card (Par cs (p * x * p⁻¹)) = Nat.card (Par cs x) := fun x =>
    Nat.card_congr ⟨fun y => ⟨p⁻¹ * y.1 * p, by
        rw [Par_conj cs p, show p * (p⁻¹ * y.1 * p) * p⁻¹ = y.1 by group]; exact y.2⟩,
      fun y => ⟨p * y.1 * p⁻¹, (Par_conj cs p x y.1).mp y.2⟩, fun y => Subtype.ext (by dsimp only; group),
      fun y => Subtype.ext (by dsimp only; group)⟩
  rw [S.lconj] at h1
  by_cases hc : S.len (S.ι q * S.ι p) = S.len (S.ι q) + S.len (S.ι p) ∧
      S.len (qprod a r (S.ι q * S.ι p)) = r * S.len (S.ι q * S.ι p) ∧
      S.len (qprod a r (S.ι q * S.ι p)) + S.len ((qprod a r (S.ι q * S.ι p))⁻¹ * S.ι (cox χ)) = S.len (S.ι (cox χ))
  · have hc' := h1.mp hc
    rw [if_pos (by omega), if_pos (by omega)]
    unfold NG
    rw [if_pos hc.2, if_pos hc'.2, h5, h6, h7, S.cnt_conj, h4]
  · have hc' := fun h => hc (h1.mpr h)
    have e1 : (if S.len (S.ι p) + S.len (S.ι q) = S.len (S.ι q * S.ι p) then S.NG a r g (S.ι q * S.ι p) else 0) = 0 := by
      split_ifs with h
      · unfold NG; rw [if_neg fun h' => hc ⟨by omega, h'⟩]
      · rfl
    have e2 : (if S.len (S.ι p) + S.len (S.ι q) = S.len (a * S.ι p * a⁻¹ * S.ι q) then S.NG a r g (a * S.ι p * a⁻¹ * S.ι q) else 0) = 0 := by
      split_ifs with h
      · unfold NG; rw [if_neg fun h' => hc' ⟨by omega, h'⟩]
      · rfl
    rw [e1, e2]

end TD
end RT
end

/-! Part 4c: the sector sum in the extension, and the extension of `W` by a colour-keeping diagram automorphism. -/
section
namespace RT
open Finset F16 F48 Conj86
open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}

namespace TD
variable {Γ : Type} [Group Γ] [Fintype Γ] (S : TD cs χ Γ)

theorem image_conj (x y : Γ) (T : Finset Γ) :
    (T.image fun t => y * t * y⁻¹).image (fun t => x * t * x⁻¹) = T.image fun t => (x * y) * t * (x * y)⁻¹ := by
  rw [image_image]; congr 1; funext t; simp only [Function.comp]; group

theorem TG_c (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (m i : ℕ) :
    (S.TG i).image (fun t => S.ι (cox χ ^ m) * t * (S.ι (cox χ ^ m))⁻¹) = S.TG (i + 2 * m) := by
  unfold TG
  rw [← Ts_conj_pow hL h2 m i, image_image, image_image]
  congr 1; funext t; simp only [Function.comp]; rw [map_mul, map_mul, map_inv]

theorem TG_d (i : ℕ) : (S.TG i).image (fun t => S.d * t * S.d⁻¹) = S.TG i := by
  unfold TG
  conv_rhs => rw [← S.φT i]
  rw [image_image, image_image]; congr 1; funext t; simp only [Function.comp]; rw [S.dι]

theorem TG_mod {i j : ℕ} (h : i ≡ j [MOD χ.order]) : S.TG i = S.TG j := by unfold TG; rw [Ts_mod h]

variable {S} {l : ℕ} {a : Γ}

theorem IsA.TG_inv (h : S.IsA l a) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (i : ℕ) :
    (S.TG i).image (fun t => a⁻¹ * t * a⁻¹⁻¹) = S.TG (i + 2 * l) := by
  rw [h.inv, ← image_conj, S.TG_d, S.TG_c hL h2]

theorem IsA.TG_a (h : S.IsA l a) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {A : ℕ} (hA : 2 * l + A ≡ 0 [MOD χ.order]) (i : ℕ) :
    (S.TG i).image (fun t => a * t * a⁻¹) = S.TG (i + A) := by
  have h1 : S.TG i = S.TG (i + A + 2 * l) := S.TG_mod (by
    have := hA.symm.add_left i; rwa [add_zero, show i + (2 * l + A) = i + A + 2 * l by ring] at this)
  rw [h1, ← h.TG_inv hL h2, image_conj, mul_inv_cancel]; simp

theorem IsA.τ_eq (h : S.IsA l a) {τ : Γ} {r : ℕ} (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) : τ = (a⁻¹) ^ r * S.ι (cox χ ^ 1) := by
  rw [inv_pow, hτ, pow_one]; group

theorem IsA.comm_τ (h : S.IsA l a) {τ : Γ} {r : ℕ} (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) : Commute a τ := by
  rw [h.τ_eq hτ, pow_one]; exact ((Commute.refl a).inv_right.pow_right r).mul_right h.comm

theorem IsA.TG_τ (h : S.IsA l a) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {τ : Γ} {r : ℕ} (hτ : a ^ r = S.ι (cox χ) * τ⁻¹)
    (hl : 2 * (l * r + 1) ≡ 0 [MOD χ.order]) (i : ℕ) : (S.TG i).image (fun t => τ * t * τ⁻¹) = S.TG i := by
  have h3 : ∀ (r i : ℕ), (S.TG i).image (fun t => (a⁻¹) ^ r * t * ((a⁻¹) ^ r)⁻¹) = S.TG (i + 2 * l * r) := by
    intro r
    induction r with
    | zero => intro i; simp
    | succ r ih => intro i; rw [pow_succ', ← image_conj, ih, h.TG_inv hL h2]; congr 1; ring
  rw [h.τ_eq hτ, ← image_conj, S.TG_c hL h2, h3]
  apply S.TG_mod
  have := hl.add_left i; rwa [add_zero, show i + 2 * (l * r + 1) = i + 2 * 1 + 2 * l * r by ring] at this

variable (S)

/-- **the rotation sum over the sectors** in the extension, relative to the parking count with the automorphism -/
theorem sector_sumG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {e : W → ℂ → ℕ}
    (hNC : ∀ (m : ℕ) [NeZero m] (v : ℕ) (w : W), C86.parkFixT cs χ S.φ m v w =
      (m * χ.order + 1) ^ e w (Complex.exp (2 * Real.pi * Complex.I * v / (m * χ.order))))
    (w : W) {r A : ℕ} {τ : Γ} (ha : S.IsA l a) (hr : 0 < r) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹)
    (hA : 2 * l + A ≡ 0 [MOD χ.order]) (hl : 2 * (l * r + 1) ≡ 0 [MOD χ.order]) :
    ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss τ (S.TG j)),
      (∏ j, sg τ (X j)) * (if ∑ j, (X j).card = S.len (rpr fun j => pi (X j)) then
        S.NG a r (S.ι w * S.d) (rpr fun j => pi (X j)) else 0) =
      (1 - (r : ℚ) * A) ^ e w (Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * χ.order))) := by
  set s := e w (Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * χ.order))) with hs
  have hh : 0 < χ.order := by omega
  have haτ : Commute a τ := ha.comm_τ hτ
  have hac := ha.comm
  have hPa : ∀ x, (S.DG τ).P (a⁻¹ * x * a) ↔ (S.DG τ).P x := by
    have key : ∀ b : Γ, (∀ z ∈ S.ι.range, b * z * b⁻¹ ∈ S.ι.range) → Commute b (S.ι (cox χ)) → Commute b τ →
        ∀ x, (S.DG τ).P x → (S.DG τ).P (b * x * b⁻¹) := by
      intro b hb hbc hbτ x hx
      obtain ⟨⟨x, rfl, hx1⟩, hx2⟩ := hx
      obtain ⟨y, hy⟩ := hb _ ⟨x, rfl⟩
      refine ⟨⟨y, hy, ?_⟩, ?_⟩
      · have h3 := (RlApi.absLe_iff cs _ _).mp hx1
        rw [RlApi.absLe_iff, ← S.lι, ← S.lι, ← S.lι, map_mul, map_inv, hy, S.lconj,
          show (b * S.ι x * b⁻¹)⁻¹ * S.ι (cox χ) = b * ((S.ι x)⁻¹ * S.ι (cox χ)) * b⁻¹ by
            have h4 : b⁻¹ * S.ι (cox χ) = S.ι (cox χ) * b⁻¹ := hbc.inv_left.eq
            calc (b * S.ι x * b⁻¹)⁻¹ * S.ι (cox χ) = b * (S.ι x)⁻¹ * (b⁻¹ * S.ι (cox χ)) := by group
              _ = _ := by rw [h4]; group, S.lconj, ← map_inv, ← map_mul, S.lι, S.lι, S.lι]
        exact h3
      · calc τ * (b * S.ι x * b⁻¹) * τ⁻¹ = (τ * b) * S.ι x * (τ * b)⁻¹ := by group
          _ = (b * τ) * S.ι x * (b * τ)⁻¹ := by rw [hbτ.eq]
          _ = b * (τ * S.ι x * τ⁻¹) * b⁻¹ := by group
          _ = _ := by rw [hx2]
    have hr2 : ∀ z ∈ S.ι.range, a⁻¹ * z * a⁻¹⁻¹ ∈ S.ι.range := by
      rintro _ ⟨w, rfl⟩; rw [inv_inv]; exact ⟨_, (ha.conj_inv w).symm⟩
    intro x
    constructor
    · intro h; have := key a ha.range hac haτ _ h; rwa [show a * (a⁻¹ * x * a) * a⁻¹ = x by group] at this
    · intro h; have := key a⁻¹ hr2 hac.inv_left haτ.inv_left _ h; rwa [show a⁻¹ * x * a⁻¹⁻¹ = a⁻¹ * x * a by group] at this
  have hτrpr : ∀ (m : ℕ) (y : Fin m → Γ), (∀ j, (S.DG τ).P (y j)) → τ * rpr y * τ⁻¹ = rpr y := by
    intro m y hy; rw [← rpr_conj]; congr 1; funext j; exact (hy j).2
  have main := abstract_sum (D := S.DG τ) S.lconj τ a haτ hPa S.TG (S.isSliceG hL h2 τ) χ.order A hh
    (fun i => S.TG_mod (by unfold Nat.ModEq; rw [Nat.add_mod_right])) (ha.TG_a hL h2 hA)
    (fun v hv => S.rising_stabG hL h2 τ (ha.TG_τ hL h2 hτ hl) hv) (S.NG a r (S.ι w * S.d)) ?_ ?_ ?_ (r * χ.order : ℚ) s ?_
  · have e : (1 - (r * χ.order : ℚ) * A / χ.order) = 1 - (r : ℚ) * A := by
      have : (χ.order : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp
    rw [e] at main
    exact main
  · rintro p ⟨q, q', hq, hq', _, rfl⟩ h
    obtain ⟨⟨q, rfl, hq1⟩, hq2⟩ := hq
    obtain ⟨⟨q', rfl, hq1'⟩, hq2'⟩ := hq'
    rw [← map_mul] at h
    refine ⟨⟨q' * q, map_mul _ _ _, NG_P ha hr h⟩, ?_⟩
    calc τ * (S.ι q' * S.ι q) * τ⁻¹ = (τ * S.ι q' * τ⁻¹) * (τ * S.ι q * τ⁻¹) := by group
      _ = _ := by rw [hq2, hq2']
  · intro m y hy _ h
    choose y' hy' _ using fun j => (hy j).1
    have e : rpr y = S.ι (rpr y') := by rw [rpr_map]; congr 1; funext j; exact (hy' j).symm
    rw [e] at h
    exact ⟨⟨_, e.symm, NG_P ha hr h⟩, hτrpr m y hy⟩
  · intro p q hp hq
    obtain ⟨⟨p, rfl, hp1⟩, hp2⟩ := hp
    obtain ⟨⟨q, rfl, hq1⟩, hq2⟩ := hq
    exact NG_twist ha hr hτ _ p q hp2
  · intro t ht
    have : NeZero (r * t) := ⟨(Nat.mul_pos hr ht).ne'⟩
    have h3 := S.park_sumG (l := l) (a := a) hr ht ha hτ haτ w
    refine h3.symm.trans ?_
    rw [hNC (r * t) (l * (r * t) + t) w]
    have e : (2 * Real.pi * Complex.I * ((l * (r * t) + t : ℕ) : ℂ) / (((r * t : ℕ) : ℂ) * χ.order)) =
        2 * Real.pi * Complex.I * ((l * r + 1 : ℕ) : ℂ) / (r * χ.order) := by
      have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have h6 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      push_cast; field_simp
    rw [e, ← hs]; push_cast; congr 1; ring

end TD

/-! ### The extension by a diagram automorphism -/

theorem exists_phi (cs : CoxeterSystem M W) {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i') :
    ∃ φ : W ≃* W, ∀ i, φ (cs.simple i) = cs.simple (δ i) := by
  have hδM' : ∀ i i', M (δ.symm i) (δ.symm i') = M i i' := fun i i' => by rw [← hδM, δ.apply_symm_apply, δ.apply_symm_apply]
  have h1 : CoxeterMatrix.IsLiftable M fun i => cs.simple (δ i) := fun i i' => by rw [← hδM i i']; exact cs.simple_mul_simple_pow _ _
  have h2 : CoxeterMatrix.IsLiftable M fun i => cs.simple (δ.symm i) := fun i i' => by rw [← hδM' i i']; exact cs.simple_mul_simple_pow _ _
  refine ⟨MonoidHom.toMulEquiv (cs.lift ⟨_, h1⟩) (cs.lift ⟨_, h2⟩) ?_ ?_, fun i => cs.lift_apply_simple h1 i⟩
  · refine cs.ext_simple fun i => ?_
    rw [MonoidHom.comp_apply, cs.lift_apply_simple h1, cs.lift_apply_simple h2, δ.symm_apply_apply]; rfl
  · refine cs.ext_simple fun i => ?_
    rw [MonoidHom.comp_apply, cs.lift_apply_simple h2, cs.lift_apply_simple h1, δ.apply_symm_apply]; rfl

section Phi
variable {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : W ≃* W}
  (hφ : ∀ i, φ (cs.simple i) = cs.simple (δ i))

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

theorem mapDomain_surj (δ : Equiv.Perm B) : Function.Surjective (Finsupp.mapDomain δ : (B →₀ ℝ) → (B →₀ ℝ)) :=
  fun y => ⟨Finsupp.mapDomain δ.symm y, by rw [← Finsupp.mapDomain_comp]; simp⟩

include hδM hδc hφ

theorem phi_act (w : W) (y : B →₀ ℝ) : Finsupp.mapDomain δ (σr cs w y) = σr cs (φ w) (Finsupp.mapDomain δ y) :=
  F47.CpfDiagApi.dc_mapDomain_sigma cs χ δ hδM hδc φ.toMonoidHom hφ w y

theorem phi_Par (x y : W) : y ∈ Par cs x ↔ φ y ∈ Par cs (φ x) := by
  have hinj : Function.Injective (Finsupp.mapDomain δ : (B →₀ ℝ) → (B →₀ ℝ)) := Finsupp.mapDomain_injective δ.injective
  have h1 : ∀ (w : W) (v : B →₀ ℝ), σr cs (φ w) (Finsupp.mapDomain δ v) = Finsupp.mapDomain δ v ↔ σr cs w v = v := fun w v => by
    rw [← phi_act hδM hδc hφ, hinj.eq_iff]
  rw [mem_Par, mem_Par]
  constructor
  · intro h v hv
    obtain ⟨v, rfl⟩ := mapDomain_surj δ v
    exact (h1 _ _).mpr (h v ((h1 _ _).mp hv))
  · intro h v hv; exact (h1 _ _).mp (h _ ((h1 _ _).mpr hv))

theorem phi_len (w : W) : reflLength cs (φ w) = reflLength cs w := by
  have h1 := RlApi.reflLength_add_finrank_ker cs w
  have h2 := RlApi.reflLength_add_finrank_ker cs (φ w)
  let l : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) := Finsupp.domLCongr δ
  have hl : ∀ v, l v = Finsupp.mapDomain δ v := fun v => by
    simp only [l]; rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  have h3 : LinearMap.ker (σr cs (φ w) - LinearMap.id) = (LinearMap.ker (σr cs w - LinearMap.id)).map (l : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := by
    ext y
    obtain ⟨y, rfl⟩ := l.surjective y
    constructor
    · intro h
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hl, ← phi_act hδM hδc hφ, ← hl, ← hl, l.injective.eq_iff] at h
      exact ⟨y, by rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact h, rfl⟩
    · rintro ⟨y', hy', h⟩
      have : y' = y := l.injective h
      subst this
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hy'
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hl, ← phi_act hδM hδc hφ, hy']
  rw [h3, LinearEquiv.finrank_map_eq l] at h2
  omega

theorem phi_rootRefl {r : B →₀ ℝ} (hr : r ∈ roots cs) (hr' : Finsupp.mapDomain δ r ∈ roots cs) :
    φ (rootRefl cs r) = rootRefl cs (Finsupp.mapDomain δ r) := by
  apply F16.Glue.geometricRepresentation_injective cs
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := mapDomain_surj δ y
  rw [← phi_act hδM hδc hφ, RootApi.rootRefl_apply cs hr, RootApi.rootRefl_apply cs hr', F59.BaseApi.form_mapDomain_mapDomain δ hδM]
  rw [sub_eq_add_neg, Finsupp.mapDomain_add, ← neg_smul, Finsupp.mapDomain_smul, neg_smul, ← sub_eq_add_neg]

theorem lev_phi {i : ℕ} {b : B →₀ ℝ} (hb : b ∈ lev χ i) : Finsupp.mapDomain δ b ∈ lev χ i := by
  rw [← F47.DiagApi.diag_lev cs χ δ hδM hδc i]; exact ⟨b, hb, rfl⟩

theorem phi_Ts (hL : LevelsL1 χ) (i : ℕ) : (Ts χ i).image φ = Ts χ i := by
  have hh : 0 < χ.order := orderOf_pos _
  have hroot : ∀ b ∈ lev χ (i % χ.order), b ∈ roots cs := fun b hb =>
    lev_root cs χ hL (by have := Nat.mod_lt i hh; omega) hb
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ φ.injective])
  intro t ht
  obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
  obtain ⟨b, hb, rfl⟩ := (mem_filter.mp ht').2
  have hb' := lev_phi hδM hδc hφ hb
  exact mem_filter.mpr ⟨mem_univ _, _, hb', (phi_rootRefl hδM hδc hφ (hroot _ hb) (hroot _ hb')).symm⟩

end Phi

/-- the automorphisms of `W` that keep the reflection length -/
def LA (cs : CoxeterSystem M W) : Subgroup (MulAut W) where
  carrier := {ψ | ∀ x, reflLength cs (ψ x) = reflLength cs x}
  mul_mem' := fun {a b} ha hb x => by change reflLength cs (a (b x)) = _; rw [ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha x => by have := ha (a⁻¹ x); rw [MulAut.apply_inv_self] at this; exact this.symm

/-- the extension -/
abbrev Hol (cs : CoxeterSystem M W) : Type := W ⋊[(LA cs).subtype] LA cs

instance : Finite (Hol cs) := by
  have h1 : Finite (MulAut W) := Finite.of_injective (fun ψ : MulAut W => (ψ : W → W)) DFunLike.coe_injective
  exact Finite.of_equiv _ (SemidirectProduct.equivProd (φ := (LA cs).subtype)).symm

noncomputable instance : Fintype (Hol cs) := Fintype.ofFinite _

theorem reflLength_le (cs : CoxeterSystem M W) (w : W) : reflLength cs w ≤ Fintype.card B := by
  have := RlApi.reflLength_add_finrank_ker cs w; omega

/-- the length on the extension -/
noncomputable def hlen (cs : CoxeterSystem M W) (z : Hol cs) : ℕ := if z.right = 1 then reflLength cs z.left else Fintype.card B + 1

theorem hlen_le (z : Hol cs) : hlen cs z ≤ Fintype.card B + 1 := by
  unfold hlen; split_ifs
  · have := reflLength_le cs z.left; omega
  · exact le_rfl

/-- **the extension of `W` by a colour-keeping diagram automorphism** -/
noncomputable def holTD (hL : LevelsL1 χ) {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : W ≃* W} (hφ : ∀ i, φ (cs.simple i) = cs.simple (δ i)) : TD cs χ (Hol cs) where
  ι := SemidirectProduct.inl
  inj := SemidirectProduct.inl_injective
  d := SemidirectProduct.inr ⟨φ, fun x => phi_len hδM hδc hφ x⟩
  φ := φ
  dι w := by
    rw [← map_inv]; exact (SemidirectProduct.inl_aut (φ := (LA cs).subtype) ⟨φ, fun x => phi_len hδM hδc hφ x⟩ w).symm
  φc := by
    apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := mapDomain_surj δ y
    rw [← phi_act hδM hδc hφ]; exact F47.Shared.l0_c cs χ δ hδM hδc y
  φP := phi_Par hδM hδc hφ
  φT := phi_Ts hδM hδc hφ hL
  len := hlen cs
  lι w := by unfold hlen; rw [if_pos (SemidirectProduct.right_inl w), SemidirectProduct.left_inl]
  l_zero x h := by
    unfold hlen at h
    split_ifs at h with h1
    exact SemidirectProduct.ext ((RlApi.reflLength_eq_zero_iff cs _).mp h) h1
  tri x y := by
    by_cases hx : x.right = 1
    · by_cases hy : y.right = 1
      · have h1 : (x * y).right = 1 := by rw [SemidirectProduct.mul_right, hx, hy, one_mul]
        unfold hlen
        rw [if_pos hx, if_pos hy, if_pos h1, SemidirectProduct.mul_left, hx, map_one]
        exact RlApi.reflLength_mul_le cs _ _
      · have := hlen_le (x * y)
        have h2 : hlen cs y = Fintype.card B + 1 := by unfold hlen; rw [if_neg hy]
        omega
    · have := hlen_le (x * y)
      have h2 : hlen cs x = Fintype.card B + 1 := by unfold hlen; rw [if_neg hx]
      omega
  lconj g x := by
    unfold hlen
    have h1 : (g * x * g⁻¹).right = g.right * x.right * g.right⁻¹ := by
      rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    by_cases hx : x.right = 1
    · rw [if_pos hx, if_pos (by rw [h1, hx]; group)]
      have h2 : (g * x * g⁻¹).left = g.left * (LA cs).subtype g.right x.left * g.left⁻¹ := by
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left, hx, mul_one]
        congr 1
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [h2, RlApi.reflLength_conj]; exact g.right.2 _
    · rw [if_neg hx, if_neg (by rw [h1, conj_eq_one_iff]; exact hx)]

end RT
end

section
namespace RT
open Finset F16 F48 Conj86
open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {Γ : Type} [Group Γ] [Fintype Γ]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

/-- the data of the label map `Θ = R^k ∘ δ` in one sector -/
structure LD (S : TD cs χ Γ) (a τ : Γ) (l r A : ℕ) (Θ : (B →₀ ℝ) → (B →₀ ℝ)) : Prop where
  hA : 0 < A
  hr : 0 < r
  hrA : r * A = χ.order + 2
  isA : S.IsA l a
  hτ : a ^ r = S.ι (cox χ) * τ⁻¹
  mA : 2 * l + A ≡ 0 [MOD χ.order]
  ml : 2 * (l * r + 1) ≡ 0 [MOD χ.order]
  lv : ∀ {i : ℕ} {b : B →₀ ℝ}, i < χ.order + 2 → b ∈ lev χ i → Θ b ∈ lev χ (nlv χ.order A i)
  lo : ∀ {i : ℕ} {b : B →₀ ℝ}, i < χ.order + 2 → i < A → b ∈ lev χ i →
    S.ι (rootRefl cs (Θ b)) = (a⁻¹ * S.ι (cox χ)) * S.ι (rootRefl cs b) * (a⁻¹ * S.ι (cox χ))⁻¹
  hi : ∀ {i : ℕ} {b : B →₀ ℝ}, i < χ.order + 2 → A ≤ i → b ∈ lev χ i →
    S.ι (rootRefl cs (Θ b)) = a⁻¹ * S.ι (rootRefl cs b) * a⁻¹⁻¹
  inj : Set.InjOn Θ (aPos cs : Set (B →₀ ℝ))
  mem : ∀ {b : B →₀ ℝ}, b ∈ aPos cs → Θ b ∈ aPos cs

namespace LD
variable {S : TD cs χ Γ} {a τ : Γ} {l r A : ℕ} {Θ : (B →₀ ℝ) → (B →₀ ℝ)}

theorem hAL (T : LD S a τ l r A Θ) : A ≤ χ.order + 2 := by rw [← T.hrA]; exact Nat.le_mul_of_pos_left A T.hr

theorem τ_eq (T : LD S a τ l r A Θ) : τ = (a⁻¹) ^ r * S.ι (cox χ) := by have := T.isA.τ_eq T.hτ; rwa [pow_one] at this

/-- after `q + 1` steps from the first sector -/
theorem iter (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) {i : ℕ} (hi : i < A) {b : B →₀ ℝ} (hb : b ∈ lev χ i) (q : ℕ) (hq : q < r) :
    Θ^[q + 1] b ∈ lev χ (i + (χ.order + 2) - (q + 1) * A) ∧
      S.ι (rootRefl cs (Θ^[q + 1] b)) = ((a⁻¹) ^ (q + 1) * S.ι (cox χ)) * S.ι (rootRefl cs b) * ((a⁻¹) ^ (q + 1) * S.ι (cox χ))⁻¹ := by
  have hrA := T.hrA
  have hA := T.hA
  have hAL := T.hAL
  induction q with
  | zero =>
    have h1 := T.lv (by omega) hb
    have h2 := T.lo (by omega) hi hb
    unfold nlv at h1
    rw [if_neg (by omega)] at h1
    rw [zero_add, Function.iterate_one, one_mul, pow_one]; exact ⟨h1, h2⟩
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : (q + 1 + 1) * A ≤ r * A := Nat.mul_le_mul_right A (by omega)
    have h4 : (q + 1 + 1) * A = (q + 1) * A + A := by ring
    have h5 : A ≤ (q + 1) * A := Nat.le_mul_of_pos_left A (by omega)
    have hlt : i + (χ.order + 2) - (q + 1) * A < χ.order + 2 := by omega
    have h6 := T.lv hlt h1
    have h7 := T.hi hlt (by omega) h1
    unfold nlv at h6
    rw [if_pos (by omega)] at h6
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · rw [show i + (χ.order + 2) - (q + 1 + 1) * A = i + (χ.order + 2) - (q + 1) * A - A by omega]; exact h6
    · rw [h7, h2, pow_succ' (a⁻¹) (q + 1)]; group

theorem iter_r (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) {i : ℕ} (hi : i < A) {b : B →₀ ℝ} (hb : b ∈ lev χ i) :
    Θ^[r] b ∈ lev χ i ∧ S.ι (rootRefl cs (Θ^[r] b)) = τ * S.ι (rootRefl cs b) * τ⁻¹ := by
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := T.hr; omega⟩
  have h1 := T.iter hL hi hb q (by omega)
  rw [← hq, T.hrA, Nat.add_sub_cancel, ← T.τ_eq] at h1
  exact h1

end LD

/-- the reflections of the labels of `f` in the level `i`, in the extension -/
noncomputable def FLG (S : TD cs χ Γ) (f : Finset (B →₀ ℝ)) (i : ℕ) : Finset Γ := (FL χ f i).image S.ι

theorem mem_FLG {S : TD cs χ Γ} {f : Finset (B →₀ ℝ)} {i : ℕ} {t : Γ} :
    t ∈ FLG S f i ↔ ∃ b ∈ f, b ∈ lev χ i ∧ S.ι (rootRefl cs b) = t := by
  unfold FLG; rw [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; obtain ⟨b, h1, h2, rfl⟩ := mem_Fl.mp ht; exact ⟨b, h1, h2, rfl⟩
  · rintro ⟨b, h1, h2, rfl⟩; exact ⟨_, mem_Fl.mpr ⟨b, h1, h2, rfl⟩, rfl⟩

/-- the products of the levels in the extension -/
theorem PP_FLG (S : TD cs χ Γ) (hL : LevelsL1 χ) (f : Finset (B →₀ ℝ)) {n : ℕ} (hn : n ≤ χ.order + 2) :
    PP (fun i => pi (FLG S f i)) n = S.ι (PP (fun i => pi (FL χ f i)) n) := by
  rw [PP_map]
  refine PP_congr fun i hi => ?_
  refine pi_map S.ι S.inj ?_
  intro s hs t ht
  obtain ⟨a, _, h1, rfl⟩ := mem_Fl.mp hs
  obtain ⟨b, _, h2, rfl⟩ := mem_Fl.mp ht
  exact (Levels.levc cs χ hL i (by omega) a b h1 h2).2

/-- the extension of a first sector -/
noncomputable def EG (a : Γ) (A : ℕ) (X : ℕ → Finset Γ) (i : ℕ) : Finset Γ :=
  (X (i % A)).image fun t => a ^ (i / A) * t * (a ^ (i / A))⁻¹

section EG
variable {a : Γ} {A : ℕ}

theorem EG_lt {X : ℕ → Finset Γ} {i : ℕ} (hi : i < A) : EG a A X i = X i := by
  unfold EG; rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; simp

theorem EG_add (hA : 0 < A) (X : ℕ → Finset Γ) (i : ℕ) : EG a A X (i + A) = (EG a A X i).image fun t => a * t * a⁻¹ := by
  unfold EG; rw [Nat.add_div_right _ hA, Nat.add_mod_right, image_image]
  congr 1; funext t; simp only [Function.comp, pow_succ']; group

theorem EG_mul (hA : 0 < A) (X : ℕ → Finset Γ) {i : ℕ} (hi : i < A) (n : ℕ) :
    EG a A X (i + n * A) = (X i).image fun t => a ^ n * t * (a ^ n)⁻¹ := by
  unfold EG; rw [Nat.add_mul_div_right _ _ hA, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, zero_add]
end EG

/-- the label set of a first sector -/
noncomputable def fG (S : TD cs χ Γ) (a : Γ) (A : ℕ) (X : ℕ → Finset Γ) : Finset (B →₀ ℝ) :=
  (aPos cs).filter fun b => S.ι (rootRefl cs b) ∈ EG a A X (lvl χ b)

theorem fG_sub {S : TD cs χ Γ} {a : Γ} {A : ℕ} {X : ℕ → Finset Γ} : fG S a A X ⊆ aPos cs := filter_subset _ _

theorem mem_fG {S : TD cs χ Γ} {a : Γ} {A : ℕ} (hL : LevelsL1 χ) {X : ℕ → Finset Γ} {i : ℕ} (hi : i < χ.order + 2) {b : B →₀ ℝ} (hb : b ∈ lev χ i) :
    b ∈ fG S a A X ↔ S.ι (rootRefl cs b) ∈ EG a A X i := by
  unfold fG
  rw [mem_filter, lvl_eq cs χ hL (by omega) hb]
  exact and_iff_right (Levels.mem_aPos_of_mem_lev cs χ hL (by omega) hb)

namespace LD
variable {S : TD cs χ Γ} {a τ : Γ} {l r A : ℕ} {Θ : (B →₀ ℝ) → (B →₀ ℝ)}

theorem EG_sub (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {X : ℕ → Finset Γ} (hX : ∀ i < A, X i ⊆ S.TG i) (i : ℕ) :
    EG a A X i ⊆ S.TG i := by
  have key : ∀ n, ∀ i < A, EG a A X (i + n * A) ⊆ S.TG (i + n * A) := by
    intro n i hi
    induction n with
    | zero => rw [zero_mul, add_zero, EG_lt hi]; exact hX i hi
    | succ n ih =>
      rw [Nat.succ_mul, ← add_assoc, EG_add T.hA, ← T.isA.TG_a hL h2 T.mA]; exact image_subset_image ih
  have := key (i / A) (i % A) (Nat.mod_lt _ T.hA)
  rwa [mul_comm (i / A), Nat.mod_add_div] at this

theorem hinj (b : Γ) (Y : Finset Γ) (t : Γ) : b * t * b⁻¹ ∈ Y.image (fun t => b * t * b⁻¹) ↔ t ∈ Y := by
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, h⟩; rwa [← (conj_inj b) h]
  · intro h; exact ⟨t, h, rfl⟩

theorem EG_hi (T : LD S a τ l r A Θ) {X : ℕ → Finset Γ} {i : ℕ} (h1 : A ≤ i) (t : Γ) :
    a⁻¹ * t * a⁻¹⁻¹ ∈ EG a A X (nlv χ.order A i) ↔ t ∈ EG a A X i := by
  unfold nlv
  rw [if_pos h1]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + A := ⟨i - A, by omega⟩
  rw [Nat.add_sub_cancel, EG_add T.hA, ← hinj a (EG a A X j)]
  rw [show a * (a⁻¹ * t * a⁻¹⁻¹) * a⁻¹ = t by group]

theorem EG_lo (T : LD S a τ l r A Θ) {X : ℕ → Finset Γ} (hX : ∀ i < A, Stab τ (X i)) {i : ℕ} (h1 : i < A) (t : Γ) :
    (a⁻¹ * S.ι (cox χ)) * t * (a⁻¹ * S.ι (cox χ))⁻¹ ∈ EG a A X (nlv χ.order A i) ↔ t ∈ EG a A X i := by
  unfold nlv
  rw [if_neg (by omega)]
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := T.hr; omega⟩
  have hAL := T.hAL
  have e : i + (χ.order + 2) - A = i + q * A := by rw [← T.hrA, hq, Nat.succ_mul]; omega
  rw [e, EG_mul T.hA X h1, EG_lt h1]
  have hst := (stab_iff _ _).mp (hX i h1)
  have e2 : (a⁻¹ * S.ι (cox χ)) * t * (a⁻¹ * S.ι (cox χ))⁻¹ = a ^ q * (τ * t * τ⁻¹) * (a ^ q)⁻¹ := by
    have h3 : a ^ q * τ = a⁻¹ * S.ι (cox χ) := by rw [T.τ_eq, hq, pow_succ, inv_pow]; group
    rw [← h3]; group
  rw [e2, hinj]
  conv_lhs => rw [← hst]
  exact hinj _ _ _

theorem fG_theta (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) {X : ℕ → Finset Γ} (hX : ∀ i < A, Stab τ (X i))
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) : Θ b ∈ fG S a A X ↔ b ∈ fG S a A X := by
  obtain ⟨h1, h2⟩ := exists_lv' hL hb
  have h3 := T.lv h1 h2
  have h4 : nlv χ.order A (lvl χ b) < χ.order + 2 := by unfold nlv; have := T.hAL; have := T.hA; split_ifs <;> omega
  rw [mem_fG hL h4 h3, mem_fG hL h1 h2]
  rcases Nat.lt_or_ge (lvl χ b) A with h | h
  · rw [T.lo h1 h h2, T.EG_lo hX h]
  · rw [T.hi h1 h h2, T.EG_hi h]

theorem FLG_fG (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {X : ℕ → Finset Γ} (hX : ∀ i < A, X i ⊆ S.TG i) {i : ℕ}
    (hi : i < χ.order + 2) : FLG S (fG S a A X) i = EG a A X i := by
  ext t
  rw [mem_FLG]
  constructor
  · rintro ⟨b, h1, h3, rfl⟩; exact (mem_fG hL hi h3).mp h1
  · intro ht
    obtain ⟨t, ht', rfl⟩ := mem_image.mp (T.EG_sub hL h2 hX i ht)
    obtain ⟨b, hb, rfl⟩ := (mem_Ts_lev hL h2 (by omega) t).mp ht'
    exact ⟨b, (mem_fG hL hi hb).mpr ht, hb, rfl⟩

/-- the first sector of a stable label set is a family of stable subsets of the slices -/
theorem FLG_Ss (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs)
    (hst : ∀ b ∈ f, Θ b ∈ f) {i : ℕ} (hi : i < A) : FLG S f i ∈ Ss τ (S.TG i) := by
  have hAL := T.hAL
  rw [Ss, mem_filter, mem_powerset]
  constructor
  · intro t ht
    obtain ⟨b, _, h3, rfl⟩ := mem_FLG.mp ht
    exact mem_image_of_mem _ ((mem_Ts_lev hL h2 (by omega) _).mpr ⟨b, h3, rfl⟩)
  · intro t ht
    obtain ⟨b, h1, h3, rfl⟩ := mem_FLG.mp ht
    obtain ⟨h4, h5⟩ := T.iter_r hL hi h3
    have h6 : ∀ n, Θ^[n] b ∈ f := by
      intro n; induction n with
      | zero => exact h1
      | succ n ih => rw [Function.iterate_succ_apply']; exact hst _ ih
    exact mem_FLG.mpr ⟨_, h6 r, h4, h5⟩

/-- a stable label set is determined by its first sector -/
theorem fG_FLG (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs)
    (hst : ∀ b ∈ f, Θ b ∈ f) {X : ℕ → Finset Γ} (hX : ∀ i < A, X i = FLG S f i) : fG S a A X = f := by
  have hAL := T.hAL
  have hXst : ∀ i < A, Stab τ (X i) := fun i hi => by
    have := T.FLG_Ss hL h2 hf hst hi; rw [Ss, mem_filter] at this; rw [hX i hi]; exact this.2
  have himg : f.image Θ = f := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb; obtain ⟨b, hb', rfl⟩ := mem_image.mp hb; exact hst b hb'
    · rw [card_image_of_injOn (T.inj.mono (by exact_mod_cast hf))]
  have key : ∀ n, ∀ i, i / A = n → i < χ.order + 2 → ∀ b ∈ lev χ i, b ∈ fG S a A X ↔ b ∈ f := by
    intro n
    induction n with
    | zero =>
      intro i hn hi b hb
      have hiA : i < A := by
        rcases Nat.div_eq_zero_iff.mp hn with h | h
        · have := T.hA; omega
        · exact h
      rw [mem_fG hL hi hb, EG_lt hiA, hX i hiA, mem_FLG]
      constructor
      · rintro ⟨b', hb', h3, h4⟩; rwa [← lab_inj hL hi h3 hb (S.inj h4)]
      · intro h; exact ⟨b, h, hb, rfl⟩
    | succ n ih =>
      intro i hn hi b hb
      have hiA : A ≤ i := by
        by_contra h; rw [not_le] at h; rw [Nat.div_eq_of_lt h] at hn; omega
      have h3 := T.lv hi hb
      unfold nlv at h3; rw [if_pos hiA] at h3
      have h4 : (i - A) / A = n := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + A := ⟨i - A, by omega⟩
        rw [Nat.add_div_right _ T.hA] at hn; rw [Nat.add_sub_cancel]; omega
      have h5 := ih (i - A) h4 (by omega) _ h3
      have hbP := Levels.mem_aPos_of_mem_lev cs χ hL (by omega) hb
      rw [← T.fG_theta hL hXst hbP, h5]
      constructor
      · intro h
        rw [← himg, mem_image] at h
        obtain ⟨b', hb', h6⟩ := h
        rwa [← T.inj (by exact_mod_cast hf hb') (by exact_mod_cast hbP) h6]
      · exact hst b
  ext b
  constructor
  · intro hb
    obtain ⟨h1, h3⟩ := exists_lv' hL (fG_sub hb)
    exact (key _ _ rfl h1 b h3).mp hb
  · intro hb
    obtain ⟨h1, h3⟩ := exists_lv' hL (hf hb)
    exact (key _ _ rfl h1 b h3).mpr hb

/-- the products of the label set of a first sector -/
theorem fG_prod (T : LD S a τ l r A Θ) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {X : Fin A → Finset Γ} (hX : ∀ j : Fin A, X j ⊆ S.TG j) :
    S.ι (PP (fun i => pi (FL χ (fG S a A (XN X)) i)) A) = rpr (fun j => pi (X j)) ∧
      S.ι (PP (fun i => pi (FL χ (fG S a A (XN X)) i)) (χ.order + 2)) = qprod a r (rpr fun j => pi (X j)) ∧
        (fG S a A (XN X)).card = r * ∑ j, (X j).card := by
  have hAL := T.hAL
  have hXN : ∀ i < A, XN X i ⊆ S.TG i := fun i hi => by rw [XN_lt hi]; exact hX ⟨i, hi⟩
  have hF : ∀ i < χ.order + 2, FLG S (fG S a A (XN X)) i = EG a A (XN X) i := fun i hi => T.FLG_fG hL h2 hXN hi
  have hper : ∀ i, pi (EG a A (XN X) (i + A)) = a * pi (EG a A (XN X) i) * a⁻¹ := by
    intro i
    rw [EG_add T.hA]
    exact pi_conj _ (fun s hs t ht => (S.isSliceG hL h2 τ i).comm s (T.EG_sub hL h2 hXN i hs) t (T.EG_sub hL h2 hXN i ht)) _
  have e1 : PP (fun i => pi (EG a A (XN X) i)) A = rpr (fun j => pi (X j)) :=
    (rpr_eq_PP _ _ fun i => by rw [EG_lt i.2, XN_lt i.2]).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← PP_FLG S hL _ hAL, ← e1]; exact PP_congr fun i hi => by rw [hF i (by omega)]
  · rw [← PP_FLG S hL _ le_rfl, ← e1, ← PP_per hper, T.hrA]; exact PP_congr fun i hi => by rw [hF i hi]
  · have hc : ∀ i < χ.order + 2, (FL χ (fG S a A (XN X)) i).card = (EG a A (XN X) i).card := fun i hi => by
      rw [← hF i hi]; unfold FLG; rw [card_image_of_injective _ S.inj]
    rw [card_sum hL fG_sub, Finset.sum_congr rfl fun i hi => hc i (mem_range.mp hi), ← T.hrA]
    have h1 : ∀ n : ℕ, ∑ i ∈ range (n * A), (EG a A (XN X) i).card = n * ∑ j, (X j).card := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => (EG a A (XN X) (n * A + i)).card)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm (n * A), EG_mul T.hA _ j.2, card_image_of_injective _ (conj_inj _), XN_lt j.2]
    exact h1 r

/-- the face condition for the label set of a first sector -/
theorem fG_gamma (T : LD S a τ l r A Θ) (hirr : IsIrreducible M) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {X : Fin A → Finset Γ}
    (hX : ∀ j : Fin A, X j ⊆ S.TG j) : fG S a A (XN X) ∈ gammaC χ ↔
      ∑ j, (X j).card = S.len (rpr fun j => pi (X j)) ∧
        S.len (qprod a r (rpr fun j => pi (X j))) = r * S.len (rpr fun j => pi (X j)) ∧
        S.len (qprod a r (rpr fun j => pi (X j))) + S.len ((qprod a r (rpr fun j => pi (X j)))⁻¹ * S.ι (cox χ)) = S.len (S.ι (cox χ)) := by
  obtain ⟨_, e2, e3⟩ := T.fG_prod hL h2 hX
  have hlen : ∑ j, S.len (pi (X j)) = ∑ j, (X j).card := Finset.sum_congr rfl fun j _ => (S.isSliceG hL h2 τ j).len _ (hX j)
  have hiff := len_iffG S.len S.lconj S.tri S.l_one (S.ι (cox χ)) (a := a) T.hr (fun j => pi (X j))
  rw [hlen] at hiff
  rw [gamma_iff' hirr hL, e3, ← hiff, RlApi.absLe_iff, ← S.lι, ← S.lι, ← S.lι, map_mul, map_inv, e2]
  constructor
  · rintro ⟨_, h3, h4⟩; rw [← h4]; exact h3
  · intro h
    obtain ⟨h3, h4, h5⟩ := hiff.mp h
    exact ⟨fG_sub, h5, by rw [h3, h4]⟩

end LD
end RT
end

section
namespace RT
open Finset F16 F48 Conj86
open scoped Classical

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {Γ : Type} [Group Γ] [Fintype Γ]

/-- the label map of `R^k ∘ w ∘ δ` -/
noncomputable def Th (χ : Bicolouring cs) (δ : Equiv.Perm B) (k : ℕ) (b : B →₀ ℝ) : B →₀ ℝ := (Rphi χ)^[k] (Finsupp.mapDomain δ b)

theorem mkLD (S : TD cs χ Γ) (hL : LevelsL1 χ) {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (hφ : ∀ i, S.φ (cs.simple i) = cs.simple (δ i)) {k l r A : ℕ} (Sc : Sec χ.order k l r A) :
    LD S (S.ι (cox χ ^ l) * S.d)⁻¹ (((S.ι (cox χ ^ l) * S.d)⁻¹ ^ r)⁻¹ * S.ι (cox χ)) l r A (Th χ δ k) := by
  have hA : S.IsA l (S.ι (cox χ ^ l) * S.d)⁻¹ := ⟨inv_inv _⟩
  have hp : ∀ {i : ℕ} {b : B →₀ ℝ}, b ∈ lev χ i → Finsupp.mapDomain δ b ∈ lev χ i := fun hb => lev_phi hδM hδc hφ hb
  have hrf : ∀ {i : ℕ} {b : B →₀ ℝ}, i < χ.order + 2 → b ∈ lev χ i →
      S.ι (rootRefl cs (Finsupp.mapDomain δ b)) = S.d * S.ι (rootRefl cs b) * S.d⁻¹ := fun hi hb => by
    rw [S.dι, phi_rootRefl hδM hδc hφ (lev_root cs χ hL (by omega) hb) (lev_root cs χ hL (by omega) (hp hb))]
  have hmem : ∀ {b : B →₀ ℝ}, b ∈ aPos cs → Finsupp.mapDomain δ b ∈ aPos cs := fun hb =>
    F47.CpfDiagApi.dc_mapDomain_mem_aPos cs χ δ hδM hδc hb
  refine ⟨Sc.hA, Sc.hr, Sc.hrA, hA, ?_, Sc.modA, Sc.modl, ?_, ?_, ?_, ?_, ?_⟩
  · generalize (S.ι (cox χ ^ l) * S.d)⁻¹ ^ r = x; group
  · intro i b hi hb; exact (theta hL Sc hi (hp hb)).1
  · intro i b hi hiA hb
    unfold Th
    rw [theta_refl hL Sc hi (hp hb)]
    unfold nex
    rw [if_neg (by omega), map_mul, map_mul, map_inv, hrf hi hb, inv_inv,
      show S.ι (cox χ ^ l) * S.d * S.ι (cox χ) = S.ι (cox χ ^ (l + 1)) * S.d by
        rw [mul_assoc, S.comm_dc.eq, ← mul_assoc, ← map_mul, ← pow_succ]]
    group
  · intro i b hi hiA hb
    unfold Th
    rw [theta_refl hL Sc hi (hp hb)]
    unfold nex
    rw [if_pos hiA, map_mul, map_mul, map_inv, hrf hi hb, inv_inv]
    group
  · intro b hb b' hb' h
    exact Finsupp.mapDomain_injective δ.injective (theta_inj hL k (mem_coe.mpr (hmem (mem_coe.mp hb))) (mem_coe.mpr (hmem (mem_coe.mp hb'))) h)
  · intro b hb; exact theta_mem k (hmem hb)
end Gen

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ9 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

variable {Q : F18.CoxFactor} {Γ : Type} [Group Γ] [Fintype Γ] {S : TD Q.cs Q.chi Γ} {δ : Equiv.Perm Q.B}
  {k l r A : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)} {a τ : Γ}

/-- the permutation `g` of the vertices is `R^k ∘ w ∘ δ` -/
def IsG (δ : Equiv.Perm Q.B) (k : ℕ) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q)) : Prop :=
  ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w (F18.dact δ v.1))

theorem dact_lev (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i)) {i : ℕ} {b : Q.B →₀ ℝ} (hb : b ∈ lev Q.chi i) :
    Finsupp.mapDomain δ b ∈ lev Q.chi i := lev_phi hδ.1 hδ.2 hφ hb

theorem g_rootG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i)) (hg : IsG δ k w g) (v : LTJ.Vt Q) :
    (g v).1.root = Th Q.chi δ k v.1.root := by
  obtain ⟨h1, h2⟩ := exists_lv' (lvQ Q) (root_aPos v)
  rw [hg, rx_iter k (F56.Base.act_mem_verts Q w (F52.Shared.dact_mem_verts Q hδ v.2)) h1
    (show (act Q.cs w (F18.dact δ v.1)).root ∈ _ from dact_lev hδ hφ h2)]; rfl

theorem g_pow_rootG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i)) (hg : IsG δ k w g) (m : ℕ) (v : LTJ.Vt Q) :
    ((g ^ m) v).1.root = (Th Q.chi δ k)^[m] v.1.root := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, g_rootG hδ hφ hg, ih, Function.iterate_succ_apply']

/-- the image of a vertex of `(f, u W_f)` -/
theorem g_ptG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i)) (Sc : Sec Q.chi.order k l r A) (hg : IsG δ k w g)
    {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) {u : Q.G} {v : LTJ.Vt Q} (hv : v ∈ Ph f u) :
    (g v).1.pt = σr Q.cs (w * S.φ u * (S.φ (cox Q.chi ^ l * PP (fun i => pi (FL Q.chi f i)) A))⁻¹) (xv Q.chi (g v).1.root) := by
  obtain ⟨hfa, hv1, hv2⟩ := gamma_iff.mp hf
  obtain ⟨h1, h2⟩ := exists_lv' (lvQ Q) (root_aPos v)
  obtain ⟨h3, h4⟩ := mem_Ph.mp hv
  have hAL : A ≤ Q.chi.order + 2 := by rw [← Sc.hrA]; exact Nat.le_mul_of_pos_left A Sc.hr
  have hp := p_act (lvQ Q) hfa hv1 hv2 hAL h1 h3 h2
  set p := PP (fun i => pi (FL Q.chi f i)) A
  set i := lvl Q.chi v.1.root
  have hPb := dact_lev hδ hφ h2
  have hB0 : σr Q.cs (cox Q.chi ^ l * p) (xv Q.chi v.1.root) = σr Q.cs (cox Q.chi ^ nex l A i) (xv Q.chi v.1.root) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hp]
    unfold nex
    split_ifs
    · rfl
    · rw [pow_succ, F16.Glue.geometricRepresentation_mul_apply Q.cs (cox Q.chi ^ l) (cox Q.chi)]
  have hxv := F47.Shared.l0_xv Q.cs Q.chi δ hδ.1 hδ.2 v.1.root
  have hB : σr Q.cs (S.φ (cox Q.chi ^ l * p)) (xv Q.chi (Finsupp.mapDomain δ v.1.root)) =
      σr Q.cs (cox Q.chi ^ nex l A i) (xv Q.chi (Finsupp.mapDomain δ v.1.root)) := by
    rw [← hxv, ← phi_act hδ.1 hδ.2 hφ, hB0, phi_act hδ.1 hδ.2 hφ, map_pow, S.φc]
  rw [g_rootG hδ hφ hg]
  unfold Th
  rw [theta_xv (lvQ Q) Sc h1 hPb, ← hB, map_smul, F16.Glue.geometricRepresentation_mul_apply Q.cs (w * S.φ u),
    F16.Glue.geometricRepresentation_inv_apply_apply, hg, rx_iter k (F56.Base.act_mem_verts Q w (F52.Shared.dact_mem_verts Q hδ v.2)) h1
      (show (act Q.cs w (F18.dact δ v.1)).root ∈ _ from hPb)]
  change _ • σr Q.cs w (Finsupp.mapDomain δ v.1.pt) = _
  rw [h4, phi_act hδ.1 hδ.2 hφ, hxv, F16.Glue.geometricRepresentation_mul_apply]

/-- the condition for a fixed coset, in the extension -/
theorem ι_cond (hA : S.IsA l a) (u w p : Q.G) :
    S.ι (u⁻¹ * (w * S.φ u * (S.φ (cox Q.chi ^ l * p))⁻¹)) = (S.ι u)⁻¹ * (S.ι w * S.d) * S.ι u * (a⁻¹ * S.ι p)⁻¹ := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← S.dι, ← S.dι, map_mul, ← hA.dc]; group

/-- **the fixed faces** -/
theorem fixed_iffG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i)) (Sc : Sec Q.chi.order k l r A)
    (T : LD S a τ l r A (Th Q.chi δ k)) (hg : IsG δ k w g) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) (u : Q.G) : Ph f u = (Ph f u).map g.toEmbedding ↔ (∀ b ∈ f, Th Q.chi δ k b ∈ f) ∧
      (S.ι u)⁻¹ * (S.ι w * S.d) * S.ι u * (a⁻¹ * S.ι (PP (fun i => pi (FL Q.chi f i)) A))⁻¹ ∈
        S.PG ((PP (fun i => pi (FL Q.chi f i)) (Q.chi.order + 2))⁻¹ * cox Q.chi) := by
  obtain ⟨hfa, hv1, hv2⟩ := gamma_iff.mp hf
  rw [← ι_cond T.isA, S.mem_PG_ι]
  set z := w * S.φ u * (S.φ (cox Q.chi ^ l * PP (fun i => pi (FL Q.chi f i)) A))⁻¹ with hz
  have himg : (∀ b ∈ f, Th Q.chi δ k b ∈ f) → f.image (Th Q.chi δ k) = f := by
    intro hst
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb; obtain ⟨b, hb', rfl⟩ := mem_image.mp hb; exact hst b hb'
    · rw [card_image_of_injOn (T.inj.mono (by exact_mod_cast hfa))]
  have hpt : ∀ y : Q.B →₀ ℝ, σr Q.cs (u⁻¹ * z) y = y ↔ σr Q.cs z y = σr Q.cs u y := by
    intro y
    rw [F16.Glue.geometricRepresentation_mul_apply Q.cs u⁻¹]
    constructor
    · intro h; conv_rhs => rw [← h]
      rw [F16.Glue.geometricRepresentation_apply_inv_apply]
    · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [stab_face (lvQ Q) hfa hv1 hv2]
  constructor
  · intro h
    have hm : ∀ v ∈ Ph f u, g v ∈ Ph f u := fun v hv => by rw [h]; exact Finset.mem_map_of_mem _ hv
    have hst : ∀ b ∈ f, Th Q.chi δ k b ∈ f := by
      intro b hb
      have := (mem_Ph.mp (hm _ (vt_mem (hfa hb) hb u))).1
      rwa [g_rootG hδ hφ hg] at this
    refine ⟨hst, ?_⟩
    intro b hb
    rw [← himg hst, mem_image] at hb
    obtain ⟨b, hb', rfl⟩ := hb
    have h1 := vt_mem (hfa hb') hb' u
    have h2 := (mem_Ph.mp (hm _ h1)).2
    rw [g_ptG hδ hφ Sc hg hf h1, g_rootG hδ hφ hg] at h2
    exact (hpt _).mpr h2
  · rintro ⟨hst, h⟩
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [card_map])
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
    have h1 : (g v).1.root ∈ f := by rw [g_rootG hδ hφ hg]; exact hst _ (mem_Ph.mp hv).1
    refine mem_Ph.mpr ⟨h1, ?_⟩
    change (g v).1.pt = _
    rw [g_ptG hδ hφ Sc hg hf hv]
    exact (hpt _).mp (h _ h1)

/-- the number of orbits on a fixed face -/
theorem orbit_countG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i))
    (T : LD S a τ l r A (Th Q.chi δ k)) (hg : IsG δ k w g) {f : Finset (Q.B →₀ ℝ)}
    (hfa : f ⊆ aPos Q.cs) (u : Q.G) (hfix : Ph f u = (Ph f u).map g.toEmbedding) :
    oc g (Ph f u) = ∑ j : Fin A, ((FLG S f j).image (orb τ)).card := by
  have e0 : oc g (Ph f u) = ((Ph f u).image (LCTRO.orbit g)).card := by unfold oc; congr!
  rw [e0]
  set s := Ph f u with hs
  have hL := lvQ Q
  have hAL := T.hAL
  have hm : ∀ (m : ℕ), ∀ v ∈ s, (g ^ m) v ∈ s := by
    intro m; induction m with
    | zero => intro v hv; simpa using hv
    | succ m ih => intro v hv; rw [pow_succ', Equiv.Perm.mul_apply]; rw [hfix]; exact Finset.mem_map_of_mem _ (ih v hv)
  have huniq : ∀ v ∈ s, ∀ v' ∈ s, v.1.root = v'.1.root → v = v' := by
    intro v hv v' hv' h
    exact vt_ext h (by rw [(mem_Ph.mp hv).2, (mem_Ph.mp hv').2, h])
  have hrm : ∀ (m : ℕ) {i : ℕ} (hi : i < A) {b : Q.B →₀ ℝ} (hb : b ∈ lev Q.chi i), (Th Q.chi δ k)^[r * m] b ∈ lev Q.chi i ∧
      S.ι (rootRefl Q.cs ((Th Q.chi δ k)^[r * m] b)) = τ ^ m * S.ι (rootRefl Q.cs b) * (τ ^ m)⁻¹ := by
    intro m i hi b hb
    induction m with
    | zero => simpa using hb
    | succ m ih =>
      have h1 := T.iter_r hL hi ih.1
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      refine ⟨h1.1, ?_⟩
      rw [h1.2, ih.2, pow_succ' τ]; group
  set s0 := s.filter fun v => lvl Q.chi v.1.root < A with hs0
  -- every orbit meets the first sector
  have e1 : s.image (LCTRO.orbit g) = s0.image (LCTRO.orbit g) := by
    apply subset_antisymm
    · intro O hO
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hO
      have key : ∀ n, ∀ v ∈ s, lvl Q.chi v.1.root ≤ n → LCTRO.orbit g v ∈ s0.image (LCTRO.orbit g) := by
        intro n
        induction n with
        | zero =>
          intro v hv h
          exact mem_image_of_mem _ (mem_filter.mpr ⟨hv, by have := T.hA; omega⟩)
        | succ n ih =>
          intro v hv h
          by_cases h1 : lvl Q.chi v.1.root < A
          · exact mem_image_of_mem _ (mem_filter.mpr ⟨hv, h1⟩)
          · obtain ⟨h2, h3⟩ := exists_lv' hL (root_aPos v)
            have h4 := T.lv h2 h3
            unfold nlv at h4; rw [if_pos (by omega)] at h4
            have h5 : g v ∈ s := by have := hm 1 v hv; rwa [pow_one] at this
            have h6 : lvl Q.chi (g v).1.root = lvl Q.chi v.1.root - A := by
              rw [g_rootG hδ hφ hg]; exact lvl_eq Q.cs Q.chi hL (by omega) h4
            have h7 := ih (g v) h5 (by have := T.hA; omega)
            rwa [(orbit_eq g v (g v)).mpr ⟨1, by simp⟩]
      exact key _ v hv le_rfl
    · exact image_subset_image (filter_subset _ _)
  have e2 : (s0.image (LCTRO.orbit g)).card = (s0.image fun v => (lvl Q.chi v.1.root, orb τ (S.ι (rootRefl Q.cs v.1.root)))).card := by
    apply card_image_congr
    intro v hv v' hv'
    rw [hs0, mem_filter] at hv hv'
    obtain ⟨h2, h3⟩ := exists_lv' hL (root_aPos v)
    obtain ⟨h2', h3'⟩ := exists_lv' hL (root_aPos v')
    rw [orbit_eq, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨m, hm'⟩ := h.exists_nat_pow_eq
      have h4 := g_pow_rootG hδ hφ hg m v
      rw [hm'] at h4
      have hrpos := T.hr
      obtain ⟨m1, ρ, hρ, rfl⟩ : ∃ m1 ρ, ρ < r ∧ m = ρ + r * m1 := ⟨m / r, m % r, Nat.mod_lt _ hrpos, (Nat.mod_add_div m r).symm⟩
      rw [Function.iterate_add_apply] at h4
      obtain ⟨h5, h6⟩ := hrm m1 hv.2 h3
      rcases Nat.eq_zero_or_pos ρ with h0 | h0
      · subst h0
        rw [Function.iterate_zero_apply] at h4
        rw [← h4] at h5 h6
        have h7 := lvl_eq Q.cs Q.chi hL (by omega) h5
        exact ⟨h7.symm, (orb_eq (mem_orb.mpr ⟨m1, h6⟩)).symm⟩
      · exfalso
        obtain ⟨q, rfl⟩ : ∃ q, ρ = q + 1 := ⟨ρ - 1, by omega⟩
        have h7 := (T.iter hL hv.2 h5 q (by omega)).1
        rw [← h4] at h7
        have h8 : (q + 1 + 1) * A ≤ r * A := Nat.mul_le_mul_right A (by omega)
        have h9 : (q + 1 + 1) * A = (q + 1) * A + A := by ring
        have h11 : A ≤ (q + 1) * A := Nat.le_mul_of_pos_left A (by omega)
        have h12 := T.hrA
        have h10 := lvl_eq Q.cs Q.chi hL (by omega) h7
        have := hv'.2; omega
    · rintro ⟨h4, h5⟩
      have h6 : S.ι (rootRefl Q.cs v'.1.root) ∈ orb τ (S.ι (rootRefl Q.cs v.1.root)) := by rw [h5]; exact self_mem_orb _
      obtain ⟨m, h6⟩ := mem_orb.mp h6
      obtain ⟨h7, h8⟩ := hrm m hv.2 h3
      rw [h4] at h7
      have h9 := lab_inj hL h2' h7 h3' (S.inj (by rw [h8, h6]))
      refine ⟨(r * m : ℕ), ?_⟩
      rw [zpow_natCast]
      exact huniq _ (hm _ v hv.1) _ hv'.1 (by rw [g_pow_rootG hδ hφ hg, h9])
  have e3 : (s0.image fun v => (lvl Q.chi v.1.root, orb τ (S.ι (rootRefl Q.cs v.1.root)))) =
      (univ : Finset (Fin A)).biUnion fun j => ((FLG S f j).image (orb τ)).image fun O => ((j : ℕ), O) := by
    ext ⟨i, O⟩
    simp only [mem_image, mem_biUnion, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨v, hv, rfl, rfl⟩
      rw [hs0, mem_filter] at hv
      obtain ⟨h2, h3⟩ := exists_lv' hL (root_aPos v)
      exact ⟨⟨_, hv.2⟩, _, ⟨_, mem_FLG.mpr ⟨_, (mem_Ph.mp hv.1).1, h3, rfl⟩, rfl⟩, rfl, rfl⟩
    · rintro ⟨j, O', ⟨t, ht, rfl⟩, rfl, rfl⟩
      obtain ⟨b, hb, h3, rfl⟩ := mem_FLG.mp ht
      have h4 : lvl Q.chi b = j := lvl_eq Q.cs Q.chi hL (by have := j.2; omega) h3
      refine ⟨vt b (hfa hb) u, mem_filter.mpr ⟨vt_mem _ hb u, ?_⟩, h4, rfl⟩
      change lvl Q.chi b < A
      rw [h4]; exact j.2
  rw [e1, e2, e3, card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => card_image_of_injective _ fun O O' h => (Prod.mk.inj h).2
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨O, _, rfl⟩ := mem_image.mp hx
    obtain ⟨O', _, h⟩ := mem_image.mp hy
    exact hij (Fin.ext (Prod.mk.inj h).1.symm)

/-- **the sum over the fixed faces is the sum over the first sectors** -/
theorem sum_sectorsG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, S.φ (Q.cs.simple i) = Q.cs.simple (δ i)) (Sc : Sec Q.chi.order k l r A)
    (T : LD S a τ l r A (Th Q.chi δ k)) (hg : IsG δ k w g) :
    ∑ s ∈ fixedG (LTJ.Xc Q) g, (-1 : ℚ) ^ oc g s =
      ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss τ (S.TG j)),
        (∏ j, sg τ (X j)) * (if ∑ j, (X j).card = S.len (rpr fun j => pi (X j)) then
          S.NG a r (S.ι w * S.d) (rpr fun j => pi (X j)) else 0) := by
  have hL := lvQ Q
  have h2 : 2 ≤ Q.chi.order := F59.Orb.order_ge_two Q
  let rs : Finset (LTJ.Vt Q) → Finset (Q.B →₀ ℝ) := fun s => s.image fun v => v.1.root
  let ph : Finset (LTJ.Vt Q) → Fin A → Finset Γ := fun s j => FLG S (rs s) j
  have hdata : ∀ s ∈ fixedG (LTJ.Xc Q) g, ∃ f ∈ gammaC Q.chi, ∃ u, s = Ph f u ∧ f ⊆ aPos Q.cs ∧ rs s = f ∧
      ∀ b ∈ f, Th Q.chi δ k b ∈ f := by
    intro s hs
    obtain ⟨h1, h3⟩ := mem_fixedG.mp hs
    obtain ⟨f, hf, u, rfl⟩ := mem_Xc.mp h1
    have hfa := (gamma_iff.mp hf).1
    exact ⟨f, hf, u, rfl, hfa, root_image hfa u, ((fixed_iffG hδ hφ Sc T hg hf u).mp h3).1⟩
  have hmaps : ∀ s ∈ fixedG (LTJ.Xc Q) g, ph s ∈ Fintype.piFinset (fun j : Fin A => Ss τ (S.TG j)) := by
    intro s hs
    obtain ⟨f, _, u, _, hfa, h3, hst⟩ := hdata s hs
    rw [Fintype.mem_piFinset]
    intro j
    simp only [ph]
    rw [h3]
    exact T.FLG_Ss hL h2 hfa hst j.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Fintype.mem_piFinset] at hX
  have hX' : ∀ j, X j ⊆ S.TG j ∧ Stab τ (X j) := fun j => by have := hX j; rwa [Ss, mem_filter, mem_powerset] at this
  obtain ⟨e1, e2, e3⟩ := T.fG_prod hL h2 fun j => (hX' j).1
  have hΓ := T.fG_gamma Q.irr hL h2 fun j => (hX' j).1
  set f := fG S a A (XN X) with hf
  set p := rpr (fun j => pi (X j)) with hp
  have hfa : f ⊆ aPos Q.cs := fG_sub
  have hXst : ∀ i < A, Stab τ (XN X i) := fun i hi => by rw [XN_lt hi]; exact (hX' _).2
  have hst : ∀ b ∈ f, Th Q.chi δ k b ∈ f := fun b hb => (T.fG_theta hL hXst (hfa hb)).mpr hb
  have hAL := T.hAL
  have hFL : ∀ j : Fin A, FLG S f j = X j := fun j => by
    rw [hf, T.FLG_fG hL h2 (fun i hi => by rw [XN_lt hi]; exact (hX' _).1) (by have := j.2; omega), EG_lt j.2, XN_lt j.2]
  have hback : ∀ s ∈ fixedG (LTJ.Xc Q) g, ph s = X → f ∈ gammaC Q.chi ∧ ∃ u, s = Ph f u := by
    intro s hs hsX
    obtain ⟨f', hf', u, h1, hfa', h3, hst'⟩ := hdata s hs
    have : f = f' := by
      refine T.fG_FLG hL h2 hfa' hst' fun i hi => ?_
      rw [XN_lt hi, ← hsX]; simp only [ph]; rw [h3]
    rw [this]; exact ⟨hf', u, h1⟩
  by_cases hG : f ∈ gammaC Q.chi
  · have hG' := hΓ.mp hG
    rw [if_pos hG'.1]
    unfold TD.NG
    rw [if_pos hG'.2]
    set x := (PP (fun i => pi (FL Q.chi f i)) (Q.chi.order + 2))⁻¹ * cox Q.chi with hx
    have hxl : S.lf ((qprod a r p)⁻¹ * S.ι (cox Q.chi)) = x := by rw [← e2, ← map_inv, ← map_mul, S.lf_ι]
    rw [hxl]
    set U : Finset Q.G := univ.filter fun u => (S.ι u)⁻¹ * (S.ι w * S.d) * S.ι u * (a⁻¹ * p)⁻¹ ∈ S.PG x with hU
    have hfixu : ∀ u, Ph f u = (Ph f u).map g.toEmbedding ↔ u ∈ U := by
      intro u
      rw [fixed_iffG hδ hφ Sc T hg hG u, e1, hU, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨hst, h.2⟩⟩
    have hPh : ∀ u v, Ph f v = Ph f u ↔ u⁻¹ * v ∈ Par Q.cs x := by
      intro u v
      have h5 := stab_face hL hfa (gamma_iff.mp hG).2.1 (gamma_iff.mp hG).2.2 (u⁻¹ * v)
      rw [Ph_eq_iff hfa, h5]
    have hset : (fixedG (LTJ.Xc Q) g).filter (fun s => ph s = X) = U.image (Ph f) := by
      ext s
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨_, u, rfl⟩ := hback s h3 h4
        exact ⟨u, (hfixu u).mp (mem_fixedG.mp h3).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨mem_fixedG.mpr ⟨mem_Xc.mpr ⟨f, hG, u, rfl⟩, (hfixu u).mpr hu⟩, ?_⟩
        funext j
        simp only [ph, rs]
        rw [root_image hfa u, hFL]
    have hval : ∀ s ∈ U.image (Ph f), (-1 : ℚ) ^ oc g s = ∏ j, sg τ (X j) := by
      intro s hs
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
      rw [orbit_countG hδ hφ T hg hfa u ((hfixu u).mpr hu), ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hFL]; rfl
    have hcount := card_coset (Par Q.cs x) U (Ph f) (fun u _ v => hPh u v) (by
      intro u hu v hv
      rw [← hfixu] at hu ⊢
      rw [(hPh u v).mpr hv]; exact hu)
    have hne : (Nat.card (Par Q.cs x) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hfc : S.cnt (S.ι w * S.d) (a⁻¹ * p) x = U.card := by unfold TD.cnt; rw [hU]
    rw [hset, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm, hfc, hcount]
    congr 1
    push_cast
    rw [mul_div_assoc, div_self hne, mul_one]
    congr!
  · have hset : (fixedG (LTJ.Xc Q) g).filter (fun s => ph s = X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs h; exact hG (hback s hs h).1
    rw [hset, sum_empty]
    symm
    apply mul_eq_zero_of_right
    split_ifs with h
    · unfold TD.NG; rw [if_neg fun h' => hG (hΓ.mpr ⟨h, h'⟩)]
    · rfl

end RT
end

section
namespace TWN
open Finset F1 F16 F18 F48 RT ROTCM
open scoped Classical TensorProduct

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFQ10 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

section Eig
variable {B : Type}

theorem eigT_pow (T : Module.End ℝ (B →₀ ℝ)) {μ : ℂ} {u N : ℕ} (hN : 0 < N) (hT : T ^ N = 1) (hμ : μ ^ N = 1) (hu : u.Coprime N) :
    C86.eigT (T ^ u) (μ ^ u) = C86.eigT T μ := by
  obtain ⟨n, hn⟩ := RT.exists_inv_pow hN hu
  have hpow : ∀ (k : ℕ) (x : Module.End ℝ (B →₀ ℝ)), LinearMap.baseChange ℂ (x ^ k) = (LinearMap.baseChange ℂ x) ^ k :=
    fun k x => LinearMap.baseChange_pow ..
  have e : Module.End.eigenspace ((LinearMap.baseChange ℂ T) ^ u) (μ ^ u) = Module.End.eigenspace (LinearMap.baseChange ℂ T) μ := by
    refine le_antisymm ?_ (RT.eig_le _ μ u)
    have h1 := RT.eig_le ((LinearMap.baseChange ℂ T) ^ u) (μ ^ u) n
    have h2 : ((LinearMap.baseChange ℂ T) ^ u) ^ n = LinearMap.baseChange ℂ T := by rw [← hpow, ← hpow, hn T hT]
    rwa [hn μ hμ, h2] at h1
  unfold C86.eigT
  rw [hpow, e]

/-- complex conjugation on `ℂ ⊗ V` -/
noncomputable def cj (V : Type) [AddCommGroup V] [Module ℝ V] : (ℂ ⊗[ℝ] V) ≃ₗ[ℝ] (ℂ ⊗[ℝ] V) :=
  TensorProduct.congr Complex.conjAe.toLinearEquiv (LinearEquiv.refl ℝ V)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem cj_tmul (z : ℂ) (v : V) : cj V (z ⊗ₜ v) = (starRingEnd ℂ z) ⊗ₜ v := by
  unfold cj; rw [TensorProduct.congr_tmul]; rfl

theorem cj_smul (c : ℂ) (x : ℂ ⊗[ℝ] V) : cj V (c • x) = (starRingEnd ℂ c) • cj V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul z v => rw [TensorProduct.smul_tmul', cj_tmul, cj_tmul, TensorProduct.smul_tmul', smul_eq_mul, map_mul, smul_eq_mul]

theorem cj_base (T : V →ₗ[ℝ] V) (x : ℂ ⊗[ℝ] V) : cj V (LinearMap.baseChange ℂ T x) = LinearMap.baseChange ℂ T (cj V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul z v => rw [LinearMap.baseChange_tmul, cj_tmul, cj_tmul, LinearMap.baseChange_tmul]

theorem finrank_two (E : Submodule ℂ (ℂ ⊗[ℝ] V)) : Module.finrank ℝ (E.restrictScalars ℝ) = 2 * Module.finrank ℂ E := by
  rw [← Complex.finrank_real_complex]
  exact (Module.finrank_mul_finrank ℝ ℂ E).symm

/-- a real map has the same dimension at `μ` and at the conjugate of `μ` -/
theorem eigT_conj (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (μ : ℂ) : C86.eigT T (starRingEnd ℂ μ) = C86.eigT T μ := by
  have key : ((Module.End.eigenspace (LinearMap.baseChange ℂ T) μ).restrictScalars ℝ).map (cj (B →₀ ℝ) : (ℂ ⊗[ℝ] (B →₀ ℝ)) →ₗ[ℝ] _) =
      (Module.End.eigenspace (LinearMap.baseChange ℂ T) (starRingEnd ℂ μ)).restrictScalars ℝ := by
    ext y
    obtain ⟨x, rfl⟩ := (cj (B →₀ ℝ)).surjective y
    rw [Submodule.restrictScalars_mem, Module.End.mem_eigenspace_iff, ← cj_base, ← cj_smul, (cj (B →₀ ℝ)).injective.eq_iff]
    constructor
    · rintro ⟨x', hx', h⟩
      have : x' = x := (cj (B →₀ ℝ)).injective h
      subst this
      exact Module.End.mem_eigenspace_iff.mp hx'
    · intro h; exact ⟨x, Module.End.mem_eigenspace_iff.mpr h, rfl⟩
  have h1 := LinearEquiv.finrank_map_eq (cj (B →₀ ℝ)) ((Module.End.eigenspace (LinearMap.baseChange ℂ T) μ).restrictScalars ℝ)
  rw [key, finrank_two, finrank_two] at h1
  unfold C86.eigT
  omega

end Eig

section Pow
variable {Q : F18.CoxFactor} {δ : Equiv.Perm Q.B} {φ : Q.G ≃* Q.G}

theorem colDiag_pow (hδ : F18.IsColDiag Q δ) (n : ℕ) : F18.IsColDiag Q (δ ^ n) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨fun i i' => by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1, hδ.1], fun i => by rw [Equiv.Perm.mul_apply, ih.2, hδ.2]⟩

/-- the `W`-part of the power `(w δ)^m` -/
def wm (φ : Q.G ≃* Q.G) (w : Q.G) : ℕ → Q.G
  | 0 => 1
  | m + 1 => w * φ (wm φ w m)

theorem dact_actφ (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) (u : Q.G) (v : CPFVtx Q.B) :
    dact δ (act Q.cs u v) = act Q.cs (φ u) (dact δ v) := by
  change CPFVtx.mk (Finsupp.mapDomain δ v.root) (Finsupp.mapDomain δ (σr Q.cs u v.pt)) =
    CPFVtx.mk (Finsupp.mapDomain δ v.root) (σr Q.cs (φ u) (Finsupp.mapDomain δ v.pt))
  rw [RT.phi_act (χ := Q.chi) hδ.1 hδ.2 hφ]

theorem g_powG (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) {k : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)}
    (hg : IsG δ k w g) (m : ℕ) (v : LTJ.Vt Q) :
    ((g ^ m) v).1 = (Rx Q.chi)^[m * k] (act Q.cs (wm φ w m) (dact (δ ^ m) v.1)) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, F52.Shared.dact_one, zero_mul]; exact (F52.Shared.act_one Q.cs v.1).symm
  | succ m ih =>
    have h1 := F52.Shared.dact_mem_verts Q (colDiag_pow hδ m) v.2
    have h2 := F52.Shared.act_mem_verts Q (wm φ w m) h1
    have h3 := F52.Shared.dact_mem_verts Q hδ h1
    rw [pow_succ', Equiv.Perm.mul_apply, hg, ih, F52.Shared.dact_rx_iter Q hδ _ h2, dact_actφ hδ hφ,
      ← F56.Rot.iterate_rx_act Q w _ (F52.Shared.act_mem_verts Q _ h3), ← F52.Shared.act_mul, ← F52.Shared.dact_mul,
      ← Function.iterate_add_apply, ← pow_succ']
    change (Rx Q.chi)^[k + m * k] (act Q.cs (wm φ w (m + 1)) _) = _
    congr 2; ring

theorem lT_pow (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) (w : Q.G) (m : ℕ) :
    C86.lT Q.cs (δ ^ m) (wm φ w m) = ((C86.lT Q.cs δ w : Module.End ℝ (Q.B →₀ ℝ)) ^ m : Module.End ℝ (Q.B →₀ ℝ)) := by
  have hl : ∀ (δ : Equiv.Perm Q.B) (w : Q.G) (y : Q.B →₀ ℝ), C86.lT Q.cs δ w y = σr Q.cs w (Finsupp.mapDomain δ y) := fun _ _ _ => rfl
  induction m with
  | zero =>
    refine LinearMap.ext fun y => ?_
    rw [hl, pow_zero, pow_zero]
    change σr Q.cs 1 (Finsupp.mapDomain id y) = y
    rw [Finsupp.mapDomain_id, F16.Glue.geometricRepresentation_one_apply]
  | succ m ih =>
    refine LinearMap.ext fun y => ?_
    rw [pow_succ' (C86.lT Q.cs δ w : Module.End ℝ (Q.B →₀ ℝ)), Module.End.mul_apply, ← ih, hl, hl, hl, RT.phi_act (χ := Q.chi) hδ.1 hδ.2 hφ,
      ← F16.Glue.geometricRepresentation_mul_apply]
    change σr Q.cs (w * φ (wm φ w m)) _ = _
    congr 1
    rw [← Finsupp.mapDomain_comp, pow_succ']; rfl

theorem lT_order (hδ : F18.IsColDiag Q δ) (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) (w : Q.G) :
    (C86.lT Q.cs δ w : Module.End ℝ (Q.B →₀ ℝ)) ^ (orderOf δ * Nat.card Q.G) = 1 := by
  have h1 := lT_pow hδ hφ w (orderOf δ)
  have h2 : ∀ u : Q.G, C86.lT Q.cs (1 : Equiv.Perm Q.B) u = σr Q.cs u := fun u => by
    refine LinearMap.ext fun y => ?_
    change σr Q.cs u (Finsupp.mapDomain id y) = _
    rw [Finsupp.mapDomain_id]
  rw [pow_orderOf_eq_one, h2] at h1
  rw [pow_mul, ← h1, ← map_pow, pow_card_eq_one', map_one]

end Pow

section Count
variable {Q : F18.CoxFactor} {δ : Equiv.Perm Q.B}

set_option maxHeartbeats 1000000 in
/-- **the signed number of orbits on the fixed faces of `R^k ∘ w ∘ δ`** -/
theorem count_T (hδ : F18.IsColDiag Q δ) {k : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)} (hg : IsG δ k w g) :
    ∑ s ∈ fixedG (LTJ.Xc Q) g, (-1 : ℚ) ^ oc g s =
      (-(Q.chi.order : ℚ) - 1) ^ C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))) := by
  have h2 : 2 ≤ Q.chi.order := F59.Orb.order_ge_two Q
  obtain ⟨φ, hφ⟩ := RT.exists_phi Q.cs hδ.1
  set L := Q.chi.order + 2 with hL
  have hog : 0 < orderOf g := orderOf_pos g
  have hoT : 0 < orderOf δ * Nat.card Q.G := Nat.mul_pos (orderOf_pos δ) Nat.card_pos
  have hT1 := lT_order hδ hφ w
  set oT := orderOf δ * Nat.card Q.G with hoT'
  obtain ⟨u, l, r, A, hu, Sc⟩ := RT.exists_mult Q.chi.order k (L * oT * orderOf g) h2
    (Nat.mul_pos (Nat.mul_pos (by omega) hoT) hog) (Dvd.intro (oT * orderOf g) (by ring))
  have hug : u.Coprime (orderOf g) := Nat.Coprime.coprime_mul_left_right hu
  have huLw : u.Coprime (L * oT) := Nat.Coprime.coprime_mul_right_right hu
  obtain ⟨n, hn⟩ : ∃ n, g = (g ^ u) ^ n := by
    obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hug
    exact ⟨n, hn.symm⟩
  rw [RT.fixed_congr Q (g' := g ^ u) rfl hn]
  have hδu : F18.IsColDiag Q (δ ^ u) := colDiag_pow hδ u
  obtain ⟨ψ, hψ⟩ := RT.exists_phi Q.cs hδu.1
  have hg' : IsG (δ ^ u) (u * k + 1 * (Q.chi.order + 2)) (wm φ w u) (g ^ u) := by
    intro v
    rw [RT.rx_period_mul _ _ (F52.Shared.act_mem_verts Q _ (F52.Shared.dact_mem_verts Q hδu v.2))]
    exact g_powG hδ hφ hg u v
  have hLv := RT.lvQ Q
  have T := RT.mkLD (RT.holTD hLv hδu.1 hδu.2 hψ) hLv hδu.1 hδu.2 hψ Sc
  rw [RT.sum_sectorsG hδu hψ Sc T hg', RT.TD.sector_sumG _ hLv h2 (e := fun w μ => C86.eigT (C86.lT Q.cs (δ ^ u) w) μ)
    (fun m _ v w => C86.ncT Q.irr Q.chi hδu.1 hδu.2 hψ m v w) _ T.isA Sc.hr T.hτ Sc.modA Sc.modl]
  set μ := Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2)) with hμ
  have hLc : ((Q.chi.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show Q.chi.order + 2 ≠ 0 by omega)
  have hμL : μ ^ L = 1 := by
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by rw [hL]; push_cast; field_simp⟩
  have he : Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * Q.chi.order)) = μ ^ u := by
    have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast Sc.hr.ne'
    have h6 : (Q.chi.order : ℂ) ≠ 0 := by exact_mod_cast (show Q.chi.order ≠ 0 by omega)
    have h7 : ((Q.chi.order : ℂ) + 2) * (l * r + 1) = r * Q.chi.order * (u * k + (Q.chi.order + 2)) := by
      have h8 : (Q.chi.order + 2) * (l * r + 1) = r * Q.chi.order * (u * k + (Q.chi.order + 2)) := by
        have h9 := Sc.hk
        calc (Q.chi.order + 2) * (l * r + 1) = r * (l * (Q.chi.order + 2)) + (Q.chi.order + 2) := by ring
          _ = r * (l * (Q.chi.order + 2) + A) := by rw [← Sc.hrA]; ring
          _ = _ := by rw [← h9]; ring
      exact_mod_cast h8
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have h10 : ((l * r + 1 : ℕ) : ℂ) / (r * Q.chi.order) = (u * k) / (Q.chi.order + 2) + 1 := by
      rw [div_add_one hLc, div_eq_div_iff (mul_ne_zero h5 h6) hLc]; push_cast; linear_combination h7
    calc _ = 2 * Real.pi * Complex.I * (((l * r + 1 : ℕ) : ℂ) / (r * Q.chi.order)) := by ring
      _ = _ := by rw [h10]; push_cast; ring
  have h11 := eigT_pow (C86.lT Q.cs δ w) (u := u) (N := L * oT) (Nat.mul_pos (by omega) hoT)
    (by rw [mul_comm, pow_mul, hT1, one_pow]) (show μ ^ (L * oT) = 1 by rw [pow_mul, hμL, one_pow]) huLw
  rw [he, lT_pow hδ hφ, h11]
  congr 1
  have : (r : ℚ) * A = Q.chi.order + 2 := by exact_mod_cast Sc.hrA
  rw [this]; ring

/-- the map `R^k ∘ w ∘ δ` is a simplicial automorphism -/
theorem autT (hδ : F18.IsColDiag Q δ) (k : ℕ) (w : Q.G) : IsSimpAut (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v) := by
  have h1 : IsSimpAut (cpf Q.cs Q.chi) (rowT Q.chi (k, w)) :=
    F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)
  have h2 := F52.Shared.isSimpAut_comp _ h1 (F52.Shared.dact_isSimpAut Q hδ)
  exact h2

/-- the reduced Euler number of the fixed complex of `R^k ∘ w ∘ δ` -/
theorem rchi_T (hδ : F18.IsColDiag Q δ) (k : ℕ) (w : Q.G) :
    LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) =
      -(-(Q.chi.order : ℤ) - 1) ^ C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))) := by
  obtain ⟨g, hg⟩ := RT.perm_of (autT hδ k w)
  have h5 := count_T (g := g) hδ hg
  have h6 := RT.rchi_fixed (LTJ.Xc Q) g (HXLTJAux.xc_isCx Q)
  have h7 := ROTHOM.rchiK_abs (X := LTJ.Xc Q) (g := g) (Y := cpf Q.cs Q.chi) (𝒯 := ∅) (T := fun v => rowT Q.chi (k, w) (dact δ v))
    (U := fun v : LTJ.Vt Q => {v.1})
    (F16.cpf_isComplex Q.cs Q.chi) (HXLTJAux.xc_isCx Q)
    (fun A => by
      rw [HXLTJAux.mem_xc]
      have e : A.map (Function.Embedding.subtype _) = A.biUnion fun v : LTJ.Vt Q => ({v.1} : Finset (CPFVtx Q.B)) := by
        ext x; simp [eq_comm]
      rw [e])
    (fun a => Finset.singleton_nonempty _)
    (fun a b v ha hb => Subtype.ext ((Finset.mem_singleton.1 ha).symm.trans (Finset.mem_singleton.1 hb)))
    (fun s hs _ v hv => ⟨⟨v, F16.cpf_face_subset_verts Q.cs Q.chi _ hs hv⟩, Finset.mem_singleton_self v, Finset.singleton_subset_iff.2 hv⟩)
    (fun A _ T hT => absurd hT (Set.notMem_empty T))
    (fun a => by rw [Finset.image_singleton, hg])
  rw [Set.empty_union, h6, h5, orbitS_singleton] at h7
  have h9 : ((LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) : ℤ) : ℚ) =
      ((-(-(Q.chi.order : ℤ) - 1) ^ C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))) : ℤ) : ℚ) := by
    rw [← h7]; push_cast; ring
  exact_mod_cast h9

end Count

end TWN
end

section
namespace TWN
open F1 F16 F74 F18 ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Fan
variable {Q : CoxFactor} {δ : Equiv.Perm Q.B}

theorem facet_aut {T : CPFVtx Q.B → CPFVtx Q.B} (hT : IsSimpAut (cpf Q.cs Q.chi) T) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ F1.facets (cpf Q.cs Q.chi)) : s.image T ∈ F1.facets (cpf Q.cs Q.chi) := by
  classical
  obtain ⟨hB, hF⟩ := hT
  unfold F1.facets at hs ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  have hsv := cpf_face_subset_verts Q.cs Q.chi s h1
  refine Finset.mem_filter.2 ⟨(hF s hsv).1 h1, fun t ht hst => ?_⟩
  have htv := cpf_face_subset_verts Q.cs Q.chi t ht
  let r := (verts (cpf Q.cs Q.chi)).filter fun v => T v ∈ t
  have hr : r.image T = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hB.surjOn (Finset.mem_coe.2 (htv hy))
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩, rfl⟩
  have hrX : r ∈ cpf Q.cs Q.chi := (hF r (Finset.filter_subset _ _)).2 (by rw [hr]; exact ht)
  have hsr : s ⊆ r := fun v hv => Finset.mem_filter.2 ⟨hsv hv, hst (Finset.mem_image_of_mem _ hv)⟩
  rw [h2 r hrX hsr, hr]

/-- the decoration depends on the level only, so the automorphism keeps it -/
theorem k_dact (hδ : IsColDiag Q δ) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k) {a : Q.B →₀ ℝ}
    (ha : a ∈ aPos Q.cs) : k (Finsupp.mapDomain δ a) = k a := by
  have hD := HXT41.eq_kDec_of_isDecoration Q.cs Q.irr Q.chi hk
  have ha' : Finsupp.mapDomain δ a ∈ aPos Q.cs := F47.CpfDiagApi.dc_mapDomain_mem_aPos Q.cs Q.chi δ hδ.1 hδ.2 ha
  obtain ⟨h1, h2⟩ := HXT41.levIdx_spec Q.cs Q.irr Q.chi ha
  have h3 : Finsupp.mapDomain δ a ∈ lev Q.chi (HXT41.levIdx Q.chi a) := by
    rw [← F47.DiagApi.diag_lev Q.cs Q.chi δ hδ.1 hδ.2]; exact ⟨a, h2, rfl⟩
  have h4 := HXT41.levIdx_eq Q.cs Q.irr Q.chi h1 h3
  rw [hD _ ha', hD _ ha]
  unfold HXT41.kDec
  rw [h4]

theorem altProd_dact (hδ : IsColDiag Q δ) (e : Bool) (n : ℕ) (y : Q.B →₀ ℝ) :
    Finsupp.mapDomain δ (CoxeterSystem.geometricRepresentation Q.cs (altProd (Q.chi.prod e) (Q.chi.prod (!e)) n) y) =
      CoxeterSystem.geometricRepresentation Q.cs (altProd (Q.chi.prod e) (Q.chi.prod (!e)) n) (Finsupp.mapDomain δ y) := by
  induction n generalizing e with
  | zero =>
    change Finsupp.mapDomain δ (CoxeterSystem.geometricRepresentation Q.cs 1 y) = CoxeterSystem.geometricRepresentation Q.cs 1 _
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    have h := ih (!e)
    rw [Bool.not_not] at h
    change Finsupp.mapDomain δ (CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod e * altProd (Q.chi.prod (!e)) (Q.chi.prod e) n) y) =
      CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod e * altProd (Q.chi.prod (!e)) (Q.chi.prod e) n) _
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F47.Shared.l0_cox Q.cs Q.chi δ hδ.1 hδ.2, h]

/-- the automorphism keeps the mixed adjacency of the doubled fan -/
theorem mixedAdj_dact (hδ : IsColDiag Q δ) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))}
    (hk : IsDecoration Q.cs Q.chi k) {v w : CPFVtx Q.B} (hv : v.root ∈ aPos Q.cs) (hw : w.root ∈ aPos Q.cs)
    (h : mixedAdj Q.cs Q.chi ω k v w) : mixedAdj Q.cs Q.chi ω k (dact δ v) (dact δ w) := by
  obtain ⟨g, i, j, t, s, ht, hs, h1, h2⟩ := h
  obtain ⟨g', hg'⟩ := F47.Shared.l0_conj Q.cs Q.chi δ hδ.1 hδ.2 g
  have hωδ : ∀ i, Finsupp.mapDomain δ (ω i) = ω (δ i) := F59.BaseApi.mapDomain_fundWt Q.cs hω δ hδ.1
  have hd : absDk Q.chi k (dact δ v) (dact δ w) = absDk Q.chi k v w := by
    unfold absDk
    rw [F52.Shared.dact_root, F52.Shared.dact_root, k_dact hδ hk hv, k_dact hδ hk hw]
  refine ⟨g', δ i, δ j, t, s, ht, hs, ?_, ?_⟩
  · rw [F52.Shared.dact_pt, ← hg', h1, Finsupp.mapDomain_smul, hωδ]
  · rw [F52.Shared.dact_pt, ← hg', h2, Finsupp.mapDomain_smul, altProd_dact hδ, hωδ, hd, hδ.2]

/-- **the automorphism maps faces of the doubled fan to faces** -/
theorem Xi_dact (hδ : IsColDiag Q δ) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))}
    (hk : IsDecoration Q.cs Q.chi k) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k) : c.image (liftXi (dact δ)) ∈ Xi Q.cs Q.chi ω k := by
  classical
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hq', hadj⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
  have hV : ∀ {s : Finset (CPFVtx Q.B)}, s ∈ F1.facets (cpf Q.cs Q.chi) → ∀ v ∈ s, v.root ∈ aPos Q.cs := fun hs v hv =>
    F52.Shared.root_mem_aPos Q (cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.1 hs).1 hv)
  have hF : ∀ {s : Finset (CPFVtx Q.B)}, s ∈ F1.facets (cpf Q.cs Q.chi) → s.image (dact δ) ∈ F1.facets (cpf Q.cs Q.chi) :=
    fun hs => facet_aut (F52.Shared.dact_isSimpAut Q hδ) hs
  refine Finset.mem_biUnion.2 ⟨(q.1.image (dact δ)).image (XiVtx.mk false) ∪ (q.2.image (dact δ)).image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(q.1.image (dact δ), q.2.image (dact δ)), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hF h1, hF h2⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv'
    exact mixedAdj_dact hδ hω hk (hV h1 x hx) (hV h2 y hy) (hadj x hx y hy)
  · rw [Finset.mem_powerset, ← liftXi_mk, ← liftXi_mk, ← Finset.image_union]
    exact Finset.image_subset_image (Finset.mem_powerset.1 hcf)

/-- the linear map of `δ` on `V × V` -/
noncomputable def PP2 (δ : Equiv.Perm Q.B) : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :=
  LinearMap.prodMap (Finsupp.lmapDomain ℝ ℝ δ) (Finsupp.lmapDomain ℝ ℝ δ)

theorem PP2_apply (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : PP2 δ z = (Finsupp.mapDomain δ z.1, Finsupp.mapDomain δ z.2) := rfl

/-- the automorphism acts on the rays of the doubled fan by its linear map on both copies -/
theorem ray_dact (hδ : IsColDiag Q δ) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k) (b : Bool)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : xiRay Q.chi k ⟨b, dact δ v⟩ = PP2 δ (xiRay Q.chi k ⟨b, v⟩) := by
  have h := k_dact hδ hk (F52.Shared.root_mem_aPos Q hv)
  have ha : xiAngle Q.chi k ⟨b, dact δ v⟩ = xiAngle Q.chi k ⟨b, v⟩ := by
    unfold xiAngle
    change Real.pi * (((k (Finsupp.mapDomain δ v.root)).val : ℝ) + _) / _ = _
    rw [h]
  rw [PP2_apply]
  unfold xiRay
  rw [ha]
  change (_ • Finsupp.mapDomain δ v.pt, _ • Finsupp.mapDomain δ v.pt) = _
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]

theorem ray_T (hδ : IsColDiag Q δ) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k) (b : Bool) (p : ℕ × Q.G)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    xiRay Q.chi k ⟨b, rowT Q.chi p (dact δ v)⟩ = (rowL Q.chi p ∘ₗ PP2 δ) (xiRay Q.chi k ⟨b, v⟩) := by
  rw [LinearMap.comp_apply, ← ray_dact hδ hk b hv]
  exact (ray_row Q.cs Q.chi k hk b p (F52.Shared.dact_mem_verts Q hδ hv)).1

theorem LL_rotL (p : ℕ × Q.G) (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :
    (rowL Q.chi p ∘ₗ PP2 δ) (rotL Q.B θ z) = rotL Q.B θ ((rowL Q.chi p ∘ₗ PP2 δ) z) := by
  have h : PP2 δ (rotL Q.B θ z) = rotL Q.B θ (PP2 δ z) := by
    simp only [rotL_apply, PP2_apply]
    change (Finsupp.lmapDomain ℝ ℝ δ _, Finsupp.lmapDomain ℝ ℝ δ _) = (_ • Finsupp.lmapDomain ℝ ℝ δ _ - _ • Finsupp.lmapDomain ℝ ℝ δ _, _ • Finsupp.lmapDomain ℝ ℝ δ _ + _ • Finsupp.lmapDomain ℝ ℝ δ _)
    simp only [map_sub, map_add, map_smul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, rowL_rotL]

theorem card_bound1 {T : CPFVtx Q.B → CPFVtx Q.B} {L : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))}
    {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))}
    (hray : ∀ (b : Bool) {v : CPFVtx Q.B}, v ∈ verts (cpf Q.cs Q.chi) → xiRay Q.chi k ⟨b, T v⟩ = L (xiRay Q.chi k ⟨b, v⟩))
    (hrot : ∀ (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), L (rotL Q.B θ z) = rotL Q.B θ (L z))
    {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ orbitS (cpf Q.cs Q.chi) {T}) : 2 * S.card ≤ Module.finrank ℝ (LinearMap.ker (L - 1)) := by
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
  have hd := disj hcx h1
  have mem_fix : ∀ z, z ∈ LinearMap.ker (L - 1) ↔ L z = z := fun z => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  let r0 : CPFVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => xiRay Q.chi k ⟨false, v⟩
  let r1 : CPFVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => rotL Q.B (Real.pi / 2) (r0 v)
  have hf0 : ∀ A ∈ S, orbitSum r0 A ∈ LinearMap.ker (L - 1) := by
    intro A hA
    obtain ⟨hAX, -, hAT, -⟩ := mem_atomsS.1 (atom_val (h1 hA))
    rw [mem_fix]
    have hT := hAT _ (Set.mem_singleton T)
    unfold orbitSum
    rw [map_sum]
    have h := Finset.sum_image (f := r0) (OrbitApi.injOn_of_image_eq hT)
    rw [hT] at h
    rw [h]
    exact Finset.sum_congr rfl fun v hv => (hray false (cpf_face_subset_verts Q.cs Q.chi _ hAX hv)).symm
  have hr1 : ∀ A : AtomOf (CPFVtx Q.B), orbitSum r1 A = rotL Q.B (Real.pi / 2) (orbitSum r0 A) := fun A => by
    unfold orbitSum; rw [map_sum]
  have hf1 : ∀ A ∈ S, orbitSum r1 A ∈ LinearMap.ker (L - 1) := by
    intro A hA
    rw [mem_fix, hr1, hrot, (mem_fix _).1 (hf0 A hA)]
  let F : S ⊕ S → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := Sum.elim (fun A => orbitSum r0 A.1) (fun A => orbitSum r1 A.1)
  have hF : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : AtomOf (CPFVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inl ⟨A, h⟩) else 0
    let β : AtomOf (CPFVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inr ⟨A, h⟩) else 0
    have hα : ∀ x : S, α x.1 = c (Sum.inl x) := fun x => by simp [α]
    have hβ : ∀ x : S, β x.1 = c (Sum.inr x) := fun x => by simp [β]
    have e1 : ∑ A ∈ S, α A • orbitSum r0 A + ∑ A ∈ S, β A • orbitSum r1 A = 0 := by
      have h := hc
      rw [Fintype.sum_sum_type] at h
      rw [← S.sum_coe_sort fun A => α A • orbitSum r0 A, ← S.sum_coe_sort fun A => β A • orbitSum r1 A, ← h]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [hα]; rfl
      · exact Finset.sum_congr rfl fun x _ => by rw [hβ]; rfl
    rw [sum_cf hd α r0, sum_cf hd β r1] at e1
    have hy := pts_indep Q h2
    let θ : CPFVtx Q.B → ℝ := fun v => xiAngle Q.chi k ⟨false, v⟩
    have e2 : ∑ v ∈ S.biUnion AtomOf.val, (cf S α v * Real.cos (θ v) - cf S β v * Real.sin (θ v)) • v.pt = 0 := by
      have h := congrArg Prod.fst e1
      rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, ← Finset.sum_add_distrib] at h
      rw [← Prod.fst_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [r1, r0, rotL_apply, xiRay, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_fst]
      module
    have e3 : ∑ v ∈ S.biUnion AtomOf.val, (cf S α v * Real.sin (θ v) + cf S β v * Real.cos (θ v)) • v.pt = 0 := by
      have h := congrArg Prod.snd e1
      rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, ← Finset.sum_add_distrib] at h
      rw [← Prod.snd_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [r1, r0, rotL_apply, xiRay, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_snd]
      module
    have key : ∀ A ∈ S, α A = 0 ∧ β A = 0 := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      have hvU : v ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
      have g1 := eq_zero_of (ρ := fun v : CPFVtx Q.B => v.pt) hy e2 hvU
      have g2 := eq_zero_of (ρ := fun v : CPFVtx Q.B => v.pt) hy e3 hvU
      rw [cf_eq hd α hA hv, cf_eq hd β hA hv] at g1 g2
      have g3 := Real.sin_sq_add_cos_sq (θ v)
      constructor
      · linear_combination (Real.cos (θ v)) * g1 + (Real.sin (θ v)) * g2 - (α A) * g3
      · linear_combination (-Real.sin (θ v)) * g1 + (Real.cos (θ v)) * g2 - (β A) * g3
    rintro (x | x)
    · rw [← hα]; exact (key x.1 x.2).1
    · rw [← hβ]; exact (key x.1 x.2).2
  have h3 := finrank_span_eq_card hF
  have h4 : Submodule.span ℝ (Set.range F) ≤ LinearMap.ker (L - 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hf0 x.1 x.2
    · exact hf1 x.1 x.2
  have h5 := Submodule.finrank_mono h4
  rw [h3, Fintype.card_sum, Fintype.card_coe] at h5
  omega

theorem fan_cm {T : CPFVtx Q.B → CPFVtx Q.B} {L : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))}
    {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    (hray : ∀ (b : Bool) {v : CPFVtx Q.B}, v ∈ verts (cpf Q.cs Q.chi) → xiRay Q.chi k ⟨b, T v⟩ = L (xiRay Q.chi k ⟨b, v⟩))
    (hrot : ∀ (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), L (rotL Q.B θ z) = rotL Q.B θ (L z))
    (hXi : ∀ c ∈ Xi Q.cs Q.chi ω k, c.image (liftXi T) ∈ Xi Q.cs Q.chi ω k) :
    IsPure (orbitC (cpf Q.cs Q.chi) T) ∧ IsCM (orbitC (cpf Q.cs Q.chi) T) ∧
      2 * (dim (orbitC (cpf Q.cs Q.chi) T) + 1) = (Module.finrank ℝ (LinearMap.ker (L - 1)) : ℤ) := by
  have hF : IsCompleteFan ⊤ (xiRay Q.chi k) (Xi Q.cs Q.chi ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hU := u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hX : ∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k ↔ s ∈ cpf Q.cs Q.chi := F74.xi_half_faces Q.cs Q.chi ω k hU
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  let ℋ : Set ((XiVtx Q.B → XiVtx Q.B) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) := {(liftXi T, L)}
  have hT := traceS hF ℋ
    (by
      rintro _ rfl c hc ⟨b, v⟩ ha
      exact hray b (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc ha))
    (by
      rintro _ rfl c hc
      exact hXi c hc)
  have e1 : Prod.fst '' ℋ = liftXi '' {T} := by simp only [ℋ, Set.image_singleton]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = LinearMap.ker (L - 1) := by
    simp only [ℋ, Set.image_singleton, Set.mem_singleton_iff, iInf_iInf_eq_left, top_inf_eq]
  rw [e1, e2] at hT
  have hS := F74.fanSphere _ _ (LinearMap.ker (L - 1)) _ _ hT
  have hb : 2 * (dim (orbitS (cpf Q.cs Q.chi) {T}) + 1) ≤ (Module.finrank ℝ (LinearMap.ker (L - 1)) : ℤ) := by
    have h : (orbitS (cpf Q.cs Q.chi) {T}).sup Finset.card ≤ Module.finrank ℝ (LinearMap.ker (L - 1)) / 2 := Finset.sup_le fun S hS => by
      have := card_bound1 hray hrot hS
      omega
    unfold dim
    omega
  obtain ⟨c0, -, hd⟩ := cm_halves _ _ hS _ _ (hf_cover hF.1 hX) (hf_disj hF.1 hX) _ _ (half_iso hF.1 hX hcx false) (half_iso hF.1 hX hcx true) (by omega)
  rw [orbitS_singleton] at c0 hd
  exact ⟨F10.isPure_of_isCM _ c0, c0, by omega⟩

end Fan

section Cplx
open scoped TensorProduct
variable {Q : CoxFactor} {δ : Equiv.Perm Q.B}

theorem thE_base (x : ROTHOM.VC Q.B) :
    ROTHOM.thE Q.B (LinearMap.baseChange ℂ (Finsupp.lmapDomain ℝ ℝ δ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) x) = PP2 δ (ROTHOM.thE Q.B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c v =>
    rw [LinearMap.baseChange_tmul, ROTHOM.thE_tmul, ROTHOM.thE_tmul]
    unfold PP2
    rw [LinearMap.prodMap_apply, map_smul, map_smul]

/-- the real dimension of the fixed space is twice the multiplicity of the eigenvalue -/
theorem finrank_LL (p : ℕ × Q.G) : Module.finrank ℝ (LinearMap.ker (rowL Q.chi p ∘ₗ PP2 δ - 1)) =
    2 * C86.eigT (C86.lT Q.cs δ p.2) (((ROTHOM.zeta Q.chi) ^ (2 * p.1))⁻¹) := by
  set z := (ROTHOM.zeta Q.chi) ^ (2 * p.1) with hz
  have hz0 : z ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have e : (LinearMap.ker (rowL Q.chi p ∘ₗ PP2 δ - 1)).comap (ROTHOM.thE Q.B : ROTHOM.VC Q.B →ₗ[ℝ] _) =
      (Module.End.eigenspace (LinearMap.baseChange ℂ (C86.lT Q.cs δ p.2)) z⁻¹).restrictScalars ℝ := by
    ext x
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      LinearMap.comp_apply]
    change rowL Q.chi p (PP2 δ (ROTHOM.thE Q.B x)) = ROTHOM.thE Q.B x ↔ _
    rw [← thE_base, ← ROTHOM.thE_lin, (ROTHOM.thE Q.B).injective.eq_iff]
    have h : ROTHOM.linC Q.chi p (LinearMap.baseChange ℂ (Finsupp.lmapDomain ℝ ℝ δ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) x) =
        z • LinearMap.baseChange ℂ (C86.lT Q.cs δ p.2) x := by
      unfold ROTHOM.linC C86.lT
      rw [LinearMap.smul_apply, LinearMap.baseChange_comp]; rfl
    rw [h]
    exact (eq_inv_smul_iff₀ hz0).symm
  have h1 := (LinearEquiv.ofSubmodule' (ROTHOM.thE Q.B) (LinearMap.ker (rowL Q.chi p ∘ₗ PP2 δ - 1))).finrank_eq
  rw [e] at h1
  rw [← h1]
  exact finrank_two _

theorem zeta_exp (j : ℕ) : (ROTHOM.zeta Q.chi) ^ (2 * j) = Complex.exp (2 * Real.pi * Complex.I * j / (Q.chi.order + 2)) := by
  unfold ROTHOM.zeta
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem conj_exp' (j h : ℕ) : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * j / (h + 2))) =
    (Complex.exp (2 * Real.pi * Complex.I * j / (h + 2)))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
  ring

/-- the fixed complex of `R^j ∘ w ∘ δ` is pure and Cohen-Macaulay over `ℤ`, and its dimension is the multiplicity of
`exp(2 π i j/(h + 2))` as an eigenvalue of `w δ` on `V_ℂ`, minus 1 -/
theorem cm_T (hδ : IsColDiag Q δ) (j : ℕ) (w : Q.G) :
    IsPure (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (j, w) (dact δ v)) ∧
      IsCM (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (j, w) (dact δ v)) ∧
      dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (j, w) (dact δ v)) =
        (C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * j / (Q.chi.order + 2))) : ℤ) - 1 := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  obtain ⟨h1, h2, h3⟩ := fan_cm (T := fun v => rowT Q.chi (j, w) (dact δ v)) (L := rowL Q.chi (j, w) ∘ₗ PP2 δ) hω hk
    (fun b {v} hv => ray_T hδ hk b (j, w) hv) (LL_rotL (j, w)) (fun c hc => by
      have h := Xi_row Q hω k hk (j, w) (Xi_dact hδ hω hk hc)
      rw [Finset.image_image] at h
      exact h)
  refine ⟨h1, h2, ?_⟩
  rw [finrank_LL, zeta_exp, ← conj_exp', eigT_conj] at h3
  push_cast at h3
  omega

end Cplx

end TWN
end

section
namespace TWROT
open F1 F16 F18 ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Statements

def IsRowTwist (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Prop :=
  ∃ (k : ℕ) (w : Q.G), ∀ v ∈ verts (cpf Q.cs Q.chi), dact δ v = rowT Q.chi (k, w) v

def NONREALTWISTS : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ¬ IsRowTwist Q δ → ∀ k : ℕ, ¬ (δ * δ = 1 ∧ Q.chi.order + 2 ∣ 2 * k) → ∀ (w : Q.G) (s : ℕ),
    dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1 →
      LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s

/-- `s(k, w, δ)`: the complex dimension of the space `{ x ∈ V_ℂ : w δ x = exp(2 π i k/(h + 2)) x }` -/
noncomputable def mult (Q : CoxFactor) (δ : Equiv.Perm Q.B) (k : ℕ) (w : Q.G) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace
    (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ∘ₗ Finsupp.lmapDomain ℝ ℝ δ))
    (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))))

/-- Source. The first part of Theorem 8.7 of "Cluster parking functions and the doubled cluster fan", for `m = 1`.

Hand proof. Let `T = R^k w delta` with a diagram automorphism `delta` that keeps the colours, and `s` the multiplicity of `exp(2 pi i k/(h+2))` as an eigenvalue of `w delta`.
(1) `delta` permutes the labels of each level and keeps the relation of mixed adjacency, so it acts on the doubled cluster fan by its linear map on both copies of `V`. So `T` is the restriction
of a linear automorphism `L` of the fan.
(2) The complete fan induces a complete fan on the fixed space of `L`; the real dimension of this space is `2s`. The orbit complex of `T` is the part of its sphere on one copy; a cone of the fixed
fan has at most `s` rays in each copy. So the orbit complex is pure and Cohen-Macaulay of dimension `s-1`.
(3) The reduced Euler number is minus the signed number of the orbits of `T` on the kept faces. The first-sector argument for `R^k w` works in the extension of `W` by `delta`, with the count of
`TWROT.EXTPARK` for `w delta`. It gives `-(-h-1)^s`.
(4) A Cohen-Macaulay complex of dimension `s-1` has reduced homology only in degree `s-1`, and it is free there; its rank is the absolute value `(h+1)^s` of the Euler number.

Fidelity. `m = 1` only; the printed theorem has every `m >= 1`. The rotation number is `exp(2 pi i k/(h+2))` with natural `k`; the paper has the opposite sign in the exponent and integral `k`. The
two forms agree because a real map has eigenspaces of the same dimension at a number and at its conjugate. -/
def EXTROWS : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ∀ (k : ℕ) (w : Q.G),
    ROTHOM.HOM (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) (mult Q δ k w) Q.chi.order

/-- `R^k ∘ w ∘ δ` is a permutation `g` of the vertices, it induces maps on the reduced rational homology, and for each such
family the trace in the top degree is `(-1)^n (-h - 1)^s`

Source. The trace formula of Theorem 8.7 of "Cluster parking functions and the doubled cluster fan", for `m = 1`; with `delta = 1` it is contained in Proposition 8.9.

Hand proof. `T = R^k w delta` permutes the vertices and keeps the complex, so it induces maps on the reduced rational homology. This homology is zero below the top degree `n-1`. By the Hopf trace
formula the trace in the top degree is `(-1)^n` times the signed number of the orbits of `T` on the kept faces. The count in the extension of `W` by `delta` gives the number `(-h-1)^s` for
this signed number, `s = dim ker(w delta - exp(2 pi i k/(h+2)))`.

Fidelity. `m = 1` only; the printed theorem has every `m >= 1`. The exponent has the sign `+` and `k` is natural, see `TWROT.EXTROWS`. The statement also says that the permutation and the induced
maps exist. -/
def EXTTRACE : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ∀ (k : ℕ) (w : Q.G),
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = rowT Q.chi (k, w) (dact δ v.1)) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = rowT Q.chi (k, w) (dact δ v.1)) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = (-1 : ℚ) ^ Fintype.card Q.B * (-(Q.chi.order : ℚ) - 1) ^ mult Q δ k w

/-- `φ` is the automorphism of `W` with `φ(s_i) = s_(δ i)`. For every `m ≥ 1`, `v`, `w`, the number of the
`m`-Fuss parking functions that `w ∘ δ ∘ ρ^v` fixes is `(m h + 1)^s`, `s` the multiplicity of `exp(2 π i v/(m h))` as an eigenvalue of `w δ`

Source. Lemma 8.8 of "Cluster parking functions and the doubled cluster fan".

Hand proof. Put `W` in a Euclidean space as a finite reflection group; `delta` becomes an orthogonal map `D` that normalises `W` and permutes the simple roots, and it keeps the Coxeter element,
because the colours are kept. The number of the noncrossing parking functions of parameter `m` that are fixed by an element of the coset `W D` with `v` rotation steps is known for each finite
irreducible reflection group and each such normaliser element: it is `(mh+1)^d`, where `d` is the dimension of the eigenspace of `w delta` at `exp(2 pi i v/(mh))`. The dictionary between tuples in `W`
and tuples in the reflection group respects the length, the cosets, the rotation and the action. So the count is the same on both sides.

Fidelity. Every `m >= 1`, every `v` and every `w`. The automorphism of `W` is given by `phi(s_i) = s_(delta i)`. The exponent has the sign `+`; the dimension does not change under conjugation. -/
def EXTPARK : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ∃ φ : Q.G ≃* Q.G, (∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) ∧
    ∀ (m : ℕ) [NeZero m] (v : ℕ) (w : Q.G),
      Nat.card {p : (Fin m → Q.G) × Set Q.G // RT.IsPark Q.cs Q.chi p ∧
        RT.wact w ((fun q : (Fin m → Q.G) × Set Q.G => (fun i => φ (q.1 i), φ '' q.2)) ((RT.prot Q.chi)^[v] p)) = p} =
      (m * Q.chi.order + 1) ^ Module.finrank ℂ (Module.End.eigenspace
        (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ∘ₗ Finsupp.lmapDomain ℝ ℝ δ))
        (Complex.exp (2 * Real.pi * Complex.I * v / (m * Q.chi.order))))

def UNIT_TWROT : Prop := NONREALTWISTS ∧ EXTROWS ∧ EXTTRACE ∧ EXTPARK

end Statements

theorem hom_of {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s h : ℕ} (hP : IsPure K) (hCM : IsCM K) (hd : dim K = (s : ℤ) - 1)
    (hr : LCTRE.rchi K = -(-(h : ℤ) - 1) ^ s) : ROTHOM.HOM K s h := by
  have hf := ROTHOM.top_free _ _ (ROTHOM.no_faces _ _ hd)
  refine ⟨⟨hP, hCM, hd⟩, hr, ⟨hf.1, hf.2, ?_⟩, fun i hi => HXG1DAux.homology_ne_dim _ hCM i (by rw [hd]; exact hi)⟩
  have h1 := LeanExpC235.C235_top_betti _ _ hCM hd
  have h2 : LeanExpC235.redEuler K = -(-(h : ℤ) - 1) ^ s := by
    rw [← hr]
    unfold LeanExpC235.redEuler LCTRE.rchi
    rw [Finset.sum_neg_distrib]
  rw [h2] at h1
  have h3 : (((((s : ℤ) - 1).negOnePow : ℤˣ)) : ℤ) = -(-1) ^ s := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, Int.negOnePow_def, zpow_natCast]
    simp
  rw [h3] at h1
  have h4 : -(-1 : ℤ) ^ s * -(-(h : ℤ) - 1) ^ s = ((h : ℤ) + 1) ^ s := by
    rw [neg_mul_neg, ← mul_pow]; congr 1; ring
  rw [h4] at h1
  exact_mod_cast h1

theorem extrows_proof : EXTROWS := fun Q δ hδ k w => by
  obtain ⟨h1, h2, h3⟩ := TWN.cm_T hδ k w
  exact hom_of h1 h2 h3 (TWN.rchi_T hδ k w)

/-- the count for every extended rotation, with no exception: -/
theorem count_all (Q : CoxFactor) (k : ℕ) (w : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (s : ℕ)
    (hs : dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1) :
    LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s := by
  obtain ⟨⟨-, -, h1⟩, h2, -⟩ := extrows_proof Q δ hδ k w
  have h3 : mult Q δ k w = s := by rw [h1] at hs; omega
  rw [h2, h3]

theorem nonrealtwists_proof : NONREALTWISTS := fun Q δ hδ _ k _ w s hs => count_all Q k w δ hδ s hs

theorem exttrace_proof : EXTTRACE := by
  intro Q δ hδ k w
  have ha := TWN.autT hδ k w
  refine ⟨RT.perm_of ha, fun g hg => ⟨RT.induced_of ha hg, fun φ hφ => ?_⟩⟩
  rw [RT.trace_fixed Q g (fun s hs => (RT.map_iff ha hg s).mpr hs) φ hφ, TWN.count_T hδ (g := g) (k := k) (w := w) hg]
  rfl

theorem extpark_proof : EXTPARK := by
  intro Q δ hδ
  let _ : Fintype Q.G := Fintype.ofFinite _
  obtain ⟨φ, hφ⟩ := RT.exists_phi Q.cs hδ.1
  exact ⟨φ, hφ, fun m _ v w => C86.ncT Q.irr Q.chi hδ.1 hδ.2 hφ m v w⟩

end TWROT

theorem TWROT.unitProof_TWROT : TWROT.UNIT_TWROT :=
  ⟨TWROT.nonrealtwists_proof, TWROT.extrows_proof, TWROT.exttrace_proof, TWROT.extpark_proof⟩

end
