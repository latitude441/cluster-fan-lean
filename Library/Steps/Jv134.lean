/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Conj13
public import Library.Steps.Conj86full
public import Library.Steps.Hmc410

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The bigraded character of the diagonal coinvariant ring, and its value at `(q, t)` as the trace of `diag(q, t)`. -/

namespace JV134
open Finset MvPolynomial DC13
open scoped Classical

variable {N : ℕ}

/-- the bidegree of a variable: `X_i` has bidegree `(1, 0)`, `Y_i` has bidegree `(0, 1)` -/
def bw (N : ℕ) (p : Fin 2 × Fin N) : ℕ × ℕ := if p.1 = 0 then (1, 0) else (0, 1)

/-- the quotient map `A → A/I` as a linear map -/
noncomputable def mkL (N : ℕ) : Pol N →ₗ[ℂ] DC N := (Ideal.Quotient.mkₐ ℂ (coinvI N)).toLinearMap

/-- the part of `A/I` of bidegree `c = (a, b)`: the image of the polynomials of degree `a` in the `X_i` and `b` in the `Y_i` -/
noncomputable def Bi (N : ℕ) (c : ℕ × ℕ) : Submodule ℂ (DC N) := (weightedHomogeneousSubmodule ℂ (bw N) c).map (mkL N)

theorem pact_diag_X (q t : ℂ) (σ : Equiv.Perm (Fin N)) (p : Fin 2 × Fin N) :
    pact !![q, 0; 0, t] σ (X p) = (q ^ (bw N p).1 * t ^ (bw N p).2) • pact 1 σ (X p) := by
  obtain ⟨j, i⟩ := p
  rw [pact_X, pact_X]
  fin_cases j <;> simp [Fin.sum_univ_two, bw, Matrix.one_apply]

theorem pact_diag_mon (q t : ℂ) (σ : Equiv.Perm (Fin N)) (d : Fin 2 × Fin N →₀ ℕ) :
    pact !![q, 0; 0, t] σ (monomial d 1) =
      (q ^ (Finsupp.weight (bw N) d).1 * t ^ (Finsupp.weight (bw N) d).2) • pact 1 σ (monomial d 1) := by
  induction d using Finsupp.induction_linear with
  | zero =>
    have h : (monomial (0 : Fin 2 × Fin N →₀ ℕ) (1 : ℂ)) = 1 := rfl
    rw [h, map_one, map_one]; simp
  | add d e hd he =>
    have h : (monomial (d + e) (1 : ℂ)) = monomial d 1 * monomial e 1 := by rw [monomial_mul, one_mul]
    rw [h, map_mul, map_mul, hd, he, smul_mul_smul_comm, map_add, Prod.fst_add, Prod.snd_add, pow_add, pow_add]
    congr 1; ring
  | single p n =>
    have h : (monomial (Finsupp.single p n) (1 : ℂ)) = X p ^ n := by rw [X_pow_eq_monomial]
    rw [h, map_pow, map_pow, pact_diag_X, smul_pow, Finsupp.weight_single, Prod.smul_fst, Prod.smul_snd, mul_pow,
      ← pow_mul, ← pow_mul, smul_eq_mul, smul_eq_mul, mul_comm n, mul_comm n]

/-- on polynomials of bidegree `(a, b)` the matrix `diag(q, t)` acts by the factor `q^a t^b` -/
theorem pact_diag (q t : ℂ) (σ : Equiv.Perm (Fin N)) {c : ℕ × ℕ} {f : Pol N} (hf : IsWeightedHomogeneous (bw N) f c) :
    pact !![q, 0; 0, t] σ f = (q ^ c.1 * t ^ c.2) • pact 1 σ f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : Finsupp.weight (bw N) d = c := hf (mem_support_iff.mp hd)
  have h2 : (monomial d (f.coeff d)) = (f.coeff d) • (monomial d (1 : ℂ)) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h2, map_smul, map_smul, pact_diag_mon, h1, smul_comm]

theorem dact_diag (q t : ℂ) (σ : Equiv.Perm (Fin N)) {c : ℕ × ℕ} {a : DC N} (ha : a ∈ Bi N c) :
    dact !![q, 0; 0, t] σ a = (q ^ c.1 * t ^ c.2) • dact 1 σ a := by
  obtain ⟨f, hf, rfl⟩ := ha
  have h := congrArg (mkL N) (pact_diag q t σ hf)
  rw [map_smul] at h
  exact h

/-- a permutation keeps the bidegree -/
theorem pact_wh (σ : Equiv.Perm (Fin N)) {c : ℕ × ℕ} {f : Pol N} (hf : IsWeightedHomogeneous (bw N) f c) :
    IsWeightedHomogeneous (bw N) (pact 1 σ f) c := by
  have hX : ∀ p : Fin 2 × Fin N, pact 1 σ (X p) = X (p.1, σ p.2) := by
    rintro ⟨j, i⟩; rw [pact_X]; fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply]
  have e : pact (1 : Matrix (Fin 2) (Fin 2) ℂ) σ = rename (fun p : Fin 2 × Fin N => (p.1, σ p.2)) :=
    MvPolynomial.algHom_ext fun p => by rw [hX, rename_X]
  rw [e, f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  have h1 : Finsupp.weight (bw N) d = c := hf (mem_support_iff.mp hd)
  rw [← h1]
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : Fin 2 × Fin N) (c : ℕ) => c • bw N i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem dact_mapsTo (σ : Equiv.Perm (Fin N)) (c : ℕ × ℕ) : Set.MapsTo (dact 1 σ) (Bi N c) (Bi N c) := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨pact 1 σ f, pact_wh σ hf, rfl⟩

theorem dact_diag_mapsTo (q t : ℂ) (σ : Equiv.Perm (Fin N)) (c : ℕ × ℕ) :
    Set.MapsTo (dact !![q, 0; 0, t] σ) (Bi N c) (Bi N c) := by
  intro a ha
  rw [dact_diag q t σ ha]
  exact (Bi N c).smul_mem _ (dact_mapsTo σ c ha)

/-- the parts are independent: they lie in different eigenspaces of `diag(2, 3)` -/
theorem Bi_indep (N : ℕ) : iSupIndep (Bi N) := by
  have hinj : Function.Injective fun c : ℕ × ℕ => ((2 : ℂ) ^ c.1 * 3 ^ c.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 : (2 : ℂ) ^ a * 3 ^ b = 2 ^ a' * 3 ^ b' := h
    have h1 : (2 : ℕ) ^ a * 3 ^ b = 2 ^ a' * 3 ^ b' := by exact_mod_cast h0
    have h2 := congrArg (padicValNat 2) h1
    have h3 := congrArg (padicValNat 3) h1
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have n23 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    have n32 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity)] at h2 h3
    simp only [padicValNat.pow, padicValNat.self (Nat.one_lt_ofNat), n23, n32, mul_one, mul_zero, add_zero, zero_add] at h2 h3
    rw [h2, h3]
  refine ((Module.End.eigenspaces_iSupIndep (dact (N := N) !![2, 0; 0, 3] 1)).comp hinj).mono fun c a ha => ?_
  rw [Function.comp_apply, Module.End.mem_eigenspace_iff, dact_diag 2 3 1 ha, dact_one]
  rfl

theorem Bi_top (N : ℕ) : ⨆ c, Bi N c = ⊤ := by
  have h : ∀ d r, mkL N (monomial d r) ∈ ⨆ c, Bi N c := fun d r =>
    Submodule.mem_iSup_of_mem (Finsupp.weight (bw N) d) ⟨_, isWeightedHomogeneous_monomial _ _ _ rfl, rfl⟩
  rw [eq_top_iff]
  rintro a -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  change mkL N f ∈ _
  rw [f.as_sum, map_sum]
  exact Submodule.sum_mem _ fun d _ => h d _

theorem Bi_internal (N : ℕ) : DirectSum.IsInternal (Bi N) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Bi_indep N) (Bi_top N)

instance DCfin (N : ℕ) : Module.Finite ℂ (DC N) := HM410.DC_finite N

theorem Bi_fin (N : ℕ) : {c | Bi N c ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep (Bi_indep N)

/-- the trace of `σ` on the part of bidegree `c` -/
noncomputable def bitr (σ : Equiv.Perm (Fin N)) (c : ℕ × ℕ) : ℂ := LinearMap.trace ℂ (Bi N c) ((dact 1 σ).restrict (dact_mapsTo σ c))

theorem bitr_zero (σ : Equiv.Perm (Fin N)) {c : ℕ × ℕ} (h : Bi N c = ⊥) : bitr σ c = 0 := by
  have : Subsingleton (Bi N c) := by rw [h]; infer_instance
  unfold bitr
  rw [Subsingleton.elim ((dact 1 σ).restrict (dact_mapsTo σ c)) 0, map_zero]

/-- the exponent of `q^a t^b`; the variable `0` is `q`, the variable `1` is `t` -/
noncomputable def ex2 (c : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 c.1 + Finsupp.single 1 c.2

/-- **The bigraded character `Δ(σ) = ∑ q^a t^b tr(σ | (A/I)_(a,b))`**, a polynomial in `q` (variable 0) and `t` (variable 1). -/
noncomputable def BiCh (σ : Equiv.Perm (Fin N)) : MvPolynomial (Fin 2) ℂ := ∑ c ∈ (Bi_fin N).toFinset, monomial (ex2 c) (bitr σ c)

theorem ex2_inj : Function.Injective ex2 := by
  intro c c' h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp [ex2] at h0 h1
  exact Prod.ext h0 h1

/-- the coefficient of `q^a t^b` in `Δ(σ)` is the trace of `σ` on the part of bidegree `(a, b)`, for all `a`, `b` -/
theorem BiCh_coeff (σ : Equiv.Perm (Fin N)) (c : ℕ × ℕ) : (BiCh σ).coeff (ex2 c) = bitr σ c := by
  unfold BiCh
  simp only [coeff_sum, coeff_monomial, ex2_inj.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (bitr_zero σ (by simpa using h)).symm

/-- **the value of the bigraded character at `(q, t)` is the trace of `(diag(q, t), σ)` on `A/I`** -/
theorem BiCh_eval (σ : Equiv.Perm (Fin N)) (q t : ℂ) : eval ![q, t] (BiCh σ) = Dl !![q, 0; 0, t] σ := by
  unfold Dl
  rw [LinearMap.trace_eq_sum_trace_restrict' (Bi_internal N) (Bi_fin N) (dact_diag_mapsTo q t σ)]
  unfold BiCh
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (dact !![q, 0; 0, t] σ).restrict (dact_diag_mapsTo q t σ c) =
      (q ^ c.1 * t ^ c.2) • (dact 1 σ).restrict (dact_mapsTo σ c) :=
    LinearMap.ext fun a => Subtype.ext (dact_diag q t σ a.2)
  rw [e, map_smul, eval_monomial, smul_eq_mul, mul_comm]
  congr 1
  unfold ex2
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i n => (![q, t] : Fin 2 → ℂ) i ^ n) (pow_zero _),
    Finsupp.prod_single_index (h := fun i n => (![q, t] : Fin 2 → ℂ) i ^ n) (pow_zero _)]
  simp

end JV134

namespace JV134
open Finset F16 F18 P4TR DC13
open scoped Classical

/-! ### Maps from the dihedral group -/

section Lift
variable {G : Type*} [Monoid G] {m : ℕ} [NeZero m] (R S : G)

/-- `r i ↦ R^i`, `sr i ↦ S R^i` -/
def dfun : DihedralGroup m → G
  | .r i => R ^ i.val
  | .sr i => S * R ^ i.val

variable {R S} (hR : R ^ m = 1) (hS : S * S = 1) (hRS : R * S * R = S)
include hR in
theorem pow_val_add (a b : ZMod m) : R ^ (a + b).val = R ^ a.val * R ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hR, pow_add]

include hRS in
theorem pow_conj (k : ℕ) : R ^ k * S * R ^ k = S := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc R ^ (k + 1) * S * R ^ (k + 1) = (R ^ k * R) * S * (R * R ^ k) :=
          congrArg₂ (fun a b => a * S * b) (pow_succ R k) (pow_succ' R k)
      _ = R ^ k * (R * S * R) * R ^ k := by simp only [mul_assoc]
      _ = S := by rw [hRS, ih]

/-- the homomorphism of the dihedral group of order `2m` given by `R^m = S^2 = 1`, `R S R = S` -/
def dlift : DihedralGroup m →* G where
  toFun := dfun R S
  map_one' := by
    change R ^ (0 : ZMod m).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' := by
    have key : ∀ i j : ZMod m, R ^ i.val * (S * R ^ j.val) = S * R ^ (j - i).val := by
      intro i j
      have h : R ^ j.val = R ^ i.val * R ^ (j - i).val := by rw [← pow_val_add hR]; congr 2; ring
      rw [h, ← mul_assoc, ← mul_assoc, pow_conj hRS]
    rintro (i | i) (j | j)
    · exact pow_val_add hR i j
    · exact (key i j).symm
    · change S * R ^ (i + j).val = S * R ^ i.val * R ^ j.val
      rw [pow_val_add hR, mul_assoc]
    · change R ^ (j - i).val = S * R ^ i.val * (S * R ^ j.val)
      rw [mul_assoc, key, ← mul_assoc, hS, one_mul]

theorem dlift_r (i : ZMod m) : dlift hR hS hRS (.r i) = R ^ i.val := rfl
theorem dlift_sr (i : ZMod m) : dlift hR hS hRS (.sr i) = S * R ^ i.val := rfl
end Lift

/-! ### The representation `ρ₁` in the coordinates `X, Y`, and over the reals -/

theorem Rm_pow (N k : ℕ) : Rm N 1 ^ k = Rm N k := by
  induction k with
  | zero => rw [pow_zero, Rm_zero]
  | succ k ih =>
    rw [pow_succ, ih]
    unfold Rm
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ, mul_comm]

/-- `ρ₁` in the coordinates of the source, equations (2), (3): `R(X_i) = z X_i`, `R(Y_i) = z⁻¹ Y_i`, `S` exchanges `X_i` and `Y_i`,
`z = exp(2 π i / (N + 2))` -/
noncomputable def rho1 (N : ℕ) : DihedralGroup (N + 2) →* Matrix (Fin 2) (Fin 2) ℂ :=
  dlift (R := Rm N 1) (S := Sm)
    (by rw [Rm_pow]; unfold Rm; rw [zN_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by unfold Sm; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      have hz := zN_ne N 1
      unfold Rm Sm
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] at hz ⊢ <;> field_simp)

/-- the rotation of the plane by the angle `θ` -/
noncomputable def Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem Rot_pow (θ : ℝ) (k : ℕ) : Rot θ ^ k = Rot (k * θ) := by
  induction k with
  | zero => unfold Rot; ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    have h : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
    rw [h]
    unfold Rot
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- **the defining representation `Dih_(N+2) → O(R²)`**: `R` is the rotation by `2π/(N + 2)`, `S` is the reflection `(x, y) ↦ (x, -y)` -/
noncomputable def rhoR (N : ℕ) : DihedralGroup (N + 2) →* Matrix (Fin 2) (Fin 2) ℝ :=
  dlift (R := Rot (2 * Real.pi / (N + 2))) (S := !![1, 0; 0, -1])
    (by
      rw [Rot_pow]
      have h : ((N + 2 : ℕ) : ℝ) * (2 * Real.pi / (N + 2)) = 2 * Real.pi := by
        push_cast; field_simp
      rw [h]; unfold Rot; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      have h := Real.sin_sq_add_cos_sq (2 * Real.pi / (N + 2))
      unfold Rot
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h])

theorem zN_trig (N k : ℕ) : zN N ^ k = Complex.cos ((k * (2 * Real.pi / (N + 2)) : ℝ)) + Complex.sin ((k * (2 * Real.pi / (N + 2)) : ℝ)) * Complex.I := by
  unfold zN
  rw [← Complex.exp_nat_mul, ← Complex.exp_mul_I]
  congr 1; push_cast; ring

theorem zN_inv (N k : ℕ) : (zN N ^ k)⁻¹ = Complex.cos ((k * (2 * Real.pi / (N + 2)) : ℝ)) - Complex.sin ((k * (2 * Real.pi / (N + 2)) : ℝ)) * Complex.I := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [zN_trig]
  have h := Complex.sin_sq_add_cos_sq ((k * (2 * Real.pi / (N + 2)) : ℝ) : ℂ)
  linear_combination h - (Complex.sin ((k * (2 * Real.pi / (N + 2)) : ℝ) : ℂ)) ^ 2 * Complex.I_sq

/-- the two forms of `ρ₁` have the same characteristic polynomial, so the same eigenvalues -/
theorem charpoly_eq (N : ℕ) (g : DihedralGroup (N + 2)) :
    ((rhoR N g).map Complex.ofRealHom).charpoly = (rho1 N g).charpoly := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
  rcases g with i | i
  · have e1 : rhoR N (.r i) = Rot (i.val * (2 * Real.pi / (N + 2))) := Rot_pow _ _
    have e2 : rho1 N (.r i) = Rm N i.val := Rm_pow _ _
    have h1 := zN_trig N i.val
    have h2 := zN_inv N i.val
    have h3 := Complex.sin_sq_add_cos_sq ((i.val * (2 * Real.pi / (N + 2)) : ℝ) : ℂ)
    have hz : zN N ^ i.val * (zN N ^ i.val)⁻¹ = 1 := mul_inv_cancel₀ (zN_ne N _)
    rw [e1, e2]
    refine congrArg₂ (fun a b => Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b) ?_ ?_
    · rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp only [Rot, Rm, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h2, h1]; simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_cos]; ring
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Rot, Rm, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hz]; simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg]
      linear_combination h3
  · have e1 : rhoR N (.sr i) = !![1, 0; 0, -1] * Rot (i.val * (2 * Real.pi / (N + 2))) :=
      congrArg (fun M => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * M) (Rot_pow _ _)
    have e2 : rho1 N (.sr i) = Sm * Rm N i.val := congrArg (fun M => Sm * M) (Rm_pow _ _)
    have h3 := Complex.sin_sq_add_cos_sq ((i.val * (2 * Real.pi / (N + 2)) : ℝ) : ℂ)
    have hz : zN N ^ i.val * (zN N ^ i.val)⁻¹ = 1 := mul_inv_cancel₀ (zN_ne N _)
    rw [e1, e2]
    refine congrArg₂ (fun a b => Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b) ?_ ?_
    · rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [Rot, Rm, Sm, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Rot, Rm, Sm, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofRealHom_eq_coe]
      push_cast at h3 ⊢
      linear_combination (-1 : ℂ) * h3 + hz

/-- the trace on `A/I` at `g` is the bigraded character at the two eigenvalues of `ρ₁(g)`, in either order -/
theorem Dl_eig (N : ℕ) (g : DihedralGroup (N + 2)) (σ : Equiv.Perm (Fin N)) (l1 l2 : ℂ)
    (h : ((rhoR N g).map Complex.ofRealHom).charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2)) :
    Dl (rho1 N g) σ = MvPolynomial.eval ![l1, l2] (BiCh σ) := by
  rw [BiCh_eval]
  rw [charpoly_eq] at h
  have hsw : ∀ a b : ℂ, Dl !![a, 0; 0, b] σ = Dl !![b, 0; 0, a] σ := by
    intro a b
    have e : (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) = Sm * !![b, 0; 0, a] * Sm := by
      unfold Sm; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    exact Dl_conj _ _ _ (by unfold Sm; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) σ
  -- a diagonal value with the same characteristic polynomial
  have hd : ∀ a b : ℂ, Dl (rho1 N g) σ = Dl !![a, 0; 0, b] σ → a + b = (rho1 N g).trace → a * b = (rho1 N g).det →
      Dl (rho1 N g) σ = Dl !![l1, 0; 0, l2] σ := by
    intro a b h0 ht hdet
    rw [Matrix.charpoly_fin_two] at h
    have h1 := congrArg (Polynomial.eval a) h
    have h2 := congrArg (Polynomial.eval 0) h
    have h3 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1 h2 h3
    rw [← ht, ← hdet] at h1 h2 h3
    have h4 : (a - l1) * (a - l2) = 0 := by rw [← h1]; ring
    have h5 : a + b = l1 + l2 := by linear_combination h2 - h3
    rcases mul_eq_zero.mp h4 with h6 | h6
    · have ha : a = l1 := sub_eq_zero.mp h6
      have hb : b = l2 := by linear_combination h5 - ha
      rw [h0, ha, hb]
    · have ha : a = l2 := sub_eq_zero.mp h6
      have hb : b = l1 := by linear_combination h5 - ha
      rw [h0, ha, hb, hsw]
  rcases g with i | i
  · have e2 : rho1 N (.r i) = Rm N i.val := Rm_pow _ _
    refine hd (zN N ^ i.val) (zN N ^ i.val)⁻¹ (by rw [e2]; rfl) ?_ ?_
    · rw [e2, Matrix.trace_fin_two]; rfl
    · rw [e2, Matrix.det_fin_two]; simp [Rm]
  · have e2 : rho1 N (.sr i) = Sm * Rm N i.val := congrArg (fun M => Sm * M) (Rm_pow _ _)
    refine hd 1 (-1) (by rw [e2]; exact Dl_refl _ _) ?_ ?_
    · rw [e2, Matrix.trace_fin_two]; simp [Rm, Sm, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [e2, Matrix.det_fin_two]; simp [Rm, Sm, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ (zN_ne N _)]

/-! ### The action on the cluster parking complex and the sign character -/

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Action
variable {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (χ : Bicolouring cs)

/-- the vertex permutation `R` of the cluster parking complex -/
noncomputable def pR : Equiv.Perm (LTJ.Vt (QA hn cs χ)) := (RT.perm_of (F52.Shared.rx_isSimpAut (QA hn cs χ))).choose
theorem pR_val (v : LTJ.Vt (QA hn cs χ)) : (pR hn cs χ v).1 = Rx χ v.1 := (RT.perm_of (F52.Shared.rx_isSimpAut (QA hn cs χ))).choose_spec v
/-- the vertex permutation `S` -/
noncomputable def pS : Equiv.Perm (LTJ.Vt (QA hn cs χ)) := (RT.perm_of (F52.Shared.fx_isSimpAut (QA hn cs χ) Refl.S)).choose
theorem pS_val (v : LTJ.Vt (QA hn cs χ)) : (pS hn cs χ v).1 = Sx χ v.1 := (RT.perm_of (F52.Shared.fx_isSimpAut (QA hn cs χ) Refl.S)).choose_spec v
/-- the vertex permutation of `w` -/
noncomputable def pW (w : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (LTJ.Vt (QA hn cs χ)) :=
  (RT.perm_of (F52.Shared.act_isSimpAut (QA hn cs χ) w)).choose
theorem pW_val (w : Equiv.Perm (Fin (n + 1))) (v : LTJ.Vt (QA hn cs χ)) : (pW hn cs χ w v).1 = act cs w v.1 :=
  (RT.perm_of (F52.Shared.act_isSimpAut (QA hn cs χ) w)).choose_spec v

theorem pR_pow (k : ℕ) (v : LTJ.Vt (QA hn cs χ)) : ((pR hn cs χ ^ k) v).1 = (Rx χ)^[k] v.1 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, pR_val]; rfl

/-- the action of the dihedral group of order `2(N + 2)`, `N = n + 1`, on the vertices -/
noncomputable def dihA : DihedralGroup (n + 1 + 2) →* Equiv.Perm (LTJ.Vt (QA hn cs χ)) :=
  dlift (R := pR hn cs χ) (S := pS hn cs χ)
    (by
      ext1 v; apply Subtype.ext
      rw [pR_pow, Equiv.Perm.one_apply]
      have h := F52.Shared.rx_period (QA hn cs χ) v.2
      rw [show (QA hn cs χ).chi.order = n + 1 from RT.order_sym hn cs χ] at h
      exact h)
    (by
      ext1 v; apply Subtype.ext
      rw [Equiv.Perm.mul_apply, pS_val, pS_val]
      exact F52.Shared.sx_sx (QA hn cs χ) v.2)
    (by
      ext1 v; apply Subtype.ext
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pR_val, pS_val, pR_val, pS_val]
      exact F52.Shared.rx_sx_rx (QA hn cs χ) v.2)

/-- the action of `S_N` on the vertices -/
noncomputable def symA : Equiv.Perm (Fin (n + 1)) →* Equiv.Perm (LTJ.Vt (QA hn cs χ)) where
  toFun := pW hn cs χ
  map_one' := by
    ext1 v; apply Subtype.ext
    rw [pW_val]; exact F52.Shared.act_one cs v.1
  map_mul' a b := by
    ext1 v; apply Subtype.ext
    rw [Equiv.Perm.mul_apply, pW_val, pW_val, pW_val]
    exact F52.Shared.act_mul cs a b v.1

theorem dihA_val (ε : Bool) (k : ZMod (n + 1 + 2)) (w : Equiv.Perm (Fin (n + 1))) (v : LTJ.Vt (QA hn cs χ)) :
    ((dihA hn cs χ (if ε then .sr k else .r k) * symA hn cs χ w) v).1 = RT.Dih χ ε k.val w v.1 := by
  rw [Equiv.Perm.mul_apply]
  cases ε
  · exact (pR_pow hn cs χ _ _).trans (congrArg _ (pW_val hn cs χ w v))
  · change ((pS hn cs χ * pR hn cs χ ^ k.val) (pW hn cs χ w v)).1 = _
    rw [Equiv.Perm.mul_apply, pS_val, pR_pow, pW_val]
    rfl

theorem act_comm (g : DihedralGroup (n + 1 + 2)) (w : Equiv.Perm (Fin (n + 1))) : Commute (dihA hn cs χ g) (symA hn cs χ w) := by
  have hR : Commute (pR hn cs χ) (symA hn cs χ w) := by
    refine Equiv.ext fun v => Subtype.ext ?_
    change (pR hn cs χ (pW hn cs χ w v)).1 = (pW hn cs χ w (pR hn cs χ v)).1
    rw [pR_val, pW_val, pW_val, pR_val]
    exact F52.Shared.rx_act (QA hn cs χ) w v.2
  have hS : Commute (pS hn cs χ) (symA hn cs χ w) := by
    refine Equiv.ext fun v => Subtype.ext ?_
    change (pS hn cs χ (pW hn cs χ w v)).1 = (pW hn cs χ w (pS hn cs χ v)).1
    rw [pS_val, pW_val, pW_val, pS_val]
    exact F52.Shared.sx_act (QA hn cs χ) w v.2
  rcases g with i | i
  · exact hR.pow_left _
  · exact hS.mul_left (hR.pow_left _)

/-- **the action of `Dih_(N+2) × S_N` on the cluster parking complex** -/
noncomputable def cpfA : DihedralGroup (n + 1 + 2) × Equiv.Perm (Fin (n + 1)) →* Equiv.Perm (LTJ.Vt (QA hn cs χ)) :=
  (dihA hn cs χ).noncommCoprod (symA hn cs χ) (act_comm hn cs χ)

/-- **the sign character `Σ` of `Dih_(N+2)`** (Definition 8.1 of the source): `Σ(S) = (-1)^(number of black nodes)`, `Σ(R) = (-1)^n` -/
noncomputable def Sig : DihedralGroup (n + 1 + 2) →* ℚ :=
  dlift (R := (-1) ^ n) (S := (-1) ^ (univ.filter fun i => χ.colour i = true).card)
    (by
      rw [← pow_mul]
      refine Even.neg_one_pow ?_
      rcases Nat.even_or_odd n with h | h
      · exact h.mul_right _
      · exact (by rcases h with ⟨k, hk⟩; exact ⟨k + 2, by omega⟩ : Even (n + 1 + 2)).mul_left _)
    (by rw [← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩)
    (by rw [mul_right_comm, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul])

theorem sg_nat (m : ℕ) : LTJ.sg (m : ℤ) = (-1) ^ m := by unfold LTJ.sg; rw [zpow_natCast]; push_cast; rfl

theorem card_filter_iff {β : Type*} (f1 f2 : Fintype β) (p q : β → Prop) (d1 : DecidablePred p) (d2 : DecidablePred q) (h : ∀ i, p i ↔ q i) :
    (@Finset.filter β p d1 (@Finset.univ β f1)).card = (@Finset.filter β q d2 (@Finset.univ β f2)).card := by
  refine congrArg Finset.card ?_
  ext i
  simp [h i]

theorem nJ'_S : LTJ.nJ' (QA hn cs χ) Refl.S = (univ.filter fun i => χ.colour i = true).card :=
  card_filter_iff (β := Fin n) _ _ _ _ _ _ fun i => (show ¬ (χ.colour i = false) ↔ χ.colour i = true by rw [Bool.not_eq_false])

theorem Sig_val (ε : Bool) (k : ZMod (n + 1 + 2)) : Sig cs χ (if ε then .sr k else .r k) = RT.DihS (QA hn cs χ) ε k.val := by
  have hc : Fintype.card (QA hn cs χ).B = n := Fintype.card_fin n
  unfold RT.DihS
  rw [sg_nat, nJ'_S, hc, mul_comm k.val, pow_mul]
  cases ε
  · exact (one_mul _).symm
  · rfl

/-- `Σ(S R) = (-1)^(number of white nodes)`: the second value of Definition 8.1 -/
theorem Sig_SR : Sig cs χ (.sr 1) = (-1) ^ (univ.filter fun i => χ.colour i = false).card := by
  have h : (univ.filter fun i => χ.colour i = true).card + (univ.filter fun i => χ.colour i = false).card = n := by
    have := RT.card_split (fun i => χ.colour i = true) (fun i => χ.colour i = false) (fun i => (Bool.not_eq_true _).symm.to_iff)
    rwa [Fintype.card_fin] at this
  have h1 : (1 : ZMod (n + 1 + 2)).val = 1 := ZMod.val_one'' (by omega)
  change (-1 : ℚ) ^ _ * ((-1) ^ n) ^ (1 : ZMod (n + 1 + 2)).val = _
  rw [h1, pow_one]
  generalize (univ.filter fun i => χ.colour i = true).card = a at h ⊢
  generalize (univ.filter fun i => χ.colour i = false).card = b at h ⊢
  have h2 : (-1 : ℚ) ^ n = (-1) ^ a * (-1) ^ b := by rw [← pow_add, h]
  rw [h2, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

theorem Sig_S : Sig cs χ (.sr 0) = (-1) ^ (univ.filter fun i => χ.colour i = true).card := by
  change (-1 : ℚ) ^ _ * ((-1) ^ n) ^ (0 : ZMod (n + 1 + 2)).val = _
  rw [ZMod.val_zero, pow_zero, mul_one]

end Action

/-- `Λ Σ = Δ` as functions on `Dih_(N+2) × S_N`. -/
theorem jv13 {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (h1 : HaimanOne (n + 1)) (h2 : HaimanInv (n + 1)) (F : DihedralGroup (n + 1 + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
    (∃ φ, LTJ.Induced (QA hn cs χ) (cpfA hn cs χ (F, σ)) φ) ∧
    ∀ φ, LTJ.Induced (QA hn cs χ) (cpfA hn cs χ (F, σ)) φ →
      ((LinearMap.trace ℚ _ (φ n) * Sig cs χ F : ℚ) : ℂ) = Dl (rho1 (n + 1) F) σ := by
  have hNC : RT.NC cs χ (RT.eigD cs) := C86.nc (QA hn cs χ).irr χ
  have key : ∀ (ε : Bool) (k : ZMod (n + 1 + 2)), F = (if ε then .sr k else .r k) →
      (∃ φ, LTJ.Induced (QA hn cs χ) (cpfA hn cs χ (F, σ)) φ) ∧
      ∀ φ, LTJ.Induced (QA hn cs χ) (cpfA hn cs χ (F, σ)) φ →
        ((LinearMap.trace ℚ _ (φ n) * Sig cs χ F : ℚ) : ℂ) = Dl (rho1 (n + 1) F) σ := by
    rintro ε k rfl
    have h := (RT.conj13_final hn cs hcs χ h1 h2 hNC ε k.val σ).2 (cpfA hn cs χ (_, σ)) (dihA_val hn cs χ ε k σ)
    refine ⟨h.1, fun φ hφ => ?_⟩
    have h3 := h.2 φ hφ
    have hc : Fintype.card (QA hn cs χ).B = n := Fintype.card_fin n
    rw [hc, ← Sig_val hn cs χ ε k] at h3
    rw [h3]
    refine congrArg (fun M => Dl M σ) ?_
    cases ε
    · exact (Rm_pow _ _).symm
    · exact congrArg (Sm * ·) (Rm_pow _ _).symm
  rcases F with i | i
  · exact key false i rfl
  · exact key true i rfl

/-- `(Λ Σ)(F, σ)` is the
bigraded character `Δ(σ)` at `q = λ₁`, `t = λ₂`, where `λ₁, λ₂` are the eigenvalues of `ρ₁(F) ∈ O(R²)`. -/
theorem jv14 {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (h1 : HaimanOne (n + 1)) (h2 : HaimanInv (n + 1)) (F : DihedralGroup (n + 1 + 2)) (σ : Equiv.Perm (Fin (n + 1))) (l1 l2 : ℂ)
    (hl : ((rhoR (n + 1) F).map Complex.ofRealHom).charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2)) :
    (∃ φ, LTJ.Induced (QA hn cs χ) (cpfA hn cs χ (F, σ)) φ) ∧
    ∀ φ, LTJ.Induced (QA hn cs χ) (cpfA hn cs χ (F, σ)) φ →
      ((LinearMap.trace ℚ _ (φ n) * Sig cs χ F : ℚ) : ℂ) = MvPolynomial.eval ![l1, l2] (BiCh σ) := by
  have h := jv13 hn cs hcs χ h1 h2 F σ
  exact ⟨h.1, fun φ hφ => (h.2 φ hφ).trans (Dl_eig _ F σ l1 l2 hl)⟩

end JV134
