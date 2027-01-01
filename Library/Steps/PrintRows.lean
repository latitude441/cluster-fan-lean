/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The matrix part of the printed proof of the sign law with a phase

Source: "Cluster parking functions and the doubled cluster fan", proof of Theorems 4.10 and 4.11, the parts "Two row vectors",
"The case q ≥ 0" and "Let q < 0".

Setting (`Data`): `X` is a finite set, `p x` are vectors that span the space `V`, `Up` and `Dn` are endomorphisms of `V`, `U` and `D` are matrices with
entries `≥ 0` and `Up (p x) = ∑ U z x p z`, `Dn (p x) = ∑ D z x p z`; `k : X → ℕ` with `k ≤ h - 1`; `U` lowers `k`, `D` raises `k`; the weights
`ρ > 0` satisfy the two linear identities that come from the forms `Λ₁` and `Λ₂`.
-/

namespace PRINTROWS

open Finset Real

/-- The data of the printed proof after the paragraph "Matrices for Up and Dn". -/
structure Data (X V : Type) [Fintype X] [AddCommGroup V] [Module ℝ V] (h : ℕ) (Up Dn : Module.End ℝ V) where
  /-- the vectors of the index set -/
  p : X → V
  span : Submodule.span ℝ (Set.range p) = ⊤
  /-- the matrix of `Up` -/
  U : X → X → ℝ
  /-- the matrix of `Dn` -/
  D : X → X → ℝ
  U_nn : ∀ z x, 0 ≤ U z x
  D_nn : ∀ z x, 0 ≤ D z x
  U_eq : ∀ x, Up (p x) = ∑ z, U z x • p z
  D_eq : ∀ x, Dn (p x) = ∑ z, D z x • p z
  /-- the height -/
  k : X → ℕ
  k_lt : ∀ x, k x < h
  U_k : ∀ z x, U z x ≠ 0 → k z + 1 ≤ k x
  D_k : ∀ z x, D z x ≠ 0 → k x + 1 ≤ k z
  /-- the Perron weights -/
  wt : X → ℝ
  wt_pos : ∀ x, 0 < wt x
  /-- the form `Λ₁` -/
  U_wt : ∀ x, ∑ z, U z x * (wt z * sin ((k z + 1 : ℝ) * (π / h))) = wt x * sin ((k x : ℝ) * (π / h))
  /-- the form `Λ₂` -/
  D_wt : ∀ x, ∑ z, D z x * (wt z * sin ((k z : ℝ) * (π / h))) = wt x * sin ((k x + 1 : ℝ) * (π / h))

/-- `θ cot θ` decreases: in the form `sin (a) sin (b t) ≤ ...`. The ratio `sin (u η) / sin (u π / h)` is increasing for `0 < u < h`. -/
theorem ratio_mono {η β u v : ℝ} (hη : 0 < η) (hηβ : η < β) (hu : 0 < u) (huv : u ≤ v) (hv : v * β < π) :
    sin (u * η) * sin (v * β) ≤ sin (v * η) * sin (u * β) := by
  -- g(t) = sin (tη) sin (vβ) - sin(vη) sin (tβ); use concavity-free argument through the derivative of the quotient
  have hβ : 0 < β := hη.trans hηβ
  have key : ∀ t : ℝ, 0 < t → t * β < π → 0 ≤ η * cos (t * η) * sin (t * β) - β * sin (t * η) * cos (t * β) := by
    intro t ht htβ
    let F : ℝ → ℝ := fun x => η * cos (x * η) * sin (x * β) - β * sin (x * η) * cos (x * β)
    have hF : ∀ x, HasDerivAt F ((β ^ 2 - η ^ 2) * (sin (x * η) * sin (x * β))) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x * η) η x := by simpa using (hasDerivAt_id x).mul_const η
      have h2 : HasDerivAt (fun x : ℝ => x * β) β x := by simpa using (hasDerivAt_id x).mul_const β
      have h3 := ((h1.cos.const_mul η).mul h2.sin).sub ((h1.sin.const_mul β).mul h2.cos)
      refine h3.congr_deriv ?_
      ring
    have hmono : MonotoneOn F (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => (hF x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hF x).deriv]
      have hx1 : 0 < x * η := mul_pos hx.1 hη
      have hx2 : x * β < π := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx.2.le hβ.le) htβ
      have hx3 : x * η < π := lt_of_lt_of_le (mul_lt_mul_of_pos_left hηβ hx.1) hx2.le
      have hx4 : 0 < x * β := mul_pos hx.1 hβ
      have := mul_pos (sin_pos_of_pos_of_lt_pi hx1 hx3) (sin_pos_of_pos_of_lt_pi hx4 hx2)
      have h5 : 0 ≤ β ^ 2 - η ^ 2 := by nlinarith
      exact mul_nonneg h5 this.le
    have := hmono (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
    simpa [F] using this
  -- the quotient
  let Q : ℝ → ℝ := fun t => sin (t * η) / sin (t * β)
  have hQ : MonotoneOn Q (Set.Icc u v) := by
    have hs : ∀ t ∈ Set.Icc u v, 0 < sin (t * β) := fun t ht =>
      sin_pos_of_pos_of_lt_pi (mul_pos (hu.trans_le ht.1) hβ) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 hβ.le) hv)
    have hd : ∀ t ∈ Set.Icc u v, HasDerivAt Q ((cos (t * η) * η * sin (t * β) - sin (t * η) * (cos (t * β) * β)) / sin (t * β) ^ 2) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => x * η) η t := by simpa using (hasDerivAt_id t).mul_const η
      have h2 : HasDerivAt (fun x : ℝ => x * β) β t := by simpa using (hasDerivAt_id t).mul_const β
      exact h1.sin.div h2.sin (hs t ht).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have := key x (hu.trans_le hx'.1) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx'.2 hβ.le) hv)
    linarith
  have h1 := hQ (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
  have su : 0 < sin (u * β) := sin_pos_of_pos_of_lt_pi (mul_pos hu hβ) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right huv hβ.le) hv)
  have sv : 0 < sin (v * β) := sin_pos_of_pos_of_lt_pi (mul_pos (hu.trans_le huv) hβ) hv
  exact (div_le_div_iff₀ su sv).mp h1

section
variable {X V : Type} [Fintype X] [AddCommGroup V] [Module ℝ V] {h : ℕ} {Up Dn : Module.End ℝ V} (S : Data X V h Up Dn)

/-- `(w U)(x)` for a row vector `w` and a matrix `U` -/
def row (U : X → X → ℝ) (w : X → ℝ) (x : X) : ℝ := ∑ z, w z * U z x

theorem row_mono {U : X → X → ℝ} (hU : ∀ z x, 0 ≤ U z x) {w w' : X → ℝ} (hw : ∀ x, w x ≤ w' x) (x : X) : row U w x ≤ row U w' x :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hw z) (hU z x)

variable {η q : ℝ}

/-- `φ₁` -/
noncomputable def f1 (η : ℝ) (j : ℕ) : ℝ := sin (j * η)

/-- `φ₂` -/
noncomputable def f2 (η q : ℝ) (j : ℕ) : ℝ := sin (j * η) + q * sin (((j : ℝ) - 1) * η)

/-- `w_ν` -/
noncomputable def w1 (η : ℝ) (x : X) : ℝ := S.wt x * f1 η (S.k x + 1)

/-- `w_ν` -/
noncomputable def w2 (η q : ℝ) (x : X) : ℝ := S.wt x * f2 η q (S.k x + 1)

include S in
theorem h_pos (x : X) : 0 < h := lt_of_le_of_lt (Nat.zero_le _) (S.k_lt x)

theorem f1_pos (h0 : 0 < h) (hη : 0 < η) (hη' : η < π / h) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ h) : 0 < f1 η j := by
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  have a1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have a2 : (j : ℝ) ≤ h := by exact_mod_cast hj'
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc (j : ℝ) * η ≤ h * η := by gcongr
    _ < h * (π / h) := by gcongr
    _ = π := by field_simp

theorem sinh_pos (h0 : 0 < h) (hη : 0 < η) (hη' : η < π / h) : 0 < sin ((h : ℝ) * η) := by
  simpa [f1] using f1_pos h0 hη hη' h0 le_rfl

/-- the printed formula `φ₂(j) = c sin ((h + 1 - j) η)`, `c = sin η / sin (h η)` -/
theorem f2_eq (h0 : 0 < h) (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) + q * sin ((h : ℝ) * η) = 0) (j : ℕ) :
    f2 η q j = sin η / sin ((h : ℝ) * η) * sin (((h : ℝ) + 1 - j) * η) := by
  have hs := sinh_pos h0 hη hη'
  have hq' : q = -sin (((h : ℝ) + 1) * η) / sin ((h : ℝ) * η) := by field_simp; linarith
  have e1 : ((h : ℝ) + 1) * η = h * η + η := by ring
  have e2 : ((h : ℝ) + 1 - j) * η = h * η + η - j * η := by ring
  have e3 : ((j : ℝ) - 1) * η = j * η - η := by ring
  unfold f2
  rw [hq', e1, e2, e3, sin_sub, sin_add, sin_sub, sin_add, cos_add]
  have := sin_sq_add_cos_sq η
  generalize sin ((h : ℝ) * η) = A at *
  have hA := hs.ne'
  field_simp
  linear_combination (-(A * sin ((j : ℝ) * η))) * this

theorem f2_pos (h0 : 0 < h) (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) + q * sin ((h : ℝ) * η) = 0) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ h) : 0 < f2 η q j := by
  rw [f2_eq h0 hη hη' hq]
  have h1 : 0 < sin η := by simpa [f1] using f1_pos h0 hη hη' le_rfl h0
  have h2 := f1_pos h0 hη hη' (j := h + 1 - j) (by omega) (by omega)
  have h3 : ((h + 1 - j : ℕ) : ℝ) = (h : ℝ) + 1 - j := by push_cast [Nat.cast_sub (show j ≤ h + 1 by omega)]; ring
  unfold f1 at h2
  rw [h3] at h2
  exact mul_pos (div_pos h1 (sinh_pos h0 hη hη')) h2

/-- the first inequality (rows): `(w₁ U)(x) ≤ ρ_x φ₁(k_x)` -/
theorem row_U (hη : 0 < η) (hη' : η < π / h) (x : X) : row S.U (w1 S η) x ≤ S.wt x * f1 η (S.k x) := by
  have h0 := h_pos S x
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  rcases Nat.eq_zero_or_pos (S.k x) with hk | hk
  · have : row S.U (w1 S η) x = 0 := sum_eq_zero fun z _ => by
      have : S.U z x = 0 := by by_contra hne; have := S.U_k z x hne; omega
      rw [this, mul_zero]
    rw [this, hk]; simp [f1]
  · have hkb : (S.k x : ℝ) * (π / h) < π := by
      have : (S.k x : ℝ) < h := by exact_mod_cast S.k_lt x
      calc (S.k x : ℝ) * (π / h) < h * (π / h) := by gcongr
        _ = π := by field_simp
    have hkp : (0 : ℝ) < S.k x := by exact_mod_cast hk
    have hsb : 0 < sin ((S.k x : ℝ) * (π / h)) := sin_pos_of_pos_of_lt_pi (by positivity) hkb
    have : row S.U (w1 S η) x * sin ((S.k x : ℝ) * (π / h)) ≤ S.wt x * f1 η (S.k x) * sin ((S.k x : ℝ) * (π / h)) := by
      calc row S.U (w1 S η) x * sin ((S.k x : ℝ) * (π / h))
          = ∑ z, S.U z x * S.wt z * (f1 η (S.k z + 1) * sin ((S.k x : ℝ) * (π / h))) := by
            unfold row w1; rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
        _ ≤ ∑ z, S.U z x * S.wt z * (f1 η (S.k x) * sin ((S.k z + 1 : ℝ) * (π / h))) := by
            refine sum_le_sum fun z _ => ?_
            by_cases hne : S.U z x = 0
            · simp [hne]
            · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (S.U_nn z x) (S.wt_pos z).le)
              have hz := S.U_k z x hne
              have hz' : (S.k z : ℝ) + 1 ≤ S.k x := by exact_mod_cast hz
              unfold f1
              push_cast
              exact ratio_mono hη hη' (by positivity) hz' hkb
        _ = f1 η (S.k x) * ∑ z, S.U z x * (S.wt z * sin ((S.k z + 1 : ℝ) * (π / h))) := by
            rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
        _ = _ := by rw [S.U_wt]; ring
    exact le_of_mul_le_mul_right this hsb

/-- the second inequality (rows): `(w₂ D)(x) ≤ ρ_x φ₂(k_x + 2)` -/
theorem row_D (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) + q * sin ((h : ℝ) * η) = 0) (x : X) :
    row S.D (w2 S η q) x ≤ S.wt x * f2 η q (S.k x + 2) := by
  have h0 := h_pos S x
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  have hkx := S.k_lt x
  rcases Nat.lt_or_ge (S.k x + 1) h with hk | hk
  swap
  · have : row S.D (w2 S η q) x = 0 := sum_eq_zero fun z _ => by
      have : S.D z x = 0 := by by_contra hne; have := S.D_k z x hne; have := S.k_lt z; omega
      rw [this, mul_zero]
    rw [this]
    have e : S.k x + 2 = h + 1 := by omega
    rw [e, f2_eq h0 hη hη' hq]; simp
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, S.k x + 1 + j = h := ⟨h - (S.k x + 1), by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hjR : (S.k x : ℝ) + 1 + j = h := by exact_mod_cast hj
    have hjp : (0 : ℝ) < j := by exact_mod_cast hj1
    have hc : 0 < sin η / sin ((h : ℝ) * η) := div_pos (by simpa [f1] using f1_pos h0 hη hη' le_rfl h0) (sinh_pos h0 hη hη')
    set c := sin η / sin ((h : ℝ) * η) with hcdef
    have hjb : (j : ℝ) * (π / h) < π := by
      have : (j : ℝ) < h := by exact_mod_cast (by omega : j < h)
      calc (j : ℝ) * (π / h) < h * (π / h) := by gcongr
        _ = π := by field_simp
    have hsb : 0 < sin ((j : ℝ) * (π / h)) := sin_pos_of_pos_of_lt_pi (by positivity) hjb
    have hpi : ((h : ℝ)) * (π / h) = π := by field_simp
    have hsx : sin ((S.k x + 1 : ℝ) * (π / h)) = sin ((j : ℝ) * (π / h)) := by
      have e : ((S.k x : ℝ) + 1 + j) * (π / h) = π := by rw [hjR, hpi]
      have : (S.k x + 1 : ℝ) * (π / h) = π - (j : ℝ) * (π / h) := by linarith
      rw [this, sin_pi_sub]
    have hfx : f2 η q (S.k x + 2) = c * sin ((j : ℝ) * η) := by
      rw [f2_eq h0 hη hη' hq]; congr 2; push_cast; rw [← hjR]; ring
    have : row S.D (w2 S η q) x * sin ((j : ℝ) * (π / h)) ≤ S.wt x * f2 η q (S.k x + 2) * sin ((j : ℝ) * (π / h)) := by
      calc row S.D (w2 S η q) x * sin ((j : ℝ) * (π / h))
          = ∑ z, S.D z x * S.wt z * (f2 η q (S.k z + 1) * sin ((j : ℝ) * (π / h))) := by
            unfold row w2; rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
        _ ≤ ∑ z, S.D z x * S.wt z * (c * sin ((j : ℝ) * η) * sin ((S.k z : ℝ) * (π / h))) := by
            refine sum_le_sum fun z _ => ?_
            by_cases hne : S.D z x = 0
            · simp [hne]
            · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (S.D_nn z x) (S.wt_pos z).le)
              have hz := S.D_k z x hne
              have hzl := S.k_lt z
              obtain ⟨i, hi⟩ : ∃ i : ℕ, S.k z + i = h := ⟨h - S.k z, by omega⟩
              have hiR : (S.k z : ℝ) + i = h := by exact_mod_cast hi
              have hi1 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
              have hij : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
              have e1 : f2 η q (S.k z + 1) = c * sin ((i : ℝ) * η) := by
                rw [f2_eq h0 hη hη' hq]; congr 2; push_cast; rw [← hiR]; ring
              have e2 : sin ((S.k z : ℝ) * (π / h)) = sin ((i : ℝ) * (π / h)) := by
                have e : ((S.k z : ℝ) + i) * (π / h) = π := by rw [hiR, hpi]
                have : (S.k z : ℝ) * (π / h) = π - (i : ℝ) * (π / h) := by linarith
                rw [this, sin_pi_sub]
              rw [e1, e2]
              have := mul_le_mul_of_nonneg_left (ratio_mono hη hη' hi1 hij hjb) hc.le
              nlinarith [this]
        _ = c * sin ((j : ℝ) * η) * ∑ z, S.D z x * (S.wt z * sin ((S.k z : ℝ) * (π / h))) := by
            rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
        _ = _ := by rw [S.D_wt, hsx, hfx]; ring
    exact le_of_mul_le_mul_right this hsb

theorem w1_pos (hη : 0 < η) (hη' : η < π / h) (x : X) : 0 < w1 S η x :=
  mul_pos (S.wt_pos x) (f1_pos (h_pos S x) hη hη' (by omega) (S.k_lt x))

theorem w2_pos (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) + q * sin ((h : ℝ) * η) = 0) (x : X) : 0 < w2 S η q x :=
  mul_pos (S.wt_pos x) (f2_pos (h_pos S x) hη hη' hq (by omega) (S.k_lt x))

/-! ### The lift of an eigenvector -/

/-- the matrix `U` as an endomorphism of `ℝ^X` -/
def mv (U : X → X → ℝ) : Module.End ℝ (X → ℝ) where
  toFun y z := ∑ x, U z x * y x
  map_add' y y' := by ext z; simp [mul_add, sum_add_distrib]
  map_smul' r y := by ext z; simp [mul_sum, mul_left_comm]

theorem mv_apply (U : X → X → ℝ) (y : X → ℝ) (z : X) : mv U y z = ∑ x, U z x * y x := rfl

/-- the map `p : ℝ^X → V` -/
noncomputable def P : (X → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ S.p

theorem P_surj : Function.Surjective (P S) := by
  rw [← LinearMap.range_eq_top, P, Fintype.range_linearCombination, S.span]

theorem P_U (y : X → ℝ) : P S (mv S.U y) = Up (P S y) := by
  simp only [P, Fintype.linearCombination_apply, map_sum, map_smul, S.U_eq, mv_apply, sum_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [smul_smul, mul_comm]

theorem P_D (y : X → ℝ) : P S (mv S.D y) = Dn (P S y) := by
  simp only [P, Fintype.linearCombination_apply, map_sum, map_smul, S.D_eq, mv_apply, sum_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [smul_smul, mul_comm]

/-- if `A` on `V` comes from `B` on `ℝ^X` and `B` is injective, then `A` is injective (the printed "every eigenvalue is an eigenvalue") -/
theorem inj_of_lift [Module.Finite ℝ V] {A : Module.End ℝ V} {B : Module.End ℝ (X → ℝ)} (hAB : ∀ y, P S (B y) = A (P S y)) (hB : Function.Injective B) :
    Function.Injective A := by
  have h1 : Function.Surjective B := LinearMap.injective_iff_surjective.mp hB
  rw [LinearMap.injective_iff_surjective]
  intro v
  obtain ⟨y, rfl⟩ := P_surj S v
  obtain ⟨y', rfl⟩ := h1 y
  exact ⟨P S y', (hAB y').symm⟩

theorem pair_row (U : X → X → ℝ) (w y : X → ℝ) : ∑ z, w z * mv U y z = ∑ x, row U w x * y x := by
  simp only [mv_apply, row, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

theorem mv_abs {U : X → X → ℝ} (hU : ∀ z x, 0 ≤ U z x) (y : X → ℝ) (z : X) : |mv U y z| ≤ mv U (fun x => |y x|) z := by
  rw [mv_apply, mv_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hU z x)]

theorem mv_mono {U : X → X → ℝ} (hU : ∀ z x, 0 ≤ U z x) {y y' : X → ℝ} (hy : ∀ x, y x ≤ y' x) (z : X) : mv U y z ≤ mv U y' z :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hy x) (hU z x)

/-- the positive sum `∑ w(x) |y_x|` -/
theorem wsum_pos {w y : X → ℝ} (hw : ∀ x, 0 < w x) (hy : y ≠ 0) : 0 < ∑ x, w x * |y x| := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hy
  exact sum_pos' (fun x _ => mul_nonneg (hw x).le (abs_nonneg _)) ⟨x, mem_univ x, mul_pos (hw x) (abs_pos.mpr hx)⟩

/-! ### The case `q ≥ 0` -/

theorem f_rec (η : ℝ) (j : ℕ) : f1 η j + f2 η q (j + 2) = (2 * cos η + q) * f1 η (j + 1) := by
  unfold f1 f2
  push_cast
  have e1 : (j : ℝ) * η = (j + 1) * η - η := by ring
  have e2 : ((j : ℝ) + 2) * η = (j + 1) * η + η := by ring
  have e3 : ((j : ℝ) + 2 - 1) * η = (j + 1) * η := by ring
  rw [e1, e2, e3, sin_sub, sin_add]; ring

theorem f12 (η : ℝ) (j : ℕ) : f1 η (j + 1) + q * f1 η j = f2 η q (j + 1) := by
  unfold f1 f2; push_cast; rw [add_sub_cancel_right]

/-- an eigenvalue of `N̂ = Û + D̂ + q Û D̂` is at most `2 cos η + q` in absolute value -/
theorem eig_pos (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) + q * sin ((h : ℝ) * η) = 0) (hq0 : 0 ≤ q) {l : ℝ}
    {y : X → ℝ} (hy : y ≠ 0) (he : mv S.U y + mv S.D y + q • mv S.U (mv S.D y) = l • y) : |l| ≤ 2 * cos η + q := by
  have hw := w1_pos S hη hη'
  have hs := wsum_pos hw hy
  refine le_of_mul_le_mul_right ?_ hs
  have r1 : ∀ x, w1 S η x + q * row S.U (w1 S η) x ≤ w2 S η q x := fun x => by
    have := mul_le_mul_of_nonneg_left (row_U S hη hη' x) hq0
    have e := f12 (q := q) η (S.k x)
    unfold w1 w2
    rw [← e, mul_add]
    have : q * (S.wt x * f1 η (S.k x)) = S.wt x * (q * f1 η (S.k x)) := by ring
    unfold w1 at *
    linarith
  set Y : X → ℝ := fun x => |y x|
  have hY0 : ∀ x, 0 ≤ Y x := fun x => abs_nonneg _
  have hD0 : ∀ z, 0 ≤ mv S.D Y z := fun z => sum_nonneg fun x _ => mul_nonneg (S.D_nn z x) (hY0 x)
  calc |l| * ∑ x, w1 S η x * |y x| = ∑ x, w1 S η x * |l * y x| := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [abs_mul]; ring
    _ ≤ ∑ x, w1 S η x * (mv S.U Y x + mv S.D Y x + q * mv S.U (mv S.D Y) x) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x).le
        have := congrFun he x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (mv_abs S.U_nn y x) (mv_abs S.D_nn y x))) ?_)
        rw [abs_mul, abs_of_nonneg hq0]
        exact mul_le_mul_of_nonneg_left ((mv_abs S.U_nn _ x).trans (mv_mono S.U_nn (mv_abs S.D_nn y) x)) hq0
    _ = ∑ x, row S.U (w1 S η) x * Y x + ∑ x, (w1 S η x + q * row S.U (w1 S η) x) * mv S.D Y x := by
        have e1 := pair_row S.U (w1 S η) Y
        have e2 := pair_row S.U (w1 S η) (mv S.D Y)
        rw [← e1]
        have : ∑ x, (w1 S η x + q * row S.U (w1 S η) x) * mv S.D Y x = ∑ x, w1 S η x * mv S.D Y x + q * ∑ x, w1 S η x * mv S.U (mv S.D Y) x := by
          rw [e2, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
        rw [this, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, S.wt x * f1 η (S.k x) * Y x + ∑ x, w2 S η q x * mv S.D Y x :=
        add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (row_U S hη hη' x) (hY0 x))
          (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (r1 x) (hD0 x))
    _ = ∑ x, (S.wt x * f1 η (S.k x) + row S.D (w2 S η q) x) * Y x := by
        rw [pair_row, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, (S.wt x * f1 η (S.k x) + S.wt x * f2 η q (S.k x + 2)) * Y x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by linarith [row_D S hη hη' hq x]) (hY0 x)
    _ = (2 * cos η + q) * ∑ x, w1 S η x * |y x| := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
        have := f_rec (q := q) η (S.k x)
        unfold w1
        rw [← mul_add, this]; ring

/-! ### The case `q < 0` -/

/-- the printed `κ_q φ₁(j) + r φ₂(j + 1) = φ₂(j)`, `r = -q` -/
theorem f_neg (η : ℝ) (j : ℕ) : f2 η q (j + 1) + q * f2 η q (j + 2) = (1 + q ^ 2 + 2 * q * cos η) * f1 η (j + 1) := by
  unfold f1 f2
  push_cast
  have e0 : ((j : ℝ) + 1 - 1) * η = (j + 1) * η - η := by ring
  have e2 : ((j : ℝ) + 2) * η = (j + 1) * η + η := by ring
  have e3 : ((j : ℝ) + 2 - 1) * η = (j + 1) * η := by ring
  rw [e0, e2, e3, sin_sub, sin_add]; ring

/-- an eigenvalue of `P̂ = (1 - r Û) (1 - r D̂)`, `r = -q > 0`, is at least `κ_q = 1 + q² + 2 q cos η` in absolute value -/
theorem eig_neg (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) + q * sin ((h : ℝ) * η) = 0) (hq0 : q ≤ 0) {l : ℝ}
    {y : X → ℝ} (hy : y ≠ 0) (he : (y + q • mv S.D y) + q • mv S.U (y + q • mv S.D y) = l • y) : 1 + q ^ 2 + 2 * q * cos η ≤ |l| := by
  have hw := w1_pos S hη hη'
  have hw2 := w2_pos S hη hη' hq
  have hs := wsum_pos hw hy
  refine le_of_mul_le_mul_right ?_ hs
  set u : X → ℝ := y + q • mv S.D y with hu
  set Y : X → ℝ := fun x => |y x|
  set U' : X → ℝ := fun x => |u x|
  have hr : 0 ≤ -q := by linarith
  -- `w₂ ≤ w₁ (1 - r Û)` and `κ w₁ ≤ w₂ (1 - r D̂)`
  have r1 : ∀ x, w2 S η q x ≤ w1 S η x + q * row S.U (w1 S η) x := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (row_U S hη hη' x) hr
    have e := f12 (q := q) η (S.k x)
    unfold w2
    rw [← e]
    unfold w1 at *
    nlinarith [h1]
  have r2 : ∀ x, (1 + q ^ 2 + 2 * q * cos η) * w1 S η x ≤ w2 S η q x + q * row S.D (w2 S η q) x := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (row_D S hη hη' hq x) hr
    have e := f_neg (q := q) η (S.k x)
    have : (1 + q ^ 2 + 2 * q * cos η) * w1 S η x = S.wt x * ((1 + q ^ 2 + 2 * q * cos η) * f1 η (S.k x + 1)) := by unfold w1; ring
    rw [this, ← e]
    unfold w2 at *
    nlinarith [h1]
  -- `(1 - r D̂) |y| ≤ |u|` and `(1 - r Û) |u| ≤ |λ| |y|`
  have a1 : ∀ x, Y x + q * mv S.D Y x ≤ U' x := fun x => by
    have h1 : y x = u x - q * mv S.D y x := by simp [hu]
    have h2 : |y x| ≤ |u x| + -q * |mv S.D y x| := by
      have := abs_sub (u x) (q * mv S.D y x)
      rw [← h1, abs_mul, abs_of_nonpos hq0] at this
      exact this
    have h3 := mul_le_mul_of_nonneg_left (mv_abs S.D_nn y x) hr
    change |y x| + q * mv S.D (fun x => |y x|) x ≤ |u x|
    linarith
  have a2 : ∀ x, U' x + q * mv S.U U' x ≤ |l| * Y x := fun x => by
    have h1 : u x = l * y x - q * mv S.U u x := by
      have := congrFun he x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    have h2 : |u x| ≤ |l * y x| + -q * |mv S.U u x| := by
      have := abs_sub (l * y x) (q * mv S.U u x)
      rw [← h1, abs_mul q, abs_of_nonpos hq0] at this
      exact this
    have h3 := mul_le_mul_of_nonneg_left (mv_abs S.U_nn u x) hr
    rw [abs_mul] at h2
    change |u x| + q * mv S.U (fun x => |u x|) x ≤ |l| * |y x|
    linarith
  have pr : ∀ (U : X → X → ℝ) (w y : X → ℝ), ∑ x, (w x + q * row U w x) * y x = ∑ x, w x * (y x + q * mv U y x) := fun U w y => by
    have := pair_row U w y
    have e1 : ∑ x, (w x + q * row U w x) * y x = ∑ x, w x * y x + q * ∑ x, row U w x * y x := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e1, ← this, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  calc (1 + q ^ 2 + 2 * q * cos η) * ∑ x, w1 S η x * |y x| = ∑ x, ((1 + q ^ 2 + 2 * q * cos η) * w1 S η x) * Y x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, (w2 S η q x + q * row S.D (w2 S η q) x) * Y x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (r2 x) (abs_nonneg _)
    _ = ∑ x, w2 S η q x * (Y x + q * mv S.D Y x) := pr _ _ _
    _ ≤ ∑ x, w2 S η q x * U' x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (a1 x) (hw2 x).le
    _ ≤ ∑ x, (w1 S η x + q * row S.U (w1 S η) x) * U' x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (r1 x) (abs_nonneg _)
    _ = ∑ x, w1 S η x * (U' x + q * mv S.U U' x) := pr _ _ _
    _ ≤ ∑ x, w1 S η x * (|l| * Y x) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (a2 x) (hw x).le
    _ = |l| * ∑ x, w1 S η x * |y x| := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

/-! ### The determinant -/

/-- the angle `η` with `θ < η < π / h` and `sin ((h + 1) η) + q sin (h η) = 0` -/
theorem eta_ex (h2 : 2 ≤ h) {θ τ : ℝ} (hθ : 0 < θ) (h0 : 0 < θ + τ) (h1 : ((h : ℝ) + 1) * θ + τ < π) :
    0 < sin (θ + τ) ∧ ∃ η, θ < η ∧ η < π / h ∧ sin (((h : ℝ) + 1) * η) + -sin τ / sin (θ + τ) * sin ((h : ℝ) * η) = 0 := by
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hhθ : (h : ℝ) * θ < π := by nlinarith
  have hθπ : θ < π / h := by rw [lt_div_iff₀ (by linarith)]; linarith
  have ha : θ + τ < π := by nlinarith
  have hs : 0 < sin (θ + τ) := sin_pos_of_pos_of_lt_pi h0 ha
  refine ⟨hs, ?_⟩
  set q := -sin τ / sin (θ + τ) with hq
  let f : ℝ → ℝ := fun t => sin (((h : ℝ) + 1) * t) + q * sin ((h : ℝ) * t)
  have hf : Continuous f := by fun_prop
  have f1 : 0 < f θ := by
    have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by nlinarith)
    have h3 : 0 < sin (((h : ℝ) + 1) * θ + τ) := sin_pos_of_pos_of_lt_pi (by nlinarith) h1
    have e : f θ = sin θ * sin (((h : ℝ) + 1) * θ + τ) / sin (θ + τ) := by
      have e1 : ((h : ℝ) + 1) * θ = h * θ + θ := by ring
      simp only [f, hq]
      field_simp
      rw [e1, sin_add (h * θ + θ) τ, sin_add θ τ, sin_add (h * θ) θ, cos_add (h * θ) θ]
      have := sin_sq_add_cos_sq θ
      linear_combination (sin τ * sin (h * θ)) * this
    rw [e]; positivity
  have f2 : f (π / h) < 0 := by
    have hne : (h : ℝ) ≠ 0 := by linarith
    have e1 : ((h : ℝ) + 1) * (π / h) = π / h + π := by field_simp; ring
    have e2 : (h : ℝ) * (π / h) = π := by field_simp
    simp only [f]
    rw [e1, e2, sin_add_pi, sin_pi]
    have : 0 < sin (π / h) := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos])
    linarith
  obtain ⟨η, ⟨h3, h4⟩, h5⟩ := intermediate_value_Ioo' hθπ.le hf.continuousOn ⟨f2, f1⟩
  exact ⟨η, h3, h4, h5⟩

/-- a monic real polynomial without a zero in `[x, ∞)` is positive at `x` -/
theorem monic_pos {p : Polynomial ℝ} (hp : p.Monic) {x : ℝ} (h : ∀ t, x ≤ t → p.eval t ≠ 0) : 0 < p.eval x := by
  by_contra hn
  have hx : p.eval x < 0 := lt_of_le_of_ne (not_lt.1 hn) (h x le_rfl)
  have hd : 0 < p.degree := by
    by_contra hd
    have e := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)
    have e1 : p.coeff 0 = 1 := by
      have := hp.leadingCoeff
      rw [e, Polynomial.leadingCoeff_C] at this
      simpa using this
    rw [e, Polynomial.eval_C, e1] at hx; linarith
  have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hd (by rw [hp.leadingCoeff]; exact zero_le_one)
  obtain ⟨T, hT, hT'⟩ := ((ht.eventually_ge_atTop 0).and (Filter.eventually_ge_atTop x)).exists
  obtain ⟨t, ⟨h1, -⟩, h2⟩ := intermediate_value_Icc hT' p.continuous.continuousOn ⟨hx.le, hT⟩
  exact h t h1 h2

include S in
/-- **The matrix part of the printed proof of Theorem 4.11.** With `q = -sin τ / sin (θ + τ)` and `μ = 2 cos θ`, the determinant of
`μ + q - Up - Dn - q Up Dn` is not zero, and it is positive if `q ≥ 0`.

Source: the paper, proof of Theorem 4.11, "The case q ≥ 0" and "The determinant".

Hand proof: there is an angle `η` with `θ < η < π/h` and `sin ((h+1)η) + q sin (hη) = 0`, by the intermediate value theorem. For `q ≥ 0` an eigenvector of
`N = Up + Dn + q Up Dn` for a real `x ≥ μ + q` lifts to an eigenvector `y` of `N̂` on `ℝ^X`. The row vector `w₁` gives `w₁ N̂ ≤ (2 cos η + q) w₁`, so
`x ≤ 2 cos η + q < μ + q`, a contradiction. So the monic polynomial `det (x - N)` has no zero in `[μ + q, ∞)` and is positive at `μ + q`. For `q < 0`
let `r = -q`, `P = (1 - r Up)(1 - r Dn)`; then `q (μ + q - Up - Dn - q Up Dn) = (1 + q² + q μ) - P`. If the determinant is zero, then `1 + q² + q μ > 0` is an
eigenvalue of `P`, and it lifts to `P̂`. The two row vectors give that it is `≥ κ_q = 1 + q² + 2 q cos η`, but `θ < η` and `q < 0` give `1 + q² + q μ < κ_q`.

Fidelity: the steps are the printed ones. One step is shorter: the print uses the inverse of `P̂` (a finite sum with entries `≥ 0`); here the same two
inequalities `w₂ ≤ w₁ (1 - r Û)` and `κ_q w₁ ≤ w₂ (1 - r D̂)` are applied to `|(1 - r D̂) y|` and `|y|`, so no inverse and no nilpotent matrix is needed. -/
theorem det_sign [Module.Finite ℝ V] (h2 : 2 ≤ h) {θ τ : ℝ} (hθ : 0 < θ) (h0 : 0 < θ + τ) (h1 : ((h : ℝ) + 1) * θ + τ < π) {q : ℝ}
    (hqd : q = -sin τ / sin (θ + τ)) :
    LinearMap.det ((2 * cos θ + q) • (1 : Module.End ℝ V) - Up - Dn - q • (Up * Dn)) ≠ 0 ∧
      (0 ≤ q → 0 < LinearMap.det ((2 * cos θ + q) • (1 : Module.End ℝ V) - Up - Dn - q • (Up * Dn))) := by
  obtain ⟨hs, η, hη, hη', hqη⟩ := eta_ex h2 hθ h0 h1
  rw [← hqd] at hqη
  have hη0 : 0 < η := hθ.trans hη
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hηπ : η ≤ π := by
    refine hη'.le.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]
  have hcos : cos η < cos θ := cos_lt_cos_of_nonneg_of_le_pi hθ.le hηπ hη
  have pos : 0 ≤ q → 0 < LinearMap.det ((2 * cos θ + q) • (1 : Module.End ℝ V) - Up - Dn - q • (Up * Dn)) := by
    intro hq0
    have key : ∀ t : ℝ, 2 * cos θ + q ≤ t → LinearMap.det (t • (1 : Module.End ℝ V) - (Up + Dn + q • (Up * Dn))) ≠ 0 := by
      intro t ht h3
      let B : Module.End ℝ (X → ℝ) := t • 1 - (mv S.U + mv S.D + q • (mv S.U * mv S.D))
      have hB : Function.Injective B := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro y hy
        by_contra hne
        have h4 : mv S.U y + mv S.D y + q • mv S.U (mv S.D y) = t • y := (sub_eq_zero.1 hy).symm
        have h5 := (le_abs_self t).trans (eig_pos S hη0 hη' hqη hq0 hne h4)
        linarith
      have h4 := inj_of_lift S (A := t • (1 : Module.End ℝ V) - (Up + Dn + q • (Up * Dn))) (B := B) (fun y => by
        simp only [B, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, map_add, map_smul, P_U, P_D]) hB
      rw [← LinearMap.ker_eq_bot] at h4
      exact (LinearMap.bot_lt_ker_of_det_eq_zero h3).ne' h4
    have e : (2 * cos θ + q) • (1 : Module.End ℝ V) - Up - Dn - q • (Up * Dn) = (2 * cos θ + q) • 1 - (Up + Dn + q • (Up * Dn)) := by abel
    rw [e]
    have ev : ∀ t : ℝ, (Up + Dn + q • (Up * Dn)).charpoly.eval t = LinearMap.det (t • (1 : Module.End ℝ V) - (Up + Dn + q • (Up * Dn))) := fun t => by
      rw [LinearMap.eval_charpoly]; rfl
    rw [← ev]
    exact monic_pos (LinearMap.charpoly_monic _) fun t ht => by rw [ev]; exact key t ht
  refine ⟨?_, pos⟩
  rcases le_or_gt 0 q with hq0 | hq0
  · exact (pos hq0).ne'
  intro h3
  set l := 1 + q ^ 2 + q * (2 * cos θ) with hl
  have hl0 : 0 < l := by
    have h4 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (hη.trans_le hηπ)
    have h5 := sin_sq_add_cos_sq θ
    have : l = (q + cos θ) ^ 2 + sin θ ^ 2 := by rw [hl]; linear_combination -h5
    rw [this]; positivity
  have hlk : l < 1 + q ^ 2 + 2 * q * cos η := by rw [hl]; nlinarith
  let B : Module.End ℝ (X → ℝ) := l • 1 - (1 + q • mv S.U) * (1 + q • mv S.D)
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hne
    have h4 : (y + q • mv S.D y) + q • mv S.U (y + q • mv S.D y) = l • y := (sub_eq_zero.1 hy).symm
    have h5 := eig_neg S hη0 hη' hqη hq0.le hne h4
    rw [abs_of_pos hl0] at h5
    linarith
  have h4 := inj_of_lift S (A := l • (1 : Module.End ℝ V) - (1 + q • Up) * (1 + q • Dn)) (B := B) (fun y => by
    simp only [B, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, map_add, map_smul, P_U, P_D]) hB
  have e : l • (1 : Module.End ℝ V) - (1 + q • Up) * (1 + q • Dn) = q • ((2 * cos θ + q) • (1 : Module.End ℝ V) - Up - Dn - q • (Up * Dn)) := by
    rw [hl]
    ext v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_add, map_smul]
    module
  rw [e] at h4
  have h5 := LinearMap.bot_lt_ker_of_det_eq_zero h3
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h5.ne'
  refine hv0 (h4 ?_)
  rw [LinearMap.smul_apply, LinearMap.mem_ker.1 hv, smul_zero, map_zero]

end

end PRINTROWS
