/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Basic
public import Library.Base020.Glue
public import Library.Base020.TauApi
public import Library.Base020.PathApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F20

namespace VecApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `b (a b)^m b = ((a b)^m)⁻¹`. -/
theorem grp_conj_pow (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    b * (a * b) ^ m * b = ((a * b) ^ m)⁻¹ := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h1 : b * (a * b) * b⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, ha', hb', mul_assoc, mul_assoc, hb, mul_one]
  calc b * (a * b) ^ m * b = b * (a * b) ^ m * b⁻¹ := by rw [hb']
    _ = (b * (a * b) * b⁻¹) ^ m := conj_pow.symm
    _ = ((a * b) ^ m)⁻¹ := by rw [h1, inv_pow]

/-- `b (a b)^m = ((a b)^m)⁻¹ b`. -/
theorem grp_swap (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    b * (a * b) ^ m = ((a * b) ^ m)⁻¹ * b := by
  rw [← grp_conj_pow a b ha hb m, mul_assoc _ b b, hb, mul_one]

/-- `b ((a b)^m)⁻¹ b = (a b)^m`. -/
theorem grp_conj_inv (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    b * ((a * b) ^ m)⁻¹ * b = (a * b) ^ m := by
  rw [← grp_conj_pow a b ha hb m]
  simp only [← mul_assoc, hb, one_mul]
  rw [mul_assoc, hb, mul_one]

/-- `b ((a b)^m)⁻¹ = (a b)^m b`. -/
theorem grp_black1 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    b * ((a * b) ^ m)⁻¹ = (a * b) ^ m * b := by
  conv_rhs => rw [← grp_conj_inv a b ha hb m]
  rw [mul_assoc _ b b, hb, mul_one]

/-- `(a b)⁻¹ b (a b)^m = ((a b)^(m+1))⁻¹ b`. -/
theorem grp_black2 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    (a * b)⁻¹ * b * (a * b) ^ m = ((a * b) ^ (m + 1))⁻¹ * b := by
  rw [mul_assoc, grp_swap a b ha hb m, ← mul_assoc, ← mul_inv_rev, ← pow_succ]

/-- `(a b)⁻¹ b ((a b)^m b) = ((a b)^m)⁻¹ b a`. -/
theorem grp_white1 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    (a * b)⁻¹ * b * ((a * b) ^ m * b) = ((a * b) ^ m)⁻¹ * b * a := by
  have hinv : (a * b)⁻¹ = b * a := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
  have e1 : (a * b)⁻¹ * b * ((a * b) ^ m * b) = (a * b)⁻¹ * (b * (a * b) ^ m * b) := by
    simp only [mul_assoc]
  rw [e1, grp_conj_pow a b ha hb m, ← mul_inv_rev, ← pow_succ, pow_succ', mul_inv_rev, hinv, mul_assoc]

/-- `b (((a b)^m)⁻¹ b) = (a b)^(m+1) b a`. -/
theorem grp_white2 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    b * (((a * b) ^ m)⁻¹ * b) = (a * b) ^ (m + 1) * b * a := by
  rw [← mul_assoc, grp_conj_inv a b ha hb m, pow_succ]
  simp only [mul_assoc]
  rw [← mul_assoc b b a, hb, one_mul, ha, mul_one]

/-- `((a b)^n)⁻¹ b (a b)^(2n+1) = (a b)^(n+1) b` when `(a b)^(4n+2) = 1`. -/
theorem grp_bchS2 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (n : ℕ)
    (hh : (a * b) ^ ((2 * n + 1) + (2 * n + 1)) = 1) :
    ((a * b) ^ n)⁻¹ * b * (a * b) ^ (2 * n + 1) = (a * b) ^ (n + 1) * b := by
  rw [mul_assoc, grp_swap a b ha hb (2 * n + 1), ← mul_assoc, ← mul_inv_rev, ← pow_add]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, ← hh]
  congr 1
  omega

/-! ### the class products on `V` and on fundamental weights -/

/-- `σ(c_e)` is an involution. -/
theorem prod_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, Glue.prod_mul_self, Glue.geometricRepresentation_one_apply]

/-- `c⁻¹ = c_w c_b`. -/
theorem cox_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (χ.prod true * χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ false),
    inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ true)]

/-- `σ(c_e) ω_i = ω_i - 2 α_i`. -/
theorem prod_omega_same [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
  rw [Glue.prod_apply, Finset.sum_eq_single i]
  · rw [hω i i, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [hω i j, ite_eq_right hji, mul_zero, zero_smul]
  · intro hi'
    exact (hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim

/-- `σ(c_e) ω_i = ω_i`. -/
theorem prod_omega_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i := by
  rw [Glue.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hi (Finset.mem_filter.mp hj).2
  rw [hω i j, ite_eq_right hji, mul_zero, zero_smul]

/-! ### CF 2.1: `x c_b = -c_w x`, `x c_w = -c⁻¹ c_w x`, and the start values -/

/-- CF 2.1 (i): `x c_b = -c_w x`. -/
theorem xv_cb' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) := by
  rw [Glue.xv_eq_iff]
  conv_rhs => rw [← Glue.xv_sub cs χ v]
  simp only [map_neg, map_sub, Glue.geometricRepresentation_mul_apply, prod_prod_apply]
  abel

/-- CF 2.1 (i): `x c_w = -c⁻¹ c_w x`. -/
theorem xv_cw' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false)
        (xv χ v) := by
  rw [Glue.xv_eq_iff, cox_inv]
  conv_rhs => rw [← Glue.xv_sub cs χ v]
  simp only [map_neg, map_sub, Glue.geometricRepresentation_mul_apply, prod_prod_apply]
  abel

/-- `x_{-α_i} = (1/2) c_w ω_i`. -/
theorem xv_negSimple_white' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B)
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  rw [Glue.xv_eq_iff, map_smul, Glue.geometricRepresentation_mul_apply, prod_prod_apply,
    prod_omega_same cs χ ω hω i false hi, prod_omega_other cs χ ω hω i true (by rw [hi]; decide)]
  module

/-- `x_{-α_k} = -(1/2) ω_k`. -/
theorem xv_negSimple_black' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (hk : χ.colour k = true) :
    xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) := by
  rw [Glue.xv_eq_iff, map_neg, map_smul, Glue.geometricRepresentation_mul_apply,
    prod_omega_other cs χ ω hω k false (by rw [hk]; decide), prod_omega_same cs χ ω hω k true hk]
  module

/-- for `k ≤ h`, `q_{k+2} = σ(c_{e_k}) q_{k+1}` with the step colour
`e_k` of `qWalk` (`k = 0`: `τ` acts linearly on `-α_t` of its own colour; `k ≥ 1`: `q_{k+1}` is a positive
root by `PathApi.path_P`, and `TauApi.tauC_of_nonneg`). -/
theorem qWalk_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k ≤ χ.order) :
    qWalk χ t (k + 1) = CoxeterSystem.geometricRepresentation cs
      (χ.prod (if k % 2 = 0 then χ.colour t else !χ.colour t)) (qWalk χ t k) := by
  show tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k) = _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : qWalk χ t 0 = -simpleRoot t := rfl
    rw [h0]
    unfold tauC
    have hne : ¬ ∃ i, χ.colour i ≠ (if 0 % 2 = 0 then χ.colour t else !χ.colour t) ∧
        -simpleRoot t = -simpleRoot i := by
      rintro ⟨i, hi, hti⟩
      have h1 : simpleRoot t = simpleRoot i := neg_inj.mp hti
      have h2 : t = i := by
        unfold simpleRoot at h1
        exact (Finsupp.single_left_inj one_ne_zero).mp h1
      subst h2
      exact hi (by simp)
    rw [ite_eq_right hne]
  · apply TauApi.tauC_of_nonneg
    have hpos := (PathApi.path_P cs hirr χ hRED hSC t).1 (k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hpos
    obtain ⟨_, h2⟩ := hpos
    exact h2

/-- White start, step `q_{2m+1} ↦ q_{2m+2}` (`2m ≤ h`): `x = -(1/2) c^{-m} c_w ω_t`. -/
theorem white_step1 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false) (m : ℕ)
    (hm : 2 * m ≤ χ.order)
    (hA : xv χ (qWalk χ t (2 * m)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω t)) :
    xv χ (qWalk χ t (2 * m + 1)) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t)) := by
  have hpar : 2 * m % 2 = 0 := by omega
  have key : CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false)⁻¹ * χ.prod false *
        ((χ.prod true * χ.prod false) ^ m * χ.prod false)) (ω t) =
      CoxeterSystem.geometricRepresentation cs
        (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t) := by
    rw [grp_white1 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false) m,
      Glue.geometricRepresentation_mul_apply cs
        (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (χ.prod true),
      prod_omega_other cs χ ω hω t true (by rw [ht]; decide)]
  rw [qWalk_step cs hirr χ hRED hSC t (2 * m) hm, ite_eq_left hpar, ht, xv_cw', hA, map_smul,
    ← Glue.geometricRepresentation_mul_apply, key]

/-- White start, step `q_{2m+2} ↦ q_{2m+3}` (`2m + 1 ≤ h`): `x = (1/2) c^{m+1} c_w ω_t`. -/
theorem white_step2 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false) (m : ℕ)
    (hm : 2 * m + 1 ≤ χ.order)
    (hB : xv χ (qWalk χ t (2 * m + 1)) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t))) :
    xv χ (qWalk χ t (2 * (m + 1))) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ (m + 1) * χ.prod false) (ω t) := by
  have hpar : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  have key : CoxeterSystem.geometricRepresentation cs
      (χ.prod false * (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false)) (ω t) =
      CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ (m + 1) * χ.prod false) (ω t) := by
    rw [grp_white2 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false) m,
      Glue.geometricRepresentation_mul_apply cs
        ((χ.prod true * χ.prod false) ^ (m + 1) * χ.prod false) (χ.prod true),
      prod_omega_other cs χ ω hω t true (by rw [ht]; decide)]
  rw [e, qWalk_step cs hirr χ hRED hSC t (2 * m + 1) hm, ite_eq_right hpar, ht, Bool.not_false, xv_cb', hB,
    map_neg, neg_neg, map_smul, ← Glue.geometricRepresentation_mul_apply, key]

/-- Black start, step `q_{2m+1} ↦ q_{2m+2}` (`2m ≤ h`): `x = (1/2) c^m ω_t`. -/
theorem black_step1 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true) (m : ℕ)
    (hm : 2 * m ≤ χ.order)
    (hA : xv χ (qWalk χ t (2 * m)) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m)⁻¹ (ω t))) :
    xv χ (qWalk χ t (2 * m + 1)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m) (ω t) := by
  have hpar : 2 * m % 2 = 0 := by omega
  have key : CoxeterSystem.geometricRepresentation cs
      (χ.prod false * ((χ.prod true * χ.prod false) ^ m)⁻¹) (ω t) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t) := by
    rw [grp_black1 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false) m,
      Glue.geometricRepresentation_mul_apply cs ((χ.prod true * χ.prod false) ^ m) (χ.prod false),
      prod_omega_other cs χ ω hω t false (by rw [ht]; decide)]
  rw [qWalk_step cs hirr χ hRED hSC t (2 * m) hm, ite_eq_left hpar, ht, xv_cb', hA, map_neg, neg_neg,
    map_smul, ← Glue.geometricRepresentation_mul_apply, key]

/-- Black start, step `q_{2m+2} ↦ q_{2m+3}` (`2m + 1 ≤ h`): `x = -(1/2) c^{-(m+1)} ω_t`. -/
theorem black_step2 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true) (m : ℕ)
    (hm : 2 * m + 1 ≤ χ.order)
    (hB : xv χ (qWalk χ t (2 * m + 1)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m) (ω t)) :
    xv χ (qWalk χ t (2 * (m + 1))) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ (m + 1))⁻¹ (ω t)) := by
  have hpar : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  have key : CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false)⁻¹ * χ.prod false * (χ.prod true * χ.prod false) ^ m) (ω t) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1))⁻¹ (ω t) := by
    rw [grp_black2 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false) m,
      Glue.geometricRepresentation_mul_apply cs ((χ.prod true * χ.prod false) ^ (m + 1))⁻¹ (χ.prod false),
      prod_omega_other cs χ ω hω t false (by rw [ht]; decide)]
  rw [e, qWalk_step cs hirr χ hRED hSC t (2 * m + 1) hm, ite_eq_right hpar, ht, Bool.not_true, xv_cw', hB,
    map_smul, ← Glue.geometricRepresentation_mul_apply, key]

theorem path_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false) (m : ℕ) :
    (2 * m ≤ χ.order + 1 → xv χ (qWalk χ t (2 * m)) = (1 / 2 : ℝ) •
        CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω t)) ∧
      (2 * m + 1 ≤ χ.order + 1 → xv χ (qWalk χ t (2 * m + 1)) = -((1 / 2 : ℝ) •
        CoxeterSystem.geometricRepresentation cs
          (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t))) := by
  induction m with
  | zero =>
    have hA : xv χ (qWalk χ t (2 * 0)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ 0 * χ.prod false) (ω t) := by
      rw [pow_zero, one_mul]
      exact xv_negSimple_white' cs χ ω hω t ht
    exact ⟨fun _ => hA, fun _ => white_step1 cs hirr χ hRED hSC ω hω t ht 0 (by omega) hA⟩
  | succ m ih =>
    have hA : 2 * (m + 1) ≤ χ.order + 1 → xv χ (qWalk χ t (2 * (m + 1))) = (1 / 2 : ℝ) •
        CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (m + 1) * χ.prod false) (ω t) :=
      fun h => white_step2 cs hirr χ hRED hSC ω hω t ht m (by omega) (ih.2 (by omega))
    exact ⟨hA, fun h => white_step1 cs hirr χ hRED hSC ω hω t ht (m + 1) (by omega) (hA (by omega))⟩

theorem path_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true) (m : ℕ) :
    (2 * m ≤ χ.order + 1 → xv χ (qWalk χ t (2 * m)) = -((1 / 2 : ℝ) •
        CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)⁻¹ (ω t))) ∧
      (2 * m + 1 ≤ χ.order + 1 → xv χ (qWalk χ t (2 * m + 1)) = (1 / 2 : ℝ) •
        CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) := by
  induction m with
  | zero =>
    have hA : xv χ (qWalk χ t (2 * 0)) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ 0)⁻¹ (ω t)) := by
      rw [pow_zero, inv_one, Glue.geometricRepresentation_one_apply]
      exact xv_negSimple_black' cs χ ω hω t ht
    exact ⟨fun _ => hA, fun _ => black_step1 cs hirr χ hRED hSC ω hω t ht 0 (by omega) hA⟩
  | succ m ih =>
    have hA : 2 * (m + 1) ≤ χ.order + 1 → xv χ (qWalk χ t (2 * (m + 1))) = -((1 / 2 : ℝ) •
        CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1))⁻¹ (ω t)) :=
      fun h => black_step2 cs hirr χ hRED hSC ω hω t ht m (by omega) (ih.2 (by omega))
    exact ⟨hA, fun h => black_step1 cs hirr χ hRED hSC ω hω t ht (m + 1) (by omega) (hA (by omega))⟩

/-- the family `j ↦ -σ(w₀) ω_{ι j}` is a fundamental-weight family, hence `ω`
(`Glue.isFundamentalWeights_unique`). -/
theorem longest_omega [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω i) = -ω (opp cs Set.univ i) := by
  have hinv : Function.Involutive (opp cs Set.univ) := (Glue.opp_univ_involutive cs).1
  have hsq : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ)
      (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v) = v := fun v => by
    rw [← Glue.geometricRepresentation_mul_apply, Glue.longest_mul_self,
      Glue.geometricRepresentation_one_apply]
  have key : ∀ k v, CoxeterMatrix.geometricForm M (simpleRoot k)
      (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v) =
      -CoxeterMatrix.geometricForm M (simpleRoot (opp cs Set.univ k)) v := by
    intro k v
    conv_lhs => rw [← hsq (simpleRoot k)]
    rw [Glue.geometricForm_geometricRepresentation, Glue.longest_simpleRoot, map_neg,
      LinearMap.neg_apply]
  have hω' : IsFundamentalWeights M (fun j =>
      -CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω (opp cs Set.univ j))) := by
    intro j k
    show CoxeterMatrix.geometricForm M (simpleRoot k)
        (-CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω (opp cs Set.univ j))) =
      if k = j then 1 else 0
    rw [map_neg, key, neg_neg, hω (opp cs Set.univ j) (opp cs Set.univ k)]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : opp cs Set.univ k ≠ opp cs Set.univ j := fun h => hkj (hinv.injective h)
      rw [ite_eq_right hkj, ite_eq_right hne]
  have hι := congrFun (Glue.isFundamentalWeights_unique cs hω hω') (opp cs Set.univ i)
  simp only [hinv i] at hι
  rw [hι, neg_neg]

/-- `h` even): `x_{m_F(s)} = (1/2) Z_F ω_s` for `s` of colour `κ(F)`. -/
theorem bch_xv' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (F : Refl) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (s : B)
    (hs : χ.colour s = kapF χ F) :
    xv χ (mF χ F s) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (ZF χ F) (ω s) := by
  have hCC : ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i := (Glue.lemmaCC cs hirr χ).1.mp heven
  have hw0 : longest cs Set.univ = (χ.prod true * χ.prod false) ^ (χ.order / 2) :=
    (PathApi.path_COR cs hirr χ).1 heven
  have hωι : ω (opp cs Set.univ s) =
      -CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω s) := by
    rw [longest_omega cs ω hω s, neg_neg]
  have hord : (χ.prod true * χ.prod false) ^ χ.order = 1 := pow_orderOf_eq_one _
  have ha := Glue.prod_mul_self cs χ true
  have hb := Glue.prod_mul_self cs χ false
  obtain ⟨r, hr⟩ := heven
  rcases Nat.even_or_odd r with ⟨n, hn⟩ | ⟨n, hn⟩
  · -- `h = 4n`: `L = 2n + 1` is odd, `κ(F) = F.colour`
    have h4 : χ.order % 4 = 0 := by omega
    have hL : (χ.order + 2) / 2 % 2 = 1 := by omega
    have hidx : (χ.order + 2) / 2 - 1 = 2 * n := by omega
    have hq : χ.order / 4 = n := by omega
    have hhalf : χ.order / 2 = n + n := by omega
    cases F with
    | S =>
      have hsb : χ.colour s = true := by
        rw [hs]; unfold kapF; rw [ite_eq_left hL]; rfl
      have hZ : ZF χ Refl.S = (χ.prod true * χ.prod false) ^ n := by
        show (if χ.order % 4 = 0 then _ else _) = _
        rw [ite_eq_left h4, hq]
      show xv χ (qWalk χ (opp cs Set.univ s) ((χ.order + 2) / 2 - 1)) = _
      rw [hidx, (path_black cs hirr χ hRED hSC ω hω (opp cs Set.univ s)
          (by rw [hCC]; exact hsb) n).1 (by omega),
        hωι, hZ, map_neg, smul_neg, neg_neg, ← Glue.geometricRepresentation_mul_apply, hw0, hhalf,
        pow_add, inv_mul_cancel_left]
    | SR =>
      have hsw : χ.colour s = false := by
        rw [hs]; unfold kapF; rw [ite_eq_left hL]; rfl
      have hZ : ZF χ Refl.SR = (χ.prod true * χ.prod false) ^ n * χ.prod false := by
        show (if χ.order % 4 = 0 then _ else _) = _
        rw [ite_eq_left h4, hq]
      show xv χ (qWalk χ s ((χ.order + 2) / 2 - 1)) = _
      rw [hidx, (path_white cs hirr χ hRED hSC ω hω s hsw n).1 (by omega), hZ]
  · -- `h = 4n + 2`: `L = 2n + 2` is even, `κ(F) = !F.colour`
    have h4 : ¬ (χ.order % 4 = 0) := by omega
    have hL : ¬ ((χ.order + 2) / 2 % 2 = 1) := by omega
    have hidx : (χ.order + 2) / 2 - 1 = 2 * n + 1 := by omega
    have hhalf : χ.order / 2 = 2 * n + 1 := by omega
    cases F with
    | S =>
      have hsw : χ.colour s = false := by
        rw [hs]; unfold kapF; rw [ite_eq_right hL]; rfl
      have hq : (χ.order + 2) / 4 = n + 1 := by omega
      have hZ : ZF χ Refl.S = (χ.prod true * χ.prod false) ^ (n + 1) * χ.prod false := by
        show (if χ.order % 4 = 0 then _ else _) = _
        rw [ite_eq_right h4, hq]
      have hh : (χ.prod true * χ.prod false) ^ ((2 * n + 1) + (2 * n + 1)) = 1 := by
        rw [← hn, ← hr]
        exact hord
      show xv χ (qWalk χ (opp cs Set.univ s) ((χ.order + 2) / 2 - 1)) = _
      rw [hidx, (path_white cs hirr χ hRED hSC ω hω (opp cs Set.univ s)
          (by rw [hCC]; exact hsw) n).2 (by omega),
        hωι, hZ, map_neg, smul_neg, neg_neg, ← Glue.geometricRepresentation_mul_apply, hw0, hhalf,
        grp_bchS2 _ _ ha hb n hh]
    | SR =>
      have hsb : χ.colour s = true := by
        rw [hs]; unfold kapF; rw [ite_eq_right hL]; rfl
      have hq : (χ.order - 2) / 4 = n := by omega
      have hZ : ZF χ Refl.SR = (χ.prod true * χ.prod false) ^ n := by
        show (if χ.order % 4 = 0 then _ else _) = _
        rw [ite_eq_right h4, hq]
      show xv χ (qWalk χ s ((χ.order + 2) / 2 - 1)) = _
      rw [hidx, (path_black cs hirr χ hRED hSC ω hω s hsb n).2 (by omega), hZ]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `x c_b = -c_w x` on all of `V`
(`x = (1 - c)⁻¹ = xv χ`, `Glue.xv_eq_iff`; `c_b (1 - c) = c_b - c_w = -(1 - c) c_w`; every finite `W`). -/
theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) := by
  exact xv_cb' cs χ v

/-- CF 2.1 (i), second identity: `x c_w = -c⁻¹ c_w x` on all of `V` (every finite `W`). -/
theorem xv_cw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false) (xv χ v) := by
  exact xv_cw' cs χ v

/--
`x_{-α_i} = (1/2) c_w ω_i` (every finite `W`). -/
theorem xv_negSimple_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B)
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  exact xv_negSimple_white' cs χ ω hω i hi

/-- `x_{-α_k} = -(1/2) ω_k` (every finite `W`). -/
theorem xv_negSimple_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (hk : χ.colour k = true) :
    xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) := by
  exact xv_negSimple_black' cs χ ω hω k hk

/-- along the walk from `t`, for the
`q_j` with `j ∈ [1, h + 2]` (`c = c_b c_w`;
white `t`: `x_{q_{2m+1}} = c^m c_w ω_t`, `x_{q_{2m+2}} = -c^{-m} c_w ω_t`;
black `t`: `x_{q_{2m+1}} = -c^{-m} ω_t`, `x_{q_{2m+2}} = c^m ω_t`. -/
theorem path_V [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ) :
    (χ.colour t = false →
      (2 * m + 1 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 1 - 1)) =
        (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω t)) ∧
      (2 * m + 2 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 2 - 1)) =
        -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t)))) ∧
      (χ.colour t = true →
        (2 * m + 1 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 1 - 1)) =
          -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ m)⁻¹ (ω t))) ∧
        (2 * m + 2 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 2 - 1)) =
          (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ m) (ω t))) := by
  have e1 : 2 * m + 1 - 1 = 2 * m := by omega
  have e2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  rw [e1, e2]
  exact ⟨fun ht => ⟨fun _ => (path_white cs hirr χ hRED hSC ω hω t ht m).1 (by omega),
      fun _ => (path_white cs hirr χ hRED hSC ω hω t ht m).2 (by omega)⟩,
    fun ht => ⟨fun _ => (path_black cs hirr χ hRED hSC ω hω t ht m).1 (by omega),
      fun _ => (path_black cs hirr χ hRED hSC ω hω t ht m).2 (by omega)⟩⟩

/-- `h` even): -/
theorem bch_xv [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (F : Refl) :
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ s, χ.colour s = kapF χ F →
      xv χ (mF χ F s) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (ZF χ F) (ω s) := by
  intro ω hω s hs
  exact bch_xv' cs hirr χ hRED hSC heven F ω hω s hs

end Exports

end VecApi

end F20
