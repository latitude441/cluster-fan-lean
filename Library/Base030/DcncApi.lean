/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Glue
public import Library.Base030.Shared
public import Library.Base030.VocApi
public import Library.Base030.ZetaApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace DcncApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section DcncHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(s_i) v = v - 2 B(α_i, v) α_i`. -/
theorem dc_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.geometricRepresentation_simple_apply cs i v

/-- `s_i` fixes every `v` with `B(α_i, v) = 0`. -/
theorem dc_simple_fix (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ)
    (h : CoxeterMatrix.geometricForm M (simpleRoot i) v = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v = v := by
  rw [dc_simple_apply, h, mul_zero, zero_smul, sub_zero]

/-- The coefficient pairing `B(ω_k, v) = v_k`. -/
theorem dc_form_omega [DecidableEq B] (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (v : B →₀ ℝ) : CoxeterMatrix.geometricForm M (ω k) v = v k := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · rw [map_zero, Finsupp.zero_apply]
  · intro f g hf hg
    rw [map_add, hf, hg, Finsupp.add_apply]
  · intro a r
    have e : Finsupp.single a r = r • simpleRoot a := by
      unfold simpleRoot
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, Glue.geometricForm_comm, hω k a, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold simpleRoot
    rw [Finsupp.single_apply]

/-- `B(u, σ(w) v) = B(σ(w⁻¹) u, v)`. -/
theorem dc_form_rep_right (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w⁻¹ u) v := by
  rw [← Glue.geometricForm_geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ u) v,
    ← Glue.geometricRepresentation_mul_apply, mul_inv_cancel, Glue.geometricRepresentation_one_apply]

/-- The class formula on a fundamental weight of the colour `e`: `σ(c_e) ω_i = ω_i - 2 α_i`. -/
theorem dc_prod_omega_same [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
  rw [Glue.prod_apply, Finset.sum_eq_single i]
  · rw [hω i i, if_pos rfl, mul_one]
  · intro j _ hji
    rw [hω i j, if_neg hji, mul_zero, zero_smul]
  · intro hi'
    exact (hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim

/-- The class formula on a fundamental weight of the other colour: `σ(c_e) ω_i = ω_i`. -/
theorem dc_prod_omega_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i := by
  rw [Glue.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hi (Finset.mem_filter.mp hj).2
  rw [hω i j, if_neg hji, mul_zero, zero_smul]

/-- `σ(s_t) ω_t = σ(c_{colour t}) ω_t` (both are `ω_t - 2 α_t`). -/
theorem dc_simple_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple t) (ω t) =
      CoxeterSystem.geometricRepresentation cs (χ.prod (χ.colour t)) (ω t) := by
  rw [dc_simple_apply, hω t t, if_pos rfl, mul_one, dc_prod_omega_same cs χ ω hω t (χ.colour t) rfl]

/-- A class product on a simple root of its own colour: `σ(c_{colour t}) α_t = -α_t`. -/
theorem dc_prod_simpleRoot_same [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod (χ.colour t)) (simpleRoot t) = -simpleRoot t := by
  have hself : CoxeterMatrix.geometricForm M (simpleRoot t) (simpleRoot t) = 1 :=
    F20.Glue.geometricForm_simpleRoot_self t
  rw [Glue.prod_apply, Finset.sum_eq_single t]
  · rw [hself]
    module
  · intro i hi hit
    rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hit (Finset.mem_filter.mp hi).2, mul_zero,
      zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

/-- Group identity: `c^(n+1) (c^n)⁻¹ b = a` for `c = a b`, `b² = 1`. -/
theorem dc_grp1 (a b : W) (hb : b * b = 1) (n : ℕ) : (a * b) ^ (n + 1) * (((a * b) ^ n)⁻¹ * b) = a := by
  rw [pow_succ', mul_assoc (a * b) ((a * b) ^ n), mul_inv_cancel_left, mul_assoc, hb, mul_one]

/-- Group identity: `c^m (c^k b) = c^(m+k) b`. -/
theorem dc_grp3 (a b : W) (m k : ℕ) : (a * b) ^ m * ((a * b) ^ k * b) = (a * b) ^ (m + k) * b := by
  rw [← mul_assoc, ← pow_add]

/-- Group identity: `(c^n)⁻¹ (c^n)⁻¹ = (c^(2n))⁻¹`. -/
theorem dc_grp4 (c : W) (n : ℕ) : (c ^ n)⁻¹ * (c ^ n)⁻¹ = (c ^ (2 * n))⁻¹ := by
  rw [← mul_inv_rev, ← pow_add, two_mul]

/-- Group identity: `c^m b (c^k)⁻¹ = c^(m+k) b` for `c = a b` with `a² = b² = 1`. -/
theorem dc_grp5 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m k : ℕ) :
    (a * b) ^ m * b * ((a * b) ^ k)⁻¹ = (a * b) ^ (m + k) * b := by
  rw [mul_assoc, F20.VecApi.grp_black1 a b ha hb k, ← mul_assoc, ← pow_add]

/-- Group identity: `c^(m+1) b a = c^m` for `c = a b` with `a² = b² = 1`. -/
theorem dc_grp6 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    (a * b) ^ (m + 1) * b * a = (a * b) ^ m := by
  rw [pow_succ, mul_assoc ((a * b) ^ m) (a * b) b, mul_assoc a b b, hb, mul_one, mul_assoc, ha, mul_one]

/-- Group identity: `c^N b = b (c^N)⁻¹` for `c = a b` with `a² = b² = 1`. -/
theorem dc_grp7 (a b : W) (ha : a * a = 1) (hb : b * b = 1) (N : ℕ) :
    (a * b) ^ N * b = b * ((a * b) ^ N)⁻¹ :=
  (F20.VecApi.grp_black1 a b ha hb N).symm

/--
`B(α_t, σ(c^N c_w) ω_t) = -[c^N α_t : α_t]`. -/
theorem dc_fix_white [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false) (N : ℕ)
    (hN : (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ N) (simpleRoot t)) t = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ N * χ.prod false) (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ N * χ.prod false) (ω t) := by
  apply dc_simple_fix
  rw [dc_grp7 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false) N,
    Glue.geometricRepresentation_mul_apply, dc_form_rep_right cs (χ.prod false),
    inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ false)]
  have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot t) = -simpleRoot t := by
    have := dc_prod_simpleRoot_same cs χ t
    rwa [ht] at this
  rw [h1, map_neg, LinearMap.neg_apply, dc_form_rep_right, inv_inv, Glue.geometricForm_comm,
    dc_form_omega ω hω t, hN, neg_zero]

/-- CAP-LIN's coefficient condition makes `s_t` fix `c^(-N) ω_t`. -/
theorem dc_fix_black [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (N : ℕ)
    (hN : (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ N) (simpleRoot t)) t = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ N)⁻¹ (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ N)⁻¹ (ω t) := by
  apply dc_simple_fix
  rw [dc_form_rep_right, inv_inv, Glue.geometricForm_comm, dc_form_omega ω hω t, hN]

/-- `σ(c^E s_t c^(n+1)) (σ((c^n)⁻¹ c_w) ω_t) = σ(c^E c_w) ω_t`. -/
theorem dc_W_a [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false) (E n : ℕ) :
    CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ E * cs.simple t * (χ.prod true * χ.prod false) ^ (n + 1))
        (CoxeterSystem.geometricRepresentation cs (((χ.prod true * χ.prod false) ^ n)⁻¹ * χ.prod false) (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ E * χ.prod false) (ω t) := by
  rw [← Glue.geometricRepresentation_mul_apply, mul_assoc _ ((χ.prod true * χ.prod false) ^ (n + 1)),
    dc_grp1 _ _ (Glue.prod_mul_self cs χ false) n, Glue.geometricRepresentation_mul_apply,
    dc_prod_omega_other cs χ ω hω t true (by rw [ht]; decide), Glue.geometricRepresentation_mul_apply,
    dc_simple_omega cs χ ω hω t, ht, ← Glue.geometricRepresentation_mul_apply]

/-- if `s_t` fixes `c^(2(n+1)) c_w ω_t` then
`σ(c^E s_t c^(n+1)) (σ(c^(n+1) c_w) ω_t) = σ(c^(E + 2(n+1)) c_w) ω_t`. -/
theorem dc_W_b [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (t : B) (E n : ℕ)
    (hfix : CoxeterSystem.geometricRepresentation cs (cs.simple t)
        (CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (2 * (n + 1)) * χ.prod false) (ω t)) =
      CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (2 * (n + 1)) * χ.prod false) (ω t)) :
    CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ E * cs.simple t * (χ.prod true * χ.prod false) ^ (n + 1))
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (n + 1) * χ.prod false) (ω t)) =
      CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ (E + 2 * (n + 1)) * χ.prod false) (ω t) := by
  rw [← Glue.geometricRepresentation_mul_apply, mul_assoc _ ((χ.prod true * χ.prod false) ^ (n + 1)),
    dc_grp3, ← two_mul, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hfix,
    ← Glue.geometricRepresentation_mul_apply, dc_grp3]

/-- if `s_t` fixes `c^(-2(n+1)) ω_t` then
`σ(c^E c_w s_t (c^(n+1))⁻¹) (σ((c^(n+1))⁻¹) ω_t) = σ(c^(E + 2(n+1))) ω_t`. -/
theorem dc_B_a [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true) (E n : ℕ)
    (hfix : CoxeterSystem.geometricRepresentation cs (cs.simple t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (2 * (n + 1)))⁻¹ (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (2 * (n + 1)))⁻¹ (ω t)) :
    CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ E * χ.prod false * cs.simple t *
          ((χ.prod true * χ.prod false) ^ (n + 1))⁻¹)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (n + 1))⁻¹ (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (E + 2 * (n + 1))) (ω t) := by
  rw [← Glue.geometricRepresentation_mul_apply, mul_assoc _ ((χ.prod true * χ.prod false) ^ (n + 1))⁻¹,
    dc_grp4, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hfix,
    ← Glue.geometricRepresentation_mul_apply,
    dc_grp5 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false),
    Glue.geometricRepresentation_mul_apply,
    dc_prod_omega_other cs χ ω hω t false (by rw [ht]; decide)]

/-- `σ(c^(E+1) c_w s_t (c^(n+1))⁻¹) (σ(c^(n+1)) ω_t) = σ(c^E) ω_t`. -/
theorem dc_B_b [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true) (E n : ℕ) :
    CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ (E + 1) * χ.prod false * cs.simple t *
          ((χ.prod true * χ.prod false) ^ (n + 1))⁻¹)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (n + 1)) (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ E) (ω t) := by
  rw [← Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, Glue.geometricRepresentation_mul_apply,
    dc_simple_omega cs χ ω hω t, ht, ← Glue.geometricRepresentation_mul_apply,
    dc_grp6 _ _ (Glue.prod_mul_self cs χ true) (Glue.prod_mul_self cs χ false)]

theorem dc_q_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    qWalk χ t (k + 1) = tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k) := rfl

theorem dc_q_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) :
    qWalk χ t 0 = -simpleRoot t := rfl

/-- The forward step: `τ_{e_k} q(k) = q(k+1)`. -/
theorem dc_fwd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) (e : Bool)
    (he : (if k % 2 = 0 then χ.colour t else !χ.colour t) = e) :
    tauC χ e (qWalk χ t k) = qWalk χ t (k + 1) := by
  rw [dc_q_succ, he]

/-- The backward step: `τ_{e_k} q(k+1) = q(k)`. -/
theorem dc_back [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (k : ℕ)
    (e : Bool) (he : (if k % 2 = 0 then χ.colour t else !χ.colour t) = e) :
    tauC χ e (qWalk χ t (k + 1)) = qWalk χ t k := by
  have := qWalk_back cs χ t k
  rwa [he] at this

theorem dc_e_even {x : Bool} {k : ℕ} (hk : k % 2 = 0) : (if k % 2 = 0 then x else !x) = x := if_pos hk

theorem dc_e_odd {x : Bool} {k : ℕ} (hk : k % 2 = 1) : (if k % 2 = 0 then x else !x) = !x :=
  if_neg (by omega)

theorem dc_R_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = tauC χ true (tauC χ false a) := (tau_eq cs χ).2.1 a

/-- White `t`: `R q(2a) = q(2a+2)`. -/
theorem dc_wR_even [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = false) (a : ℕ) :
    Rphi χ (qWalk χ t (2 * a)) = qWalk χ t (2 * a + 1 + 1) := by
  rw [dc_R_eq, dc_fwd χ t (2 * a) false (by rw [dc_e_even (by omega), ht]),
    dc_fwd χ t (2 * a + 1) true (by rw [dc_e_odd (by omega), ht, Bool.not_false])]

/-- White `t`: `R q(2a+3) = q(2a+1)`. -/
theorem dc_wR_odd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = false) (a : ℕ) :
    Rphi χ (qWalk χ t (2 * a + 1 + 1 + 1)) = qWalk χ t (2 * a + 1) := by
  rw [dc_R_eq, dc_back cs χ t (2 * a + 1 + 1) false (by rw [dc_e_even (by omega), ht]),
    dc_back cs χ t (2 * a + 1) true (by rw [dc_e_odd (by omega), ht, Bool.not_false])]

/-- White `t`: `R q(1) = q(0)`. -/
theorem dc_wR_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = false) :
    Rphi χ (qWalk χ t 1) = qWalk χ t 0 := by
  rw [dc_R_eq, dc_back cs χ t 0 false (by rw [dc_e_even (by omega), ht]), dc_q_zero,
    tauC_of_mem χ true t (by rw [ht]; decide)]

/-- Black `t`: `R q(2a+1) = q(2a+3)`. -/
theorem dc_bR_odd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = true) (a : ℕ) :
    Rphi χ (qWalk χ t (2 * a + 1)) = qWalk χ t (2 * a + 1 + 1 + 1) := by
  rw [dc_R_eq, dc_fwd χ t (2 * a + 1) false (by rw [dc_e_odd (by omega), ht, Bool.not_true]),
    dc_fwd χ t (2 * a + 1 + 1) true (by rw [dc_e_even (by omega), ht])]

/-- Black `t`: `R q(2a+2) = q(2a)`. -/
theorem dc_bR_even [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = true) (a : ℕ) :
    Rphi χ (qWalk χ t (2 * a + 1 + 1)) = qWalk χ t (2 * a) := by
  rw [dc_R_eq, dc_back cs χ t (2 * a + 1) false (by rw [dc_e_odd (by omega), ht, Bool.not_true]),
    dc_back cs χ t (2 * a) true (by rw [dc_e_even (by omega), ht])]

/-- Black `t`: `R q(0) = q(1)`. -/
theorem dc_bR_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = true) :
    Rphi χ (qWalk χ t 0) = qWalk χ t 1 := by
  rw [dc_R_eq, dc_q_zero, tauC_of_mem χ false t (by rw [ht]; decide), ← dc_q_zero χ t,
    dc_fwd χ t 0 true (by rw [dc_e_even (by omega), ht])]

/-- White `t`: `R^m q(2a) = q(2(a+m))`. -/
theorem dc_wR_up [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = false) (a m : ℕ) :
    (Rphi χ)^[m] (qWalk χ t (2 * a)) = qWalk χ t (2 * (a + m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (a + (m + 1)) = 2 * (a + m) + 1 + 1 by ring, Function.iterate_succ_apply', ih,
      dc_wR_even cs χ t ht (a + m)]

/-- White `t`: `R^m q(2(a+m)+1) = q(2a+1)`. -/
theorem dc_wR_down [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = false) (m : ℕ) :
    ∀ a, (Rphi χ)^[m] (qWalk χ t (2 * (a + m) + 1)) = qWalk χ t (2 * a + 1) := by
  induction m with
  | zero => intro a; rfl
  | succ m ih =>
    intro a
    rw [Function.iterate_succ_apply, show 2 * (a + (m + 1)) + 1 = 2 * (a + m) + 1 + 1 + 1 by ring,
      dc_wR_odd cs χ t ht (a + m), ih a]

/-- White `t`: `R^(n+1) q(2n+1) = q(0)`. -/
theorem dc_wR_toA [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = false) (n : ℕ) :
    (Rphi χ)^[n + 1] (qWalk χ t (2 * n + 1)) = qWalk χ t 0 := by
  have h := dc_wR_down cs χ t ht n 0
  rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add] at h
  rw [Function.iterate_succ_apply', h, dc_wR_one cs χ t ht]

/-- Black `t`: `R^m q(2a+1) = q(2(a+m)+1)`. -/
theorem dc_bR_up [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = true) (a m : ℕ) :
    (Rphi χ)^[m] (qWalk χ t (2 * a + 1)) = qWalk χ t (2 * (a + m) + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (a + (m + 1)) + 1 = 2 * (a + m) + 1 + 1 + 1 by ring, Function.iterate_succ_apply', ih,
      dc_bR_odd cs χ t ht (a + m)]

/-- Black `t`: `R^m q(2(a+m)) = q(2a)`. -/
theorem dc_bR_down [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = true) (m : ℕ) :
    ∀ a, (Rphi χ)^[m] (qWalk χ t (2 * (a + m))) = qWalk χ t (2 * a) := by
  induction m with
  | zero => intro a; rfl
  | succ m ih =>
    intro a
    rw [Function.iterate_succ_apply, show 2 * (a + (m + 1)) = 2 * (a + m) + 1 + 1 by ring,
      dc_bR_even cs χ t ht (a + m), ih a]

/-- Black `t`: `R^n q(2n) = q(0)` and `R^(n+1) q(2n) = q(1)`. -/
theorem dc_bR_toA [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    (ht : χ.colour t = true) (n : ℕ) :
    (Rphi χ)^[n] (qWalk χ t (2 * n)) = qWalk χ t 0 ∧
      (Rphi χ)^[n + 1] (qWalk χ t (2 * n)) = qWalk χ t 1 := by
  have h := dc_bR_down cs χ t ht n 0
  rw [Nat.zero_add, Nat.mul_zero] at h
  exact ⟨h, by rw [Function.iterate_succ_apply', h, dc_bR_zero cs χ t ht]⟩

/-- White `t`: `q(2m) = -σ(c^m) α_t` for `2m ≤ h + 1` (linear steps). -/
theorem dc_wq_vec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) (ht : χ.colour t = false) :
    ∀ m, 2 * m ≤ χ.order + 1 →
      qWalk χ t (2 * m) =
        -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot t) := by
  intro m
  induction m with
  | zero => intro _; rw [pow_zero, Glue.geometricRepresentation_one_apply]; rfl
  | succ m ih =>
    intro hm
    have h1 := qWalk_step cs hirr χ t (2 * m) (by omega)
    have h2 := qWalk_step cs hirr χ t (2 * m + 1) (by omega)
    rw [dc_e_even (by omega), ht] at h1
    rw [dc_e_odd (by omega), ht, Bool.not_false] at h2
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h2, h1, ih (by omega), map_neg, map_neg,
      ← Glue.geometricRepresentation_mul_apply, ← Glue.geometricRepresentation_mul_apply, ← pow_succ']

/-- Black `t`: `q(2m+1) = σ(c^m) α_t` for `2m + 1 ≤ h + 1` (linear steps). -/
theorem dc_bq_vec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) (ht : χ.colour t = true) :
    ∀ m, 2 * m + 1 ≤ χ.order + 1 →
      qWalk χ t (2 * m + 1) =
        CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot t) := by
  intro m
  induction m with
  | zero => intro _; rw [pow_zero, Glue.geometricRepresentation_one_apply]; exact qWalk_one cs χ t
  | succ m ih =>
    intro hm
    have h1 := qWalk_step cs hirr χ t (2 * m + 1) (by omega)
    have h2 := qWalk_step cs hirr χ t (2 * m + 1 + 1) (by omega)
    rw [dc_e_odd (by omega), ht, Bool.not_true] at h1
    rw [dc_e_even (by omega), ht] at h2
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, h2, h1, ih (by omega),
      ← Glue.geometricRepresentation_mul_apply, ← Glue.geometricRepresentation_mul_apply, ← pow_succ']

theorem dc_simpleRoot_pos (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ positiveRoots cs :=
  F20.TauApi.TauInt.simpleRoot_mem_positiveRoots cs i

theorem dc_simpleRoot_self (i : B) : (simpleRoot i) i = 1 := by
  unfold simpleRoot
  rw [Finsupp.single_eq_same]

/-- the pair `{q(2n+1), q(2n+2)}` compatible gives `[c^(2(n+1)) α_t : α_t] = 0`
(move it by `R^(n+1)` to `(-α_t, q(4n+4))`, then `ifr22`). -/
theorem dc_caplin_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (t : B) (ht : χ.colour t = false) (n : ℕ) (hn : 2 * (n + 1) + 1 ≤ (χ.order + 2) / 2)
    (hc : Compat χ (qWalk χ t (2 * n + 1)) (qWalk χ t (2 * (n + 1)))) :
    (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (2 * (n + 1)))
      (simpleRoot t)) t = 0 := by
  have hL : 0 < (χ.order + 2) / 2 := by omega
  have h := (compat_iterate_iff cs χ hL hRL (n + 1) (qWalk_mem_aPos cs χ t _)
    (qWalk_mem_aPos cs χ t _)).2 hc
  rw [dc_wR_toA cs χ t ht n, dc_wR_up cs χ t ht (n + 1) (n + 1), dc_q_zero] at h
  have hpos : qWalk χ t (2 * (n + 1 + (n + 1))) ∈ positiveRoots cs := by
    have := (path_P cs hirr χ t).1 (2 * (n + 1 + (n + 1)) + 1) (by omega) (by omega)
    rwa [show 2 * (n + 1 + (n + 1)) + 1 - 1 = 2 * (n + 1 + (n + 1)) by omega] at this
  have h2 := ((ifr22 cs hirr χ).2.1 t _ hpos).1 h
  rw [dc_wq_vec cs hirr χ t ht (n + 1 + (n + 1)) (by omega), Finsupp.neg_apply, neg_eq_zero,
    show n + 1 + (n + 1) = 2 * (n + 1) by ring] at h2
  exact h2

/-- the pair `{q(2n+2), q(2n+3)}` compatible gives `[c^(2(n+1)) α_t : α_t] = 0`. -/
theorem dc_caplin_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (t : B) (ht : χ.colour t = true) (n : ℕ) (hn : 2 * (n + 1) + 1 + 1 ≤ (χ.order + 2) / 2)
    (hc : Compat χ (qWalk χ t (2 * (n + 1))) (qWalk χ t (2 * (n + 1) + 1))) :
    (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (2 * (n + 1)))
      (simpleRoot t)) t = 0 := by
  have hL : 0 < (χ.order + 2) / 2 := by omega
  have h := (compat_iterate_iff cs χ hL hRL (n + 1) (qWalk_mem_aPos cs χ t _)
    (qWalk_mem_aPos cs χ t _)).2 hc
  rw [(dc_bR_toA cs χ t ht (n + 1)).1, dc_bR_up cs χ t ht (n + 1) (n + 1), dc_q_zero] at h
  have hpos : qWalk χ t (2 * (n + 1 + (n + 1)) + 1) ∈ positiveRoots cs := by
    have := (path_P cs hirr χ t).1 (2 * (n + 1 + (n + 1)) + 1 + 1) (by omega) (by omega)
    rwa [show 2 * (n + 1 + (n + 1)) + 1 + 1 - 1 = 2 * (n + 1 + (n + 1)) + 1 by omega] at this
  have h2 := ((ifr22 cs hirr χ).2.1 t _ hpos).1 h
  rw [dc_bq_vec cs hirr χ t ht (n + 1 + (n + 1)) (by omega),
    show n + 1 + (n + 1) = 2 * (n + 1) by ring] at h2
  exact h2

theorem dc_xw_even [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false)
    (m : ℕ) (hm : 2 * m + 1 ≤ χ.order + 2) :
    xv χ (qWalk χ t (2 * m)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω t) := by
  have := ((path_V cs hirr χ ω hω t m).1 ht).1 hm
  rwa [show 2 * m + 1 - 1 = 2 * m by omega] at this

theorem dc_xw_odd [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = false)
    (m : ℕ) (hm : 2 * m + 2 ≤ χ.order + 2) :
    xv χ (qWalk χ t (2 * m + 1)) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t)) := by
  have := ((path_V cs hirr χ ω hω t m).1 ht).2 hm
  rwa [show 2 * m + 2 - 1 = 2 * m + 1 by omega] at this

theorem dc_xb_even [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true)
    (m : ℕ) (hm : 2 * m + 1 ≤ χ.order + 2) :
    xv χ (qWalk χ t (2 * m)) = -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m)⁻¹ (ω t)) := by
  have := ((path_V cs hirr χ ω hω t m).2 ht).1 hm
  rwa [show 2 * m + 1 - 1 = 2 * m by omega] at this

theorem dc_xb_odd [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (ht : χ.colour t = true)
    (m : ℕ) (hm : 2 * m + 2 ≤ χ.order + 2) :
    xv χ (qWalk χ t (2 * m + 1)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ m) (ω t) := by
  have := ((path_V cs hirr χ ω hω t m).2 ht).2 hm
  rwa [show 2 * m + 2 - 1 = 2 * m + 1 by omega] at this

/-- `e = zetaExp χ = ⌊L / 2⌋`: `2e ≤ L ≤ 2e + 1`. -/
theorem dc_zetaExp_bounds [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    2 * zetaExp χ ≤ (χ.order + 2) / 2 ∧ (χ.order + 2) / 2 ≤ 2 * zetaExp χ + 1 := by
  unfold zetaExp
  split_ifs with h <;> omega

theorem dc_E3_of {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : V →ₗ[ℝ] V) (X1 X2 Y1 Y2 : V) (ε : ℝ)
    (hε : ε ≠ 0) (h1 : φ X1 = ε • Y1) (h2 : φ X2 = -(ε • Y2)) :
    (∃ s : ℝ, s ≠ 0 ∧ φ (X1 - X2) = s • (Y1 + Y2)) ∧ (∃ s : ℝ, s ≠ 0 ∧ φ (X1 + X2) = s • (Y1 - Y2)) := by
  refine ⟨⟨ε, hε, ?_⟩, ⟨ε, hε, ?_⟩⟩
  · rw [map_sub, h1, h2]; module
  · rw [map_add, h1, h2]; module

theorem dc_E3_of' {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : V →ₗ[ℝ] V) (X1 X2 Y1 Y2 : V) (ε : ℝ)
    (hε : ε ≠ 0) (h1 : φ X1 = ε • Y2) (h2 : φ X2 = -(ε • Y1)) :
    (∃ s : ℝ, s ≠ 0 ∧ φ (X1 - X2) = s • (Y1 + Y2)) ∧ (∃ s : ℝ, s ≠ 0 ∧ φ (X1 + X2) = s • (Y1 - Y2)) := by
  refine ⟨⟨ε, hε, ?_⟩, ⟨-ε, neg_ne_zero.mpr hε, ?_⟩⟩
  · rw [map_sub, h1, h2]; module
  · rw [map_add, h1, h2]; module

/-- the S-cap pair `(q(2n+1), q(2n+2))` on the walk from a white `t`
(`2(n+1) ≤ L - 1`); `g = c^E s_t c^(n+1)` with `e = E + n + 1`. -/
theorem dc_main_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (t : B) (ht : χ.colour t = false) (n : ℕ) (hn : 2 * (n + 1) + 1 ≤ (χ.order + 2) / 2)
    (hc : Compat χ (qWalk χ t (2 * n + 1)) (qWalk χ t (2 * (n + 1)))) :
    ∃ g : W,
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g
          (xv χ (qWalk χ t (2 * n + 1)) - xv χ (qWalk χ t (2 * (n + 1)))) =
        s • (xv χ (zeta χ (qWalk χ t (2 * n + 1))) + xv χ (zeta χ (qWalk χ t (2 * (n + 1)))))) ∧
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g
          (xv χ (qWalk χ t (2 * n + 1)) + xv χ (qWalk χ t (2 * (n + 1)))) =
        s • (xv χ (zeta χ (qWalk χ t (2 * n + 1))) - xv χ (zeta χ (qWalk χ t (2 * (n + 1)))))) := by
  classical
  obtain ⟨ω, hω⟩ := exists_isFundamentalWeights cs
  obtain ⟨he1, he2⟩ := dc_zetaExp_bounds χ
  obtain ⟨E, hE⟩ : ∃ E, zetaExp χ = E + (n + 1) := ⟨zetaExp χ - (n + 1), by omega⟩
  have hz1 : zeta χ (qWalk χ t (2 * n + 1)) = qWalk χ t (2 * E) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * n + 1)) = _
    rw [hE, Function.iterate_add_apply, dc_wR_toA cs χ t ht n]
    have := dc_wR_up cs χ t ht 0 E
    rwa [Nat.mul_zero, Nat.zero_add] at this
  have hz2 : zeta χ (qWalk χ t (2 * (n + 1))) = qWalk χ t (2 * (n + 1 + (E + (n + 1)))) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * (n + 1))) = _
    rw [hE, dc_wR_up cs χ t ht (n + 1) (E + (n + 1))]
  have hfix := dc_fix_white cs χ ω hω t ht (2 * (n + 1)) (dc_caplin_white cs hirr χ hRL t ht n hn hc)
  rw [hz1, hz2]
  refine ⟨(χ.prod true * χ.prod false) ^ E * cs.simple t * (χ.prod true * χ.prod false) ^ (n + 1),
    dc_E3_of _ _ _ _ _ (-1) (by norm_num) ?_ ?_⟩
  · rw [dc_xw_odd cs hirr χ ω hω t ht n (by omega), dc_xw_even cs hirr χ ω hω t ht E (by omega), map_neg,
      map_smul, dc_W_a cs χ ω hω t ht E n]
    module
  · rw [dc_xw_even cs hirr χ ω hω t ht (n + 1) (by omega),
      dc_xw_even cs hirr χ ω hω t ht (n + 1 + (E + (n + 1))) (by omega), map_smul, dc_W_b cs χ ω t E n hfix,
      show E + 2 * (n + 1) = n + 1 + (E + (n + 1)) by ring]
    module

/-- the S-cap pair `(q(2n+2), q(2n+3))` on the walk from a black `t`
(`2(n+1) + 1 ≤ L - 1`); `g = c^(E+1) c_w s_t (c^(n+1))⁻¹` with `e = E + n + 2`. -/
theorem dc_main_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (t : B) (ht : χ.colour t = true) (n : ℕ) (hn : 2 * (n + 1) + 1 + 1 ≤ (χ.order + 2) / 2)
    (hc : Compat χ (qWalk χ t (2 * (n + 1))) (qWalk χ t (2 * (n + 1) + 1))) :
    ∃ g : W,
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g
          (xv χ (qWalk χ t (2 * (n + 1))) - xv χ (qWalk χ t (2 * (n + 1) + 1))) =
        s • (xv χ (zeta χ (qWalk χ t (2 * (n + 1)))) + xv χ (zeta χ (qWalk χ t (2 * (n + 1) + 1))))) ∧
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g
          (xv χ (qWalk χ t (2 * (n + 1))) + xv χ (qWalk χ t (2 * (n + 1) + 1))) =
        s • (xv χ (zeta χ (qWalk χ t (2 * (n + 1)))) - xv χ (zeta χ (qWalk χ t (2 * (n + 1) + 1))))) := by
  classical
  obtain ⟨ω, hω⟩ := exists_isFundamentalWeights cs
  obtain ⟨he1, he2⟩ := dc_zetaExp_bounds χ
  obtain ⟨E, hE⟩ : ∃ E, zetaExp χ = E + (n + 1 + 1) := ⟨zetaExp χ - (n + 1 + 1), by omega⟩
  have hz1 : zeta χ (qWalk χ t (2 * (n + 1))) = qWalk χ t (2 * E + 1) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * (n + 1))) = _
    rw [hE, Function.iterate_add_apply, (dc_bR_toA cs χ t ht (n + 1)).2]
    have := dc_bR_up cs χ t ht 0 E
    rwa [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at this
  have hz2 : zeta χ (qWalk χ t (2 * (n + 1) + 1)) = qWalk χ t (2 * (n + 1 + (E + (n + 1 + 1))) + 1) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * (n + 1) + 1)) = _
    rw [hE, dc_bR_up cs χ t ht (n + 1) (E + (n + 1 + 1))]
  have hfix := dc_fix_black cs χ ω hω t (2 * (n + 1)) (dc_caplin_black cs hirr χ hRL t ht n hn hc)
  rw [hz1, hz2]
  refine ⟨(χ.prod true * χ.prod false) ^ (E + 1) * χ.prod false * cs.simple t *
      ((χ.prod true * χ.prod false) ^ (n + 1))⁻¹,
    dc_E3_of' _ _ _ _ _ (-1) (by norm_num) ?_ ?_⟩
  · rw [dc_xb_even cs hirr χ ω hω t ht (n + 1) (by omega),
      dc_xb_odd cs hirr χ ω hω t ht (n + 1 + (E + (n + 1 + 1))) (by omega), map_neg, map_smul,
      dc_B_a cs χ ω hω t ht (E + 1) n hfix, show E + 1 + 2 * (n + 1) = n + 1 + (E + (n + 1 + 1)) by ring]
    module
  · rw [dc_xb_odd cs hirr χ ω hω t ht (n + 1) (by omega), dc_xb_odd cs hirr χ ω hω t ht E (by omega),
      map_smul, dc_B_b cs χ ω hω t ht E n]
    module

theorem dc_pair_symm [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (r r' : B →₀ ℝ)
    (H : ∃ g : W,
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (xv χ r - xv χ r') =
        s • (xv χ (zeta χ r) + xv χ (zeta χ r'))) ∧
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (xv χ r + xv χ r') =
        s • (xv χ (zeta χ r) - xv χ (zeta χ r')))) :
    ∃ g : W,
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (xv χ r' - xv χ r) =
        s • (xv χ (zeta χ r') + xv χ (zeta χ r))) ∧
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (xv χ r' + xv χ r) =
        s • (xv χ (zeta χ r') - xv χ (zeta χ r))) := by
  obtain ⟨g, ⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩ := H
  refine ⟨g, ⟨-s1, neg_ne_zero.mpr hs1, ?_⟩, ⟨-s2, neg_ne_zero.mpr hs2, ?_⟩⟩
  · rw [show xv χ r' - xv χ r = -(xv χ r - xv χ r') by abel, map_neg, h1]
    module
  · rw [show xv χ r' + xv χ r = xv χ r + xv χ r' by abel, h2]
    module

/-- The walk is a palindrome when `ι t = t`: `q(h + 1 - k) = q(k)`. -/
theorem dc_pal [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (t : B) (k : ℕ)
    (hk : k ≤ χ.order + 1) :
    qWalk χ t (χ.order + 1 - k) = qWalk χ t k := by
  have h := twPath_b cs hirr χ t (k + 1) (by omega) (by omega)
  rw [opp_eq_self_of_neg cs hneg t, show k + 1 - 1 = k by omega,
    show χ.order + 3 - (k + 1) - 1 = χ.order + 1 - k by omega] at h
  exact h

/-- Every almost positive root is `q(k)` on some walk with `k ≤ L - 1` (path_E + the palindrome). -/
theorem dc_locate [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (r : B →₀ ℝ)
    (hr : r ∈ aPos cs) :
    ∃ t k, k + 1 ≤ (χ.order + 2) / 2 ∧ qWalk χ t k = r := by
  obtain ⟨H, hH⟩ := order_even_of_neg cs hirr χ hneg
  obtain ⟨t, j, hj1, hj2, hq⟩ := (path_E cs hirr χ).1 r hr
  by_cases hjL : j ≤ (χ.order + 2) / 2
  · exact ⟨t, j - 1, by omega, hq⟩
  · refine ⟨t, χ.order + 1 - (j - 1), by omega, ?_⟩
    rw [dc_pal cs hirr χ hneg t (j - 1) (by omega), hq]

/-- `F^ = dualF χ S` on `Φ_{≥-1}` for `L` even: `τ_b`. -/
theorem dc_dualF_even [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : (χ.order + 2) / 2 % 2 = 0) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    Flab χ (dualF χ Refl.S) a = tauC χ true a := by
  have hd : dualF χ Refl.S = Refl.S := by
    unfold dualF
    rw [if_pos hL]
  rw [hd]
  exact flab_eq_tauC cs χ Refl.S a ha

/-- `F^ = dualF χ S` on `Φ_{≥-1}` for `L` odd: `τ_w`. -/
theorem dc_dualF_odd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : (χ.order + 2) / 2 % 2 = 1) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    Flab χ (dualF χ Refl.S) a = tauC χ false a := by
  have hd : dualF χ Refl.S = Refl.SR := by
    unfold dualF
    rw [if_neg (by omega)]
    all_goals rfl
  rw [hd]
  exact flab_eq_tauC cs χ Refl.SR a ha

/-- `F^ (ζ q(2n+1)) = ζ q(2n+2)` (the two images are
`q(2E)` and `q(2E + 4n + 4)`; one step of `F^` from `q(2E)` and the palindrome `q(h + 1 - k) = q(k)` meet). -/
theorem dc_zflab_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (t : B) (ht : χ.colour t = false) (n : ℕ) (hn : 2 * (n + 1) + 1 ≤ (χ.order + 2) / 2) :
    Flab χ (dualF χ Refl.S) (zeta χ (qWalk χ t (2 * n + 1))) = zeta χ (qWalk χ t (2 * (n + 1))) := by
  obtain ⟨H, hH⟩ := order_even_of_neg cs hirr χ hneg
  obtain ⟨he1, he2⟩ := dc_zetaExp_bounds χ
  obtain ⟨E, hE⟩ : ∃ E, zetaExp χ = E + (n + 1) := ⟨zetaExp χ - (n + 1), by omega⟩
  have hz1 : zeta χ (qWalk χ t (2 * n + 1)) = qWalk χ t (2 * E) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * n + 1)) = _
    rw [hE, Function.iterate_add_apply, dc_wR_toA cs χ t ht n]
    have := dc_wR_up cs χ t ht 0 E
    rwa [Nat.mul_zero, Nat.zero_add] at this
  have hz2 : zeta χ (qWalk χ t (2 * (n + 1))) = qWalk χ t (2 * (n + 1 + (E + (n + 1)))) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * (n + 1))) = _
    rw [hE, dc_wR_up cs χ t ht (n + 1) (E + (n + 1))]
  rw [hz1, hz2]
  rcases Nat.mod_two_eq_zero_or_one ((χ.order + 2) / 2) with hL | hL
  · obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    rw [dc_dualF_even cs χ hL _ (qWalk_mem_aPos cs χ t _), show 2 * (E' + 1) = 2 * E' + 1 + 1 by ring,
      dc_back cs χ t (2 * E' + 1) true (by rw [dc_e_odd (by omega), ht, Bool.not_false]),
      ← dc_pal cs hirr χ hneg t (2 * E' + 1) (by omega)]
    congr 1
    omega
  · rw [dc_dualF_odd cs χ hL _ (qWalk_mem_aPos cs χ t _),
      dc_fwd χ t (2 * E) false (by rw [dc_e_even (by omega), ht]),
      ← dc_pal cs hirr χ hneg t (2 * E + 1) (by omega)]
    congr 1
    omega

/-- `F^ (ζ q(2n+2)) = ζ q(2n+3)`. -/
theorem dc_zflab_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (t : B) (ht : χ.colour t = true) (n : ℕ) (hn : 2 * (n + 1) + 1 + 1 ≤ (χ.order + 2) / 2) :
    Flab χ (dualF χ Refl.S) (zeta χ (qWalk χ t (2 * (n + 1)))) = zeta χ (qWalk χ t (2 * (n + 1) + 1)) := by
  obtain ⟨H, hH⟩ := order_even_of_neg cs hirr χ hneg
  obtain ⟨he1, he2⟩ := dc_zetaExp_bounds χ
  obtain ⟨E, hE⟩ : ∃ E, zetaExp χ = E + (n + 1 + 1) := ⟨zetaExp χ - (n + 1 + 1), by omega⟩
  have hz1 : zeta χ (qWalk χ t (2 * (n + 1))) = qWalk χ t (2 * E + 1) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * (n + 1))) = _
    rw [hE, Function.iterate_add_apply, (dc_bR_toA cs χ t ht (n + 1)).2]
    have := dc_bR_up cs χ t ht 0 E
    rwa [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at this
  have hz2 : zeta χ (qWalk χ t (2 * (n + 1) + 1)) = qWalk χ t (2 * (n + 1 + (E + (n + 1 + 1))) + 1) := by
    show (Rphi χ)^[zetaExp χ] (qWalk χ t (2 * (n + 1) + 1)) = _
    rw [hE, dc_bR_up cs χ t ht (n + 1) (E + (n + 1 + 1))]
  rw [hz1, hz2]
  rcases Nat.mod_two_eq_zero_or_one ((χ.order + 2) / 2) with hL | hL
  · rw [dc_dualF_even cs χ hL _ (qWalk_mem_aPos cs χ t _),
      dc_back cs χ t (2 * E) true (by rw [dc_e_even (by omega), ht]),
      ← dc_pal cs hirr χ hneg t (2 * E) (by omega)]
    congr 1
    omega
  · rw [dc_dualF_odd cs χ hL _ (qWalk_mem_aPos cs χ t _),
      dc_fwd χ t (2 * E + 1) false (by rw [dc_e_odd (by omega), ht, Bool.not_true]),
      ← dc_pal cs hirr χ hneg t (2 * E + 1 + 1) (by omega)]
    congr 1
    omega

theorem dc_lines_of_pair' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (r : B →₀ ℝ)
    (hz : Flab χ (dualF χ Refl.S) (zeta χ r) = zeta χ (Flab χ Refl.S r))
    (H : ∃ g : W,
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (xv χ r - xv χ (Flab χ Refl.S r)) =
        s • (xv χ (zeta χ r) + xv χ (zeta χ (Flab χ Refl.S r)))) ∧
      (∃ s : ℝ, s ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (xv χ r + xv χ (Flab χ Refl.S r)) =
        s • (xv χ (zeta χ r) - xv χ (zeta χ (Flab χ Refl.S r))))) :
    ∃ g : W,
      (∃ t : ℝ, t ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (dCap χ Refl.S r) =
        t • sCap χ (dualF χ Refl.S) (zeta χ r)) ∧
      (∃ t : ℝ, t ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (sCap χ Refl.S r) =
        t • dCap χ (dualF χ Refl.S) (zeta χ r)) := by
  obtain ⟨g, h1, h2⟩ := H
  refine ⟨g, ?_, ?_⟩
  · unfold dCap sCap
    rw [hz]
    exact h1
  · unfold dCap sCap
    rw [hz]
    exact h2

end DcncHelpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem dcnc_lines [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (hROT : ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) :
    ∀ r, IsFCap χ Refl.S r → ∃ g : W,
      (∃ t : ℝ, t ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (dCap χ Refl.S r) =
        t • sCap χ (dualF χ Refl.S) (zeta χ r)) ∧
      (∃ t : ℝ, t ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (sCap χ Refl.S r) =
        t • dCap χ (dualF χ Refl.S) (zeta χ r)) := by
  intro r hr
  classical
  have hFS : ∀ a, Flab χ Refl.S a = tauC χ true a := fun a => (tau_eq cs χ).1 a
  have hsub : ({r, Flab χ Refl.S r} : Finset (B →₀ ℝ)) ⊆ aPos cs :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hr.2).1
  have hra : r ∈ aPos cs := hsub (Finset.mem_insert_self _ _)
  have hcomp1 : Compat χ r (Flab χ Refl.S r) :=
    (Finset.mem_filter.mp hr.2).2 r (Finset.mem_insert_self _ _) _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm hr.1)
  have hcomp2 : Compat χ (Flab χ Refl.S r) r :=
    (Finset.mem_filter.mp hr.2).2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) r
      (Finset.mem_insert_self _ _) hr.1
  obtain ⟨H, hH⟩ := order_even_of_neg cs hirr χ hneg
  have hend : ∀ t (m : ℕ), m + 1 = (χ.order + 2) / 2 → qWalk χ t (m + 1) = qWalk χ t m := by
    intro t m hm
    rw [← dc_pal cs hirr χ hneg t m (by omega)]
    congr 1
    omega
  have hnc : ∀ t, χ.colour t = true → ¬ Compat χ (qWalk χ t 0) (qWalk χ t 1) := by
    intro t _ h
    rw [dc_q_zero, qWalk_one cs χ t] at h
    have := ((ifr22 cs hirr χ).2.1 t _ (dc_simpleRoot_pos cs t)).1 h
    rw [dc_simpleRoot_self] at this
    exact one_ne_zero this
  have hzm : ∀ a ∈ aPos cs, zeta χ a ∈ aPos cs := fun a ha => Rphi_iterate_mem cs χ (zetaExp χ) a ha
  obtain ⟨t, k, hk, rfl⟩ := dc_locate cs hirr χ hneg r hra
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩ <;> cases hc : χ.colour t
  · -- white, even position `2n`
    rcases n with _ | n
    · exfalso
      apply hr.1
      rw [hFS, show 2 * 0 = 0 from rfl, dc_q_zero, tauC_of_mem χ true t (by rw [hc]; decide)]
    · have hF : Flab χ Refl.S (qWalk χ t (2 * (n + 1))) = qWalk χ t (2 * n + 1) := by
        rw [hFS, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
          dc_back cs χ t (2 * n + 1) true (by rw [dc_e_odd (by omega), hc, Bool.not_false])]
      rw [hF] at hcomp2
      refine dc_lines_of_pair' χ _ ?_ ?_
      · rw [hF, ← dc_zflab_white cs hirr χ hneg t hc n (by omega),
          flab_flab cs χ _ _ (hzm _ (qWalk_mem_aPos cs χ t _))]
      · rw [hF]
        exact dc_pair_symm χ _ _ (dc_main_white cs hirr χ hRL t hc n (by omega) hcomp2)
  · -- black, even position `2n`
    rcases n with _ | n
    · exfalso
      have hF : Flab χ Refl.S (qWalk χ t (2 * 0)) = qWalk χ t 1 := by
        rw [hFS]
        exact dc_fwd χ t 0 true (by rw [dc_e_even (by omega), hc])
      rw [hF] at hcomp1
      exact hnc t hc hcomp1
    · have hF : Flab χ Refl.S (qWalk χ t (2 * (n + 1))) = qWalk χ t (2 * (n + 1) + 1) := by
        rw [hFS]
        exact dc_fwd χ t (2 * (n + 1)) true (by rw [dc_e_even (by omega), hc])
      by_cases hb : 2 * (n + 1) + 1 + 1 ≤ (χ.order + 2) / 2
      · rw [hF] at hcomp1
        refine dc_lines_of_pair' χ _ ?_ ?_
        · rw [hF]
          exact dc_zflab_black cs hirr χ hneg t hc n hb
        · rw [hF]
          exact dc_main_black cs hirr χ hRL t hc n hb hcomp1
      · exfalso
        apply hr.1
        rw [hF, hend t (2 * (n + 1)) (by omega)]
  · -- white, odd position `2n+1`
    have hF : Flab χ Refl.S (qWalk χ t (2 * n + 1)) = qWalk χ t (2 * (n + 1)) := by
      rw [hFS, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      exact dc_fwd χ t (2 * n + 1) true (by rw [dc_e_odd (by omega), hc, Bool.not_false])
    by_cases hb : 2 * (n + 1) + 1 ≤ (χ.order + 2) / 2
    · rw [hF] at hcomp1
      refine dc_lines_of_pair' χ _ ?_ ?_
      · rw [hF]
        exact dc_zflab_white cs hirr χ hneg t hc n hb
      · rw [hF]
        exact dc_main_white cs hirr χ hRL t hc n hb hcomp1
    · exfalso
      apply hr.1
      rw [hF, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, hend t (2 * n + 1) (by omega)]
  · -- black, odd position `2n+1`
    have hF : Flab χ Refl.S (qWalk χ t (2 * n + 1)) = qWalk χ t (2 * n) := by
      rw [hFS]
      exact dc_back cs χ t (2 * n) true (by rw [dc_e_even (by omega), hc])
    rcases n with _ | n
    · exfalso
      rw [hF] at hcomp2
      exact hnc t hc hcomp2
    · rw [hF] at hcomp2
      refine dc_lines_of_pair' χ _ ?_ ?_
      · rw [hF, ← dc_zflab_black cs hirr χ hneg t hc n (by omega),
          flab_flab cs χ _ _ (hzm _ (qWalk_mem_aPos cs χ t _))]
      · rw [hF]
        exact dc_pair_symm χ _ _ (dc_main_black cs hirr χ hRL t hc n (by omega) hcomp2)

end Exports

end DcncApi

end F30
