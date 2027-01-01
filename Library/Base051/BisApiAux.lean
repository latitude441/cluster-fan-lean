/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Main
public import Library.Base009.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace BisApiAux

open F9

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## 1. Dihedral group identities -/

section Dihedral

variable {G : Type} [Group G] {a b : G}

/-- `a (a b)^n a = ((a b)^n)⁻¹` for involutions `a`, `b`. -/
theorem dih_conj_pow (ha : a * a = 1) (hb : b * b = 1) (n : ℕ) :
    a * (a * b) ^ n * a = ((a * b) ^ n)⁻¹ := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h1 : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, hai, hbi, ← mul_assoc, ha, one_mul]
  have h2 := conj_pow (i := n) (a := a) (b := a * b)
  rw [h1, hai, inv_pow] at h2
  exact h2.symm

/-- For `(a b)^(2j+1) = 1`: `b t = t a` with `t = (a b)^j a`. -/
theorem dih_odd_conj (ha : a * a = 1) (hb : b * b = 1) (j : ℕ) (hm : (a * b) ^ (2 * j + 1) = 1) :
    b * ((a * b) ^ j * a) = ((a * b) ^ j * a) * a := by
  have hb' : b = a * (a * b) := by rw [← mul_assoc, ha, one_mul]
  have h1 : (a * b) ^ j * (a * b) ^ (j + 1) = 1 := by
    rw [← pow_add, show j + (j + 1) = 2 * j + 1 by omega, hm]
  have h2 : ((a * b) ^ (j + 1))⁻¹ = (a * b) ^ j := inv_eq_of_mul_eq_one_left h1
  calc b * ((a * b) ^ j * a) = a * (a * b) * ((a * b) ^ j * a) := by rw [← hb']
    _ = a * (a * b) ^ (j + 1) * a := by rw [pow_succ']; simp only [mul_assoc]
    _ = ((a * b) ^ (j + 1))⁻¹ := dih_conj_pow ha hb (j + 1)
    _ = (a * b) ^ j := h2
    _ = ((a * b) ^ j * a) * a := by rw [mul_assoc, ha, mul_one]

/-- `(a b)^(2l) a` is the conjugate of `a` by `(a b)^l`. -/
theorem dih_refl_even (ha : a * a = 1) (hb : b * b = 1) (l : ℕ) :
    (a * b) ^ (l + l) * a = (a * b) ^ l * a * ((a * b) ^ l)⁻¹ := by
  rw [← dih_conj_pow ha hb l, pow_add]
  simp only [mul_assoc]
  rw [← mul_assoc a a, ha, one_mul]

/-- `(a b)^(2l+1) a` is the conjugate of `b` by `(a b)^l a`. -/
theorem dih_refl_odd (ha : a * a = 1) (hb : b * b = 1) (l : ℕ) :
    (a * b) ^ (l + l + 1) * a = ((a * b) ^ l * a) * b * ((a * b) ^ l * a)⁻¹ := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  rw [mul_inv_rev, hai, ← dih_conj_pow ha hb l, show l + l + 1 = (l + 1) + l by omega, pow_add, pow_succ]
  simp only [mul_assoc]
  rw [← mul_assoc a a, ha, one_mul]

end Dihedral

/-! ## 2. The reflection of an odd edge -/

/-- An odd edge `x - y` (`m_xy = 2j + 1`) gives `t ≠ 1` (the reflection `(s_x s_y)^j s_x`) fixing every `u` with
`B(α_x, u) + B(α_y, u) = 0`. -/
theorem odd_edge_refl (cs : CoxeterSystem M W) {x y : B} (hxy : x ≠ y) (hodd : Odd (M x y)) :
    ∃ t : W, t ≠ 1 ∧ ∀ u : B →₀ ℝ,
      CoxeterMatrix.geometricForm M (simpleRoot x) u + CoxeterMatrix.geometricForm M (simpleRoot y) u = 0 →
        CoxeterSystem.geometricRepresentation cs t u = u := by
  classical
  obtain ⟨j, hj⟩ := hodd
  have ha : cs.simple x * cs.simple x = 1 := cs.simple_mul_simple_self x
  have hb : cs.simple y * cs.simple y = 1 := cs.simple_mul_simple_self y
  have hm : (cs.simple x * cs.simple y) ^ (2 * j + 1) = 1 := by
    rw [← hj]; exact cs.simple_mul_simple_pow x y
  have hconj0 := dih_odd_conj ha hb j hm
  obtain ⟨q, k, hq⟩ : ∃ (q : W) (k : B),
      (cs.simple x * cs.simple y) ^ j * cs.simple x = q * cs.simple k * q⁻¹ := by
    obtain ⟨l, hl | hl⟩ := Nat.even_or_odd' j
    · exact ⟨_, x, by rw [hl, two_mul]; exact dih_refl_even ha hb l⟩
    · exact ⟨_, y, by rw [hl, two_mul]; exact dih_refl_odd ha hb l⟩
  rw [mul_assoc, ha, mul_one] at hconj0
  -- hconj0 : s_y * t = (s_x s_y)^j ; rewrite it as `s_y * t = t * s_x`
  have hconj : cs.simple y * (q * cs.simple k * q⁻¹) = (q * cs.simple k * q⁻¹) * cs.simple x := by
    rw [← hq, hconj0, mul_assoc, ha, mul_one]
  obtain ⟨β, hβ⟩ : ∃ β, β = CoxeterSystem.geometricRepresentation cs q (simpleRoot k) := ⟨_, rfl⟩
  have hroot : β ∈ roots cs := ⟨q, k, hβ.symm⟩
  have hrefl : ∀ u, CoxeterSystem.geometricRepresentation cs (q * cs.simple k * q⁻¹) u =
      u - (2 * CoxeterMatrix.geometricForm M β u) • β := by
    intro u; rw [hβ]; exact Glue.geometricRepresentation_conj_apply cs q k u
  obtain ⟨A, hA⟩ : ∃ A, A = CoxeterSystem.geometricRepresentation cs (q * cs.simple k * q⁻¹)
      (simpleRoot x) := ⟨_, rfl⟩
  -- `σ(s_y) A = -A`
  have hTa : CoxeterSystem.geometricRepresentation cs (cs.simple y) A = -A := by
    have e1 := Glue.geometricRepresentation_mul_apply cs (cs.simple y) (q * cs.simple k * q⁻¹)
      (simpleRoot x)
    have e2 := Glue.geometricRepresentation_mul_apply cs (q * cs.simple k * q⁻¹) (cs.simple x)
      (simpleRoot x)
    rw [hconj] at e1
    rw [hA, ← e1, e2, Glue.geometricRepresentation_simple_simpleRoot, map_neg]
  rw [Glue.geometricRepresentation_simple_apply] at hTa
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = CoxeterMatrix.geometricForm M (simpleRoot y) A := ⟨_, rfl⟩
  rw [← hlam] at hTa
  have hA2 : A = lam • simpleRoot y := by
    have h3 : (2 : ℝ) • A = (2 * lam) • simpleRoot y := by
      calc (2 : ℝ) • A = A - -A := by module
        _ = A - (A - (2 * lam) • simpleRoot y) := by rw [hTa]
        _ = (2 * lam) • simpleRoot y := by module
    calc A = (1 / 2 : ℝ) • ((2 : ℝ) • A) := by module
      _ = (1 / 2 : ℝ) • ((2 * lam) • simpleRoot y) := by rw [h3]
      _ = lam • simpleRoot y := by module
  -- `lam² = 1`
  have hl2 : lam * lam = 1 := by
    have h := Glue.geometricForm_root_self cs (q * cs.simple k * q⁻¹) x
    rw [← hA, hA2] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at h
    linear_combination h
  -- coordinates of `α_x - c β = lam α_y`
  have hx' := hrefl (simpleRoot x)
  rw [← hA, hA2] at hx'
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * CoxeterMatrix.geometricForm M β (simpleRoot x) := ⟨_, rfl⟩
  rw [← hc] at hx'
  have hcx : c * β x = 1 := by
    have h := DFunLike.congr_fun hx' x
    simp only [Finsupp.smul_apply, Finsupp.coe_sub, Pi.sub_apply, simpleRoot, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hxy, smul_eq_mul, mul_zero] at h
    linarith
  have hcy : c * β y = -lam := by
    have h := DFunLike.congr_fun hx' y
    simp only [Finsupp.smul_apply, Finsupp.coe_sub, Pi.sub_apply, simpleRoot, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Ne.symm hxy), smul_eq_mul, mul_one] at h
    linarith
  -- the sign of the root `β`
  have hnn : 0 ≤ β x * β y := by
    rcases (Glue.root_nonneg_or_nonpos cs β hroot).1 with h | h
    · exact mul_nonneg (h x) (h y)
    · exact mul_nonneg_of_nonpos_of_nonpos (h x) (h y)
  have hlam0 : lam ≤ 0 := by
    have h1 : (c * β x) * (c * β y) = (c * c) * (β x * β y) := by ring
    rw [hcx, hcy] at h1
    have h2 := mul_nonneg (mul_self_nonneg c) hnn
    linarith
  have hlam1 : lam = -1 := by
    have h3 : (lam + 1) * (lam - 1) = 0 := by linear_combination hl2
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hcx
    exact zero_ne_one hcx
  have hcβ : c • β = simpleRoot x + simpleRoot y := by
    rw [hlam1] at hx'
    calc c • β = simpleRoot x - (simpleRoot x - c • β) := by module
      _ = simpleRoot x - (-1 : ℝ) • simpleRoot y := by rw [hx']
      _ = simpleRoot x + simpleRoot y := by module
  refine ⟨q * cs.simple k * q⁻¹, ?_, ?_⟩
  · intro h1
    have h2 : simpleRoot x = lam • simpleRoot y := by
      rw [← hA2, hA, h1, Glue.geometricRepresentation_one_apply]
    have h := DFunLike.congr_fun h2 x
    simp [simpleRoot, Finsupp.single_eq_of_ne hxy] at h
  · intro u hu
    rw [hrefl u]
    have h4 : c * CoxeterMatrix.geometricForm M β u = 0 := by
      have h5 : CoxeterMatrix.geometricForm M (c • β) u = c * CoxeterMatrix.geometricForm M β u := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← h5, hcβ, map_add, LinearMap.add_apply]
      exact hu
    have h6 : CoxeterMatrix.geometricForm M β u = 0 := (mul_eq_zero.1 h4).resolve_left hc0
    rw [h6, mul_zero, zero_smul, sub_zero]

/-! ## 3. The plane of the class vectors -/

section Plane

variable [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ}

/-- `c_b (s yb + t yw) = (-s + 2 μ t) yb + t yw`. -/
theorem black_apply (hNz : (cosMatrix M).mulVec z = μ • z) (s t : ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true)
        (s • Plane.classVec χ z true + t • Plane.classVec χ z false) =
      (-s + 2 * μ * t) • Plane.classVec χ z true + t • Plane.classVec χ z false := by
  rw [map_add, Plane.prod_apply_classVec_self cs χ hNz true s,
    Plane.prod_apply_classVec_other cs χ hNz (by decide : false ≠ true) t]
  module

/-- `c_w (s yb + t yw) = s yb + (-t + 2 μ s) yw`. -/
theorem white_apply (hNz : (cosMatrix M).mulVec z = μ • z) (s t : ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (s • Plane.classVec χ z true + t • Plane.classVec χ z false) =
      s • Plane.classVec χ z true + (-t + 2 * μ * s) • Plane.classVec χ z false := by
  rw [map_add, Plane.prod_apply_classVec_other cs χ hNz (by decide : true ≠ false) s,
    Plane.prod_apply_classVec_self cs χ hNz false t]
  module

/-- The alternating words map the plane into itself, the two words of one length by swapped coordinates. -/
theorem alt_apply (hNz : (cosMatrix M).mulVec z = μ • z) (k : ℕ) :
    ∀ s t : ℝ, ∃ s' t' : ℝ,
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) k)
          (s • Plane.classVec χ z true + t • Plane.classVec χ z false) =
        s' • Plane.classVec χ z true + t' • Plane.classVec χ z false ∧
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) k)
          (t • Plane.classVec χ z true + s • Plane.classVec χ z false) =
        t' • Plane.classVec χ z true + s' • Plane.classVec χ z false := by
  induction k with
  | zero =>
    intro s t
    exact ⟨s, t, by rw [Glue.altProd_zero, Glue.geometricRepresentation_one_apply],
      by rw [Glue.altProd_zero, Glue.geometricRepresentation_one_apply]⟩
  | succ k ih =>
    intro s t
    obtain ⟨s1, t1, h1, h2⟩ := ih t s
    refine ⟨-t1 + 2 * μ * s1, s1, ?_, ?_⟩
    · rw [Glue.altProd_succ, Glue.geometricRepresentation_mul_apply, h2, black_apply χ hNz]
    · rw [Glue.altProd_succ, Glue.geometricRepresentation_mul_apply, h1, white_apply χ hNz]

/-- Coordinates of `s yb + t yw`. -/
theorem plane_apply (s t : ℝ) (k : B) :
    (s • Plane.classVec χ z true + t • Plane.classVec χ z false) k =
      if χ.colour k = true then s * z k else t * z k := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Plane.classVec_apply, Plane.classVec_apply]
  cases χ.colour k <;> simp

/-- `s yb + t yw` determines `(s, t)` (given a black and a white node). -/
theorem plane_inj (hz : ∀ i, 0 < z i) {x y : B} (hx : χ.colour x = true) (hy : χ.colour y = false)
    {s t s2 t2 : ℝ}
    (h : s • Plane.classVec χ z true + t • Plane.classVec χ z false =
      s2 • Plane.classVec χ z true + t2 • Plane.classVec χ z false) : s = s2 ∧ t = t2 := by
  have hyn : χ.colour y ≠ true := by rw [hy]; decide
  have hx' := DFunLike.congr_fun h x
  have hy' := DFunLike.congr_fun h y
  rw [plane_apply, plane_apply, if_pos hx, if_pos hx] at hx'
  rw [plane_apply, plane_apply, if_neg hyn, if_neg hyn] at hy'
  exact ⟨mul_right_cancel₀ (hz x).ne' hx', mul_right_cancel₀ (hz y).ne' hy'⟩

/-- `B(α_k, s yb + t yw)`. -/
theorem form_alpha_plane (hNz : (cosMatrix M).mulVec z = μ • z) (s t : ℝ) (k : B) :
    CoxeterMatrix.geometricForm M (simpleRoot k)
        (s • Plane.classVec χ z true + t • Plane.classVec χ z false) =
      if χ.colour k = true then (s - μ * t) * z k else (t - μ * s) * z k := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Plane.form_simpleRoot_classVec χ hNz,
    Plane.form_simpleRoot_classVec χ hNz]
  cases χ.colour k
  · simp only [Bool.false_eq_true, if_false, if_true]
    ring
  · simp only [Bool.true_eq_false, if_false, if_true]
    ring

/-- The form on the plane (`S = sqSum true = sqSum false`). -/
theorem form_plane_plane (hNz : (cosMatrix M).mulVec z = μ • z)
    (hSS : Plane.sqSum χ z false = Plane.sqSum χ z true) (a b c d : ℝ) :
    CoxeterMatrix.geometricForm M (a • Plane.classVec χ z true + b • Plane.classVec χ z false)
        (c • Plane.classVec χ z true + d • Plane.classVec χ z false) =
      Plane.sqSum χ z true * (a * c + b * d - μ * (a * d + b * c)) := by
  have hbb : CoxeterMatrix.geometricForm M (Plane.classVec χ z true) (Plane.classVec χ z true) =
      Plane.sqSum χ z true := by
    rw [Plane.form_classVec_classVec χ hNz, if_pos rfl, one_mul]
  have hbw : CoxeterMatrix.geometricForm M (Plane.classVec χ z true) (Plane.classVec χ z false) =
      -μ * Plane.sqSum χ z true := by
    rw [Plane.form_classVec_classVec χ hNz, if_neg (by decide)]
  have hwb : CoxeterMatrix.geometricForm M (Plane.classVec χ z false) (Plane.classVec χ z true) =
      -μ * Plane.sqSum χ z true := by
    rw [Plane.form_classVec_classVec χ hNz, if_neg (by decide), hSS]
  have hww : CoxeterMatrix.geometricForm M (Plane.classVec χ z false) (Plane.classVec χ z false) =
      Plane.sqSum χ z true := by
    rw [Plane.form_classVec_classVec χ hNz, if_pos rfl, one_mul, hSS]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hbb, hbw, hwb, hww]
  ring

end Plane

theorem mulVec_of_sum [Fintype B] [DecidableEq B] {z : B → ℝ} {μ : ℝ}
    (hN : ∀ i, ∑ j ∈ Finset.univ.erase i, Real.cos (Real.pi / (M i j : ℝ)) * z j = μ * z i) :
    (cosMatrix M).mulVec z = μ • z := by
  funext i
  rw [Plane.mulVec_apply', Pi.smul_apply, smul_eq_mul, ← hN i,
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), Plane.cosMatrix_apply, if_pos rfl, zero_mul,
    add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Plane.cosMatrix_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]

/-- `z_x ≠ z_y`. -/
theorem bis9 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : F9.IsIrreducible M)
    (χ : Bicolouring cs) (heven : Even χ.order) {z : B → ℝ} (hz : ∀ i, 0 < z i) {μ : ℝ}
    (hNz : (cosMatrix M).mulVec z = μ • z) {x y : B} (hx : χ.colour x = true) (hy : χ.colour y = false)
    (hodd : Odd (M x y)) : z x ≠ z y := by
  intro hzxy
  have hyn : χ.colour y ≠ true := by rw [hy]; decide
  have hxy : x ≠ y := by
    rintro rfl
    exact hyn hx
  have hadj : (coxeterGraph M).Adj x y := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨hxy, Or.inl ?_⟩
    intro h2
    rw [h2] at hodd
    exact absurd hodd (by decide)
  obtain ⟨a, b, hP⟩ := Plane.isPlane_of_perron cs χ hz hNz hx hy hadj
  have hμ0 := hP.mu_pos
  have hμ1 := hP.mu_lt_one
  have hS : 0 < Plane.sqSum χ z true := Plane.sqSum_pos χ hz hx
  have hSS : Plane.sqSum χ z false = Plane.sqSum χ z true := by
    have h1 := Plane.form_classVec_classVec χ hNz true false
    have h2 := Plane.form_classVec_classVec χ hNz false true
    rw [Glue.geometricForm_comm, h2] at h1
    simp only [Bool.false_eq_true, ite_false, Bool.true_eq_false] at h1
    have hμ' : -μ ≠ 0 := neg_ne_zero.2 hμ0.ne'
    exact mul_left_cancel₀ hμ' h1
  -- the chamber point `v = yb + yw`
  have hv : (1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false ∈ openChamber M := by
    simp only [openChamber, Set.mem_setOf_eq]
    intro k
    rw [form_alpha_plane χ hNz]
    split_ifs <;> exact mul_pos (by linarith) (hz k)

  have hAW := lemmaAW_word cs hirr χ
  obtain ⟨s', t', h1, h2⟩ := alt_apply χ hNz χ.order 1 1
  rw [hAW.1] at h1
  rw [hAW.2] at h2
  have hst : s' = t' := (plane_inj χ hz hx hy (h1.symm.trans h2)).1
  rw [← hst] at h1
  have hs1 : s' ≠ 1 := by
    intro h
    rw [h] at h1
    have h3 : longest cs Set.univ = 1 := Glue.eq_one_of_mem_openChamber cs hv (by rw [h1]; exact hv)
    have : Nonempty B := ⟨x⟩
    exact Glue.longest_ne_one cs h3

  obtain ⟨n, hn⟩ := heven
  obtain ⟨s1, t1, hg1, hg2⟩ := alt_apply χ hNz n 1 1
  have hw0 := hAW.1
  rw [hn, Word.altProd_add] at hw0
  have hK : ∃ K : W, altProd (χ.prod true) (χ.prod false) n * K = longest cs Set.univ ∧
      CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs K
            ((1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false))
          ((1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false) =
        Plane.sqSum χ z true * ((1 - μ) * (s1 + t1)) := by
    by_cases hev : Even n
    · rw [if_pos hev, if_pos hev] at hw0
      refine ⟨_, hw0, ?_⟩
      rw [hg1, form_plane_plane χ hNz hSS]
      ring
    · rw [if_neg hev, if_neg hev] at hw0
      refine ⟨_, hw0, ?_⟩
      rw [hg2, form_plane_plane χ hNz hSS]
      ring
  obtain ⟨K, hgK, hKf⟩ := hK
  have hiso := Glue.geometricForm_geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) n)
    (CoxeterSystem.geometricRepresentation cs K
      ((1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false))
    ((1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false)
  rw [← Glue.geometricRepresentation_mul_apply, hgK, h1, hg1, form_plane_plane χ hNz hSS, hKf] at hiso
  have hsum : s1 + t1 = 0 := by
    have h4 : Plane.sqSum χ z true * ((s' - 1) * ((1 - μ) * (s1 + t1))) = 0 := by
      linear_combination hiso
    have h5 : (1 - μ) * (s1 + t1) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hS.ne')).resolve_left (sub_ne_zero.2 hs1)
    exact (mul_eq_zero.1 h5).resolve_left (by linarith : (0 : ℝ) < 1 - μ).ne'
  -- (C) the odd-edge reflection fixes `σ(g) v`
  obtain ⟨t, ht1, htfix⟩ := odd_edge_refl cs hxy hodd
  have hfix : CoxeterSystem.geometricRepresentation cs t
      (s1 • Plane.classVec χ z true + t1 • Plane.classVec χ z false) =
      s1 • Plane.classVec χ z true + t1 • Plane.classVec χ z false := by
    apply htfix
    rw [form_alpha_plane χ hNz, form_alpha_plane χ hNz, if_pos hx, if_neg hyn, hzxy,
      show t1 = -s1 by linarith]
    ring
  -- (D) `g⁻¹ t g` fixes the chamber point `v`
  have hfixv : CoxeterSystem.geometricRepresentation cs
      ((altProd (χ.prod true) (χ.prod false) n)⁻¹ * t * altProd (χ.prod true) (χ.prod false) n)
      ((1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false) =
      (1 : ℝ) • Plane.classVec χ z true + (1 : ℝ) • Plane.classVec χ z false := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hg1, hfix, ← hg1,
      Glue.geometricRepresentation_inv_apply_apply]
  have h6 : (altProd (χ.prod true) (χ.prod false) n)⁻¹ * t * altProd (χ.prod true) (χ.prod false) n = 1 :=
    Glue.eq_one_of_mem_openChamber cs hv (by rw [hfixv]; exact hv)
  apply ht1
  calc t = altProd (χ.prod true) (χ.prod false) n *
        ((altProd (χ.prod true) (χ.prod false) n)⁻¹ * t * altProd (χ.prod true) (χ.prod false) n) *
        (altProd (χ.prod true) (χ.prod false) n)⁻¹ := by group
    _ = 1 := by rw [h6, mul_one, mul_inv_cancel]

end BisApiAux

end F51
