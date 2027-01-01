/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace P3Api

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

theorem cos_ge_of_four_le (m : ℝ) (hm : 4 ≤ m) : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / m) := by
  rw [← Real.cos_pi_div_four]
  have hm0 : 0 < m := by linarith
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact div_nonneg Real.pi_pos.le hm0.le
  · linarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

theorem four_le_of_ne (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3) : (4 : ℝ) ≤ (n : ℝ) := by
  have : 4 ≤ n := by omega
  exact_mod_cast this

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem p3 [Finite W] (cs : CoxeterSystem M W) (x y z : B) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : M x y ≠ 2) (h2 : M y z ≠ 2) (h3 : M x z = 2) : M x y = 3 ∨ M y z = 3 := by
  by_contra hcon
  have h4 : M x y ≠ 3 := fun h => hcon (Or.inl h)
  have h5 : M y z ≠ 3 := fun h => hcon (Or.inr h)
  have hxy4 : (4 : ℝ) ≤ (M x y : ℝ) :=
    four_le_of_ne _ (F16.Glue.coxeterMatrix_ne_zero cs x y) (M.off_diagonal x y hxy) h1 h4
  have hyz4 : (4 : ℝ) ≤ (M y z : ℝ) :=
    four_le_of_ne _ (F16.Glue.coxeterMatrix_ne_zero cs y z) (M.off_diagonal y z hyz) h2 h5
  have c1 := cos_ge_of_four_le _ hxy4
  have c2 := cos_ge_of_four_le _ hyz4
  have hB : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) =
      -Real.cos (Real.pi / M i j) := fun i j => F16.Glue.geometricForm_simpleRoot_simpleRoot i j
  have hBs : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
    fun i => F16.Glue.geometricForm_simpleRoot_self i
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hxz' : Real.cos (Real.pi / (M x z : ℝ)) = 0 := by
    rw [h3]
    push_cast
    exact Real.cos_pi_div_two
  set v : B →₀ ℝ := simpleRoot x + Real.sqrt 2 • simpleRoot y + simpleRoot z with hv
  have hvx : v x = 1 := by
    simp [hv, F16.simpleRoot, Ne.symm hxy, Ne.symm hxz]
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0, Finsupp.zero_apply] at hvx
    exact zero_ne_one hvx
  have key : F16.CoxeterMatrix.geometricForm M v v =
      4 - 2 * Real.sqrt 2 * (Real.cos (Real.pi / M x y) + Real.cos (Real.pi / M y z)) := by
    simp only [hv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [F16.Glue.geometricForm_comm (simpleRoot y) (simpleRoot x),
      F16.Glue.geometricForm_comm (simpleRoot z) (simpleRoot x),
      F16.Glue.geometricForm_comm (simpleRoot z) (simpleRoot y),
      hBs x, hBs y, hBs z, hB x y, hB x z, hB y z, hxz']
    linear_combination hsq
  have hpos := F16.Glue.geometricForm_pos cs v hvne
  rw [key] at hpos
  nlinarith [mul_le_mul_of_nonneg_left c1 hs2.le, mul_le_mul_of_nonneg_left c2 hs2.le]

end Exports

end P3Api

end F51
