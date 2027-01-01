/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Basic
public import Library.Base016.Main
public import Library.Base059.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Ncp

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem form_simpleRoot_eq_zero_of_commute (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    (h : Commute (cs.simple i) (cs.simple j)) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j) = 0 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [h.mul_pow, pow_two, pow_two, cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul]
  have hdvd : M i j ∣ 2 := by
    rw [← F16.Glue.orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  have h0 : M i j ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by norm_num)
  have hle : M i j ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  have hM : M i j = 2 := by omega
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  norm_num

/--  For a finset `T` of pairwise commuting simple reflections (any commutation proof:
the library's `hT`-term, a colour class's `χ.comm`-term, ...), `σ(c_T) v = v - Σ_{k ∈ T} 2 B(α_k, v) α_k` (the `α_k`,
`k ∈ T`, are pairwise orthogonal: `form_simpleRoot_eq_zero_of_commute`). -/
theorem noncommProd_apply (cs : CoxeterSystem M W) (T : Finset B)
    (comm : (T : Set B).Pairwise (Function.onFun Commute cs.simple)) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (T.noncommProd cs.simple comm) v =
      v - ∑ k ∈ T, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, F16.Glue.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      comm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have h0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a)
        (∑ k ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      have hc : Commute (cs.simple a) (cs.simple k) :=
        comm (Finset.mem_coe.mpr (Finset.mem_insert_self a S)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk)) hak
      rw [map_smul, form_simpleRoot_eq_zero_of_commute cs hak hc, smul_zero]
    have h1 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a)
        (v - ∑ k ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k) =
          F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, F16.Glue.geometricRepresentation_mul_apply,
      ih comm', F16.Glue.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

/-- a product of pairwise commuting simple reflections is an involution, `c_T c_T = 1`. -/
theorem noncommProd_mul_self (cs : CoxeterSystem M W) (T : Finset B)
    (comm : (T : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    T.noncommProd cs.simple comm * T.noncommProd cs.simple comm = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_mul]
  | insert a S ha ih =>
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      comm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have hc : Commute (cs.simple a) (S.noncommProd cs.simple comm') :=
      Finset.noncommProd_commute S cs.simple comm' (cs.simple a) (fun k hk =>
        comm (Finset.mem_coe.mpr (Finset.mem_insert_self a S)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk))
          (fun h => ha (h ▸ hk)))
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha]
    change cs.simple a * S.noncommProd cs.simple comm' * (cs.simple a * S.noncommProd cs.simple comm') = 1
    rw [hc.symm.mul_mul_mul_comm, cs.simple_mul_simple_self, ih comm', one_mul]

theorem form_root_self (cs : CoxeterSystem M W) {u : B →₀ ℝ} (hu : u ∈ F16.roots cs) :
    F16.CoxeterMatrix.geometricForm M u u = 1 := by
  obtain ⟨w, i, rfl⟩ := hu
  exact F16.Glue.geometricForm_root_self cs w i

/-- the root system is finite (finite `W`, finite `B`): `Φ` is the range of `(w, i) ↦ σ(w) α_i`. -/
theorem roots_finite [Finite B] [Finite W] (cs : CoxeterSystem M W) : (F16.roots cs).Finite := by
  have h : F16.roots cs ⊆
      Set.range (fun p : W × B => F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2)) := by
    rintro v ⟨w, i, rfl⟩
    exact ⟨(w, i), rfl⟩
  exact (Set.finite_range _).subset h

/-- the open chamber is non-empty (finite `W`): `z = Σ_i ω_i` has `B(α_i, z) = 1 > 0`. -/
theorem exists_openChamber [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    ∃ z : B →₀ ℝ, ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z := by
  classical
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt cs
  refine ⟨∑ i, ω i, fun j => ?_⟩
  have hω' : ∀ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω i) = if j = i then 1 else 0 :=
    fun i => hω i j
  rw [map_sum]
  simp only [hω', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  norm_num

end F70.Ncp
