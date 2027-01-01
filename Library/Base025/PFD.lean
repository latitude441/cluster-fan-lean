/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

namespace PFD

section Weights

variable {B : Type*} {M : CoxeterMatrix B}

/-- `B(α_i, Σ_t c_t ω_t) = c_i` for a family of fundamental weights `ω`. -/
theorem form_simpleRoot_sum_omega [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (c : B → ℝ) (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (∑ t, c t • ω t) = c i := by
  have hω' : ∀ t, CoxeterMatrix.geometricForm M (simpleRoot i) (ω t) = if i = t then 1 else 0 :=
    fun t => hω t i
  rw [map_sum]
  simp only [map_smul, hω', smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

end Weights

section Lift

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, every assignment `c : B → ℝ` of values on the simple roots is realised by a vector `z`: -/
theorem exists_form_simpleRoot_eq [Finite W] (cs : CoxeterSystem M W) (c : B → ℝ) :
    ∃ z : B →₀ ℝ, ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) z = c i := by
  classical
  have : Finite B := Glue.finite_index cs
  have := Fintype.ofFinite B
  obtain ⟨ω, hω⟩ := Glue.exists_isFundamentalWeights (M := M) cs
  exact ⟨∑ t, c t • ω t, fun i => form_simpleRoot_sum_omega hω c i⟩

/-- a vector `z` on the walls of `J` (`B(α_j, z) = 0`, `j ∈ J`) with
`B(α_i, z) > g i` for every `i ∉ J`. -/
theorem exists_lift [Finite W] (cs : CoxeterSystem M W) (J : Set B) (g : B → ℝ) :
    ∃ z : B →₀ ℝ, (∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) z = 0) ∧
      ∀ i, i ∉ J → g i < CoxeterMatrix.geometricForm M (simpleRoot i) z := by
  classical
  obtain ⟨z, hz⟩ := exists_form_simpleRoot_eq cs (fun i => if i ∈ J then 0 else g i + 1)
  refine ⟨z, fun j hj => ?_, fun i hi => ?_⟩
  · have h := hz j
    simp only [hj, ↓reduceIte] at h
    exact h
  · have h := hz i
    simp only [hi, ↓reduceIte] at h
    rw [h]
    linarith

/-- `x ∈ C̄_J` plus a vector `z` on the walls of `J` that beats `|B(α_i, x)|` off `J` lies in
the closed chamber `C̄ = C̄_univ`. -/
theorem add_mem_closedChamberOn_univ {J : Set B} {x z : B →₀ ℝ} (hx : x ∈ closedChamberOn M J)
    (hzJ : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) z = 0)
    (hz : ∀ i, i ∉ J →
      |CoxeterMatrix.geometricForm M (simpleRoot i) x| < CoxeterMatrix.geometricForm M (simpleRoot i) z) :
    x + z ∈ closedChamberOn M Set.univ := by
  refine (Glue.mem_closedChamberOn_iff _ _).2 fun i _ => ?_
  rw [map_add]
  by_cases hi : i ∈ J
  · rw [hzJ i hi, add_zero]
    exact hx i hi
  · have h1 := hz i hi
    have h2 := neg_abs_le (CoxeterMatrix.geometricForm M (simpleRoot i) x)
    linarith

/-- The walls of the lift: `J(x + z) = J ∩ J(x)` when `z` is on the walls of `J` and beats `|B(α_i, x)|` off `J`. -/
theorem wallIndices_add {J : Set B} {x z : B →₀ ℝ}
    (hzJ : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) z = 0)
    (hz : ∀ i, i ∉ J →
      |CoxeterMatrix.geometricForm M (simpleRoot i) x| < CoxeterMatrix.geometricForm M (simpleRoot i) z) :
    wallIndices M (x + z) = J ∩ wallIndices M x := by
  ext i
  simp only [wallIndices, Set.mem_ofPred_eq, Set.mem_inter_iff, map_add]
  by_cases hi : i ∈ J
  · rw [hzJ i hi, add_zero]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · have h1 := hz i hi
    have h2 := neg_abs_le (CoxeterMatrix.geometricForm M (simpleRoot i) x)
    constructor
    · intro h
      exfalso
      linarith
    · intro h
      exact absurd h.1 hi

end Lift

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and every `J ⊆ B`: every
`x ∈ V` is moved into `C̄_J` by some element of `W_J`. -/
theorem pfd_exists [Finite W] (cs : CoxeterSystem M W) (J : Set B) (x : B →₀ ℝ) :
    ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨ρ, hρ⟩ := exists_form_simpleRoot_eq cs (fun _ => (1 : ℝ))
  have hρ' : ∀ i, CoxeterMatrix.geometricForm M ρ (simpleRoot i) = 1 := fun i => by
    rw [Glue.geometricForm_comm]
    exact hρ i
  have hS : (Finset.univ.filter (· ∈ parabolic cs J)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subgroup.one_mem _⟩⟩
  obtain ⟨w, hwS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ parabolic cs J))
    (fun w => CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs w x)) hS
  have hw : w ∈ parabolic cs J := (Finset.mem_filter.1 hwS).2
  refine ⟨w, hw, (Glue.mem_closedChamberOn_iff _ _).2 fun j hj => ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hsw : cs.simple j * w ∈ Finset.univ.filter (· ∈ parabolic cs J) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Subgroup.mul_mem _ (Glue.simple_mem_parabolic cs hj) hw⟩
  have h1 : CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs (cs.simple j * w) x) ≤
      CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs w x) := hmax _ hsw
  have h2 : CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs (cs.simple j * w) x) =
      CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs w x) -
        2 * CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs w x) := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
      smul_eq_mul, hρ' j, mul_one]
  linarith

/-- For finite `W`: if `x ∈ C̄_J`, `w ∈ W_J` and
`σ(w) x ∈ C̄_J`, then `σ(w) x = x`. -/
theorem pfd_unique [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J) :
    CoxeterSystem.geometricRepresentation cs w x = x := by
  obtain ⟨z, hzJ, hzg⟩ := exists_lift cs J (fun i =>
    |CoxeterMatrix.geometricForm M (simpleRoot i) x| +
      |CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w x)|)
  have hz : CoxeterSystem.geometricRepresentation cs w z = z :=
    Glue.apply_eq_self_of_mem_parabolic cs hzJ hw
  have hx' : x + z ∈ closedChamberOn M Set.univ := by
    refine add_mem_closedChamberOn_univ hx hzJ fun i hi => ?_
    have h1 : |CoxeterMatrix.geometricForm M (simpleRoot i) x| +
        |CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w x)| <
          CoxeterMatrix.geometricForm M (simpleRoot i) z := hzg i hi
    have h2 := abs_nonneg
      (CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w x))
    linarith
  have hwxz : CoxeterSystem.geometricRepresentation cs w (x + z) =
      CoxeterSystem.geometricRepresentation cs w x + z := by
    rw [map_add, hz]
  have hy' : CoxeterSystem.geometricRepresentation cs w (x + z) ∈ closedChamberOn M Set.univ := by
    rw [hwxz]
    refine add_mem_closedChamberOn_univ hwx hzJ fun i hi => ?_
    have h1 : |CoxeterMatrix.geometricForm M (simpleRoot i) x| +
        |CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w x)| <
          CoxeterMatrix.geometricForm M (simpleRoot i) z := hzg i hi
    have h2 := abs_nonneg (CoxeterMatrix.geometricForm M (simpleRoot i) x)
    linarith
  have h := Glue.eq_of_mem_closedChamber cs hx' hy'
  rw [hwxz] at h
  exact add_right_cancel h

/-- For finite `W`, `x ∈ C̄_J` and `w ∈ W_J`:
`σ(w) x = x` iff `w ∈ W_{J ∩ J(x)}`, `J(x) = wallIndices M x`. -/
theorem pfd_stab [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (J ∩ wallIndices M x) := by
  obtain ⟨z, hzJ, hzg⟩ := exists_lift cs J (fun i => |CoxeterMatrix.geometricForm M (simpleRoot i) x|)
  have hz : CoxeterSystem.geometricRepresentation cs w z = z :=
    Glue.apply_eq_self_of_mem_parabolic cs hzJ hw
  have hzg' : ∀ i, i ∉ J →
      |CoxeterMatrix.geometricForm M (simpleRoot i) x| < CoxeterMatrix.geometricForm M (simpleRoot i) z :=
    fun i hi => hzg i hi
  have hx' : x + z ∈ closedChamberOn M Set.univ := add_mem_closedChamberOn_univ hx hzJ hzg'
  rw [← wallIndices_add hzJ hzg', ← Glue.fix_iff_mem_parabolic cs hx' w, map_add, hz]
  exact (add_left_inj z).symm

/-- For finite `W`: -/
theorem pfd_longest [Finite W] (cs : CoxeterSystem M W) {J : Set B} {u : W} {x : B →₀ ℝ} {j : B}
    (hu : IsLongest cs J u) (hx : x ∈ closedChamberOn M J) (hj : j ∈ J) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs u x) ≤ 0 := by
  obtain ⟨hu1, hu2⟩ := hu
  -- Tits' sign lemma: every `k ∈ J` is a right descent of `u`, so `σ(u) α_k` is nonpositive.
  have hneg : ∀ k ∈ J, ∀ l, CoxeterSystem.geometricRepresentation cs u (simpleRoot k) l ≤ 0 :=
    fun k hk => Glue.nonpos_of_length_gt cs u k (hu2 k hk)
  have huinv : u⁻¹ ∈ parabolic cs J := Subgroup.inv_mem _ hu1
  obtain ⟨β, hβ⟩ : ∃ β, β = CoxeterSystem.geometricRepresentation cs u⁻¹ (simpleRoot j) := ⟨_, rfl⟩
  have hβroot : β ∈ roots cs := ⟨u⁻¹, j, hβ.symm⟩
  -- `β = σ(u⁻¹) α_j` is supported in `J` (`W_J` moves only the coordinates in `J`).
  have hsupp : ∀ i, i ∉ J → β i = 0 := by
    intro i hi
    rw [hβ, Glue.parabolic_apply_apply_of_notMem cs huinv hi]
    exact Glue.simpleRoot_apply_of_ne (fun h => hi (h ▸ hj))
  have hsuppJ : ∀ k ∈ β.support, k ∈ J := by
    intro k hk
    by_contra hkJ
    exact (Finsupp.mem_support_iff.1 hk) (hsupp k hkJ)
  -- `β` is nonpositive: a nonnegative `β` would give `1 = (σ(u) β)_j ≤ 0`.
  have hβnonpos : ∀ i, β i ≤ 0 := by
    rcases (Glue.root_nonneg_or_nonpos cs β hβroot).1 with hnn | hnp
    · exfalso
      have h1 : CoxeterSystem.geometricRepresentation cs u β = simpleRoot j := by
        rw [hβ]
        exact Glue.geometricRepresentation_apply_inv_apply cs u _
      have h2 : CoxeterSystem.geometricRepresentation cs u β j ≤ 0 := by
        rw [Glue.apply_coord_eq_sum (CoxeterSystem.geometricRepresentation cs u) β j]
        exact Finset.sum_nonpos fun k hk =>
          mul_nonpos_of_nonneg_of_nonpos (hnn k) (hneg k (hsuppJ k hk) j)
      rw [h1, Glue.simpleRoot_apply_self] at h2
      norm_num at h2
    · exact hnp
  -- `B(α_j, σ(u) x) = B(σ(u⁻¹) α_j, x) = B(β, x) = Σ_k β_k B(α_k, x) ≤ 0`.
  have hform : CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs u x) =
      CoxeterMatrix.geometricForm M β x := by
    rw [← Glue.geometricForm_geometricRepresentation cs u⁻¹ (simpleRoot j)
      (CoxeterSystem.geometricRepresentation cs u x), Glue.geometricRepresentation_inv_apply_apply, hβ]
  rw [hform, Glue.form_eq_sum]
  exact Finset.sum_nonpos fun k hk =>
    mul_nonpos_of_nonpos_of_nonneg (hβnonpos k) (hx k (hsuppJ k hk))

end Exports

end PFD

end F25
