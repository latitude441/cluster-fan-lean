/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base024.Dual

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace OptV4

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The roots of a finite Coxeter system form a finite set (the image of `W × B`). -/
theorem roots_finite [Finite W] (cs : CoxeterSystem M W) : (roots cs).Finite := by
  have : Finite B := Glue.finite_index cs
  have h : roots cs = Set.range
      (fun p : W × B => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2)) := by
    ext β
    constructor
    · rintro ⟨w, i, rfl⟩
      exact ⟨(w, i), rfl⟩
    · rintro ⟨⟨w, i⟩, rfl⟩
      exact ⟨w, i, rfl⟩
  rw [h]
  exact Set.finite_range _

/-- some `v ∈ Z` lies on a root hyperplane `β^⊥` only if all of `Z`
does (choose `v ∈ Z` with the fewest roots orthogonal to it; if `β ⊥ v` but `β ⊥̸ z ∈ Z`, then `v + t z` for
a `t ≠ 0` off finitely many values is orthogonal to strictly fewer roots). -/
theorem exists_generic [Finite W] (cs : CoxeterSystem M W) (Z : Submodule ℝ (B →₀ ℝ)) :
    ∃ v ∈ Z, ∀ β ∈ roots cs, CoxeterMatrix.geometricForm M β v = 0 →
      ∀ z ∈ Z, CoxeterMatrix.geometricForm M β z = 0 := by
  classical
  have hRfin := roots_finite cs
  let N : (B →₀ ℝ) → Set (B →₀ ℝ) := fun v =>
    {β | β ∈ roots cs ∧ CoxeterMatrix.geometricForm M β v = 0}
  have hNfin : ∀ v, (N v).Finite := fun v => hRfin.subset (fun β hβ => hβ.1)
  have hex : ∃ n, ∃ v ∈ Z, (N v).ncard = n := ⟨_, 0, Z.zero_mem, rfl⟩
  obtain ⟨v0, hv0Z, hv0n⟩ := Nat.find_spec hex
  have hmin : ∀ v ∈ Z, Nat.find hex ≤ (N v).ncard := fun v hv => Nat.find_min' hex ⟨v, hv, rfl⟩
  refine ⟨v0, hv0Z, ?_⟩
  intro β hβ hβv0 z hz
  by_contra hβz
  let S : Set ℝ := insert 0 ((fun γ => -(CoxeterMatrix.geometricForm M γ v0) /
    CoxeterMatrix.geometricForm M γ z) '' roots cs)
  have hSfin : S.Finite := (hRfin.image _).insert 0
  obtain ⟨t, ht⟩ := hSfin.exists_notMem
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (Set.mem_insert 0 _)
  have hsub : N (v0 + t • z) ⊆ N v0 := by
    rintro γ ⟨hγ, hγv⟩
    refine ⟨hγ, ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at hγv
    by_contra hγv0
    have hγz : CoxeterMatrix.geometricForm M γ z ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hγv
      exact hγv0 hγv
    apply ht
    apply Set.mem_insert_of_mem
    refine ⟨γ, hγ, ?_⟩
    show -(CoxeterMatrix.geometricForm M γ v0) / CoxeterMatrix.geometricForm M γ z = t
    rw [div_eq_iff hγz]
    linarith
  have hβ1 : β ∉ N (v0 + t • z) := by
    rintro ⟨_, h⟩
    rw [map_add, map_smul, smul_eq_mul, hβv0, zero_add] at h
    exact (mul_ne_zero ht0 hβz) h
  have hβ0 : β ∈ N v0 := ⟨hβ, hβv0⟩
  have hlt : (N (v0 + t • z)).ncard < (N v0).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hβ1 (h ▸ hβ0)⟩) (hNfin v0)
  have := hmin (v0 + t • z) (Z.add_mem hv0Z (Z.smul_mem t hz))
  omega

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- check first: step 1 (every flat Fix(w) is conjugate to span(omega_T))"; -/
theorem exists_V4 [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (w : W) :
    ∃ (x : W) (T : Set B), LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) =
      Submodule.map (CoxeterSystem.geometricRepresentation cs x) (Submodule.span ℝ (ω '' T)) := by
  classical
  have : Finite B := Glue.finite_index cs
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨v0, hv0Z, hgen⟩ :=
    exists_generic cs (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1))
  have hv0fix : CoxeterSystem.geometricRepresentation cs w v0 = v0 := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv0Z
    exact hv0Z
  obtain ⟨y, hy⟩ := Glue.exists_mem_closedChamber cs v0
  generalize hp : CoxeterSystem.geometricRepresentation cs y v0 = p at hy
  have hge : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) p :=
    (Glue.mem_closedChamber_iff M p).1 hy
  refine ⟨y⁻¹, {i | 0 < CoxeterMatrix.geometricForm M (simpleRoot i) p}, ?_⟩
  have hwall : {i | CoxeterMatrix.geometricForm M (simpleRoot i) p = 0} =
      {i | 0 < CoxeterMatrix.geometricForm M (simpleRoot i) p}ᶜ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    constructor
    · intro h
      rw [h]
    · intro h
      exact le_antisymm h (hge i)
  have hfixp : CoxeterSystem.geometricRepresentation cs (y * w * y⁻¹) p = p := by
    rw [← hp, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply, hv0fix]
  have hpar : y * w * y⁻¹ ∈
      parabolic cs {i | 0 < CoxeterMatrix.geometricForm M (simpleRoot i) p}ᶜ := by
    rw [← hwall]
    exact (Glue.fix_iff_mem_parabolic cs hy _).1 hfixp
  have hfixω := (Glue.fixer_fundamentalWeights cs hω _ _).2 hpar
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_map]
    refine ⟨CoxeterSystem.geometricRepresentation cs y z, ?_,
      Glue.geometricRepresentation_inv_apply_apply cs y z⟩
    rw [Dual.eq_sum_fundamentalWeights M hω (CoxeterSystem.geometricRepresentation cs y z)]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : 0 < CoxeterMatrix.geometricForm M (simpleRoot i) p
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hip : CoxeterMatrix.geometricForm M (simpleRoot i) p = 0 :=
        le_antisymm (not_lt.1 hi) (hge i)
      have hβ : CoxeterSystem.geometricRepresentation cs y⁻¹ (simpleRoot i) ∈ roots cs :=
        ⟨y⁻¹, i, rfl⟩
      have h1 : CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs y⁻¹ (simpleRoot i)) v0 = 0 := by
        rw [← Glue.geometricForm_geometricRepresentation cs y,
          Glue.geometricRepresentation_apply_inv_apply, hp]
        exact hip
      have h2 := hgen _ hβ h1 z hz
      have h3 : CoxeterMatrix.geometricForm M (simpleRoot i)
          (CoxeterSystem.geometricRepresentation cs y z) = 0 := by
        rw [← Glue.geometricForm_geometricRepresentation cs y⁻¹,
          Glue.geometricRepresentation_inv_apply_apply]
        exact h2
      rw [h3, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
    have h := hfixω t ht
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply] at h
    have h' := congrArg (CoxeterSystem.geometricRepresentation cs y⁻¹) h
    rwa [Glue.geometricRepresentation_inv_apply_apply] at h'

end Exports

end OptV4

end F24
