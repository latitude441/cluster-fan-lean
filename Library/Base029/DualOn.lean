/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace DualOn

section Coords

variable {B : Type*}

/-- A combination `∑_{k ∈ J} c_k α_k` of the simple roots of `J` has coordinate `0` off `J`. -/
theorem sum_apply_of_notMem (J : Set B) [Fintype J] (c : J → ℝ) {l : B} (hl : l ∉ J) :
    (∑ k : J, c k • simpleRoot (k : B)) l = 0 := by
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hlk : l ≠ (k : B) := by
    intro h
    apply hl
    rw [h]
    exact k.2
  rw [Finsupp.smul_apply, Glue.simpleRoot_apply_of_ne hlk, smul_zero]

/-- A combination `∑_{k ∈ J} c_k α_k` of the simple roots of `J` has coordinate `c_l` at `l ∈ J`. -/
theorem sum_apply_coe (J : Set B) [Fintype J] (c : J → ℝ) (l : J) :
    (∑ k : J, c k • simpleRoot (k : B)) (l : B) = c l := by
  rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single l]
  · rw [Finsupp.smul_apply, Glue.simpleRoot_apply_self, smul_eq_mul, mul_one]
  · intro k hk
    have hlk : (l : B) ≠ (k : B) := fun h => hk (Subtype.ext h.symm)
    rw [Finsupp.smul_apply, Glue.simpleRoot_apply_of_ne hlk, smul_zero]

end Coords

section Surj

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- PD-J, surjective form: for finite `W`, every `J ⊆ B` and every target `g : J → ℝ` there is a vector supported in
`J` whose labels `B(α_j, v)`, `j ∈ J`, are `g j` (the label map on `V_J` is injective by PD-J, hence surjective). -/
theorem exists_labels [Finite W] (cs : CoxeterSystem M W) (J : Set B) (g : J → ℝ) :
    ∃ v : B →₀ ℝ, (∀ k, v k ≠ 0 → k ∈ J) ∧
      ∀ j : J, CoxeterMatrix.geometricForm M (simpleRoot (j : B)) v = g j := by
  have : Finite B := Glue.finite_index cs
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨L, hL⟩ : ∃ L : (J → ℝ) →ₗ[ℝ] (J → ℝ), ∀ c j, L c j =
      CoxeterMatrix.geometricForm M (simpleRoot (j : B)) (∑ k : J, c k • simpleRoot (k : B)) := by
    refine ⟨{ toFun := fun c j =>
                CoxeterMatrix.geometricForm M (simpleRoot (j : B)) (∑ k : J, c k • simpleRoot (k : B))
              map_add' := ?_
              map_smul' := ?_ }, fun c j => rfl⟩
    · intro c d
      funext j
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
    · intro r c
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum, map_smul]
  have hsupp : ∀ c : J → ℝ, ∀ k, (∑ k : J, c k • simpleRoot (k : B)) k ≠ 0 → k ∈ J := by
    intro c k hk
    by_contra hkJ
    exact hk (sum_apply_of_notMem J c hkJ)
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro c hc
    have hlab : ∀ j ∈ J,
        CoxeterMatrix.geometricForm M (simpleRoot j) (∑ k : J, c k • simpleRoot (k : B)) = 0 := by
      intro j hj
      have h := congr_fun hc ⟨j, hj⟩
      rw [hL] at h
      exact h
    have hv0 := Glue.eq_zero_of_support_of_labels cs (hsupp c) hlab
    funext l
    rw [← sum_apply_coe J c l, hv0]
    rfl
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) g
  refine ⟨∑ k : J, c k • simpleRoot (k : B), hsupp c, fun j => ?_⟩
  rw [← hL, hc]

end Surj

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the projection of `om_t`
on `V_D` "is om^D_t"; -/
theorem exists_isDualOn [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (J : Set B) :
    ∃ y : B → B →₀ ℝ, IsDualOn M J y := by
  have hex : ∀ u, ∃ v : B →₀ ℝ, u ∈ J → ((∀ k, v k ≠ 0 → k ∈ J) ∧
      ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) v = if j = u then 1 else 0) := by
    intro u
    by_cases hu : u ∈ J
    · obtain ⟨v, hvJ, hv⟩ := exists_labels cs J (fun j : J => if (j : B) = u then 1 else 0)
      exact ⟨v, fun _ => ⟨hvJ, fun j hj => hv ⟨j, hj⟩⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose y hy using hex
  refine ⟨y, ?_⟩
  intro u hu
  exact hy u hu

end Exports

end DualOn

end F29
