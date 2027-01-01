/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base073.RootApi
public import Library.Base073.Supp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F73.Defs

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The canonical simple roots of a standard parabolic subgroup `W_K` are exactly the simple roots `α_k`, `k ∈ K`. -/
theorem canonSimple_parabolic [Fintype B] [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    F73.canonSimple cs (parabolic cs K) = simpleRoot '' K := by
  classical
  ext b
  constructor
  · rintro ⟨hbP, hbpos, hnot⟩
    have hsupp : ∀ i, i ∉ K → b i = 0 := (Supp.root_support_iff cs K b hbpos.1).2 hbP
    by_cases hs : ∃ i, b = simpleRoot i
    · obtain ⟨i, rfl⟩ := hs
      refine ⟨i, ?_, rfl⟩
      by_contra hiK
      have h1 := hsupp i hiK
      rw [F16.Glue.simpleRoot_apply_self] at h1
      exact one_ne_zero h1
    · push_neg at hs
      exfalso
      obtain ⟨i, hbi, hfi⟩ := RootApi.exists_form_pos cs hbpos
      have hiK : i ∈ K := by
        by_contra hiK
        exact hbi.ne' (hsupp i hiK)
      have hc := RootApi.simple_apply_mem_positiveRoots cs hbpos i (hs i)
      apply hnot
      refine ⟨F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b, simpleRoot i, ?_, ?_, hc, ?_, ?_, ?_,
        1, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) b, one_pos, by linarith, ?_⟩
      · refine (Supp.root_support_iff cs K _ hc.1).1 fun j hj => ?_
        rw [RootApi.simple_apply_coord, if_neg (fun h => hj (by rw [h]; exact hiK))]
        exact hsupp j hj
      · rw [RootApi.mem_rootsIn_iff, RootApi.rootRefl_simpleRoot]
        exact ⟨F16.Glue.simpleRoot_mem_roots cs i, F16.Glue.simple_mem_parabolic cs hiK⟩
      · refine ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => ?_⟩
        rw [simpleRoot, Finsupp.single_apply]
        split_ifs <;> norm_num
      · intro h
        have h1 := DFunLike.congr_fun h i
        rw [RootApi.simple_apply_coord, if_pos rfl] at h1
        linarith
      · exact (hs i).symm
      · rw [F16.Glue.geometricRepresentation_simple_apply, one_smul, sub_add_cancel]
  · rintro ⟨k, hk, rfl⟩
    refine Supp.simple_mem_canonSimple cs _ k ((RootApi.mem_rootsIn_iff cs _ _).2 ⟨F16.Glue.simpleRoot_mem_roots cs k, ?_⟩)
    rw [RootApi.rootRefl_simpleRoot]
    exact F16.Glue.simple_mem_parabolic cs hk

/-- membership is "fixes `U` pointwise". -/
theorem mem_fixer (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (g : W) :
    g ∈ fixer cs U ↔ ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x := by
  exact Iff.rfl
/-- the roots of the whole group are all the roots. -/
theorem rootsIn_top (cs : CoxeterSystem M W) : rootsIn cs ⊤ = roots cs := by
  ext b
  rw [RootApi.mem_rootsIn_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_top _⟩⟩
/-- for finite `W` the canonical simple roots of `W`
itself are exactly the simple roots (the ambient simple system). -/
theorem canonSimple_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    canonSimple cs ⊤ = Set.range (simpleRoot : B → B →₀ ℝ) := by
  have h := canonSimple_parabolic cs (Set.univ : Set B)
  rw [F16.Glue.parabolic_univ, Set.image_univ] at h
  exact h

end F73.Defs
