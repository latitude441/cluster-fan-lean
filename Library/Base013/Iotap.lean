/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Iotap

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- If `W_K` is finite, then for
every `i ∈ K`: `ι_K i ∈ K` and `σ(w₀(K)) α_i = -α_{ι_K i}`. -/
theorem longest_simpleRoot_parabolic (cs : CoxeterSystem M W) (K : Set B)
    (hK : Finite (parabolic cs K)) {i : B} (hi : i ∈ K) :
    opp cs K i ∈ K ∧
      CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) =
        -simpleRoot (opp cs K i) := by
  obtain ⟨hmem, hconj⟩ := (Glue.opp_spec cs K hK).1 i hi
  refine ⟨hmem, ?_⟩
  -- `β = σ(w₀) α_i` is nonpositive (`s_i` is a right descent of `w₀ = w₀(K)`), and `-β = σ(w₀ s_i) α_i`
  have hnonpos : IsNonpos (CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i)) :=
    Glue.nonpos_of_length_gt cs _ i ((Glue.longest_spec cs K hK).2.1 i hi)
  have hneg : CoxeterSystem.geometricRepresentation cs (longest cs K * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) :=
    Glue.geometricRepresentation_mul_simple_simpleRoot cs _ i
  -- `-β` is a positive root attached to the reflection `s_{ι i} = (w₀ s_i) s_i (w₀ s_i)⁻¹`
  have hpos1 : -CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) ∈ positiveRoots cs := by
    refine ⟨⟨longest cs K * cs.simple i, i, hneg⟩, fun k => ?_⟩
    rw [Finsupp.neg_apply]
    linarith [hnonpos k]
  have hrefl1 : IsRootReflection cs (-CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i))
      (cs.simple (opp cs K i)) := by
    refine ⟨longest cs K * cs.simple i, i, hneg, ?_⟩
    rw [← hconj, CoxeterSystem.simple_mul_simple_cancel_right, mul_inv_rev, CoxeterSystem.inv_simple,
      Glue.longest_inv cs K hK, mul_assoc]
  -- `α_{ι i}` is a positive root attached to the same reflection
  have hpos2 : simpleRoot (opp cs K i) ∈ positiveRoots cs := by
    classical
    refine ⟨Glue.simpleRoot_mem_roots cs _, fun k => ?_⟩
    rw [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hrefl2 : IsRootReflection cs (simpleRoot (opp cs K i)) (cs.simple (opp cs K i)) :=
    ⟨1, opp cs K i, Glue.geometricRepresentation_one_apply cs _, by rw [one_mul, inv_one, mul_one]⟩
  have hR : cs.IsReflection (cs.simple (opp cs K i)) :=
    ⟨1, opp cs K i, by rw [one_mul, inv_one, mul_one]⟩

  have heq := ExistsUnique.unique ((Glue.rootReflection_bijective cs).2 _ hR) ⟨hpos1, hrefl1⟩ ⟨hpos2, hrefl2⟩
  rw [← heq, neg_neg]

end F13.Iotap
