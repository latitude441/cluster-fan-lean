/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F9.Iota

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot' [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := by
  obtain ⟨j, hj⟩ := (Glue.longest_roots_univ cs).2 i
  have h1 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot j) := by
    rw [hj, Glue.geometricRepresentation_simple_simpleRoot]
  have h2 := Glue.conj_eq_of_root_eq cs h1
  rw [Glue.longest_inv, (Glue.opp_univ_spec cs).2.1 i, CoxeterSystem.inv_simple,
    CoxeterSystem.simple_mul_simple_self, one_mul] at h2
  rw [hj, Glue.simple_injective cs h2]

theorem opp_univ_involutive' [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j := by
  exact ⟨(Glue.opp_univ_spec cs).1, (Glue.opp_univ_spec cs).2.2⟩

end F9.Iota
