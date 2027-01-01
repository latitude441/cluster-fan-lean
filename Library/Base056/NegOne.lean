/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace NegOne

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem sig_w0_neg (Q : CoxFactor) (hneg : NegOneIn Q) (v : Q.B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) v = -v := by
  obtain ⟨z, hz⟩ := hneg
  have hdesc : ∀ i : Q.B, Q.cs.length (z * Q.cs.simple i) < Q.cs.length z := by
    intro i
    by_contra hnot
    have hne := Q.cs.length_mul_simple_ne z i
    have hlt : Q.cs.length z < Q.cs.length (z * Q.cs.simple i) :=
      lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm hne)
    have hnn := F16.Glue.nonneg_of_length_lt Q.cs z i hlt
    have h1 := hnn i
    rw [hz] at h1
    have e : (-(simpleRoot i : Q.B →₀ ℝ)) i = -1 := by simp [simpleRoot]
    rw [e] at h1
    norm_num at h1
  have h0 : longest Q.cs Set.univ = z := (F20.Glue.longest_unique Q.cs z hdesc).symm
  rw [h0]
  exact hz v

theorem isOpp_one (Q : CoxFactor) (hneg : NegOneIn Q) : IsOpp Q 1 := by
  intro i
  rw [sig_w0_neg Q hneg]
  rfl

theorem w0_comm (Q : CoxFactor) (hneg : NegOneIn Q) (w : Q.G) :
    longest Q.cs Set.univ * w = w * longest Q.cs Set.univ := by
  refine F16.Glue.geometricRepresentation_injective Q.cs (LinearMap.ext fun v => ?_)
  show F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ * w) v =
    F16.CoxeterSystem.geometricRepresentation Q.cs (w * longest Q.cs Set.univ) v
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    sig_w0_neg Q hneg, sig_w0_neg Q hneg, map_neg]

end NegOne

end F56
