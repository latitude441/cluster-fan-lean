/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend
public import Library.StepsL3s.Ordf
public import Library.StepsL3s.Stf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SHFIN

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- for every finite irreducible Coxeter system (one node and non-crystallographic ones included), every colouring `χ` of the nodes by two classes of
pairwise commuting simple reflections, `F ∈ {S, SR}` and every `w ∈ W`, the orbit-face complex `K(F, w)` is pure and shellable; and it is Cohen-Macaulay over `ℤ` (the main theorem). -/
def UNIT_SHFIN : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (F : Refl) (w : W), SHL.Shellable (Kfw cs χ F w)) ∧ F16.MainTheorem

end SHFIN

section SHFINproof

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem SHFIN.unitProof_SHFIN : SHFIN.UNIT_SHFIN :=
  SHEND.unitProof_SHEND ORDF.unitProof_ORDF (STF.unitProof_STF SHX.cf91)

end SHFINproof
