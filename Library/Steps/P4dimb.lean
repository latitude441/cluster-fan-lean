/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4t23

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4DIMB

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- `epsilon_J = 1` if the Coxeter graph has a branch node in `J`, `-1` otherwise. -/
noncomputable def epsJ (Q : CoxFactor) (F : F16.Refl) : ℤ := if ∃ b, Br Q b ∧ InJ Q F b then 1 else -1

/-- The epsilon form: `dim K(F, w) = |J| - 1 - p(w) + epsilon_J b(w)`, `corr_J(w) = -2 epsilon_J b(w)`, and
`2 (|J| - r_J(w)) = 2 p(w) - 2 epsilon_J b(w)`. -/
def DIMB : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    dim (Kfw Q.cs Q.chi F w) = sizeJ Q F - 1 - ((nonreal Q w / 2 : ℕ) : ℤ) + epsJ Q F * (bw Q w : ℤ) ∧
    corrJ Q F w = -2 * epsJ Q F * (bw Q w : ℤ) ∧
    2 * sizeJ Q F - twoR Q F w = 2 * ((nonreal Q w / 2 : ℕ) : ℤ) - 2 * epsJ Q F * (bw Q w : ℤ)

def UNIT_P4DIMB : Prop := DIMB

end P4DIMB

namespace HXP4DIMBAux

theorem corrJ_eq_epsJ (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) :
    RHOP.corrJ Q F w = -2 * P4DIMB.epsJ Q F * (RHOP.bw Q w : ℤ) := by
  unfold RHOP.corrJ P4DIMB.epsJ
  split_ifs <;> ring

end HXP4DIMBAux

theorem P4DIMB.unitProof_P4DIMB : P4DIMB.UNIT_P4DIMB := by
  unfold P4DIMB.UNIT_P4DIMB P4DIMB.DIMB
  intro Q F w
  have hCorr := HXP4DIMBAux.corrJ_eq_epsJ Q F w
  have hDim := (P4T23.unitProof_P4T23.1 Q F w).1
  have hRank := (SG1.unitProof_SG1 Q F w).1.2
  refine ⟨?_, hCorr, ?_⟩
  · rw [hCorr, mul_assoc] at hDim
    omega
  · rw [hRank, hCorr]
    ring
