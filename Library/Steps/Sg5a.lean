/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.Dneb
public import Library.Steps.Sg5br

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG5A

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Proposition 15.5, first sentence, on the Coxeter side.** For `W = W(D_n)`, `n ≥ 4`, and `v` the signed permutation of `w`:
`b(w) = 1` if and only if `q(w)` is positive and even. -/
def S5A : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n), SG5BR.IsDModel Q n T →
    ∀ (w : Q.G) (v : LCDNE.SPerm n), LCDNE.InD v →
      (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) →
        (RHOP.bw Q w = 1 ↔ 0 < LCDNE.qneg v ∧ Even (LCDNE.qneg v))

def UNIT_SG5A : Prop := LCDNE.UNIT_DNE → SG5BR.BR → S5A

end SG5A

namespace HXSG5AAux

end HXSG5AAux

theorem SG5A.unitProof_SG5A : SG5A.UNIT_SG5A := by
  intro hDNE hBR n hn Q T hModel w v hv hAction
  rw [hBR n hn Q T hModel w v hAction]
  exact (hDNE n v hn hv).2.1
