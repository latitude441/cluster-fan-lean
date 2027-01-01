/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1t23o1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T23AS

/-- assembly: -/
def UNIT_P1T23AS : Prop := P1T23S.OBL1 → P1T23S.OBL2 → P1T23S.OBL3 → P1T23S.OBL4 → P1T23S.OBL5 → P1T23S.F1FAN

end P1T23AS

namespace HXP1T23ASAux

end HXP1T23ASAux

theorem P1T23AS.unitProof_P1T23AS : P1T23AS.UNIT_P1T23AS := by
  intro h₁ h₂ h₃ h₄ h₅ B W _ _ M _ _ cs χ
  exact ⟨h₁ B W M cs χ, h₂ B W M cs χ, h₃ B W M cs χ, h₄ B W M cs χ, h₅ B W M cs χ⟩
