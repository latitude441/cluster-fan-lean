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

namespace P1T23O2

/-- every cluster has n labels. -/
def UNIT_P1T23O2 : Prop := P1T23S.OBL2

end P1T23O2

namespace HXP1T23O2Aux

end HXP1T23O2Aux

theorem P1T23O2.unitProof_P1T23O2 : P1T23O2.UNIT_P1T23O2 := by
  intro B W _ _ M _ _ cs χ C hC hmax
  obtain ⟨g, hg, hCg, hcard⟩ := (F60.Gamma.gamma_pure cs χ C hC).2
  simpa only [hmax g hg hCg] using hcard
