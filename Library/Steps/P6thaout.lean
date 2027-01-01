/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6thaw
public import Library.Steps.P6c54compfull
public import Library.Steps.P6l43b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6THAOUT

def UNIT_P6THAOUT : Prop := P6THAW.THMA

end P6THAOUT

theorem P6THAOUT.unitProof_P6THAOUT : P6THAOUT.UNIT_P6THAOUT := by
  refine P6C54COMPFULL.unitProof_P6C54COMPFULL.2.2 ?_
  intro B W _ _ M _ _ cs hirr hcr hn χ o ho hsign
  obtain ⟨_, hCob, _, _, _, _, _, hEquiv⟩ :=
    P6L43B.unitProof_P6L43B B W M cs hirr hcr hn χ o ho hsign
  exact ⟨hCob, hEquiv⟩
