/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shfin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Library: K -/

/--  The one-file form and this module define the same names: never import both. -/
theorem ENDT.unitProof_ENDT : SHFIN.UNIT_SHFIN :=
  SHFIN.unitProof_SHFIN
