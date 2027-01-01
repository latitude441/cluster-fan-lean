/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1c53p
public import Library.Steps.P1t51brs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem P1C53NP.unitProof_P1C53NP : P1C53P.COR53P :=
  P1C53P.unitProof_P1C53P P1T51B.unitProof_P1T51B
