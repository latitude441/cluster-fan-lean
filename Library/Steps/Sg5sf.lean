/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg5s
public import Library.Steps.Dne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem SG5SF.unitProof_SG5SF : SG5S.S5S :=
  SG5S.unitProof_SG5S SG3N.unitProof_SG3N LCDNE.unitProof_DNE SG5BR.unitProof_SG5BR
