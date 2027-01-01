/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg5a
public import Library.Steps.Sg5c
public import Library.Steps.Dne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem SG5F.unitProof_S5A : SG5A.S5A :=
  SG5A.unitProof_SG5A LCDNE.unitProof_DNE SG5BR.unitProof_SG5BR

theorem SG5F.unitProof_S5C : SG5C.S5C :=
  SG5C.unitProof_SG5C LCDNE.unitProof_DNE
