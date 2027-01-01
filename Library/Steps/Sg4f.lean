/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg4a
public import Library.Steps.Sg3n
public import Library.Steps.Sg4br

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem SG4F.unitProof_SG4F : SG4A.S1 :=
  SG4A.unitProof_SG4A SG3N.unitProof_SG3N SG4BR.unitProof_SG4BR
