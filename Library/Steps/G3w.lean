/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G3
public import Library.Steps.G3a
public import Library.Steps.G3c1
public import Library.Steps.G3c2
public import Library.Steps.G3c3
public import Library.Steps.G3c4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem G3W.unitProof_G3W : G3.UNIT_G3 :=
  G3A.unitProof_G3A G3C1.unitProof_G3C1 G3C2.unitProof_G3C2 G3C3.unitProof_G3C3 G3C4.unitProof_G3C4
