/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.Jv12odd
public import Library.StepsTwo.L80oddh

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem L80ODDHF.unitProof_L80ODDHF : L80ODDH.ODDH_ISO ∧ L80ODDH.ODDH_MAP :=
  L80ODDH.unitProof_L80ODDH JV12ODD.unitProof_JV12ODD
