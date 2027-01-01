/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base044.Main
public import Library.Base044.OptApi
public import Library.Base018.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F44

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/--  The run's route: -/
theorem levels_L1 : L1 := by
  intro Wc
  exact OptApi.levelsL1_at Wc.cs Wc.irr Wc.chi

theorem jvtgt : JVTGT := by
  exact jvtgt_of levels_L1

theorem mainTheorem_of_L1 (hJ : PJ) (hV : VLess AV AX Ar) (hL1 : L1) : MainTheorem := by
  exact F18.mainTheorem_of_PJ hJ hV (jvtgt_of hL1)

end F44
