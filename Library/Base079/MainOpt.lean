/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F79

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY ClusterSpans)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem orG_of_go_m (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hGO : GoSign cs χ) (hMS : MSign cs χ) :
    OrG cs χ := by
  exact fun a a' ha ha' hC hC' G hG => (hMS a a' ha ha' hC hC' G hG).trans (hGO a a' ha ha' hC hC' G hG)

end U3

end F79
