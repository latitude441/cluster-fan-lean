/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.T487main.Main
public import Library.StepsRd.T488main.Help

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT488

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem twSC : HXT487.TwSC := by
  intro Q δ hδ _ _ a ha β hβ h
  have key := HXT488Aux.sc_core Q.cs Q.irr (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2 a ha β hβ
    (by rw [HXT488Aux.thetaV_eq_mapDomain]; exact h)
  rw [HXT488Aux.thetaV_eq_mapDomain] at key
  exact key

end HXT488
