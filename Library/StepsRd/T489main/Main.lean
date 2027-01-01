/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.T487main.Main
public import Library.StepsRd.T489main.Help

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT489

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem twNF : HXT487.TwNF := by
  intro Q u δ hδ _ _
  obtain ⟨q, J, h⟩ := HXT489Aux.twNF_gen Q u δ hδ.1
  refine ⟨q, J, fun q' hq' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h q' hq'
  refine ⟨h1, h2, fun y => ?_⟩
  rw [HXT487.fixTw, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact h3 y

end HXT489
