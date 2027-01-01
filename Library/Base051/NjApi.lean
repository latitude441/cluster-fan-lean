/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main
public import Library.Base051.BisApi
public import Library.Base051.NjApiAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace NjApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `h(W_J) = Q`'s Coxeter number; `ν` maps `α_{e i}` to
`α_{e (D i)}`. -/
theorem nj_even [Fintype B] [Finite W] (cs : CoxeterSystem M W) (Q : CoxFactor) (e : Q.B → B)
    (he : Function.Injective e) (hM : ∀ i i', Q.M i i' = M (e i) (e i')) (hrank : 2 ≤ Fintype.card Q.B)
    (heven : Even Q.chi.order) (ν : W) (D : Equiv.Perm Q.B)
    (hν : ∀ i, F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i)) = simpleRoot (e (D i))) :
    ∀ i, Q.chi.colour (D i) = Q.chi.colour i := by
  exact NjApiAux.nj9 cs Q.cs (F16.Glue.toF9 Q.chi) Q.irr e he hM
    (fun z hz μ hNz => BisApi.bis Q.cs Q.irr hrank Q.chi heven z hz μ (NjApiAux.sum_of_mulVec hNz _)) ν D hν

end Exports

end NjApi

end F51
