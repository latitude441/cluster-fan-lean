/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 0. The ONE new definition -/

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for a presentation `e : the unique `y'` with `z y - e(y')` orthogonal to every
`α_{e k}`.  Both coordinates are chosen by `Classical.epsilon`; on the link's vertices they are unique (`psi_iso`). -/
noncomputable def psiJ0 {B' : Type} (cs : CoxeterSystem M W) (e : B' → B) (J0 : Finset B) (b : Bool) (v : CPFVtx B) :
    CPFVtx B' :=
  ⟨Classical.epsilon fun r : B' →₀ ℝ => Finsupp.mapDomain e r = v.root,
    Classical.epsilon fun y : B' →₀ ℝ => ∀ k : B', F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod) v.pt -
        Finsupp.mapDomain e y) = 0⟩

end Defs

end F58
