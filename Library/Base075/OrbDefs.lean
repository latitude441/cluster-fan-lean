/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Basic
public import Library.Tools030.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace OrbDefs

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The vertices of the Coxeter complex `Σ(W)` whose type lies in `J(F)` (`jCol Q F t = true`). -/
noncomputable def jVerts (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) : Finset (CoxVertex Q.cs) :=
  (verts (coxeterComplex Q.cs)).filter (fun v => jCol Q F v.1 = true)

open Classical in
/-- `-Π_w` for S, `-Π_b` for SR. -/
noncomputable def afVerts (Q : CoxFactor) (F : Refl) : Finset (CPFVtx Q.B) :=
  (verts (cpf Q.cs Q.chi)).filter (fun v => v.root ∈ HXT30.AF Q.chi F)

end OrbDefs

end F75
