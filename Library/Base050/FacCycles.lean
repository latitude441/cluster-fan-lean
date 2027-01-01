/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.Common
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace FacCycles

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Exports

/--  No triality of factors at any stage. `n` normalises every fixed factor. -/
theorem factor_cycles {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    π * π = 1 := by
  refine Equiv.Perm.ext fun j => ?_
  obtain ⟨i0⟩ := (pres.Q j).irr.1
  have hv : (⟨-F16.simpleRoot i0, F16.xv (pres.Q j).chi (-F16.simpleRoot i0)⟩ : CPFVtx (pres.Q j).B) ∈
      verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
    F50.Common.neg_simple_mem_verts (pres.Q j).cs (pres.Q j).chi i0
  have hx : (toLex ⟨j, ⟨-F16.simpleRoot i0, F16.xv (pres.Q j).chi (-F16.simpleRoot i0)⟩⟩ : PVtx pres) ∈
      verts (cpfP pres) := (F50.Common.mem_verts_cpfP pres j _).mpr hv
  have h := F18.PieceA.pi_pi_of_mem_verts pres T π g2 hT hA0 hA2 _ hx
  simpa using h

end Exports

end FacCycles

end F50
