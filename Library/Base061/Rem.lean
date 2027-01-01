/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base043.MainOpt
public import Library.Base044.MainOpt
public import Library.Base045.Main
public import Library.Base049.Main
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Rem

theorem mainTheorem_of_oneAtom_jv (hOne : F43.OneAtom) (hV : VLess AV AX Ar) : MainTheorem :=
  F43.mainTheorem_of_oneAtom hOne hV F44.jvtgt

theorem factor_perm_cpf {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (hT : IsSimpAut (cpfP pres) T) :
    ∃ π : Equiv.Perm (Fin pres.r), ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1 :=
  F45.factor_perm (fun j => cpf (pres.Q j).cs (pres.Q j).chi)
    (fun j => F16.cpf_isComplex (pres.Q j).cs (pres.Q j).chi)
    (fun j => F49.coconn_cpf (pres.Q j).cs (pres.Q j).irr (pres.Q j).chi) T hT

end Rem

end F61
