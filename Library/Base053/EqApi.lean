/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base043.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace EqApi

/-- projection. -/
theorem oneAtom_of_oneAtomEq (h : OneAtomEq) : F43.OneAtom := by
  intro Wc i a ha
  obtain ⟨j, Ψ, _y, h1, h2, h3, h4, -, -⟩ := h Wc i a ha
  exact ⟨j, Ψ, h1, h2, h3, h4⟩

theorem pj_of_oneAtomEq (h : OneAtomEq) : PJ := by
  exact F43.pj_of (oneAtom_of_oneAtomEq h)

end EqApi

end F53
