/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared
public import Library.Base016.OrbitApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace Disj

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- two distinct atoms of a complex `Y` under any `T` are
disjoint. -/
theorem atoms_disjoint (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (α β : Finset V)
    (hα : α ∈ atoms Y T) (hβ : β ∈ atoms Y T) (hne : α ≠ β) : Disjoint α β := by
  rw [Finset.disjoint_left]
  intro v hvα hvβ
  exact hne (F16.OrbitApi.atom_eq_of_mem hY hα hβ hvα hvβ)

end Exports

end Disj

end F39
