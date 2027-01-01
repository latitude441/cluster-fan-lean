/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base046.Basic
public import Library.Base039.Main
public import Library.Base039.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

namespace Neg

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `HasKind` for the datum read with the opposite sign is `HasKind` at the exchanged kind (no hypothesis). -/
theorem hasKind_neg {V : Type*} [LinearOrder V] (T : V → V) (E : V → ℝ → Prop) (α : Finset V) (x : F39.Kind) :
    F39.HasKind T (fun v ε => E v (-ε)) α x ↔ F39.HasKind T E α (kindSwap x) := by
  cases x with
  | A => exact Iff.rfl
  | B => simp only [F39.HasKind, kindSwap, neg_neg]
  | C => exact Iff.rfl

section Exports

variable {V : Type*} [LinearOrder V]

/-- `K[X]` for `-E` is
`K[kindSwap '' X]` for `E` (no hypothesis). -/
theorem kindSel_neg (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set F39.Kind) :
    F39.kindSel K T (fun v ε => E v (-ε)) X = F39.kindSel K T E (kindSwap '' X) := by
  ext s
  rw [F39.Shared.mem_kindSel_iff, F39.Shared.mem_kindSel_iff]
  refine and_congr_right (fun _ => forall₂_congr (fun a _ => and_congr_right (fun _ => ?_)))
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨kindSwap x, ⟨x, hx, rfl⟩, (hasKind_neg T E a.val x).1 h⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, (hasKind_neg T E a.val x).2 h⟩

end Exports

end Neg

end F46
