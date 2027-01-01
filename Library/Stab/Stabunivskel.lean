/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabuniv
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The end statements from the steps of the comparison theorem. -/

namespace FINAL
open VIII10C.DG

theorem dyn_of {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3)
    [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) : SKEL.Dyn B := ⟨M, W, inferInstance, inferInstance, cs, hM, hs, hQ⟩

/-- input 1 from the node G10 -/
theorem inBR94Q_of (h : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → STABFIN.BR94Q B) : InBR94Q :=
  fun B _ _ _ _ _ _ cs hM hs _ _ hQ => h B (dyn_of cs hM hs hQ)

/-- input 2 from the node G11 (`SKEL.G11 B` is `STABUC.StabConn B`, by definition) -/
theorem inStabConn_of (h : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → SKEL.G11 B) : InStabConn :=
  fun B _ _ _ _ _ _ cs hM hs _ _ hQ => h B (dyn_of cs hM hs hQ)

/-- input 3, `Stab(D)` is simply connected -/
theorem inStabSC_of (h : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → STABUC.StabSC B) : InStabSC :=
  fun B _ _ _ _ _ _ cs hM hs _ _ hQ => h B (dyn_of cs hM hs hQ)

/-- the end result without (D), from the two node theorems -/
theorem final₁_of (h₁ : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → STABFIN.BR94Q B)
    (h₂ : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → SKEL.G11 B) : HEADLINE ∧ UNIT_STABZ ∧ UNIT_STABCOV ∧ UNIT_STABUC_ABC :=
  unitProof_FINAL₁ (inBR94Q_of h₁) (inStabConn_of h₂)

/-- the full end result, from the two node theorems -/
theorem final₂_of.{w} (h₁ : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → STABFIN.BR94Q B)
    (h₃ : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → STABUC.StabSC B) : HEADLINE ∧ UNIT_STABZ ∧ UNIT_STABCOV ∧ UNIT_STABUC_ABC ∧ UNIT_STABUC.{w} :=
  unitProof_FINAL₂ (inBR94Q_of h₁) (inStabSC_of h₃)
end FINAL
