/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.S5loc
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Step S5 in the common form of `SKEL`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe v u w
/-- node S5 for a general category -/
theorem S5LOC.skel_S5 {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C]
    {B : Type w} (h1 : SKEL.S1 C B) (h4 : SKEL.S4b C B) : SKEL.S5 C B := S5LOC.unitProof_S5 h1 h4
