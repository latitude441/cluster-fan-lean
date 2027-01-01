/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Metric
public import Library.Stab.Mass
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The estimate for the generalized metric, with the mass inequality put in. -/

namespace METR
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe v u w

/-- **node S4 (b), no hypothesis**: for each `ℂ`-linear triangulated category with the octahedral axiom and each set of labels `B` (finite, in the text of `S4b`) -/
theorem s4b (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C] (B : Type w) : S4b C B :=
  unitProof_METRIC C B (MASSINEQ.unitProof_MASS C).1

/-- the same theorem for the common statement `SKEL.S4b` -/
theorem skel_s4b (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C] (B : Type w) : SKEL.S4b C B :=
  s4b C B
end METR
