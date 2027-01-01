/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.Challenge
public import ClusterFan.MainTheorems.SignLaw
public import ClusterFan.MainTheorems.DoubledFan
public import ClusterFan.MainTheorems.Reflections
public import ClusterFan.MainTheorems.Dihedral
public import ClusterFan.MainTheorems.Rotations
public import ClusterFan.MainTheorems.AllCones
public import ClusterFan.MainTheorems.Polytopes
public import ClusterFan.MainTheorems.Homeomorphism
public import ClusterFan.MainTheorems.ComplexStructure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The main theorems of the two papers, each as one theorem

=== HAND PROOF
Each theorem proves the proposition of the same name in `Challenge.lean`, which was written from the printed text. The proofs are in `MainTheorems/`: `Dihedral.lean` (Main Theorem), `SignLaw.lean` (A), `DoubledFan.lean` (B), `Reflections.lean` (C) and `Rotations.lean` (D) for the fan
paper, and `AllCones.lean` with `Polytopes.lean` (A), `Homeomorphism.lean` (B) and `ComplexStructure.lean` (C) for the geometry paper. They put together theorems of `Statements.lean` and `Separate.lean`; the first comment of each file has the hand proof of this step.
`Colouring_exists`: the diagram of a finite irreducible Coxeter group is a tree, so its nodes have a colouring with two colours such that neighbours have different colours. The proof is the first clause of `FUSSCLASS.unitProof_FUSSCLASS`.

=== FIDELITY
Reader verdict: two AI readers of two model families compared the eight propositions with the printed theorems, without the names and without the proofs, and found a match for all eight (`READERS.md`). `Colouring_exists` is not a printed theorem; with it the eight theorems hold for each finite
irreducible group, because each of them is for every colouring. It was not given to these readers.
-/

namespace ClusterFan.Solution

/-- The Main Theorem of the fan paper. -/
theorem Theorem_Main : ClusterFan.Challenge.Theorem_Main := MainTheorems.sol_Main

/-- Theorem A of the fan paper, the sign law. -/
theorem Theorem_A : ClusterFan.Challenge.Theorem_A := MainTheorems.sol_A

/-- Theorem B of the fan paper. -/
theorem Theorem_B : ClusterFan.Challenge.Theorem_B := MainTheorems.sol_B

/-- Theorem C of the fan paper, the reflections. -/
theorem Theorem_C : ClusterFan.Challenge.Theorem_C := MainTheorems.sol_C

/-- Theorem D of the fan paper, the rotations. -/
theorem Theorem_D : ClusterFan.Challenge.Theorem_D := MainTheorems.sol_D

/-- Theorem A of the geometry paper, for all cones of the fan. -/
theorem Theorem_GeoA : ClusterFan.Challenge.Theorem_GeoA := MainTheorems.sol_GeoA

/-- Theorem B of the geometry paper. -/
theorem Theorem_GeoB : ClusterFan.Challenge.Theorem_GeoB := MainTheorems.sol_GeoB

/-- Theorem C of the geometry paper. -/
theorem Theorem_GeoC : ClusterFan.Challenge.Theorem_GeoC := MainTheorems.sol_GeoC

/-- Each finite irreducible Coxeter system has a two-colouring, so the theorems above hold for each finite irreducible reflection group. -/
theorem Colouring_exists (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) : Nonempty (F16.Bicolouring cs) :=
  (FUSSCLASS.unitProof_FUSSCLASS B W M cs hM).1

end ClusterFan.Solution
