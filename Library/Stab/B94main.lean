/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.B94assembly
public import Library.Stab.Heart
public import Library.Stab.Scdisch
public import Library.Stab.Tiltintervalade
public import Library.Stab.Ringel
public import Library.Stab.Noncyc
public import Library.Stab.Reach
public import Library.Stab.Dictskel
public import Library.Stab.Conf
public import Library.Stab.Invar
public import Library.Stab.Omega
public import Library.Stab.Cells
public import Library.Stab.Omhomeoskel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The steps of the comparison theorem, and the comparison theorem itself, from the existence of the spherical twists alone. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
namespace SKEL
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open VIII10C.DG (DQ IsSimpleAt Stab StabBr)
open SMCD

/-- the nodes K2, K3 (b), (c), (d), K4, K9, S1, S4 (b), S5, G1 to G9 and G11 of the plan for the quiver `B`; that `Stab(D)` is simply connected; and the end node `BR94Q` -/
structure Nodes (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop where
  k2 : K2 B
  k3b : K3b B
  k3c : K3c B
  k3d : K3d B
  k4 : K4 B
  k9 : K9 B
  s1 : S1 (DQ B) B
  s4b : S4b (DQ B) B
  s5 : S5 (DQ B) B
  g1 : G1 B
  g2a : G2a B
  g2b : G2b B
  g3a : G3a B
  g3b : G3b B
  g3c : G3c B
  g4a : G4a B
  g4b : G4b B
  g5a : G5a B
  g5b : G5b B
  g5c : G5c B
  g6 : G6 B
  g7 : G7 B
  g8 : G8 B
  g9a : G9a B
  g9b : G9b B
  g11 : G11 B
  sc : SimplyConnectedSpace (Stab B)
  br94q : STABFIN.BR94Q B

/-- **THE UNIT**: for each orientation of the diagram of a finite irreducible simply laced Coxeter group, the spherical twists in the simple objects (node K8 (a)) give the nodes of the structure `Nodes`, among them `BR94Q`. -/
def UNIT_BR94Q : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], Dyn B → K8a B → Nodes B

section
variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- the nodes in the order of the plan -/
theorem nodes (hB : Dyn B) (h8a : K8a B) : Nodes B := by
  have hQ : HEART.NoCirc B := HEART.dyn_circ hB
  have h2 : K2 B := HEART.k2 hQ
  have h3b : K3b B := HEART.k3b hQ
  have h4 : K4 B := HEART.k4 hQ
  have h3c := RINGEL.k3c hB h3b
  have h3d := RINGEL.k3d hB
  have g1 := NONCYC.g1_dyn hB h3b h3c h3d h4
  obtain ⟨g2a, g2b, -⟩ := REACH.unitProof_REACH B h2 h3b h4 h8a g1
  obtain ⟨⟨-, s1, s4b, s5, g5a, g5b, g5c⟩, sc⟩ := SCDISCH.unitProof_SCDISCH B hB h3b h4 g2a
  have g3a := DICT.skel_G3a h3b h4 g2a
  have g4a := INTERVAL.skel_G4a hB h3b g2a g3a
  have g4b := INTERVAL.skel_G4b hB h3b g2a g3a
  have g6 := CONF.unitProof_CONF hB h2 h3b g2a g3a g4b g5c
  have g7 := INVAR.g7 hB h2 h3b g2a g3a
  have g8 := OMEGA.unitProof_G8 hB h2 h3b s1 g2a g3a g4b g5b g6 g7
  have g9a := CELLS.unitProof_CELLS hB h2 h3b g2a g3a
  have g9b := OMHOMEO.g9b hB h2 s5 g5b g2a g6 g9a
  exact ⟨h2, h3b, h3c, h3d, h4, NONCYC.k9_dyn hB, s1, s4b, s5, g1, g2a, g2b, g3a, DICT.skel_G3b h3b h4 g2a, DICT.skel_G3c h3b h4 g2a, g4a, g4b, g5a, g5b, g5c, g6, g7, g8, g9a, g9b,
    INVAR.g11 h2 h3b g2a s1 s5 g5b, sc, br94q hB h3b g3a g5b g6 g8 g9a g9b⟩

/-- **BR94Q from the one node K8 (a)** -/
theorem br94q_of_twists (hB : Dyn B) (h8a : K8a B) : STABFIN.BR94Q B := (nodes hB h8a).br94q
end

theorem unitProof_BR94Q : UNIT_BR94Q := fun B _ _ _ _ hB h => nodes hB h
end SKEL
end
