/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Tiltintervalade
public import Library.Stab.Heartsskel
public import Library.Stab.Dictskel
public import Library.Stab.Condone
public import Library.Stab.Metricfull
public import Library.Stab.S5locskel
public import Library.Stab.Noncyc
public import Library.Stab.Stabsc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The steps that the proof of "simply connected" uses, and "simply connected", from the existence of the twists. -/

namespace SCDISCH
open CategoryTheory SMCD
open VIII10C.DG (DQ IsSimpleAt Stab)

/-- From `Dyn`, K3 (b), K4 and G2 (a): the nodes K2, S1, S4 (b), S5, G5 (a), (b), (c), and `Stab(D)` is simply connected. -/
def UNIT_SCDISCH : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → SKEL.K3b B → SKEL.K4 B → SKEL.G2a B →
  (SKEL.K2 B ∧ SKEL.S1 (DQ B) B ∧ SKEL.S4b (DQ B) B ∧ SKEL.S5 (DQ B) B ∧ SKEL.G5a B ∧ SKEL.G5b B ∧ SKEL.G5c B) ∧ SimplyConnectedSpace (Stab B)

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

set_option linter.unusedSectionVars false
theorem s1 : SKEL.S1 (DQ B) B := CONDONE.s1
theorem s4b : SKEL.S4b (DQ B) B := METR.skel_s4b (DQ B) B
theorem s5 : SKEL.S5 (DQ B) B := S5LOC.skel_S5 (s1 B) (s4b B)

variable {B}

/-- **NODE K2**, from `Dyn B` only -/
theorem k2 (hB : SKEL.Dyn B) : SKEL.K2 B := by
  obtain ⟨M, W, _, _, cs, -, -, hQ⟩ := hB
  obtain ⟨h1, h2, -⟩ := SIMPLES.unitProof_SIMPLES.2.2.2 B W M cs hQ
  refine ⟨h1, fun S hS => ⟨fun S' hS' => h2 S S' hS hS', ?_, NONCYC.gen_up (SIMPLES.orient_no_circle cs hQ) S hS⟩⟩
  obtain ⟨b, hb⟩ := ((K0FREE.unitProof_K0FREE.2.2 B W M cs hQ).2 S hS).1
  have hr : K0FREE.Rel (DQ B) = SMCD.Rel (DQ B) := rfl
  refine ⟨b.map (QuotientAddGroup.quotientAddEquivOfEq hr).toIntLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply, hb i]
  exact QuotientAddGroup.quotientAddEquivOfEq_mk hr _

theorem g4 (hB : SKEL.Dyn B) (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) : SKEL.G4a B ∧ SKEL.G4b B :=
  have g3 := DICT.skel_G3a h3 h4 h2
  ⟨INTERVAL.skel_G4a hB h3 h2 g3, INTERVAL.skel_G4b hB h3 h2 g3⟩

theorem g5 (hB : SKEL.Dyn B) (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) : SKEL.G5a B ∧ SKEL.G5b B ∧ SKEL.G5c B :=
  have ⟨a, b⟩ := g4 hB h3 h4 h2
  ⟨HEARTS.skel_G5a h3 h2 a b, HEARTS.skel_G5b h3 h2 a b, HEARTS.skel_G5c h3 h2 a b⟩

/-- **`Stab(D)` is simply connected**, from `Dyn`, K3 (b), K4, G2 (a) -/
theorem stabSC (hB : SKEL.Dyn B) (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) : SimplyConnectedSpace (Stab B) :=
  have ⟨a, b, c⟩ := g5 hB h3 h4 h2
  SIMPLY.stabSC B (k2 hB) (s1 B) (s4b B) (s5 B) h2 a b c

theorem unitProof_SCDISCH : UNIT_SCDISCH := fun B _ _ _ _ hB h3 h4 h2 => ⟨⟨k2 hB, s1 B, s4b B, s5 B, g5 hB h3 h4 h2⟩, stabSC hB h3 h4 h2⟩

end SCDISCH
