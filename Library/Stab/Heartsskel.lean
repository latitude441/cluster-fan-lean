/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Hearts
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Step G5 in the common form of `SKEL`. -/

namespace HEARTS
open CategoryTheory SMCD VIII10C.DG
variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem fch_chn {P : (B → DQ B) → Prop} {Y Z : B → DQ B} : FCh P Y Z ↔ ∃ φ, SKEL.Chn P Y Z φ := by
  constructor
  · intro h; induction h with
    | base h => exact ⟨_, .refl h⟩
    | step k _ a b ih => obtain ⟨φ, h⟩ := ih; exact ⟨_, .step h a b⟩
  · rintro ⟨φ, h⟩; induction h with
    | refl h => exact .base h
    | step _ a b ih => exact .step _ ih a b

theorem g4_skel (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : G4 S := by
  refine fun Y hY => ⟨(h4a S hS Y hY).subset ?_, fun U h1 h2 h3 => ?_⟩
  · rintro U ⟨Z, c, rfl⟩
    obtain ⟨φ, c⟩ := fch_chn.1 c
    exact ⟨Z, φ, c, rfl⟩
  · obtain ⟨Z, φ, c, h⟩ := h4b S hS Y hY U h1 h2 h3
    exact ⟨Z, fch_chn.2 ⟨φ, c⟩, h⟩

theorem g5_all (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : G5a S ∧ G5b S ∧ G5c S :=
  unitProof_G5_DQ B S hS hK.1 (fun Y hY => (h2 S hS Y hY).1) (g4_skel h4a h4b S hS)

/-- **NODE G5 (a)** -/
theorem skel_G5a (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) : SKEL.G5a B := by
  intro S hS Y hY m hm U h1 h2' h3 h4
  obtain ⟨Z, c, h⟩ := (g5_all hK h2 h4a h4b S hS).1 Y hY m hm U h1 h2' h3 h4
  obtain ⟨φ, c⟩ := fch_chn.1 c
  exact ⟨Z, φ, c, h⟩

/-- **NODE G5 (b)** -/
theorem skel_G5b (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) : SKEL.G5b B := fun S hS => (g5_all hK h2 h4a h4b S hS).2.1

/-- **NODE G5 (c)** -/
theorem skel_G5c (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) : SKEL.G5c B := fun S hS => (g5_all hK h2 h4a h4b S hS).2.2
end HEARTS
