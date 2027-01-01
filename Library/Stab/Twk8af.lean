/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Twk8a
public import Library.Stab.Twisttri

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The spherical twist exists at each simple object, for a finite quiver without oriented circle and for each orientation of a finite diagram. No hypothesis is left. -/

section
namespace K8A
open CategoryTheory VIII10C.DG
/-- **THE SPHERICAL TWISTS EXIST**: `UNIT_TWIST` with no hypothesis -/
theorem unitProof_TWIST : UNIT_TWIST := unit_of fun Q _ _ _ i hl hB hP hF Φ hΦ => TWIST.isTwist_So i hl hB hP hF Φ hΦ

/-- **NODE K8 (a)** in the text of SKEL, from `Dyn B` only -/
theorem k8a {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hB : SKEL.Dyn B) : SKEL.K8a B := skel_K8a unitProof_TWIST hB
end K8A
end
