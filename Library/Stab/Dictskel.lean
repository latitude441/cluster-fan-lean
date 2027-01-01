/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Dict
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Step G3 in the common form of `SKEL`. -/

namespace DICT
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD
open VIII10C.DG (DQ IsSimpleAt)

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem skel_g2a (h2 : SKEL.G2a B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) : G2a S := fun Y hY => by
  obtain ⟨h, -, h3⟩ := h2 S hS Y hY
  refine ⟨h, fun i => ?_⟩
  obtain ⟨Θ, a, m, hΘ, e⟩ := h3 i
  obtain ⟨k1, k2, k3⟩ := ((KTWIST.unitProof_K8 (DQ B)).2.2.2.2 _).2.2.2.2 Θ hΘ
  exact ⟨Θ, k1, k2, k3, a, m, e⟩

theorem skel_g3 (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) : G3 S :=
  unitProof_DICT_DQ B h3.1 (fun E F => (h3.2.1 E F).subset fun m hm => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at h
    exact hm (fr_zero h)) h4 S hS (skel_g2a h2 hS)

theorem skel_chn {Y Z : B → DQ B} {φ : (B → ℝ) → B → ℝ} (h : SKEL.Chn (Itv Y) Y Z φ) : FCh Y Z φ := by
  induction h with
  | refl _ => exact .base
  | step _ hk hI ih => exact .step _ ih hk hI

/-- **NODE G3 (a)** in the common text -/
theorem skel_G3a (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) : SKEL.G3a B := fun S hS Y Y' k hY =>
  ⟨fun hk => (skel_g3 h3 h4 h2 hS).1 Y Y' k hY hk, fun hk => (skel_g3 h3 h4 h2 hS).2.1 Y Y' k hY hk⟩

/-- **NODE G3 (b)** in the common text -/
theorem skel_G3b (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) : SKEL.G3b B := fun S hS Y Y' k hY ξ hξ =>
  (skel_g3 h3 h4 h2 hS).2.2.1 Y Y' k hY ξ hξ

/-- **NODE G3 (c)** in the common text -/
theorem skel_G3c (h3 : SKEL.K3b B) (h4 : SKEL.K4 B) (h2 : SKEL.G2a B) : SKEL.G3c B := fun S hS Y hY Z φ hZ ξ hξ h0 =>
  ((skel_g3 h3 h4 h2 hS).2.2.2.1 Y hY Z φ (skel_chn hZ)).2.2.2.1 ξ hξ h0

end DICT
