/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Tiltinterval
public import Library.Stab.Tropical
public import Library.Stab.K0free
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Step G4 for the category `DQ B`, in the common form of `SKEL`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace INTERVAL
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD
open VIII10C.DG (DQ IsSimpleAt)

/-- **THE UNIT for `DQ B`.** `W` finite, irreducible, simply laced; the quiver on `B` is an orientation of its diagram; `S i` is a simple object at `i`. Named hypotheses, one for each lower node that is open here:
K3 (b) (all `Hom` spaces of `DQ B` are finite-dimensional; `vM S` is the matrix of the quiver), G2 (a) (each reachable collection is `Good`), G3 (a). Then G4 holds, with its corollaries. T3, the basis of `K_0(DQ B)`, the linear shifts and the octahedral axiom are not hypotheses. -/
def UNIT_INTERVAL_ADE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) →
      HomFin (DQ B) → (∀ i j, vM S i j = VIII10C.quivM B i j) → G2a S → G3a S → G4 S ∧ G4cor S

end INTERVAL

namespace INTERVAL
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD
open VIII10C.DG (DQ IsSimpleAt)

/-- the shift functors of `DQ Q` are `ℂ`-linear -/
theorem dq_shift_lin (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (n : ℤ) : (shiftFunctor (VIII10C.DG.DQ Q) n).Linear ℂ := by
  let P := (VIII10C.DG.FinCoh (VIII10C.DG.gam Q) ⊓ VIII10C.DG.KProj (VIII10C.DG.gam Q))
  refine ⟨fun {X Y} f r => P.ι.map_injective ?_⟩
  have k : ∀ g : X ⟶ Y, P.ι.map (g⟦n⟧') = (P.ι.commShiftIso n).hom.app X ≫ (P.ι.map g)⟦n⟧' ≫ (P.ι.commShiftIso n).inv.app Y := fun g => by
    rw [← Functor.commShiftIso_hom_naturality_assoc]; simp
  rw [k, P.ι.map_smul, P.ι.map_smul, k, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

theorem unitProof_INTERVAL_ADE : UNIT_INTERVAL_ADE := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ S hS hF hv h2 h3
  have := dq_shift_lin B
  obtain ⟨b, -⟩ := ((K0FREE.unitProof_K0FREE.2.2 B W M cs hQ).2 S hS).1
  have hT : T3 (vR S) := by
    have h := (TROPICAL.unitProof_TROPICAL_ADE B W M cs hM hs hQ).1.1
    rwa [show (fun i j => (VIII10C.quivM B i j : ℝ)) = vR S from funext fun i => funext fun j => by rw [vR, hv]] at h
  have hr : K0FREE.Rel (DQ B) = SMCD.Rel (DQ B) := rfl
  exact unitProof_INTERVAL (DQ B) B S hF ⟨b.map (QuotientAddGroup.quotientAddEquivOfEq hr).toIntLinearEquiv⟩ h2 h3 hT

end INTERVAL

/-! ## The two nodes G4 (a), G4 (b) in the common text SKEL -/
namespace INTERVAL
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD
open VIII10C.DG (DQ IsSimpleAt)
section Skel
variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem chn_fch {P : (B → DQ B) → Prop} {Y Z : B → DQ B} {φ : (B → ℝ) → (B → ℝ)} (h : SKEL.Chn P Y Z φ) : FCh P Y Z := by
  induction h with
  | refl h => exact .base h
  | step _ hk h ih => exact .step _ ih hk h

theorem fch_chn {P : (B → DQ B) → Prop} {Y Z : B → DQ B} (h : FCh P Y Z) : ∃ φ, SKEL.Chn P Y Z φ := by
  induction h with
  | base h => exact ⟨_, .refl h⟩
  | step k _ hk h ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨_, .step hφ hk h⟩

theorem vM_simple (h : SKEL.K3b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) (i j : B) : vM S i j = VIII10C.quivM B i j := by
  have h1 : ∀ i j, Module.finrank ℂ (S i ⟶ (S j)⟦(1:ℤ)⟧) = Fintype.card (j ⟶ i) := fun i j => by simpa using h.2.2 S hS i j 1
  rw [vM, h1, h1, VIII10C.quivM]

/-- G4 with its corollaries from the lower nodes K3 (b), G2 (a), G3 (a) of SKEL -/
theorem skel_all (hB : SKEL.Dyn B) (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : G4 S ∧ G4cor S := by
  obtain ⟨M, W, _, _, cs, hM, hs, hQ⟩ := hB
  exact unitProof_INTERVAL_ADE B W M cs hM hs hQ S hS h3b.1 (vM_simple h3b S hS) (fun Y hY => (h2a S hS Y hY).1) fun Y Y' k hY hk => (h3a S hS Y Y' k hY).1 hk

/-- **NODE G4 (a)** in the text of SKEL -/
theorem skel_G4a (hB : SKEL.Dyn B) (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) : SKEL.G4a B := fun S hS Y hY =>
  ((skel_all hB h3b h2a h3a S hS).1 Y hY).1.subset fun _ ⟨Z, _, hZ, hU⟩ => ⟨Z, chn_fch hZ, hU⟩

/-- **NODE G4 (b)** in the text of SKEL -/
theorem skel_G4b (hB : SKEL.Dyn B) (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) : SKEL.G4b B := fun S hS Y hY U h1 h2 h3 => by
  obtain ⟨Z, hZ, h4⟩ := ((skel_all hB h3b h2a h3a S hS).1 Y hY).2 U h1 h2 h3
  obtain ⟨φ, hφ⟩ := fch_chn hZ
  exact ⟨Z, φ, hφ, h4⟩

end Skel
end INTERVAL
