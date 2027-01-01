/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Twgen
public import Library.Stab.Twbasis
public import Library.Stab.Twstab
public import Library.Stab.Twffd
public import Library.Stab.Twistsim
public import Library.Stab.Twcone
public import Library.Stab.Twiststep10
public import Library.Stab.B94skel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The spherical twist exists at each simple object, from step 9 (b) alone. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section
namespace K8A
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra TWIST

section Abs
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- the quasi-inverse of a triangulated `ℂ`-linear equivalence, with a natural isomorphism `Φ ⋙ G ≅ 𝟭` -/
theorem absInv (G : C ⥤ C) [G.IsEquivalence] [G.Additive] [G.Linear ℂ] [G.CommShift ℤ] [G.IsTriangulated] :
    ∃ Φ : C ⥤ C, Φ.IsEquivalence ∧ (∃ _ : Φ.Additive, Φ.Linear ℂ) ∧ (∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated) ∧ Nonempty (Φ ⋙ G ≅ 𝟭 C) := by
  have h1 : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
  have h2 : G.asEquivalence.functor.Linear ℂ := inferInstanceAs (G.Linear ℂ)
  let h3 : G.asEquivalence.functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
  have h4 : G.asEquivalence.functor.IsTriangulated := inferInstanceAs G.IsTriangulated
  let h5 : G.asEquivalence.inverse.CommShift ℤ := G.asEquivalence.commShiftInverse ℤ
  have h6 : G.asEquivalence.CommShift ℤ := G.asEquivalence.commShift_of_functor ℤ
  have h7 : G.asEquivalence.toAdjunction.CommShift ℤ := h6
  exact ⟨G.asEquivalence.inverse, inferInstance, ⟨inferInstance, inferInstance⟩, ⟨h5, G.asEquivalence.toAdjunction.isTriangulated_rightAdjoint⟩, ⟨G.asEquivalence.counitIso⟩⟩
end Abs

section Quiver
variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 1 holds: the instances of `GF` -/
theorem tri (i : Q) : TWIST.TRI i := ⟨inferInstance, inferInstance⟩

/-- **the quasi-inverse** -/
theorem qinv_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hS : STAB Q) (hF : FFD i) (hE : ESS Q) : ∃ Φ : DQ Q ⥤ DQ Q, IsQInv i Φ := by
  have hs : StabAt i := hS i hl
  have := GD_equiv i hs hF (hE i hl hF)
  obtain ⟨Φ, h1, h2, h3, ⟨e⟩⟩ := absInv (GD i hs)
  exact ⟨Φ, h1, h2, h3, ⟨(Functor.isoWhiskerRight e (inD Q) : (Φ ⋙ GD i hs) ⋙ inD Q ≅ 𝟭 _ ⋙ inD Q)⟩⟩

variable (Q) in
/-- step 9 (b), for the one object `S_i` -/
def ISTWSO : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → BASIS Q → FFPD i → FAM Q → ∀ Φ : DQ Q ⥤ DQ Q, IsQInv i Φ → IsTwist (So Q i) Φ

/-- step 8 (a): `S_i` is `G E'` for some `E'` in `D` -/
theorem sims (i : Q) (hl : IsEmpty (i ⟶ i)) : TWGEN.SIM i := (GSI.gsd i hl (So Q i) (isSimpleAt_So i)).2.2

/-- **all inputs of step 9** for a quiver without oriented circle: no hypothesis is left -/
theorem input (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) : INPUT Q :=
  have g : GENS Q := TWGEN.gens hQ
  have s : STAB Q := STAB6.stab g TWGEN.cells tri
  ⟨fun i _ => tri i, unitProof_BASIS Q, keys, g, s, TWGEN.ess hQ tri s sims, fun i hi => ffd keys TWGEN.cells g i hi⟩

/-- a spherical twist in `S_i` at each node without a loop, from the inputs and step 9 (b) -/
theorem twist_of (hT : ISTWSO Q) (h : INPUT Q) (i : Q) (hl : IsEmpty (i ⟶ i)) : ∃ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ := by
  obtain ⟨-, h9, hK, hG, h6, h8, h7⟩ := h
  obtain ⟨Φ, hΦ⟩ := qinv_of i hl h6 (h7 i hl) h8
  exact ⟨Φ, hT i hl h9 (fun F => ffp_all hK hG i hl i F) fam_of Φ hΦ⟩
end Quiver

/-- **The spherical twists exist**, for a quiver without oriented circle and for each orientation of a finite diagram -/
def UNIT_TWIST : Prop :=
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ (i : B) (p : Quiver.Path i i), p.length = 0) →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ)

/-- the assembly, with step 10 as a theorem (`TWIST10.unit_of_So`). The only hypothesis is step 9 (b). -/
theorem unit_of (hT : ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)], ISTWSO Q) : UNIT_TWIST :=
  TWIST10.unit_of_So fun Q _ _ _ hQ i => twist_of (hT Q) (input hQ) i (TWIST10.no_loop hQ i)

/-- **THE BRIDGE to the node K8 (a)** of SKEL.lean version A -/
theorem skel_K8a (h : UNIT_TWIST) {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hB : SKEL.Dyn B) : SKEL.K8a B := by
  obtain ⟨M, W, _, _, cs, -, -, hO⟩ := hB
  exact fun i S hS => h.2 B W M cs hO i S hS
end K8A
end
