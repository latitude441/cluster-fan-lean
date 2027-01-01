/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Simples
public import Library.Stab.Ktwist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! At a node i without loop a twist in the model S_i is a twist in each simple object at i. -/

set_option linter.unusedSectionVars false
section
namespace TWIST10
open CategoryTheory VIII10C.DG VIII10C.CatStab SIMPLES

/-- step 10 -/
def STEP10 : Prop :=
  ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (i : Q), IsEmpty (i ⟶ i) → ∀ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ → ∀ S : DQ Q, IsSimpleAt i S → IsTwist S Φ

theorem step10 : STEP10 := fun Q _ _ _ i hl Φ h S hS => by
  obtain ⟨e⟩ := simple_unique hl (isSimpleAt_So i) hS
  exact KTWIST.isTwist_iso e h

/-- a quiver without oriented circle has no loop -/
theorem no_loop {Q : Type} [Quiver.{0} Q] (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) : IsEmpty (i ⟶ i) :=
  ⟨fun a => absurd (hQ i a.toPath) (by simp)⟩

/-- the first clause of `UNIT_TWIST` -/
def TWISTS : Prop :=
  ∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ (i : B) (p : Quiver.Path i i), p.length = 0) →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ

/-- the second clause of `UNIT_TWIST` -/
def TWISTS_OR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ

/-- the hypothesis: a twist in `S_i` at each node of each finite quiver without oriented circle -/
def TWIST_So : Prop :=
  ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)], (∀ (i : Q) (p : Quiver.Path i i), p.length = 0) → ∀ i : Q, ∃ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ

theorem unit_of_So (h : TWIST_So) : TWISTS ∧ TWISTS_OR := by
  have h1 : TWISTS := fun B _ _ _ hQ i S hS => by
    obtain ⟨Φ, hΦ⟩ := h B hQ i
    exact ⟨Φ, step10 B i (no_loop hQ i) Φ hΦ S hS⟩
  exact ⟨h1, fun B W _ _ M _ _ cs _ _ hO i S hS => h1 B (orient_no_circle cs hO) i S hS⟩

/-- The statement of the unit. -/
def UNIT_STEP10 : Prop := STEP10 ∧ (TWIST_So → TWISTS ∧ TWISTS_OR)

theorem unitProof_STEP10 : UNIT_STEP10 := ⟨step10, unit_of_So⟩

open CategoryTheory.Limits CategoryTheory.Pretriangulated in
/-- **Planted break.** Step 10 without the condition `IsSimpleAt i S` is false for each `Φ` that is a twist in `S_i`, if `S_i` is 3-spherical: then `Φ` would be a twist in 0, so `E ≅ Φ E` for each `E`, but `Φ S_i ≅ S_i[-2]` and `Hom(S_i, S_i[-2]) = 0`. -/
theorem plant {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (i : Q) (hs : KTWIST.Sph3 (So Q i)) (Φ : DQ Q ⥤ DQ Q) (h : IsTwist (So Q i) Φ) : ¬ ∀ S : DQ Q, IsTwist S Φ := by
  intro hall
  have := KTWIST.dq_shift_linear Q
  obtain ⟨η, h1⟩ := h.2.2.2
  obtain ⟨u⟩ : Nonempty (Φ.obj (So Q i) ≅ (So Q i)⟦(-2 : ℤ)⟧) := (KTWIST.exists_dt (h1 (So Q i))).elim fun D => D.at_self hs
  obtain ⟨Z, hZ⟩ : ∃ Z : DQ Q, IsZero Z := HasZeroObject.zero
  obtain ⟨η', h2⟩ := (hall Z).2.2.2
  obtain ⟨d, b, X, ι, ev, δ, -, ⟨hc⟩, -, hT⟩ := h2 (So Q i)
  have hX : IsZero X := (IsZero.iff_id_eq_zero X).2 (Cofan.IsColimit.hom_ext hc _ _ fun p => ((shiftFunctor (DQ Q) p.1).map_isZero hZ).eq_of_src _ _)
  have h3 : IsIso (η'.app (So Q i)) := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hX
  let e : So Q i ≅ (So Q i)⟦(-2 : ℤ)⟧ := (asIso (η'.app (So Q i))).trans u
  have h6 : e.hom = 0 := by
    obtain ⟨D⟩ := KTWIST.exists_dt (h1 ((So Q i)⟦(-2 : ℤ)⟧))
    have := D.fin 0
    have h4 : KTWIST.hd (So Q i) ((So Q i)⟦(-2 : ℤ)⟧) 0 = 0 := by rw [KTWIST.hd_self hs]; norm_num
    have h5 : (shiftFunctorZero (DQ Q) ℤ).hom.app (So Q i) ≫ e.hom = 0 := KTWIST.zero_of_hd h4 _
    rw [← cancel_epi ((shiftFunctorZero (DQ Q) ℤ).hom.app (So Q i)), h5, comp_zero]
  have h7 : IsZero (So Q i) := (IsZero.iff_id_eq_zero _).2 (by rw [← e.hom_inv_id, h6, zero_comp])
  have h8 := hs 0
  rw [ite_eq_left (Or.inl rfl)] at h8
  have : Subsingleton (So Q i ⟶ (So Q i)⟦(0 : ℤ)⟧) := ⟨fun a b => h7.eq_of_src a b⟩
  rw [Module.finrank_zero_of_subsingleton] at h8
  exact zero_ne_one h8

end TWIST10
end
