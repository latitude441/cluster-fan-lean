/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux1
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux5

open F1 F16 F18 IsoApiAux1

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The hypothesis `hC1` of `iso_dih_diag`: -/
def AllC1 : Prop :=
  ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), CompatC1 χ'

/-- The hypothesis `hC5` of `iso_dih_diag`: -/
def AllC5 : Prop :=
  ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), LinkNegC5 χ'

section Concl

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]

/-- The conclusion of `iso_dih_diag` for `F`. -/
def IsoConcl (cs : CoxeterSystem M W) (cs₂ : CoxeterSystem M₂ W₂) (χ₂ : Bicolouring cs₂)
    (F : (B →₀ ℝ) → (B₂ →₀ ℝ)) : Prop :=
  ∃ δ : B ≃ B₂, (∀ i j, M₂ (δ i) (δ j) = M i j) ∧ ∃ (k : ℕ) (s : Bool),
    ∀ a ∈ aPos cs, F a = (if s then Sphi χ₂ else id) ((Rphi χ₂)^[k] (Finsupp.mapDomain δ a))

/-- A diagram isomorphism `δ : -/
theorem mapDomain_aPos {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} (hirr : IsIrreducible M)
    (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂) (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) :
    ∀ a ∈ aPos cs, Finsupp.mapDomain δ a ∈ aPos cs₂ := by
  classical
  have hcomm : ∀ i j, χ₂.colour (δ i) = χ₂.colour (δ j) → Commute (cs.simple i) (cs.simple j) := by
    intro i j hij
    by_cases hne : i = j
    · subst hne; exact Commute.refl _
    · have h2 : M₂ (δ i) (δ j) = 2 :=
        F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ₂ (fun e => hne (δ.injective e)) hij
      exact F16.Opt.commute_simple_of_eq_two cs ((hδM i j).symm.trans h2)
  let χ : Bicolouring cs := ⟨fun i => χ₂.colour (δ i), hcomm⟩
  let Q : CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  have hres := F47.res_factor cs₂ χ₂ Q δ δ.injective (fun i i' => (hδM i i').symm) (fun i => rfl) false ∅
    (by simp) (by simp) (by
      intro i j _ hj
      exact absurd ⟨δ.symm j, by simp⟩ hj)
  intro a ha
  exact (hres a ha).1

end Concl

/-- **ISO (a) at rank `n`**: the statement of `iso_dih_diag` for irreducible systems of rank `n` (relative to the
global `hC1`, `hC5`), the induction hypothesis of ELV 2.5. -/
def IsoAt (_hC1 : AllC1) (_hC5 : AllC5) (n : ℕ) : Prop :=
  ∀ (B W B₂ W₂ : Type) [Fintype B] [Group W] [Finite W] [Fintype B₂] [Group W₂] [Finite W₂]
    (M : CoxeterMatrix B) (M₂ : CoxeterMatrix B₂) (cs : CoxeterSystem M W) (cs₂ : CoxeterSystem M₂ W₂)
    (_hirr : IsIrreducible M) (_hirr₂ : IsIrreducible M₂) (χ : Bicolouring cs) (χ₂ : Bicolouring cs₂)
    (F : (B →₀ ℝ) → (B₂ →₀ ℝ)), Fintype.card B = n → GIso χ χ₂ F → IsoConcl cs cs₂ χ₂ F

section Steps

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}

end Steps

end IsoApiAux5

end F51
