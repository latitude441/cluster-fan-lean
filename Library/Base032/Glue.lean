/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base032.Basic
public import Library.Base020.Basic
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F32

namespace Glue

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## 1. Field maps -/

/-- never cast. -/
def toF20 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def ofF20 {cs : CoxeterSystem M W} (χ : F20.Bicolouring cs) : F32.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF26 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def reflToF20 : F32.Refl → F20.Refl
  | F32.Refl.S => F20.Refl.S
  | F32.Refl.SR => F20.Refl.SR

theorem ofF20_toF20 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : ofF20 (toF20 χ) = χ := rfl

theorem toF20_ofF20 {cs : CoxeterSystem M W} (χ : F20.Bicolouring cs) : toF20 (ofF20 χ) = χ := rfl

theorem colour_toF20 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : (toF20 χ).colour = χ.colour := rfl

theorem colour_toF26 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : (toF26 χ).colour = χ.colour := rfl

theorem reflToF20_S : reflToF20 F32.Refl.S = F20.Refl.S := rfl

theorem reflToF20_SR : reflToF20 F32.Refl.SR = F20.Refl.SR := rfl

/-! ## 2. rfl bridges (non-recursive copies) -/

section Bridges

variable (cs : CoxeterSystem M W)

theorem geometricForm_eq : F32.CoxeterMatrix.geometricForm M = F20.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq26 : F32.CoxeterMatrix.geometricForm M = F26.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq :
    F32.CoxeterMatrix.geometricReflection M = F20.CoxeterMatrix.geometricReflection M := rfl

theorem geometricReflection_eq26 :
    F32.CoxeterMatrix.geometricReflection M = F26.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq :
    F32.CoxeterSystem.geometricRepresentation cs = F20.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq26 :
    F32.CoxeterSystem.geometricRepresentation cs = F26.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq : F32.parabolic cs = F20.parabolic cs := rfl

theorem longest_eq : F32.longest cs = F20.longest cs := rfl

theorem opp_eq : F32.opp cs = F20.opp cs := rfl

theorem coxeterGraph_eq : F32.coxeterGraph M = F20.coxeterGraph M := rfl

theorem coxeterGraph_eq26 : F32.coxeterGraph M = F26.coxeterGraph M := rfl

theorem simpleRoot_eq : (F32.simpleRoot : B → B →₀ ℝ) = F20.simpleRoot := rfl

theorem simpleRoot_eq26 : (F32.simpleRoot : B → B →₀ ℝ) = F26.simpleRoot := rfl

theorem roots_eq : F32.roots cs = F20.roots cs := rfl

theorem roots_eq26 : F32.roots cs = F26.roots cs := rfl

theorem isNonneg_eq : (F32.IsNonneg : (B →₀ ℝ) → Prop) = F20.IsNonneg := rfl

theorem positiveRoots_eq : F32.positiveRoots cs = F20.positiveRoots cs := rfl

theorem positiveRoots_eq26 : F32.positiveRoots cs = F26.positiveRoots cs := rfl

theorem isIrreducible_eq : F32.IsIrreducible M = F20.IsIrreducible M := rfl

theorem isIrreducible_eq26 : F32.IsIrreducible M = F26.IsIrreducible M := rfl

theorem isFundamentalWeights_eq [DecidableEq B] :
    F32.IsFundamentalWeights M = F20.IsFundamentalWeights M := rfl

theorem thetaV_eq (θ : Equiv.Perm B) : F32.thetaV θ = F20.thetaV θ := rfl

theorem aPos_eq [Fintype B] [Finite W] : F32.aPos cs = F20.aPos cs := rfl

theorem aPos_eq26 [Fintype B] [Finite W] : F32.aPos cs = F26.aPos cs := rfl

theorem refl_colour_eq (F : F32.Refl) : F32.Refl.colour F = F20.Refl.colour (reflToF20 F) := by
  cases F <;> rfl

theorem epsForm_eq26 [Fintype B] (c : B → Bool) : F32.epsForm c = F26.epsForm c := rfl

variable [Fintype B] {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs)

theorem prod_eq (b : Bool) : χ.prod b = (toF20 χ).prod b := rfl

theorem prod_eq26 (b : Bool) : χ.prod b = (toF26 χ).prod b := rfl

theorem order_eq : χ.order = (toF20 χ).order := rfl

theorem order_eq26 : χ.order = (toF26 χ).order := rfl

theorem Rphi_eq : F32.Rphi χ = F20.Rphi (toF20 χ) := rfl

theorem Sphi_eq : F32.Sphi χ = F20.Sphi (toF20 χ) := rfl

theorem Compat_eq : F32.Compat χ = F20.Compat (toF20 χ) := rfl

theorem gammaC_eq [Finite W] : F32.gammaC χ = F20.gammaC (toF20 χ) := rfl

theorem xv_eq : F32.xv χ = F20.xv (toF20 χ) := rfl

theorem tauC_eq : F32.tauC χ = F20.tauC (toF20 χ) := rfl

theorem tauC_eq26 : F32.tauC χ = F26.tauC (toF26 χ) := rfl

theorem tauOrbit_eq : F32.tauOrbit χ = F20.tauOrbit (toF20 χ) := rfl

theorem classList_eq : F32.classList χ = F20.classList (toF20 χ) := rfl

theorem classList_eq26 : F32.classList χ = F26.classList (toF26 χ) := rfl

theorem fzDC_eq26 : F32.fzDC χ = F26.fzDC (toF26 χ) := rfl

theorem Flab_eq (F : F32.Refl) : F32.Flab χ F = F20.Flab (toF20 χ) (reflToF20 F) := by
  cases F <;> rfl

theorem kapF_eq (F : F32.Refl) : F32.kapF χ F = F20.kapF (toF20 χ) (reflToF20 F) := by
  cases F <;> rfl

theorem ZF_eq (F : F32.Refl) : F32.ZF χ F = F20.ZF (toF20 χ) (reflToF20 F) := by
  cases F <;> rfl

theorem Aset_eq (θ : Equiv.Perm B) (F : F32.Refl) : F32.Aset χ θ F = F20.Aset (toF20 χ) θ (reflToF20 F) := by
  cases F <;> rfl

theorem AF_eq (F : F32.Refl) : F32.AF χ F = F20.AF (toF20 χ) (reflToF20 F) := by
  cases F <;> rfl

end Bridges

/-! ## 3. Transport lemmas (structural recursion: not elaborator-`rfl` at a symbolic index) -/

section Transport

set_option linter.unusedSimpArgs false

variable [Fintype B] {cs : CoxeterSystem M W}

theorem qWalk_eq (χ : F32.Bicolouring cs) : F32.qWalk χ = F20.qWalk (toF20 χ) := by
  funext t k
  induction k with
  | zero => rfl
  | succ k ih => simp only [F32.qWalk, F20.qWalk, ih]; rfl

theorem awList_eq (χ : F32.Bicolouring cs) : F32.awList χ = F20.awList (toF20 χ) := by
  funext e k
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [F32.awList, F20.awList, ih]; rfl

/-- `awList`: -/
theorem awList_eq26 (χ : F32.Bicolouring cs) : F32.awList χ = F26.awList (toF26 χ) := by
  funext e k
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [F32.awList, F26.awList, ih]; rfl

/-- `awList`: -/
theorem awList20_26 (χ : F20.Bicolouring cs) :
    F20.awList χ = F26.awList (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) := by
  funext e k
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [F20.awList, F26.awList, ih]; rfl

/-- `qMid` (built on `qWalk`). -/
theorem qMid_eq (χ : F32.Bicolouring cs) : F32.qMid χ = F20.qMid (toF20 χ) := by
  funext t; simp only [F32.qMid, F20.qMid, qWalk_eq]; rfl

/-- `midF` (built on `qMid`). -/
theorem midF_eq (χ : F32.Bicolouring cs) (F : F32.Refl) : F32.midF χ F = F20.midF (toF20 χ) (reflToF20 F) := by
  cases F <;> simp only [F32.midF, F20.midF, qMid_eq] <;> rfl

/-- `mF` (built on `qMid`). -/
theorem mF_eq (χ : F32.Bicolouring cs) (F : F32.Refl) : F32.mF χ F = F20.mF (toF20 χ) (reflToF20 F) := by
  cases F <;> funext s <;> simp only [F32.mF, F20.mF, qMid_eq] <;> rfl

/-- `Bset` (built on `qMid`). -/
theorem Bset_eq (χ : F32.Bicolouring cs) (θ : Equiv.Perm B) (F : F32.Refl) :
    F32.Bset χ θ F = F20.Bset (toF20 χ) θ (reflToF20 F) := by
  cases F <;> simp only [F32.Bset, F20.Bset, qMid_eq] <;> rfl

end Transport

/-- definitional: -/
theorem hsc20 [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ F20.roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (F20.coxeterGraph M).Adj i j) →
      ∃ k, β = F20.simpleRoot k ∨ β = -F20.simpleRoot k :=
  F26.hsc cs

theorem hred20 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F20.IsIrreducible M)
    (χ : F20.Bicolouring cs) : ∀ e, cs.IsReduced (F20.awList χ e χ.order) := by
  rw [awList20_26]
  exact F26.hred cs hirr ⟨χ.colour, χ.comm⟩

end Glue

end F32
