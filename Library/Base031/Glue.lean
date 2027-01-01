/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.RootGlue
public import Library.Base016.Glue
public import Library.Base016.MainOpt
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base012.Basic
public import Library.Base019.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F16.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F16 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F16.parabolic cs J := rfl

theorem longest_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F16.longest cs K := rfl

theorem opp_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F16.opp cs K := rfl

theorem coxeterGraph_eq_F16 (M : CoxeterMatrix B) : coxeterGraph M = F16.coxeterGraph M := rfl

theorem simpleRoot_eq_F16 (i : B) : simpleRoot i = F16.simpleRoot i := rfl

theorem roots_eq_F16 (cs : CoxeterSystem M W) : roots cs = F16.roots cs := rfl

theorem isNonneg_iff_F16 (v : B →₀ ℝ) : IsNonneg v ↔ F16.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F16 (cs : CoxeterSystem M W) : positiveRoots cs = F16.positiveRoots cs := rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

theorem isIndependent_iff_F12 {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (I : Finset V) :
    IsIndependent Δ I ↔ F12.IsIndependent Δ I := Iff.rfl

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem toF16_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF16 χ).colour = χ.colour := rfl

theorem toF9_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF9 χ).colour = χ.colour := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

theorem order_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF16 χ).order := rfl

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

end Bridges

section Cox

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `c_b * c_b = 1` (and `c_w * c_w = 1`): -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' cs (toF9 χ) b

/-- `σ(c_b) ∘ σ(c_b) = 1`. -/
theorem geometricRepresentation_prod_comp_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (b : Bool) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod b)).comp
        (CoxeterSystem.geometricRepresentation cs (χ.prod b)) = LinearMap.id := by
  rw [← Module.End.mul_eq_comp, ← map_mul, prod_mul_self, map_one, Module.End.one_eq_id]

/-- `σ(c_b) (σ(c_b) v) = v`. -/
theorem geometricRepresentation_prod_apply_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b)
        (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
  have h := congrArg (fun f => f v) (geometricRepresentation_prod_comp_self cs χ b)
  exact h

theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) :=
  F9.Glue.opp_univ_spec cs

/-- for finite irreducible `W` and every bicolouring, `h` even iff `ι` keeps every
colour, `h` odd iff `ι` changes every colour; `h` odd forces `ι` fixed-point-free and `|B|` even. -/
theorem cc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F9.lemmaCC cs hirr (toF9 χ)

/-- for finite irreducible `W`, an isometry `g` of `B` with a fixed line and
no eigenvalue `-1` forces `|B|` odd and `h` even. -/
theorem par_isometry [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hg : ∀ u v, CoxeterMatrix.geometricForm M (g u) (g v) = CoxeterMatrix.geometricForm M u v)
    (hfix : Module.finrank ℝ (LinearMap.ker (g - LinearMap.id)) = 1)
    (hneg : ∀ v, g v = -v → v = 0) :
    Odd (Fintype.card B) ∧ Even χ.order ∧ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i :=
  F9.lemmaPAR_isometry cs hirr (toF9 χ) g hg hfix hneg

/-- for finite `W`, the roots supported in `J` are the `σ(u) α_j`, `u ∈ W_J`,
`j ∈ J`. -/
theorem supp_a [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} =
      {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J,
        CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β} :=
  F19.supp_a cs J

end Cox

section CoxType

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` (reducible allowed) and every
bicolouring, `1 - σ(c_b c_w)` is bijective. -/
theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) :=
  (F16.one_sub_cox_bijective cs (toF16 χ)).1

end CoxType

end Glue

end F31
