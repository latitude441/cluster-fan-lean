/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Glue
public import Library.Base016.MainOpt
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

namespace GlueOpt

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem toF16_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF16 χ).colour = χ.colour := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

/-- The other colouring: the colours renamed, the same classes. -/
theorem swap_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : χ.swap.colour = fun i => !χ.colour i := rfl

end Bridges

section BridgesCPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem sphi_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = F16.Sphi (toF16 χ) a := rfl

theorem xv_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a = F16.xv (toF16 χ) a := rfl

end BridgesCPF

section Colour

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- distinct nodes of one colour have `M i j = 2`. -/
theorem colour_hc {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ i j, i ≠ j → χ.colour i = χ.colour j → M i j = 2 :=
  fun _ _ hij h => F16.Glue.coxeterMatrix_eq_two_of_colour_eq (toF16 χ) hij h

/-- A `Finset.noncommProd` of simple reflections is the word product along `Finset.toList`. -/
theorem noncommProd_simple_eq_wordProd (cs : CoxeterSystem M W) (s : Finset B)
    (comm : (s : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    s.noncommProd cs.simple comm = cs.wordProd s.toList := by
  classical
  rw [CoxeterSystem.wordProd, ← Finset.noncommProd_toFinset s.toList cs.simple _ (Finset.nodup_toList s)]
  exact Finset.noncommProd_congr (Finset.toList_toFinset s).symm (fun _ _ => rfl) comm

theorem prod_eq_tElt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = tElt cs χ.colour b := by
  unfold Bicolouring.prod tElt
  exact noncommProd_simple_eq_wordProd cs _ _

/-- A class product is an involution. -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  rw [prod_eq_tElt]
  exact Glue.tElt_mul_self cs χ.colour (colour_hc χ) b

end Colour

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, `1 - σ(c)` is bijective
(`c = χ.prod true * χ.prod false`) and `xv χ a` solves `x - σ(c) x = a`. -/
theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  F16.one_sub_cox_bijective cs (toF16 χ)

/-- Uniqueness: for finite `W`, every solution `x` of `x - σ(c) x = a` is `xv χ a`. -/
theorem eq_xv_of_sub_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a x : B →₀ ℝ}
    (hx : x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) :
    x = xv χ a := by
  obtain ⟨hbij, hspec⟩ := one_sub_cox_bijective cs χ
  apply hbij.1
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  rw [hx, hspec a]

end CPF

end GlueOpt

end F28
