/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base014.Basic
public import Library.Base013.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F14

namespace Glue

attribute [local instance high] Finset.decidableDforallFinset

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F13 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F13.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F13 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F13.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F13 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F13.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F13 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F13.parabolic cs J := rfl

theorem longest_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F13.longest cs K := rfl

theorem opp_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F13.opp cs K := rfl

theorem coxeterGraph_eq_F13 (M : CoxeterMatrix B) : coxeterGraph M = F13.coxeterGraph M := rfl

theorem simpleRoot_eq_F13 (i : B) : simpleRoot i = F13.simpleRoot i := rfl

theorem restrictMatrix_eq_F13 (M : CoxeterMatrix B) (K : Set B) :
    restrictMatrix M K = F13.restrictMatrix M K := rfl

theorem isConnectedOn_iff_F13 (M : CoxeterMatrix B) (K : Finset B) :
    IsConnectedOn M K ↔ F13.IsConnectedOn M K := Iff.rfl

theorem isOddHUPath_iff_F13 (M : CoxeterMatrix B) (ι : B → B) (K0 : Finset B) (r : ℕ)
    (f : Fin (2 * r) → B) : IsOddHUPath M ι K0 r f ↔ F13.IsOddHUPath M ι K0 r f := Iff.rfl

theorem isLabel3Path_iff_F13 (M : CoxeterMatrix B) {n : ℕ} (x : Fin n → B) :
    IsLabel3Path M x ↔ F13.IsLabel3Path M x := Iff.rfl

theorem isComponent_iff_F13 (M : CoxeterMatrix B) (K C : Finset B) :
    IsComponent M K C ↔ F13.IsComponent M K C := Iff.rfl

theorem cStar_eq_F13 (a : B) (C : Finset B) : cStar a C = F13.cStar a C := rfl

theorem cX_eq_F13 {n : ℕ} (x : Fin n → B) : cX x = F13.cX x := rfl

def toF13 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def ofF13 {cs : CoxeterSystem M W} (χ : F13.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF13_toF13 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF13 (toF13 χ) = χ := rfl

theorem toF13_ofF13 {cs : CoxeterSystem M W} (χ : F13.Bicolouring cs) : toF13 (ofF13 χ) = χ := rfl

theorem toF13_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF13 χ).colour = χ.colour := rfl

theorem prod_eq_F13 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF13 χ).prod b := rfl

theorem order_eq_F13 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF13 χ).order := rfl

theorem isColourSwap_iff_F13 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) :
    IsColourSwap χ K ↔ F13.IsColourSwap (toF13 χ) K := Iff.rfl

end Bridges

section F13Results

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` no label is `∞` (`0`). -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F13.Glue.coxeterMatrix_ne_zero cs i j

theorem oddHU_cryst [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B),
      IsOddHUPath M (opp cs (K0 : Set B)) K0 r f ∧ IsLabel3Path M f :=
  F13.oddHU_cryst cs (toF13 χ) K0 hconn hswap hlab

theorem resU_p [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) {a : B} (ha : a ∈ K0) :
    ∃ C1 : Finset B, (IsComponent M (K0.erase a) C1 ∧ Odd C1.card) ∧
      (∀ C : Finset B, IsComponent M (K0.erase a) C → Odd C.card → C = C1) ∧
      CoxeterSystem.geometricRepresentation cs (longest cs (C1 : Set B)) (simpleRoot a) =
        cStar a C1 ∧
      2 * CoxeterMatrix.geometricForm M (simpleRoot a)
          (CoxeterSystem.geometricRepresentation cs (longest cs (C1 : Set B)) (simpleRoot a)) = 1 :=
  F13.resU_p cs (toF13 χ) K0 hconn hswap hlab ha

theorem resU_line_colour [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (K0 : Finset B) (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) {a : B} (ha : a ∈ K0)
    (C1 : Finset B) (hC1 : IsComponent M (K0.erase a) C1) (hodd : Odd C1.card) :
    ∃ (j : ℕ) (x : Fin (2 * j - 1) → B), 1 ≤ j ∧ IsLabel3Path M x ∧ Set.range x = (C1 : Set B) ∧
      (∀ k : Fin (2 * j - 1), M a (x k) = if (k : ℕ) = 0 then 3 else 2) ∧
      cX x = ∑ i ∈ C1.filter (fun i => χ.colour i ≠ χ.colour a), simpleRoot i :=
  F13.resU_line_colour cs (toF13 χ) K0 hconn hswap hlab ha C1 hC1 hodd

end F13Results

/-! ## 3. Label facts -/

section Labels

variable {B : Type*} {M : CoxeterMatrix B}

/-- An off-diagonal label that is not `0` (`∞`) is at least `2`: off the diagonal it is never `1`
(`CoxeterMatrix.off_diagonal`). -/
theorem two_le_of_ne_zero {i j : B} (hij : i ≠ j) (h0 : M i j ≠ 0) : 2 ≤ M i j := by
  have h1 := M.off_diagonal i j hij
  omega

/-- An odd label is not `0` (`∞`). -/
theorem ne_zero_of_odd {i j : B} (hodd : Odd (M i j)) : M i j ≠ 0 := by
  intro h
  rw [h] at hodd
  exact Nat.not_odd_zero hodd

end Labels

end Glue

end F14
