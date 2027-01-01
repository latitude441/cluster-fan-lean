/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base014.Glue
public import Library.Base014.Label

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F14

attribute [local instance high] Finset.decidableDforallFinset

section SC1

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- classification-
free). For every Coxeter matrix (no group, no finiteness): under the library's convention `IsCrystallographic M`,
every finite off-diagonal label is `2`, `3`, `4` or `6`. (`M i j ≠ 0` is needed: the label `0`, read as `∞`,
has the integer value `4`.) -/
theorem isCrystallographic_label_mem (hcr : IsCrystallographic M) {i j : B} (hij : i ≠ j)
    (h0 : M i j ≠ 0) : M i j ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨A, hA⟩ := hcr
  exact Label.label_mem_of_int (Glue.two_le_of_ne_zero hij h0) (hA i j hij)

/-- For finite `W`: under `IsCrystallographic M`, every off-diagonal label is
`2`, `3`, `4` or `6`. -/
theorem isCrystallographic_label_mem_of_finite [Finite W] (cs : CoxeterSystem M W)
    (hcr : IsCrystallographic M) {i j : B} (hij : i ≠ j) : M i j ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  exact isCrystallographic_label_mem hcr hij (Glue.coxeterMatrix_ne_zero cs i j)

/-- For every Coxeter matrix (no group, no finiteness: an odd label is not
`0`): under `IsCrystallographic M`, every odd off-diagonal label is `3`. -/
theorem isCrystallographic_odd_label_eq_three (hcr : IsCrystallographic M) {i j : B} (hij : i ≠ j)
    (hodd : Odd (M i j)) : M i j = 3 := by
  have h := isCrystallographic_label_mem hcr hij (Glue.ne_zero_of_odd hodd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rw [Nat.odd_iff] at hodd
  omega

end SC1

section ODDHU

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem oddHU_crystallographic [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hcr : IsCrystallographic M) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B),
      IsOddHUPath M (opp cs (K0 : Set B)) K0 r f ∧ IsLabel3Path M f := by
  exact Glue.oddHU_cryst cs χ K0 hconn hswap
    (fun _ _ _ _ hij => isCrystallographic_label_mem_of_finite cs hcr hij)

end ODDHU

section RES

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem resU_p_crystallographic [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hcr : IsCrystallographic M) {a : B} (ha : a ∈ K0) :
    ∃ C1 : Finset B, (IsComponent M (K0.erase a) C1 ∧ Odd C1.card) ∧
      (∀ C : Finset B, IsComponent M (K0.erase a) C → Odd C.card → C = C1) ∧
      CoxeterSystem.geometricRepresentation cs (longest cs (C1 : Set B)) (simpleRoot a) =
        cStar a C1 ∧
      2 * CoxeterMatrix.geometricForm M (simpleRoot a)
          (CoxeterSystem.geometricRepresentation cs (longest cs (C1 : Set B)) (simpleRoot a)) = 1 := by
  exact Glue.resU_p cs χ K0 hconn hswap
    (fun _ _ _ _ hij => isCrystallographic_label_mem_of_finite cs hcr hij) ha

theorem resU_line_colour_crystallographic [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (K0 : Finset B) (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hcr : IsCrystallographic M) {a : B} (ha : a ∈ K0)
    (C1 : Finset B) (hC1 : IsComponent M (K0.erase a) C1) (hodd : Odd C1.card) :
    ∃ (j : ℕ) (x : Fin (2 * j - 1) → B), 1 ≤ j ∧ IsLabel3Path M x ∧ Set.range x = (C1 : Set B) ∧
      (∀ k : Fin (2 * j - 1), M a (x k) = if (k : ℕ) = 0 then 3 else 2) ∧
      cX x = ∑ i ∈ C1.filter (fun i => χ.colour i ≠ χ.colour a), simpleRoot i := by
  exact Glue.resU_line_colour cs χ K0 hconn hswap
    (fun _ _ _ _ hij => isCrystallographic_label_mem_of_finite cs hcr hij) ha C1 hC1 hodd

end RES

end F14
