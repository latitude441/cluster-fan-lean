/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2c2pf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2MOBD

open Finset F1 F16

/-- **The dual Moebius recursion.** -/
def MOBDUAL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (Z Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Z → P2T1.IsFlat cs Y → Z ≤ Y → Z ≠ Y →
      ∑ᶠ (V : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs V ∧ Z ≤ V ∧ V ≤ Y), μ V Z = 0

/-- the dual Moebius recursion, no hypothesis. -/
def UNIT_P2MOBD : Prop := MOBDUAL

end P2MOBD

namespace HXP2MOBDAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)

/-- The finite set of flats. -/
noncomputable def Fl : Finset S := (HXP2L1FAux.finite_flats cs).toFinset

theorem mem_Fl (Y : S) : Y ∈ Fl cs ↔ P2T1.IsFlat cs Y := by
  unfold Fl
  rw [Set.Finite.mem_toFinset]
  rfl

theorem fsum {R : Type*} [AddCommMonoid R] (P : S → Prop) [DecidablePred P] (f : S → R) :
    (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ P Y), f Y) = ∑ Y ∈ Fl cs, if P Y then f Y else 0 := by
  have hs : {Y : S | P2T1.IsFlat cs Y ∧ P Y} = (((Fl cs).filter P : Finset S) : Set S) := by
    ext Y
    constructor
    · rintro ⟨h1, h2⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_Fl cs Y).2 h1, h2⟩)
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h)
      exact ⟨(mem_Fl cs Y).1 h1, h2⟩
  calc (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ P Y), f Y) = ∑ᶠ Y ∈ {Y : S | P2T1.IsFlat cs Y ∧ P Y}, f Y := rfl
    _ = ∑ Y ∈ (Fl cs).filter P, f Y := by rw [hs, finsum_mem_coe_finset]
    _ = _ := Finset.sum_filter _ _

theorem mobdual (μ : S → S → ℤ) (hμ : P2T1.IsMobius cs μ) (Z Y : S) (hZ : P2T1.IsFlat cs Z) (hY : P2T1.IsFlat cs Y)
    (hne : Z ≠ Y) : ∑ᶠ (V : S) (_ : P2T1.IsFlat cs V ∧ Z ≤ V ∧ V ≤ Y), μ V Z = 0 := by
  classical
  let A : Matrix (Fl cs) (Fl cs) ℤ := fun x y => if (y : S) ≤ x then μ x y else 0
  let E : Matrix (Fl cs) (Fl cs) ℤ := fun x y => if (y : S) ≤ x then 1 else 0
  have hAE : A * E = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hk : ∑ z : Fl cs, A x z * E z y = ∑ V ∈ Fl cs, if ((y : S) ≤ V ∧ V ≤ (x : S)) then μ x V else 0 := by
      rw [← Finset.sum_coe_sort (Fl cs)]
      apply Finset.sum_congr rfl
      intro z _
      simp only [A, E]
      by_cases h1 : (z : S) ≤ x <;> by_cases h2 : (y : S) ≤ z <;> simp [h1, h2]
    rw [hk]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, Finset.sum_eq_single (x : S)]
      · rw [if_pos ⟨le_rfl, le_rfl⟩]
        exact hμ.1 _ ((mem_Fl cs _).1 x.2)
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hb (le_antisymm h2 h1)
      · intro h
        exact absurd x.2 h
    · rw [if_neg hxy]
      by_cases hle : (y : S) ≤ x
      · rw [← fsum cs (fun V => (y : S) ≤ V ∧ V ≤ (x : S)) (fun V => μ x V)]
        exact hμ.2 x y ((mem_Fl cs _).1 x.2) ((mem_Fl cs _).1 y.2) hle (fun h => hxy (Subtype.ext h).symm)
      · apply Finset.sum_eq_zero
        intro V _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hle (le_trans h1 h2)
  have hEA : E * A = 1 := mul_eq_one_comm.mp hAE
  have hY' : Y ∈ Fl cs := (mem_Fl cs Y).2 hY
  have hZ' : Z ∈ Fl cs := (mem_Fl cs Z).2 hZ
  have he := congrFun (congrFun hEA ⟨Y, hY'⟩) ⟨Z, hZ'⟩
  rw [Matrix.mul_apply, Matrix.one_apply, if_neg (fun h => hne (congrArg Subtype.val h).symm)] at he
  rw [fsum cs (fun V => Z ≤ V ∧ V ≤ Y) (fun V => μ V Z), ← Finset.sum_coe_sort (Fl cs)]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro v _
  simp only [A, E]
  by_cases h1 : (v : S) ≤ Y <;> by_cases h2 : Z ≤ (v : S) <;> simp [h1, h2]

end HXP2MOBDAux

namespace P2MOBD

theorem unitProof_P2MOBD : UNIT_P2MOBD := by
  intro B W _ _ _ _ _ M cs μ hμ Z Y hZ hY _ hne
  exact HXP2MOBDAux.mobdual cs μ hμ Z Y hZ hY hne

end P2MOBD
