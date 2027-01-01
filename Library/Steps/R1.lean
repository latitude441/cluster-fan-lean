/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G5
public import Library.Steps.E3a
public import Library.Steps.W4d
public import Library.Steps.Slu
public import Library.Steps.W4b
public import Library.Steps.W5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R1

open F26

/-- `M_o = 1/2 (λ_b + λ_{F b})` for the orbit `o = {b, F b}` of the map `F` of the labels, for the pair
with `J` = the colour class `e`: -/
noncomputable def Mo {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) : B →₀ ℝ :=
  (1 / 2 : ℝ) • (E1.lamP (Glue.toF16 χ) e b + E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b))

/-- `P_o = 1/2 (λ_b - λ_{F b})` ("up to sign": the sign depends on which element of the orbit is `b`). -/
noncomputable def Po {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) : B →₀ ℝ :=
  (1 / 2 : ℝ) • (E1.lamP (Glue.toF16 χ) e b - E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b))

/-- `h = χ.order`, `m = ⌊h/2⌋ = h / 2`
(natural division).  Let `o = {b, F b}` be an orbit of `F` that consists of positive roots (`b` and `F b` positive roots;
`F` is an involution of the labels) and `γ` a positive root with `(γ, P_o) = 0`. -/
def UNIT_R1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ),
      b ∈ positiveRoots cs → E3A.Flab (Glue.toF16 χ) e b ∈ positiveRoots cs →
      ∀ γ ∈ positiveRoots cs, E1.formP M γ (Po χ e b) = 0 → ∀ s : ℕ, W4B.IsLayer χ e γ s →
        (s ≤ χ.order / 2 → E1.formP M γ (Mo χ e b) ≤ 0) ∧ (χ.order / 2 < s → 0 ≤ E1.formP M γ (Mo χ e b))

end R1

namespace HXR1Aux

open F26

section Gen

variable {B : Type} {M : CoxeterMatrix B}

theorem formP_add_right (x u v : B →₀ ℝ) : E1.formP M x (u + v) = E1.formP M x u + E1.formP M x v := by
  unfold E1.formP
  rw [map_add]
  ring

theorem formP_sub_right (x u v : B →₀ ℝ) : E1.formP M x (u - v) = E1.formP M x u - E1.formP M x v := by
  unfold E1.formP
  rw [map_sub]
  ring

theorem formP_smul_right (x : B →₀ ℝ) (r : ℝ) (u : B →₀ ℝ) : E1.formP M x (r • u) = r * E1.formP M x u := by
  unfold E1.formP
  rw [map_smul, smul_eq_mul]
  ring

end Gen

end HXR1Aux

open F26 in
theorem R1.unitProof_R1 : R1.UNIT_R1 := by
  intro B W _ M _ _ cs hirr hn χ e b hb hFb γ hγ hP ℓ hℓ
  have hslu := SLU.unitProof_SLU B W M cs hirr χ e
  have hw4d := (W4D.unitProof_W4D B W M cs hirr χ e).1
  have hw5 := W5.unitProof_W5 B W M cs hirr χ e
  obtain ⟨⟨s1, hs1, -⟩, hs1b⟩ := hslu.1 b hb
  have hs1' := hs1b s1 hs1
  have hF1 : W4B.InSlice χ e (E3A.Flab (Glue.toF16 χ) e b) (χ.order - s1) :=
    ((hw4d s1 hs1'.2).1 b hs1)
  have hF2 := (hslu.1 _ hFb).2 _ hF1
  -- linear algebra: (γ, M_o) = (γ, λ_b) = (γ, λ_{F b})
  have hP' : E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = E1.formP M γ (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) := by
    unfold R1.Po at hP
    rw [HXR1Aux.formP_smul_right, HXR1Aux.formP_sub_right] at hP
    have : (1 / 2 : ℝ) ≠ 0 := by norm_num
    rcases mul_eq_zero.1 hP with h | h
    · exact absurd h this
    · linarith
  have hM : E1.formP M γ (R1.Mo χ e b) = E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) := by
    unfold R1.Mo
    rw [HXR1Aux.formP_smul_right, HXR1Aux.formP_add_right, ← hP']
    ring
  rw [hM]
  have hbl : b ∈ F26.positiveRoots cs ∨ ∃ i : B, b = -F26.simpleRoot i := Or.inl hb
  have hFbl : E3A.Flab (Glue.toF16 χ) e b ∈ F26.positiveRoots cs ∨
      ∃ i : B, E3A.Flab (Glue.toF16 χ) e b = -F26.simpleRoot i := Or.inl hFb
  have Sb := hw5 b hbl γ hγ s1 ℓ hs1 hℓ
  have SFb := hw5 _ hFbl γ hγ (χ.order - s1) ℓ hF1 hℓ
  by_cases hcase : 2 * s1 ≤ χ.order
  · refine ⟨fun hle => ?_, fun hgt => ?_⟩
    · have := (SFb.1 (by omega))
      rw [← hP'] at this
      exact this
    · exact Sb.2 (by omega)
  · refine ⟨fun hle => ?_, fun hgt => ?_⟩
    · exact Sb.1 (by omega)
    · have := (SFb.2 (by omega))
      rw [← hP'] at this
      exact this
