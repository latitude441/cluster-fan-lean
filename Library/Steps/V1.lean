/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E3a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace V1

open F16

def UNIT_V1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)), S ⊆ aPos cs → S.Nonempty →
      ∃ a ∈ S, ∃ d : (B →₀ ℝ) →ₗ[ℝ] ℝ, d a = 1 ∧
        (∀ b ∈ S, b ≠ a → d b ≤ 0) ∧
        (∀ b ∈ S, b ≠ a → Compat χ a b → d b = 0)

end V1

namespace HXV1Aux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- A pivot of `S`: a label `a ∈ S` and a linear form `d` as in Lemma 4.1. -/
def HasPivot (S : Set (B →₀ ℝ)) : Prop :=
  ∃ a ∈ S, ∃ d : (B →₀ ℝ) →ₗ[ℝ] ℝ, d a = 1 ∧
    (∀ b ∈ S, b ≠ a → d b ≤ 0) ∧ (∀ b ∈ S, b ≠ a → Compat χ a b → d b = 0)

/-- Step 1 of the paper: a set containing `-α_i` has the pivot `-α_i` with `d(x) = -x_i`. -/
theorem pivot_neg (S : Set (B →₀ ℝ)) (hS : S ⊆ (aPos cs : Set (B →₀ ℝ))) (i : B) (hi : -simpleRoot i ∈ S) :
    HasPivot χ S := by
  refine ⟨-simpleRoot i, hi, -(Finsupp.lapply i), ?_, ?_, ?_⟩
  · simp [F16.simpleRoot]
  · intro b hb hne
    have := HXE3AAux.coeff_nonneg (cs := cs) i (hS hb) hne
    simp only [LinearMap.neg_apply, Finsupp.lapply_apply]
    linarith
  · intro b hb hne hc
    have h0 := (F49.C1Api.compat_neg_simple cs χ i b (hS hb)).1 hc
    simp [h0]

/-- Step 2 of the paper: if `τ_e` (that is `F` or `F'`) acts on `S` as a linear map `L`, a pivot of `τ_e(S)` gives a
pivot of `S` (with the form `d ∘ L`), since `τ_e` is injective on labels and keeps compatibility. -/
theorem pivot_back (e : Bool) (S : Set (B →₀ ℝ)) (hS : S ⊆ (aPos cs : Set (B →₀ ℝ)))
    (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hL : ∀ b ∈ S, F49.tauC χ e b = L b)
    (h : HasPivot χ (F49.tauC χ e '' S)) : HasPivot χ S := by
  obtain ⟨a', ha', d, hd1, hd2, hd3⟩ := h
  obtain ⟨a, ha, rfl⟩ := ha'
  refine ⟨a, ha, d.comp L, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply, ← hL a ha, hd1]
  · intro b hb hne
    rw [LinearMap.comp_apply, ← hL b hb]
    exact hd2 _ (Set.mem_image_of_mem _ hb) (HXE3AAux.tau_ne χ e (hS hb) (hS ha) hne)
  · intro b hb hne hc
    rw [LinearMap.comp_apply, ← hL b hb]
    exact hd3 _ (Set.mem_image_of_mem _ hb) (HXE3AAux.tau_ne χ e (hS hb) (hS ha) hne)
      ((HXE3AAux.tau_compat χ e (hS ha) (hS hb)).2 hc)

/-- On a set without negative simple roots `τ_e` is the linear map `σ(c_e)`. -/
theorem tau_lin (e : Bool) (S : Set (B →₀ ℝ)) (hno : ∀ i, -simpleRoot i ∉ S) :
    ∀ b ∈ S, F49.tauC χ e b = F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) b := by
  intro b hb
  unfold F49.tauC
  rw [if_neg]
  rintro ⟨i, _, rfl⟩
  exact hno i hb

theorem image_sub (e : Bool) (S : Set (B →₀ ℝ)) (hS : S ⊆ (aPos cs : Set (B →₀ ℝ))) :
    F49.tauC χ e '' S ⊆ (aPos cs : Set (B →₀ ℝ)) := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := hx
  exact HXE3AAux.tau_mem χ e (hS hb)

/-- induction on the number of `R`-steps that carry some label of `S`
to a negative simple root. -/
theorem pivot_iter (n : ℕ) : ∀ (S : Set (B →₀ ℝ)), S ⊆ (aPos cs : Set (B →₀ ℝ)) → ∀ b ∈ S, ∀ i : B,
    (Rphi χ)^[n] b = -simpleRoot i → HasPivot χ S := by
  induction n with
  | zero =>
    intro S hS b hb i hbi
    simp only [Function.iterate_zero, id_eq] at hbi
    subst hbi
    exact pivot_neg χ S hS i hb
  | succ n ih =>
    intro S hS b hb i hbi
    by_cases h0 : ∃ j, -simpleRoot j ∈ S
    · obtain ⟨j, hj⟩ := h0
      exact pivot_neg χ S hS j hj
    push_neg at h0
    apply pivot_back χ false S hS _ (tau_lin χ false S h0)
    have hTs : F49.tauC χ false '' S ⊆ (aPos cs : Set (B →₀ ℝ)) := image_sub χ false S hS
    by_cases h1 : ∃ j, -simpleRoot j ∈ F49.tauC χ false '' S
    · obtain ⟨j, hj⟩ := h1
      exact pivot_neg χ _ hTs j hj
    push_neg at h1
    apply pivot_back χ true _ hTs _ (tau_lin χ true _ h1)
    refine ih _ (image_sub χ true _ hTs) (Rphi χ b) ?_ i ?_
    · rw [(F49.BaseApi.tau_eq16 cs χ).2.1 b]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hb)
    · rw [← Function.iterate_succ_apply]
      exact hbi

end HXV1Aux

theorem V1.unitProof_V1 : V1.UNIT_V1 := by
  intro B W _ M _ _ cs χ S hS hne
  obtain ⟨b, hb⟩ := hne
  obtain ⟨n, i, hni⟩ := (F49.rot_neg cs χ).1 b (hS hb)
  exact HXV1Aux.pivot_iter χ n (↑S) (fun x hx => hS hx) b hb i hni
