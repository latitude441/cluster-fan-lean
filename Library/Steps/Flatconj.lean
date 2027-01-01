/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fliso3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma B.6: flat functions and the solutions of the system

Source: the paper on the geometry of the doubled cluster fan, Appendix B, Lemma B.6, with the definitions of a flat vector and of a flat function that stand before it. The hand proof and the comparison with the text are in the comments of the
theorems `flat_functions` and `conj_solution`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter

namespace APPB6
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP FLISO3

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the complex bilinear scalar product `⟨z, w⟩` on `V_ℂ`, in the coordinates of the simple roots; `⟨α, α⟩ = 2` for each root -/
noncomputable def ipB (M : CoxeterMatrix B) (z w : B → ℂ) : ℂ := ∑ i, z i * ipC M (simpleRoot i) w

/-- `F` is a flat vector near `x`: a holomorphic map with values in `V_ℂ` such that near `x`, for all `ξ`, `∂_ξ F (z) = 1/2 ∑_{b > 0} (b(ξ) / b(z)) ⟨b, F(z)⟩ b`. The positive roots are the labels with nonnegative coordinates. -/
def IsFlatVector (cs : CoxeterSystem M W) (F : (B → ℂ) → B → ℂ) (x : B → ℂ) : Prop :=
  AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 x, ∀ ξ : B → ℂ,
    fderiv ℂ F z ξ = (1 / 2 : ℂ) • ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (ipC M u.1 ξ / ipC M u.1 z * ipC M u.1 (F z)) • cv u.1 else 0

/-- `f` is a flat function near `x`: `f(z) = 2/(h+2) ⟨z, F(z)⟩` near `x`, for a flat vector `F` near `x` -/
def IsFlatFunction (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : (B → ℂ) → ℂ) (x : B → ℂ) : Prop :=
  ∃ F, IsFlatVector cs F x ∧ ∀ᶠ z in 𝓝 x, f z = 2 / ((χ.order : ℂ) + 2) * ipB M z (F z)

end Def

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem ipB_bil (z w : B → ℂ) : ipB M z w = 2 * LOC6Z.bil M z w := by
  unfold ipB
  rw [LOC6Z.bil_cv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ipC_pr]; ring

/-- the right side of the equation of the flat vectors is the connection form -/
theorem rhs_eq (z ξ v : B → ℂ) :
    ((1 / 2 : ℂ) • ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (ipC M u.1 ξ / ipC M u.1 z * ipC M u.1 v) • cv u.1 else 0) = LINEZ.Om cs z ξ v := by
  classical
  rw [LINEZ.Om_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · rw [smul_smul, ipC_pr, ipC_pr, ipC_pr, mul_div_mul_left _ _ (two_ne_zero' ℂ)]
    congr 1
    rw [div_eq_mul_inv]; ring
  · rw [smul_zero]

theorem ev_open {x : B → ℂ} {p : (B → ℂ) → Prop} (h : ∀ᶠ z in 𝓝 x, p z) : ∃ U : Set (B → ℂ), IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, p z := by
  obtain ⟨U, h1, h2, h3⟩ := mem_nhds_iff.1 h
  exact ⟨U, h2, h3, h1⟩

theorem reg_near (e : Reg cs) : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0 := by
  refine Filter.eventually_all.2 fun u => ?_
  by_cases hu : IsNonneg u.1
  · have hr : u.1 ∈ roots cs := by
      rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h | ⟨i, hi⟩
      · exact h.1
      · exfalso
        have h2 := hu i
        rw [hi] at h2
        simp [simpleRoot] at h2
        linarith
    have h1 : pr M u.1 (vc cs e.1) ≠ 0 := CLFOLDOPP.pr_ne cs hr e.2
    exact ((pr M u.1).continuous.continuousAt.eventually_ne h1).mono fun z hz _ => hz
  · exact Filter.Eventually.of_forall fun z h => absurd h hu

/-- **Lemma B.6(1).** Near a point `x` of `V_ℂ^reg` the flat functions are the holomorphic solutions of the system
`∂_ξ ∂_η f = 1/2 ∑_{b > 0} (b(ξ) b(η) / b(z)) ∂_b f`, `∂_z f = (h+2)/2 f`.

HAND PROOF. The sum of `⟨b, v⟩ b` over the positive roots `b` is `h v`, because this linear map commutes with `W`, `W` acts irreducibly, and the trace is `2` times the number `n h / 2` of the positive roots. Let `F` be a flat vector and
`f(z) = 2/(h+2) ⟨z, F(z)⟩`. By this sum `⟨z, ∂_ξ F⟩ = (h/2) ⟨ξ, F⟩`, so `∂_ξ f = ⟨ξ, F⟩`. So `F` is the gradient of `f`, and the scalar product of the equation of `F` with `η` is the first equation of the system; `ξ = z` gives the second one.
Conversely, let `f` be a solution and let `F` be its gradient. The first equation for all `ξ, η` says that `F` is a flat vector, and the second one says that `f(z) = 2/(h+2) ⟨z, F(z)⟩`.

FIDELITY. `e` is a point of `V_ℂ^reg` and `vc cs e` is its vector of coordinates in the basis of the simple roots. `IsFlatVector` and `IsFlatFunction` are the two definitions of the text before the lemma, with `⟨α, α⟩ = 2` for each root. `IsSolP` is
the system (the definition that the formal theorem for Theorem 8.7 uses), with the derivatives in the real directions `ξ, η` as in the text. The colouring `χ` enters only by the Coxeter number `h = χ.order`. No cited theorem is a hypothesis. -/
theorem flat_functions (hM : IsIrreducible M) (e : Reg cs) (f : (B → ℂ) → ℂ) : IsFlatFunction cs χ f (vc cs e.1) ↔ IsSolP cs χ f (vc cs e.1) := by
  rw [solP_iff]
  have hh : ((χ.order : ℂ) + 2) ≠ 0 := CLBOUND.hh2 cs χ
  constructor
  · rintro ⟨F, ⟨h1, h2⟩, h3⟩
    obtain ⟨U, hU, hx, H⟩ := ev_open ((h1.eventually_analyticAt.and h2).and (h3.and (reg_near e)))
    have hw : CLBOUND.IsFlat cs (fun z => (2 : ℂ) • F z) U := fun z hz => by
      have hd : DifferentiableAt ℂ F z := (H z hz).1.1.differentiableAt
      have h5 : HasFDerivAt (fun z => (2 : ℂ) • F z) ((2 : ℂ) • fderiv ℂ F z) z := hd.hasFDerivAt.const_smul (2 : ℂ)
      refine ⟨h5.differentiableAt, fun ξ => ?_⟩
      have h4 : fderiv ℂ (fun z => (2 : ℂ) • F z) z = (2 : ℂ) • fderiv ℂ F z := h5.fderiv
      rw [h4]
      show (2 : ℂ) • fderiv ℂ F z ξ = LINEZ.Om cs z ξ ((2 : ℂ) • F z)
      rw [(H z hz).1.2 ξ, rhs_eq, map_smul]
    refine (CLBOUND.of_flat cs χ hM hU (fun z hz => (H z hz).2.2) hw (fun z hz => ?_) _ hx).1
    rw [(H z hz).2.1, ipB_bil, map_smul, smul_eq_mul]
  · intro h
    have h0 : ∀ᶠ z in 𝓝 (vc cs e.1), IsSol cs χ f z := by
      filter_upwards [h.1.eventually_analyticAt, eventually_eventually_nhds.2 h.2] with z h1 h2 using ⟨h1, h2⟩
    obtain ⟨U, hU, hx, H⟩ := ev_open h0
    let w : (B → ℂ) → B → ℂ := fun z => (CLBOUND.bilE cs).symm (fderiv ℂ f z)
    have hw : ∀ z ∈ U, HasFDerivAt f (LOC6Z.bil M (w z)) z := fun z hz => by
      rw [← CLBOUND.bilE_apply cs, ContinuousLinearEquiv.apply_symm_apply]; exact (H z hz).1.differentiableAt.hasFDerivAt
    obtain ⟨h1, h2⟩ := CLBOUND.to_flat cs χ hU fun z hz => ⟨H z hz, hw z hz⟩
    have ha : ∀ z ∈ U, AnalyticAt ℂ w z := fun z hz =>
      (((CLBOUND.bilE cs).symm : ((B → ℂ) →L[ℂ] ℂ) →L[ℂ] (B → ℂ)).analyticAt _).comp (H z hz).1.fderiv
    refine ⟨fun z => (1 / 2 : ℂ) • w z, ⟨AnalyticAt.fun_smul analyticAt_const (ha _ hx), ?_⟩, ?_⟩
    · filter_upwards [hU.mem_nhds hx] with z hz ξ
      have h4 : fderiv ℂ (fun z => (1 / 2 : ℂ) • w z) z = (1 / 2 : ℂ) • fderiv ℂ w z := ((h1 z hz).1.hasFDerivAt.const_smul (1 / 2 : ℂ)).fderiv
      rw [h4, rhs_eq, map_smul, ← (h1 z hz).2 ξ]; rfl
    · filter_upwards [hU.mem_nhds hx] with z hz
      rw [h2 z hz, ipB_bil, map_smul, smul_eq_mul]; ring

/-- **Lemma B.6(2).** Let `x₀` be a point of `V_ℂ^reg` and let `f` be a solution of the system near the complex conjugate of `x₀`. Then `x ↦ conj (f (conj x))` is a solution near `x₀`.

HAND PROOF. The function `p(x) = conj (f (conj x))` is holomorphic near `x₀`, with `∂_ξ p (x) = conj ((∂_{conj ξ} f)(conj x))` for each `ξ`. The roots are real, so `conj (b (conj x)) = b(x)`. The complex conjugate of the system for `f` at `conj x`
is the system for `p` at `x`.

FIDELITY. `bar` is the complex conjugation in the coordinates of the simple roots; the simple roots are real, so it is the conjugation of `V_ℂ`. `e` is the point `x₀`. The proof is the theorem `FLISO3.sol_bar` with the system in the normalization of the
text. No cited theorem is a hypothesis. -/
theorem conj_solution (e : Reg cs) (f : (B → ℂ) → ℂ) (h : IsSolP cs χ f (bar (vc cs e.1))) :
    IsSolP cs χ (fun x => starRingEnd ℂ (f (bar x))) (vc cs e.1) :=
  (solP_iff _ _).2 (sol_bar ((solP_iff _ _).1 h))

end Pf
end APPB6
