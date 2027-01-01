/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6sec3
public import Library.Base039.KindEquivSR
public import Library.Base048.RlApi
public import Library.Steps.M5b
public import Library.Steps.P1c
public import Library.Steps.P6ju
public import Library.Steps.P1l61
public import Library.Base048.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D2INT

open F1 F16 P6V Classical

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The label span `L_A = span {l_a : a ∈ A}`. -/
noncomputable def L (χ : Bicolouring cs) (A : Finset (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (lpt χ '' (A : Set (B →₀ ℝ)))

/-- `A` and `A'` are faces of the cluster complex, the placed spans
`z L_A` and `u L_A'` are equal, and `(z l_a, u l_b) = β(a, b)` for all `a ∈ A`, `b ∈ A'`. -/
def Joined [Finite W] (χ : Bicolouring cs) (A : Finset (B →₀ ℝ)) (z : W) (A' : Finset (B →₀ ℝ)) (u : W) : Prop :=
  A ∈ gammaC χ ∧ A' ∈ gammaC χ ∧
    (L χ A).map (CoxeterSystem.geometricRepresentation cs z) = (L χ A').map (CoxeterSystem.geometricRepresentation cs u) ∧
    joinedAt χ A z A' u

/-- `U` extends the isometry `τ = z⁻¹ u : L_A' → L_A` of the pair: `z U l_b = u l_b` for all `b ∈ A'`. -/
def Extends (χ : Bicolouring cs) (z : W) (A' : Finset (B →₀ ℝ)) (u U : W) : Prop :=
  ∀ b ∈ A', CoxeterSystem.geometricRepresentation cs (z * U) (lpt χ b) =
    CoxeterSystem.geometricRepresentation cs u (lpt χ b)

/-- The displacement space `D = (1 - τ) L_A'`, `τ = z⁻¹ u`. -/
noncomputable def Disp (χ : Bicolouring cs) (z : W) (A' : Finset (B →₀ ℝ)) (u : W) : Submodule ℝ (B →₀ ℝ) :=
  (L χ A').map (LinearMap.id - CoxeterSystem.geometricRepresentation cs (z⁻¹ * u))

/-- An order of the letters by column, with any order inside a column. -/
def IsLetterOrder [Finite W] (χ : Bicolouring cs) (ρ : (B →₀ ℝ) → ℕ) : Prop :=
  Set.InjOn ρ (aPos cs : Set (B →₀ ℝ)) ∧ ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, col χ a < col χ b → ρ a < ρ b

/-- `C` comes before `C'`: lexicographic comparison of the increasing lists of the letters. -/
def Before (ρ : (B →₀ ℝ) → ℕ) (C C' : Finset (B →₀ ℝ)) : Prop :=
  List.Lex (· < ·) ((C.image ρ).sort (· ≤ ·)) ((C'.image ρ).sort (· ≤ ·))

/-- `C = C₋(A)`: the first cluster that contains `A`. -/
def IsFirstOver [Finite W] (χ : Bicolouring cs) (ρ : (B →₀ ℝ) → ℕ) (A C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ clusters χ ∧ A ⊆ C ∧ ∀ C' ∈ clusters χ, A ⊆ C' → C' ≠ C → Before ρ C C'

/-- `C = C₊(A)`: the last cluster that contains `A`. -/
def IsLastOver [Finite W] (χ : Bicolouring cs) (ρ : (B →₀ ℝ) → ℕ) (A C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ clusters χ ∧ A ⊆ C ∧ ∀ C' ∈ clusters χ, A ⊆ C' → C' ≠ C → Before ρ C' C

/-- `x = χ_A`: the noncrossing element (`x ≤_T γ`, `γ = c_0 c_1`) with fixed space `L_A`. -/
def IsResidual (χ : Bicolouring cs) (A : Finset (B →₀ ℝ)) (x : W) : Prop :=
  F48.absLe cs x (P1L61.gam χ) ∧ ∀ v, CoxeterSystem.geometricRepresentation cs x v = v ↔ v ∈ L χ A

def Interval [Finite W] (χ : Bicolouring cs) (ρ : (B →₀ ℝ) → ℕ) (A : Finset (B →₀ ℝ)) (z : W) (A' : Finset (B →₀ ℝ))
    (u : W) : Prop :=
  ∃ (Cm Cp Fm Fp : Finset (B →₀ ℝ)) (t t' xA xB : W),
    IsFirstOver χ ρ A Cm ∧ IsLastOver χ ρ A Cp ∧ IsFirstOver χ ρ A' Fm ∧ IsLastOver χ ρ A' Fp ∧
    Partner χ Cm Fp t ∧ Partner χ Cp Fm t' ∧
    IsResidual χ A xA ∧ IsResidual χ A' xB ∧ t' = t * xB ∧ t' = xA * t ∧
    F48.absLe cs t (P1L61.gam χ) ∧
    LinearMap.range (LinearMap.id - CoxeterSystem.geometricRepresentation cs t) = Disp χ z A' u ∧
    F9.reflLength cs t = Module.finrank ℝ (Disp χ z A' u) ∧
    F9.reflLength cs t' + A'.card = Module.finrank ℝ (Disp χ z A' u) + Fintype.card B ∧
    ∀ U : W, (F48.absLe cs U (P1L61.gam χ) ∧ Extends χ z A' u U) ↔ (F48.absLe cs t U ∧ F48.absLe cs U t')

/-- **Full realization** (the addendum theorem): the noncrossing extensions of the pair are exactly its full partners. -/
def Realized [Finite W] (χ : Bicolouring cs) (A : Finset (B →₀ ℝ)) (z : W) (A' : Finset (B →₀ ℝ)) (u : W) : Prop :=
  ∀ U : W, (F48.absLe cs U (P1L61.gam χ) ∧ Extends χ z A' u U) ↔
    ∃ C ∈ clusters χ, ∃ F ∈ clusters χ, A ⊆ C ∧ A' ⊆ F ∧ Partner χ C F U

/-- the column cluster is an extreme one. -/
def RealizedExtreme [Finite W] (χ : Bicolouring cs) (ρ : (B →₀ ℝ) → ℕ) (A : Finset (B →₀ ℝ)) (z : W)
    (A' : Finset (B →₀ ℝ)) (u : W) : Prop :=
  ∀ U : W, (F48.absLe cs U (P1L61.gam χ) ∧ Extends χ z A' u U) ↔
    ∃ C ∈ clusters χ, ∃ F, (IsFirstOver χ ρ A' F ∨ IsLastOver χ ρ A' F) ∧ A ⊆ C ∧ Partner χ C F U

end Defs

def UNIT_D2INT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ (A : Finset (B →₀ ℝ)) (z : W) (A' : Finset (B →₀ ℝ)) (u : W), Joined χ A z A' u →
        (∀ ρ : (B →₀ ℝ) → ℕ, IsLetterOrder χ ρ → Interval χ ρ A z A' u) ∧ Realized χ A z A' u

end D2INT

/-! Layer A: the absolute order below `γ = c_0 c_1` through the two projections `Q w = (1-γ)⁻¹(1-w)`, `P w = 1 - Q w`. -/

namespace D2P

open F1 F16 P6V Classical

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ

theorem iso (w : W) (x y : V) : G (σ w x) (σ w y) = G x y := F16.Glue.geometricForm_geometricRepresentation cs w x y

theorem comm (x y : V) : G x y = G y x := F16.Glue.geometricForm_comm x y

theorem mul_ap (w w' : W) (v : V) : σ (w * w') v = σ w (σ w' v) := F16.Glue.geometricRepresentation_mul_apply cs w w' v

theorem inv_ap (w : W) (v : V) : σ w⁻¹ (σ w v) = v := F16.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem ap_inv (w : W) (v : V) : σ w (σ w⁻¹ v) = v := F16.Glue.geometricRepresentation_apply_inv_apply cs w v

theorem adj (w : W) (x y : V) : G (σ w x) y = G x (σ w⁻¹ y) := by
  rw [← iso cs w⁻¹ (σ w x) y, inv_ap]

include cs in
theorem self_zero {v : V} (h : G v v = 0) : v = 0 := by
  by_contra hv
  exact (F16.Glue.geometricForm_pos cs v hv).ne' h

/-- `γ` has no fixed vector. -/
theorem gam_fix {v : V} (h : σ γ v = v) : v = 0 := by
  have h1 : σ (χ.prod true * χ.prod false) v = v := by
    conv_lhs => rw [← h]
    rw [← mul_ap]
    have : χ.prod true * χ.prod false * P1L61.gam χ = 1 := by
      unfold P1L61.gam
      rw [mul_assoc, ← mul_assoc (χ.prod false), F44.Bridge.prod_mul_self, one_mul, F44.Bridge.prod_mul_self]
    rw [this, F16.Glue.geometricRepresentation_one_apply]
  have h2 := (F44.Bridge.xv_eq_iff cs χ (0 : V) v).mpr (by rw [h1, sub_self])
  have h3 := (F44.Bridge.xv_eq_iff cs χ (0 : V) 0).mpr (by rw [map_zero, sub_self])
  exact h2.symm.trans h3

noncomputable def N : V →ₗ[ℝ] V := LinearMap.id - σ γ

theorem N_ap (v : V) : N cs χ v = v - σ γ v := rfl

theorem N_inj : Function.Injective (N cs χ) := by
  intro x y h
  have h1 : N cs χ (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (gam_fix cs χ (sub_eq_zero.mp h1).symm)

/-- `|(1-γ)v|² = 2 (v, (1-γ)v)`. -/
theorem N_sq (v : V) : G (N cs χ v) (N cs χ v) = 2 * G v (N cs χ v) := by
  have h := iso cs γ v v
  simp only [N_ap, map_sub, LinearMap.sub_apply] at *
  rw [comm (σ γ v) v]
  linarith

theorem N_pos {v : V} (h : G v (N cs χ v) = 0) : v = 0 := by
  have h1 := N_sq cs χ v
  rw [h, mul_zero] at h1
  exact N_inj cs χ ((self_zero cs h1).trans (map_zero _).symm)

noncomputable def Ne : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo (N cs χ) (N_inj cs χ)

theorem Ne_ap (v : V) : Ne cs χ v = N cs χ v := rfl

/-- `Q w = (1-γ)⁻¹ (1-w)`. -/
noncomputable def Q (w : W) : V →ₗ[ℝ] V := (Ne cs χ).symm.toLinearMap ∘ₗ (LinearMap.id - σ w)

theorem NQ (w : W) (v : V) : N cs χ (Q cs χ w v) = v - σ w v := by
  rw [← Ne_ap]
  exact (Ne cs χ).apply_symm_apply _

theorem NP (w : W) (v : V) : N cs χ (v - Q cs χ w v) = σ w v - σ γ v := by
  rw [map_sub, NQ, N_ap]
  abel

theorem Q_zero {w : W} {v : V} : Q cs χ w v = 0 ↔ σ w v = v := by
  constructor
  · intro h
    have h1 := NQ cs χ w v
    rw [h, map_zero] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  · intro h
    apply N_inj cs χ
    rw [NQ, h, sub_self, map_zero]

theorem ell_eq (w : W) : F9.reflLength cs w = Module.finrank ℝ (LinearMap.range (LinearMap.id - σ w)) := by
  have h := F48.RlApi.reflLength_eq_finrank cs w
  rw [F48.RlApi.reflLength_eq_F9] at h
  rw [h]
  have e : LinearMap.range (σ w - LinearMap.id) = LinearMap.range (LinearMap.id - σ w) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      change -x - σ w (-x) = σ w x - x
      rw [map_neg]; abel
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      change σ w (-x) - -x = x - σ w x
      rw [map_neg]; abel
  rw [e]

theorem ell_Q (w : W) : F9.reflLength cs w = Module.finrank ℝ (LinearMap.range (Q cs χ w)) := by
  rw [ell_eq, Q, LinearMap.range_comp]
  exact (LinearEquiv.finrank_map_eq (Ne cs χ).symm _).symm

/-- `l(w⁻¹ w') = rank (Q w' - Q w)`. -/
theorem ell_diff (w w' : W) :
    F9.reflLength cs (w⁻¹ * w') = Module.finrank ℝ (LinearMap.range (Q cs χ w' - Q cs χ w)) := by
  have hinv : Function.Injective (σ w⁻¹) := F16.Glue.geometricRepresentation_apply_injective cs w⁻¹
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo (σ w⁻¹) hinv
  have h1 : LinearMap.id - σ (w⁻¹ * w') = (e.toLinearMap ∘ₗ (Ne cs χ).toLinearMap) ∘ₗ (Q cs χ w' - Q cs χ w) := by
    refine LinearMap.ext fun v => ?_
    change v - σ (w⁻¹ * w') v = σ w⁻¹ (N cs χ (Q cs χ w' v - Q cs χ w v))
    rw [map_sub, NQ, NQ, mul_ap]
    have : ∀ x a b : V, x - a - (x - b) = b - a := fun x a b => by abel
    rw [this, map_sub, inv_ap]
  rw [ell_eq, h1, LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq ((Ne cs χ).trans e) (LinearMap.range (Q cs χ w' - Q cs χ w))

theorem ell_gam : F9.reflLength cs γ = Fintype.card B := by
  rw [ell_Q cs χ]
  have h : Q cs χ γ = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply N_inj cs χ
    rw [NQ]; rfl
  rw [h, LinearMap.range_id, finrank_top, Module.finrank_finsupp_self]

theorem Q_gam : Q cs χ γ = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply N_inj cs χ
  rw [NQ]; rfl

theorem le_iff (w : W) : F48.absLe cs w γ ↔ Module.finrank ℝ (LinearMap.range (Q cs χ w)) +
    Module.finrank ℝ (LinearMap.range (LinearMap.id - Q cs χ w)) = Fintype.card B := by
  rw [F48.RlApi.absLe_iff]
  simp only [F48.RlApi.reflLength_eq_F9]
  rw [ell_gam, ell_Q cs χ, ell_diff cs χ, Q_gam]

theorem rk_nul (f : V →ₗ[ℝ] V) : Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f) = Fintype.card B := by
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_finsupp_self]

/-- `w ≤ γ` if and only if `Q w` is a projection. -/
theorem le_iff_proj (w : W) : F48.absLe cs w γ ↔ ∀ v, Q cs χ w (Q cs χ w v) = Q cs χ w v := by
  rw [le_iff]
  have h1 := rk_nul (Q cs χ w)
  have hsub : LinearMap.ker (Q cs χ w) ≤ LinearMap.range (LinearMap.id - Q cs χ w) := by
    intro v hv
    exact ⟨v, by rw [LinearMap.sub_apply, LinearMap.mem_ker.mp hv, sub_zero]; rfl⟩
  constructor
  · intro h v
    have h2 : LinearMap.ker (Q cs χ w) = LinearMap.range (LinearMap.id - Q cs χ w) :=
      Submodule.eq_of_le_of_finrank_eq hsub (by omega)
    have h3 : v - Q cs χ w v ∈ LinearMap.ker (Q cs χ w) := h2 ▸ ⟨v, rfl⟩
    have h4 := LinearMap.mem_ker.mp h3
    rw [map_sub, sub_eq_zero] at h4
    exact h4.symm
  · intro h
    have h2 : LinearMap.ker (Q cs χ w) = LinearMap.range (LinearMap.id - Q cs χ w) := by
      apply le_antisymm hsub
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h, sub_self]
    rw [← h2]; exact h1

/-- Norm comparison: `(P v, (1-γ) Q v) = 0`. -/
theorem norm_cmp (w : W) (v : V) : G (v - Q cs χ w v) (N cs χ (Q cs χ w v)) = 0 := by
  have h1 := N_sq cs χ (Q cs χ w v)
  have h2 := NQ cs χ w v
  have h3 := iso cs w v v
  have h4 : σ w v = v - N cs χ (Q cs χ w v) := by rw [h2]; abel
  rw [h4] at h3
  simp only [map_sub, LinearMap.sub_apply] at h3 ⊢
  rw [comm (N cs χ (Q cs χ w v)) v] at h3
  linarith

/-- For `w ≤ γ`: `(P x, (1-γ) Q y) = 0` for all `x`, `y`. -/
theorem cross {w : W} (h : F48.absLe cs w γ) (x y : V) : G (x - Q cs χ w x) (N cs χ (Q cs χ w y)) = 0 := by
  have hp := (le_iff_proj cs χ w).mp h
  have h1 := norm_cmp cs χ w (x - Q cs χ w x + Q cs χ w y)
  have h2 : Q cs χ w (x - Q cs χ w x + Q cs χ w y) = Q cs χ w y := by
    rw [map_add, map_sub, hp, hp, sub_self, zero_add]
  rw [h2, add_sub_cancel_right] at h1
  exact h1

/-- For `w ≤ γ`, `w` acts as `γ` on the range of `Q w`. -/
theorem on_Q {w : W} (h : F48.absLe cs w γ) (y : V) : σ w (Q cs χ w y) = σ γ (Q cs χ w y) := by
  have h1 := NP cs χ w (Q cs χ w y)
  rw [(le_iff_proj cs χ w).mp h, sub_self, map_zero] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- **Order by fixed spaces**: below `γ`, `Fix w' ⊆ Fix w` gives `w ≤ w'`. -/
theorem le_of_fix {w w' : W} (h : F48.absLe cs w γ) (h' : F48.absLe cs w' γ)
    (hf : ∀ v, σ w' v = v → σ w v = v) : F48.absLe cs w w' := by
  have hp := (le_iff_proj cs χ w).mp h
  have hp' := (le_iff_proj cs χ w').mp h'
  set q := Q cs χ w with hq
  set q' := Q cs χ w' with hq'
  have h1 : ∀ v, q (q' v) = q v := by
    intro v
    have h2 : q' (v - q' v) = 0 := by rw [map_sub, hp', sub_self]
    have h3 := (Q_zero cs χ).mpr (hf _ ((Q_zero cs χ).mp h2))
    rw [← hq, map_sub, sub_eq_zero] at h3
    exact h3.symm
  have h2 : ∀ v, q' (q v) = q v := by
    intro v
    let z := q v - q' (q v)
    have hz : q z = 0 := by rw [map_sub, hp, h1, hp, sub_self]
    have hz' : q' z = 0 := by rw [map_sub, hp', sub_self]
    have e1 := cross cs χ h z v
    have e2 := cross cs χ h' z (q v)
    rw [← hq, hz, sub_zero] at e1
    rw [← hq', hz', sub_zero] at e2
    have e3 : G z (N cs χ z) = 0 := by
      rw [show N cs χ z = N cs χ (q v) - N cs χ (q' (q v)) from map_sub _ _ _, map_sub, e1, e2, sub_self]
    exact (sub_eq_zero.mp (N_pos cs χ e3)).symm
  rw [F48.RlApi.absLe_iff]
  simp only [F48.RlApi.reflLength_eq_F9]
  rw [ell_diff cs χ, ell_Q cs χ w, ell_Q cs χ w', ← hq, ← hq']
  have hinf : LinearMap.range q ⊓ LinearMap.range (q' - q) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have h3 := congrArg q hy
    rw [LinearMap.sub_apply, map_sub, h1, hp, sub_self, hp] at h3
    exact (Submodule.mem_bot ℝ).mpr h3.symm
  have hsup : LinearMap.range q ⊔ LinearMap.range (q' - q) = LinearMap.range q' := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨x, rfl⟩; exact ⟨q x, h2 x⟩
      · rintro _ ⟨x, rfl⟩; exact ⟨x - q x, by rw [map_sub, h2, LinearMap.sub_apply]⟩
    · rintro _ ⟨x, rfl⟩
      rw [show q' x = q x + (q' - q) x by rw [LinearMap.sub_apply]; abel]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range q) (LinearMap.range (q' - q))
  rw [hinf, hsup, finrank_bot, add_zero] at h4
  exact h4.symm

theorem eq_of_fix {w w' : W} (h : F48.absLe cs w γ) (h' : F48.absLe cs w' γ)
    (hf : ∀ v, σ w' v = v ↔ σ w v = v) : w = w' :=
  F48.RlApi.absLe_antisymm cs (le_of_fix cs χ h h' fun v => (hf v).mp) (le_of_fix cs χ h' h fun v => (hf v).mpr)

/-- `Fix w' ⊆ Fix u` when `u ≤ w'`. -/
theorem fix_of_le {u w : W} (h : F48.absLe cs u w) {v : V} (hv : σ w v = v) : σ u v = v := by
  have h1 := F48.RlApi.reflLength_add_finrank_ker cs u
  have h2 := F48.RlApi.reflLength_add_finrank_ker cs (u⁻¹ * w)
  have h3 := F48.RlApi.reflLength_add_finrank_ker cs w
  rw [F48.RlApi.absLe_iff] at h
  set K1 := LinearMap.ker (σ u - LinearMap.id)
  set K2 := LinearMap.ker (σ (u⁻¹ * w) - LinearMap.id)
  set K := LinearMap.ker (σ w - LinearMap.id)
  have hle : K1 ⊓ K2 ≤ K := by
    rintro x ⟨hx1, hx2⟩
    have e1 : σ u x = x := sub_eq_zero.mp hx1
    have e2 : σ (u⁻¹ * w) x = x := sub_eq_zero.mp hx2
    refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    change σ w x = x
    calc σ w x = σ u (σ (u⁻¹ * w) x) := by rw [← mul_ap]; congr 2; group
      _ = x := by rw [e2, e1]
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq K1 K2
  have h5 : Module.finrank ℝ ↥(K1 ⊔ K2) ≤ Fintype.card B := by
    have := Submodule.finrank_le (K1 ⊔ K2)
    rwa [Module.finrank_finsupp_self] at this
  have h6 := Submodule.finrank_mono hle
  have h7 : K1 ⊓ K2 = K := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have h8 : v ∈ K := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hv)
  rw [← h7] at h8
  exact sub_eq_zero.mp h8.1

/-- The two quotients of a chain `t ≤ t' ≤ γ` lie below `γ`. -/
theorem quot_le {t t' g : W} (h : F48.absLe cs t t') (h' : F48.absLe cs t' g) :
    F48.absLe cs (t⁻¹ * t') g ∧ F48.absLe cs (t' * t⁻¹) g ∧ F48.reflLength cs (t' * t⁻¹) = F48.reflLength cs (t⁻¹ * t') := by
  have e0 : F48.reflLength cs (t' * t⁻¹) = F48.reflLength cs (t⁻¹ * t') := by
    have := F48.RlApi.reflLength_conj cs t (t⁻¹ * t')
    rwa [show t * (t⁻¹ * t') * t⁻¹ = t' * t⁻¹ by group] at this
  rw [F48.RlApi.absLe_iff] at h h'
  have a1 := F48.RlApi.reflLength_mul_le cs (t⁻¹ * t') ((t⁻¹ * t')⁻¹ * g)
  rw [show t⁻¹ * t' * ((t⁻¹ * t')⁻¹ * g) = g by group] at a1
  have a2 := F48.RlApi.reflLength_mul_le cs (t' * t⁻¹) ((t' * t⁻¹)⁻¹ * g)
  rw [show t' * t⁻¹ * ((t' * t⁻¹)⁻¹ * g) = g by group] at a2
  have b1 := F48.RlApi.reflLength_mul_le cs (t'⁻¹ * g) (g⁻¹ * t * g)
  rw [show t'⁻¹ * g * (g⁻¹ * t * g) = (t⁻¹ * t')⁻¹ * g by group] at b1
  have b2 := F48.RlApi.reflLength_conj cs g⁻¹ t
  rw [inv_inv] at b2
  have c1 := F48.RlApi.reflLength_mul_le cs t (t'⁻¹ * g)
  rw [show t * (t'⁻¹ * g) = (t' * t⁻¹)⁻¹ * g by group] at c1
  refine ⟨?_, ?_, e0⟩ <;> rw [F48.RlApi.absLe_iff] <;> omega

end D2P

/-! Layer B: letters in the order `ρ`; the partner element splits through `Q`; every partner element lies below `γ`. -/

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data terminal_iff zero_pairing_for_compat compat_of_near wall_at_label cluster_labels extend_face single_wall_pair from Library.Steps.P6dom

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ
local notation "l" => P6V.lpt χ

theorem gam_eq : σ γ = σ (χ.prod false * χ.prod true) := rfl

theorem N_dvec {y : V} (h : ¬ SUP1.Terminal χ y) : N cs χ (l y) = dvec χ y := by
  rw [d_diff h, l_N h, N_ap]; rfl

theorem col_le_top (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) : col χ a ≤ χ.order + 1 :=
  (column_data (χ := χ) hirr ha).1

theorem last_wt {ω : B → V} (hω : ∀ i j, G (simpleRoot j) (ω i) = if j = i then 1 else 0) (k : B) :
    l (last χ k) = -((1 / 2 : ℝ) • ω k) := by
  rw [← sub_eq_zero]
  apply self_zero cs
  have h : ∀ x : V, G (l (last χ k) - -((1 / 2 : ℝ) • ω k)) x = 0 := by
    intro x
    rw [map_sub, LinearMap.sub_apply, pairL, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, comm (ω k),
      F44.Orth.form_weight hω, smul_eq_mul]
    ring
  exact h _

theorem zero_last {k j : B} (hkj : k ≠ j) (hc : χ.colour k = false ∨ χ.colour j = true) :
    G (N cs χ (l (last χ k))) (l (last χ j)) = 0 := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have h0 : (simpleRoot k : V) j = 0 := by simp [simpleRoot, hkj]
  have key : G (σ γ (ω k)) (ω j) = G (ω k) (ω j) := by
    unfold P1L61.gam
    rw [mul_ap]
    by_cases hk : χ.colour k = false
    · rw [F44.Orth.prod_weight_ne cs χ hω (b := true) (by simp [hk]), F44.Orth.prod_weight_eq cs χ hω hk, map_sub,
        LinearMap.sub_apply, map_smul, LinearMap.smul_apply, F44.Orth.form_weight hω (simpleRoot k), h0, smul_zero, sub_zero]
    · have hk' : χ.colour k = true := by simpa using hk
      have hj := hc.resolve_left hk
      rw [F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false), F44.Orth.prod_weight_ne cs χ hω (b := false) (i := j) (by simp [hj]),
        F44.Orth.prod_weight_eq cs χ hω hk', map_sub,
        LinearMap.sub_apply, map_smul, LinearMap.smul_apply, F44.Orth.form_weight hω (simpleRoot k), h0, smul_zero, sub_zero]
  rw [last_wt hω, last_wt hω, N_ap]
  simp only [map_neg, map_smul, map_sub, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, key]
  ring

theorem col_last (hirr : IsIrreducible M) (k : B) : (χ.colour k = false → col χ (last χ k) = χ.order) ∧
    (χ.colour k = true → col χ (last χ k) = χ.order + 1) := by
  obtain ⟨htop, hlast⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  constructor <;> intro hk
  · apply HXP6S3Aux.col_eq_at_level hirr (Nat.le_succ _)
    rw [htop]
    exact ⟨k, hk, by simp [last, hk]⟩
  · apply HXP6S3Aux.col_eq_at_level hirr le_rfl
    rw [hlast]
    exact ⟨k, hk, by simp [last, hk]⟩

/-- The ordered zero test for whole clusters. -/
theorem zero_test (hirr : IsIrreducible M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ b ≤ col χ a) (hc : Compat χ b a) : G (N cs χ (l b)) (l a) = 0 := by
  by_cases h : SUP1.Terminal χ b
  · have h1 := (terminal_iff hirr hb).mp h
    have h2 : SUP1.Terminal χ a := (terminal_iff hirr ha).mpr (h1.trans hle)
    obtain ⟨k, rfl⟩ := T_last h
    obtain ⟨j, rfl⟩ := T_last h2
    refine zero_last (fun e => hne (by rw [e])) ?_
    by_contra hn
    push_neg at hn
    have hk : χ.colour k = true := by simpa using hn.1
    have hj : χ.colour j = false := by simpa using hn.2
    rw [(col_last hirr k).2 hk, (col_last hirr j).1 hj] at hle
    omega
  · rw [N_dvec h, d_N h]
    exact zero_pairing_for_compat hirr hb ha hle hc

theorem rho_col {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : ρ a ≤ ρ b) :
    col χ a ≤ col χ b := by
  by_contra hn
  exact absurd (hρ.2 b hb a ha (not_le.mp hn)) (not_lt.mpr h)

/-- `β` in the order of the letters, the row letter `a` first. -/
theorem beta_le {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : ρ a ≤ ρ b) :
    beta χ b a = G (l a) (l b) := by
  have := rho_col hρ ha hb h
  rw [beta, ite_eq_right (by omega), comm]

theorem beta_gt (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : ρ b < ρ a) : beta χ b a = G (l a) (σ γ (l b)) := by
  have h1 := rho_col hρ hb ha h.le
  by_cases h2 : col χ b + 2 ≤ col χ a
  · have hT : ¬ SUP1.Terminal χ b := fun hT => by
      have h3 := (terminal_iff hirr hb).mp hT
      have h4 := col_le_top (χ := χ) hirr ha
      omega
    rw [beta, ite_eq_left h2, l_N hT, comm]; rfl
  · have hne : b ≠ a := fun e => by rw [e] at h; exact lt_irrefl _ h
    have h3 := zero_test hirr ha hb hne.symm h1 (compat_of_near hirr hb ha hne h1 (by omega))
    rw [N_ap, map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
    rw [beta, ite_eq_right h2, h3, comm]

/-- The zero test inside a cluster, in the order `ρ`. -/
theorem zero_in (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C : Finset V} (hC : C ∈ clusters χ) {a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (h : ρ b < ρ a) : G (N cs χ (l b)) (l a) = 0 := by
  have hne : b ≠ a := fun e => by rw [e] at h; exact lt_irrefl _ h
  exact zero_test hirr (cluster_labels hC ha) (cluster_labels hC hb) hne.symm
    (rho_col hρ (cluster_labels hC hb) (cluster_labels hC ha) h.le) (face_compat hC hb ha hne)

/-- Every positive root is `(1-γ) l_y` for a letter `y`, and its pairings with the letters change sign after the column of `y`. -/
theorem root_letter (hirr : IsIrreducible M) {q : V} (hq : q ∈ positiveRoots cs) : ∃ y ∈ aPos cs, q = N cs χ (l y) ∧
    G (l y) q = 1 / 2 ∧ ∀ b ∈ aPos cs, (0 < G q (l b) → col χ b ≤ col χ y) ∧ (G q (l b) < 0 → col χ y < col χ b) := by
  have hinv : ∀ v : V, σ (χ.prod false) (σ (χ.prod false) v) = v := by
    intro v
    rw [← mul_ap, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]
  have hw : ∀ k, χ.colour k = false → σ (χ.prod false) (simpleRoot k) = -simpleRoot k := by
    intro k hk
    rw [F72.Prim.prod_eq_prodOn_univ]
    exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ k) hk
  have hneg : ∀ k, (-simpleRoot k : V) ∉ positiveRoots cs := by
    intro k hk
    have h1 := hk.2 k
    simp [simpleRoot] at h1
    linarith
  obtain ⟨y, hy, hyT, hyq⟩ : ∃ y ∈ aPos cs, ¬ SUP1.Terminal χ y ∧ dvec χ y = q := by
    have hTT : ¬ SUP1.Terminal χ (σ (χ.prod false) q) := by
      rintro (⟨k, hk, he⟩ | ⟨k, hk, he⟩)
      · have h1 := congrArg (σ (χ.prod false)) he
        rw [hinv, hw k hk] at h1
        exact hneg k (h1 ▸ hq)
      · have h1 := congrArg (σ (χ.prod false)) he
        rw [hinv, map_neg] at h1
        have h4 := F39.KindEquivSR.prod_pos χ false (F16.Glue.simpleRoot_mem_roots cs k) (F26.Glue.simpleRoot_mem_positiveRoots cs k).2
            (by
              rintro ⟨j, hj, he⟩
              have hkj : k = j := Finsupp.single_left_injective one_ne_zero he
              rw [hkj, hj] at hk
              exact absurd hk (by simp))
        apply F16.Glue.root_ne_zero cs hq.1
        ext i
        have h5 := hq.2 i
        have h6 := h4.2.1 i
        rw [h1, Finsupp.neg_apply] at h5 ⊢
        rw [Finsupp.zero_apply]
        linarith
    refine ⟨σ (χ.prod false) q, ?_, hTT, by rw [d_N hTT, hinv]⟩
    rw [F16.mem_aPos]
    by_cases h : ∃ j, χ.colour j = false ∧ q = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := h
      exact Or.inr ⟨j, hw j hj⟩
    · have h1 := F39.KindEquivSR.prod_pos χ false hq.1 hq.2 h
      exact Or.inl ⟨h1.1, h1.2.1⟩
  have hN : q = N cs χ (l y) := by rw [N_dvec hyT, hyq]
  refine ⟨y, hy, hN, ?_, fun b hb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := N_sq cs χ (l y)
    rw [← hN, root_unit hq.1] at h1
    linarith
  · by_contra hn
    rw [← hyq] at h
    exact absurd ((law1 hirr hy hb hyT).2 (by omega)) (not_le.mpr h)
  · by_contra hn
    rw [← hyq] at h
    exact absurd ((law1 hirr hy hb hyT).1 (by omega)) (not_le.mpr h)

/-- The splitting principle: `X`, `Y` span `V` and `((1-γ) y, x) = 0`. A vector orthogonal to `X` and to `γ Y` is zero. -/
theorem split_zero {X Y : Submodule ℝ V} (htop : X ⊔ Y = ⊤) (h0 : ∀ y ∈ Y, ∀ x ∈ X, G (N cs χ y) x = 0) {w : V}
    (hX : ∀ x ∈ X, G w x = 0) (hY : ∀ y ∈ Y, G w (σ γ y) = 0) : w = 0 := by
  have hginj : Function.Injective (σ γ) := F16.Glue.geometricRepresentation_apply_injective cs γ
  have hinf : X ⊓ Y.map (σ γ) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hx, ⟨y, hy, rfl⟩⟩
    have h1 := h0 y hy _ hx
    have h2 : σ γ y = y - N cs χ y := by rw [N_ap]; abel
    have h3 := N_sq cs χ y
    rw [h2, map_sub, comm (N cs χ y) y] at h1
    have h4 : y = 0 := N_pos cs χ (by linarith)
    rw [h4, map_zero]; exact Submodule.zero_mem _
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X (Y.map (σ γ))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h3 : Module.finrank ℝ (Y.map (σ γ)) = Module.finrank ℝ Y := (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hginj Y)).symm
  rw [hinf, finrank_bot] at h1
  rw [htop, finrank_top] at h2
  have h4 : X ⊔ Y.map (σ γ) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (X ⊔ Y.map (σ γ))
    omega
  have h5 : w ∈ X ⊔ Y.map (σ γ) := h4 ▸ Submodule.mem_top
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, he⟩ := Submodule.mem_sup.mp h5
  apply self_zero cs
  have h6 : G w (x + σ γ y) = 0 := by rw [map_add, hX x hx, hY y hy, add_zero]
  rwa [he] at h6

/-- The span of the letters of `C` with a property. -/
noncomputable def Sp (χ : Bicolouring cs) (C : Finset V) (p : V → Prop) : Submodule ℝ V := Submodule.span ℝ (lpt χ '' {c | c ∈ C ∧ p c})

theorem sp_mem {C : Finset V} {p : V → Prop} {c : V} (hc : c ∈ C) (hp : p c) : l c ∈ Sp χ C p :=
  Submodule.subset_span ⟨c, ⟨hc, hp⟩, rfl⟩

theorem sp_pair {C : Finset V} {p : V → Prop} (f : V →ₗ[ℝ] ℝ) (h : ∀ c ∈ C, p c → f (l c) = 0) {x : V} (hx : x ∈ Sp χ C p) : f x = 0 := by
  have : Sp χ C p ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, ⟨hc, hp⟩, rfl⟩
    exact h c hc hp
  exact this hx

theorem sp_top (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) (p : V → Prop) : Sp χ C (fun c => ¬ p c) ⊔ Sp χ C p = ⊤ := by
  rw [eq_top_iff]
  have h := HXP6JUAux.span_lpt_of_cluster (χ := χ) hirr hC
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨c, hc⟩, rfl⟩
  by_cases hp : p c
  · exact Submodule.mem_sup_right (sp_mem hc hp)
  · exact Submodule.mem_sup_left (sp_mem hc hp)

theorem sp_zero (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C : Finset V} (hC : C ∈ clusters χ) {p : V → Prop}
    (hp : ∀ c d, p c → ¬ p d → ρ c < ρ d) : ∀ y ∈ Sp χ C p, ∀ x ∈ Sp χ C (fun c => ¬ p c), G (N cs χ y) x = 0 := by
  intro y hy x hx
  refine sp_pair (G (N cs χ y)) (fun d hd hpd => ?_) hx
  rw [comm]
  refine sp_pair (G (l d) ∘ₗ N cs χ) (fun c hc hpc => ?_) hy
  rw [LinearMap.comp_apply, comm]
  exact zero_in hirr hρ hC hd hc (hp c d hpc hpd)

/-- **Partner splitting, columns** (`b ∈ F`): `P l_b` uses the letters of `C` up to `b`, `γ Q l_b` the later ones. -/
theorem split_col (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C F : Finset V} (hC : C ∈ clusters χ)
    (hF : F ∈ clusters χ) {T : W} (hT : Partner χ C F T) {b : V} (hb : b ∈ F) :
    l b - Q cs χ T (l b) ∈ Sp χ C (fun c => ρ c ≤ ρ b) ∧ σ γ (Q cs χ T (l b)) ∈ Sp χ C (fun c => ¬ ρ c ≤ ρ b) := by
  have hb' := cluster_labels hF hb
  have hz := sp_zero hirr hρ hC (p := fun c => ρ c ≤ ρ b) (fun c d h1 h2 => lt_of_le_of_lt h1 (not_le.mp h2))
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp (sp_top hirr hC (fun c => ρ c ≤ ρ b) ▸ Submodule.mem_top : σ T (l b) ∈ _)
  have hw : x + σ γ y - σ γ (l b) = 0 := by
    apply split_zero (sp_top hirr hC (fun c => ρ c ≤ ρ b)) hz
    · intro v hv
      refine sp_pair (G (x + σ γ y - σ γ (l b))) (fun c hc hpc => ?_) hv
      have h1 := hz y hy _ (sp_mem hc hpc)
      have h2 := hT c hc b hb
      rw [beta_gt hirr hρ (cluster_labels hC hc) hb' (not_le.mp hpc), ← he, map_add] at h2
      rw [N_ap] at h1
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h1 ⊢
      rw [comm x, comm (σ γ (l b))]
      rw [comm (l c) y] at h2
      linarith
    · intro v hv
      refine sp_pair (G (x + σ γ y - σ γ (l b)) ∘ₗ σ γ) (fun c hc hpc => ?_) hv
      have h1 := hz _ (sp_mem hc hpc) x hx
      have h2 := hT c hc b hb
      rw [beta_le hρ (cluster_labels hC hc) hb' hpc, ← he, map_add] at h2
      rw [N_ap] at h1
      simp only [LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, iso] at h1 ⊢
      rw [comm x, comm y, comm (l b)]
      linarith
  have hQ : Q cs χ T (l b) = l b - y := by
    apply N_inj cs χ
    rw [NQ, map_sub, N_ap, N_ap, ← he]
    have := sub_eq_zero.mp hw
    rw [← this]; abel
  rw [hQ]
  refine ⟨by rwa [sub_sub_cancel], ?_⟩
  rw [map_sub, ← sub_eq_zero.mp hw, add_sub_cancel_right]
  exact hx

/-- **Partner splitting, rows** (`a ∈ C`), for `v = T⁻¹ l_a`: `P v` uses the letters of `F` from `a` on, `Q v` the earlier ones. -/
theorem split_row (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C F : Finset V} (hC : C ∈ clusters χ)
    (hF : F ∈ clusters χ) {T : W} (hT : Partner χ C F T) {a : V} (ha : a ∈ C) :
    σ T⁻¹ (l a) - Q cs χ T (σ T⁻¹ (l a)) ∈ Sp χ F (fun c => ¬ ρ c < ρ a) ∧ Q cs χ T (σ T⁻¹ (l a)) ∈ Sp χ F (fun c => ρ c < ρ a) := by
  have ha' := cluster_labels hC ha
  have hz := sp_zero hirr hρ hF (p := fun c => ρ c < ρ a) (fun c d h1 h2 => lt_of_lt_of_le h1 (not_lt.mp h2))
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp (sp_top hirr hF (fun c => ρ c < ρ a) ▸ Submodule.mem_top : σ T⁻¹ (l a) ∈ _)
  have hT' : ∀ c ∈ F, G (l c) (σ T⁻¹ (l a)) = beta χ c a := by
    intro c hc
    rw [← adj, comm]; exact hT a ha c hc
  have hw : x + σ γ y - l a = 0 := by
    apply split_zero (sp_top hirr hF (fun c => ρ c < ρ a)) hz
    · intro v hv
      refine sp_pair (G (x + σ γ y - l a)) (fun c hc hpc => ?_) hv
      have h1 := hz y hy _ (sp_mem hc hpc)
      have h2 := hT' c hc
      rw [beta_le hρ ha' (cluster_labels hF hc) (not_lt.mp hpc), ← he, map_add] at h2
      rw [N_ap] at h1
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h1 ⊢
      rw [comm x]
      rw [comm (l c) y] at h2
      linarith
    · intro v hv
      refine sp_pair (G (x + σ γ y - l a) ∘ₗ σ γ) (fun c hc hpc => ?_) hv
      have h1 := hz _ (sp_mem hc hpc) x hx
      have h2 := hT' c hc
      rw [beta_gt hirr hρ ha' (cluster_labels hF hc) hpc, ← he, map_add] at h2
      rw [N_ap] at h1
      simp only [LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, iso] at h1 ⊢
      rw [comm x, comm y]
      linarith
  have hQ : Q cs χ T (σ T⁻¹ (l a)) = y := by
    apply N_inj cs χ
    rw [NQ, ap_inv, ← he, N_ap, ← sub_eq_zero.mp hw]; abel
  rw [hQ, ← he, add_sub_cancel_right]
  exact ⟨hx, hy⟩

theorem cluster_ext (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {f g : V →ₗ[ℝ] ℝ} (h : ∀ c ∈ C, f (l c) = g (l c)) :
    f = g := by
  apply LinearMap.ext_on_range (v := fun c : C => l c) (HXP6JUAux.span_lpt_of_cluster (χ := χ) hirr hC)
  exact fun c => h c c.2

theorem partner_le (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C F : Finset V} (hC : C ∈ clusters χ)
    (hF : F ∈ clusters χ) {T : W} (hT : Partner χ C F T) : F48.absLe cs T γ := by
  set q := Q cs χ T with hq
  have h1 : ∀ b ∈ F, ∀ j ∈ F, ρ b ≤ ρ j → G (l b - q (l b)) (N cs χ (q (l j))) = 0 := by
    intro b hb j hj hbj
    have e1 := (split_col hirr hρ hC hF hT hb).1
    have e2 := (split_col hirr hρ hC hF hT hj).2
    have e3 : N cs χ (q (l j)) = σ (γ)⁻¹ (σ γ (q (l j))) - σ γ (q (l j)) := by rw [inv_ap, N_ap]
    rw [e3]
    rw [← hq] at e1 e2
    generalize l b - q (l b) = x at e1
    generalize σ γ (q (l j)) = y at e2
    have e4 : G x (σ (γ)⁻¹ y - y) = -G (N cs χ x) y := by
      rw [N_ap, map_sub, map_sub, LinearMap.sub_apply, adj]; ring
    rw [e4, neg_eq_zero]
    refine sp_pair (G (N cs χ x)) (fun d hd hpd => ?_) e2
    rw [comm]
    refine sp_pair (G (l d) ∘ₗ N cs χ) (fun c hc hpc => ?_) e1
    rw [LinearMap.comp_apply, comm]
    exact zero_in hirr hρ hC hd hc (lt_of_le_of_lt (le_trans hpc hbj) (not_le.mp hpd))
  have h2 : ∀ x y : V, G (x - q x) (N cs χ (q y)) = -G (y - q y) (N cs χ (q x)) := by
    intro x y
    have e1 := norm_cmp cs χ T (x + y)
    have e2 := norm_cmp cs χ T x
    have e3 := norm_cmp cs χ T y
    rw [← hq] at e1 e2 e3
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at e1 e2 e3 ⊢
    linarith
  have h3 : ∀ b ∈ F, ∀ j ∈ F, G (l b - q (l b)) (N cs χ (q (l j))) = 0 := by
    intro b hb j hj
    rcases le_total (ρ b) (ρ j) with h | h
    · exact h1 b hb j hj h
    · rw [h2, h1 j hj b hb h, neg_zero]
  have h4 : ∀ x y : V, G (x - q x) (N cs χ (q y)) = 0 := by
    intro x y
    have e1 : ∀ j ∈ F, G (N cs χ (q (l j))) ∘ₗ (LinearMap.id - q) = 0 := fun j hj =>
      cluster_ext hirr hF fun b hb => (comm _ _).trans (h3 b hb j hj)
    have e2 : G (x - q x) ∘ₗ (N cs χ ∘ₗ q) = 0 := cluster_ext hirr hF fun j hj =>
      (comm _ _).trans (LinearMap.congr_fun (e1 j hj) x)
    exact LinearMap.congr_fun e2 y
  rw [le_iff_proj cs χ]
  intro v
  have h5 := h4 (q v) (v - q v)
  have h6 : q (v - q v) = q v - q (q v) := map_sub _ _ _
  rw [h6] at h5
  exact (sub_eq_zero.mp (N_pos cs χ h5)).symm

end D2P

namespace P1MIN5

open F1 F16 F18 HXRF DIMC FUSS P1OF

theorem wall_nonneg {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ)
    (C f : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (hfC : f ⊆ C) (hMin : P1F3R.MinOver χ m ρ C f) (r : B →₀ ℝ)
    (hr : r ∈ positiveRoots cs)
    (hrf : ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (TWU.lamV χ a.1) = 0) :
    ∀ a ∈ C, 0 ≤ F16.CoxeterMatrix.geometricForm M r (TWU.lamV χ a.1) := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, P1MK.Cod Q m a (P1MK.code Q m a) := fun a ha => (P1MK.mem_labels Q m hm).1 ha
  -- step (1): clusters and coded faces
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ P1MK.Face Q m true (D.image (P1MK.code Q m)) ∧
      Set.InjOn (P1MK.code Q m) ↑D ∧ (D.image (P1MK.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [P1MKB.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (P1MK.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (P1MK.code Q m) ↑D := by
      intro a ha b hb he
      exact P1MK.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      P1MK.Face Q m true (D.image (P1MK.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [P1MKB.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (P1MK.mem_gamma Q m hm).2 ⟨hl, hF⟩
  -- step (2): positions
  have hord : Q.chi.order = χ.order := by
    show orderOf ((P1MKB.swapC χ).prod true * (P1MKB.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [P1MKB.swapC_prod, P1MKB.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : P1MK.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := P1MKB.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have halt' : ∀ k : ℕ, (RSIDE.alt Q false k : W) = altProd (χ.prod true) (χ.prod false) k := fun k => halt k false
  have hgrp : ∀ (s : ℕ) (i : B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    show CoxeterSystem.geometricRepresentation cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt']
  have hslAux : ∀ (s : ℕ) (i : B) (b : B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · refine ⟨(bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = P1MK.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := P1MK.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (P1MK.Fr true)).2.2.2.2
    have h2' : P1MK.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (P1MK.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {P1MK.slc Q true b} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, P1MK.Cod Q m a (P1MK.code Q m a) → P1OF.pos χ m a = P1MK.pos Q true (P1MK.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => P1MK.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos P1MK.pos
      rw [ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi), ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi),
        ite_eq_right (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos P1MK.pos
      dsimp only
      rw [ite_eq_left e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := P1MK.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos P1MK.pos
      dsimp only
      rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right (by omega), P1MK.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  -- step (3): minimal over `f` in the paper's sense gives minimal in the coded sense
  have hMinT : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f →
      ∀ x ∈ D.image (P1MK.code Q m), x ∉ f.image (P1MK.code Q m) → P1MK.Min Q m true (D.image (P1MK.code Q m)) x := by
    intro D hD hfD hMD x hx hxf l hl hlD hlt hF
    obtain ⟨hlabD, -, hinjD, -⟩ := hclD D hD
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have hkf : k ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
    obtain ⟨a, hcl⟩ : ∃ a, P1MK.Cod Q m a l := ⟨_, P1MK.icode_cod Q m hl⟩
    have hcl' : P1MK.code Q m a = l := P1MK.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (P1MK.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
    have hkL : k ∈ labelsM cs m := hlabD k hk
    have hpa := hposb a (by rw [hcl']; exact hcl)
    have hpk := hposb k (hcodL k hkL)
    have hρ' : ρ a < ρ k := hρ.2 a haL k hkL (by rw [hpa, hpk, hcl']; exact hlt)
    have haD : a ∉ D.erase k := fun h =>
      hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
    have hmine : IsCl χ m (insert a (D.erase k)) := by
      refine hclI _ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact haL
        · exact hlabD b (Finset.mem_of_mem_erase hb)
      · have heq : (insert a (D.erase k)).image (P1MK.code Q m) =
            insert l ((D.image (P1MK.code Q m)).erase (P1MK.code Q m k)) := by
          rw [Finset.image_insert, hcl']
          congr 1
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbk, hb⟩, rfl⟩
            exact ⟨fun h => hbk (hinjD hb hk h), b, hb, rfl⟩
          · rintro ⟨hyk, b, hb, rfl⟩
            exact ⟨b, ⟨fun h => hyk (by rw [h]), hb⟩, rfl⟩
        rw [heq]
        convert hF using 2
      · have hpos : 0 < D.card := Finset.card_pos.2 ⟨k, hk⟩
        have hDc := hD.2
        rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
        omega
    apply hMD k hk hkf a haL hρ'
    convert hmine
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [P1MK.bf_expand Q r (HXRF.lam Q v), P1MK.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      apply LD1Aux.lam_pair
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [P1MK.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
  have hvec : ∀ a ∈ C, bf Q r (P1MK.vec Q m true (P1MK.code Q m a)) = bf Q r (TWU.lamV χ a.1) := by
    intro a ha
    have hLL : ∀ v, bf Q r (P1MK.L Q true v) = bf Q r (TWU.lamV χ v) := by
      intro v
      have h1 : P1MK.L Q true v = -HXRF.lam Q v := by unfold P1MK.L P1MK.sg; simp
      rw [h1, P1MK.bf_neg, hlam, neg_neg]
    have hc := hcodL a (hlC a ha)
    rw [← hLL]
    rcases hc with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, ha', hx⟩ | ⟨j, hj, ha', hx⟩
    · rw [hx]; unfold P1MK.vec; rw [ite_eq_left ⟨h2, h3⟩]
    · rw [hx, ha']; unfold P1MK.vec; rw [ite_eq_right (by simp), P1MK.L_neg]
    · rw [hx, ha']; unfold P1MK.vec; rw [ite_eq_right (by simp), P1MK.L_neg]
  intro a ha
  by_cases haf : a ∈ f
  · exact (hrf a haf).ge
  · have h1 := P1MK.wall_pos Q m hm _ true (C.image (P1MK.code Q m)) (f.image (P1MK.code Q m)) (P1MK.code Q m a) r hFC hcC
      (Finset.image_subset_image hfC) (hMinT C hC hfC hMin) (Finset.mem_image_of_mem _ ha) (by
        intro h
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
        exact haf (hiC (hfC hb) ha hbe ▸ hb)) rfl hr (by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        exact (hvec b (hfC hb)).trans (hrf b hb))
    rw [hvec a ha] at h1
    exact h1

end P1MIN5

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data terminal_iff cluster_labels from Library.Steps.P6dom

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "l" => P6V.lpt χ

theorem lam_l (a : V) : TWU.lamV χ a = l a := by
  rw [P6DICTCAux.lpt_eq]
  unfold TWU.lamV E1.lamP
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold TWU.epsCol
  cases χ.colour i <;> simp

/-- The position of a label of `Φ_{≥-1}` at `m = 1` is its column. -/
theorem pos_col (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) : P1OF.pos χ 1 (a, 1) = col χ a := by
  obtain ⟨hp, hal⟩ := column_data (χ := χ) hirr ha
  have hneg : ∀ k, (-simpleRoot k : V) ∉ positiveRoots cs := by
    intro k hk
    have h1 := hk.2 k
    simp [simpleRoot] at h1
    linarith
  unfold P1OF.pos
  dsimp only
  by_cases h0 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left h0]
    symm
    exact HXP6S3Aux.col_eq_at_level hirr (Nat.zero_le _) ((F44.Bridge.mem_lev_zero χ _).mpr h0)
  rw [ite_eq_right h0]
  by_cases h1 : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
  · rw [ite_eq_left h1, one_mul]
    symm
    apply HXP6S3Aux.col_eq_at_level hirr le_rfl
    rw [(F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)).2]
    exact h1
  rw [ite_eq_right h1, Nat.sub_self, zero_mul, add_zero]
  have hg : ∀ s : ℕ, HXT84.gLev χ (s + 1) = altProd (χ.prod true) (χ.prod false) s := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      match s with
      | 0 => exact HXT84.gLev_one cs χ
      | 1 =>
        rw [show 1 + 1 = 0 + 2 from rfl, HXT84.gLev_two]
        simp [HXT84.gLev, altProd, mul_assoc, F44.Bridge.prod_mul_self]
      | s + 2 =>
        rw [show s + 2 + 1 = (s + 1) + 2 from rfl, HXT84.gLev_two, ih s (by omega)]
        simp only [altProd, mul_assoc]
  have hs : ∀ s : ℕ, P1OF.InSlice χ s a ↔ s = col χ a := by
    intro s
    have hpos : 1 ≤ col χ a ∧ col χ a ≤ χ.order := by
      constructor
      · by_contra h
        have h2 : col χ a = 0 := by omega
        rw [h2] at hal
        exact h0 ((F44.Bridge.mem_lev_zero χ _).mp hal)
      · by_contra h
        have h2 : col χ a = χ.order + 1 := by omega
        rw [h2, (F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)).2] at hal
        exact h1 hal
    have key : ∀ s, 1 ≤ s → s ≤ χ.order → (P1OF.InSlice χ s a ↔ a ∈ lev χ s) := by
      intro s hs1 hs2
      obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
      rw [HXT84.lev_iff_posRoot cs hirr χ (by omega)]
      unfold P1OF.InSlice HXT84.posRoot
      rw [hg, Nat.add_sub_cancel]
      constructor
      · rintro ⟨_, _, i, h2, h3⟩; exact ⟨i, h2, h3.symm⟩
      · rintro ⟨i, h2, h3⟩; exact ⟨hs1, hs2, i, h2, h3.symm⟩
    constructor
    · intro h
      have h2 := (key s h.1 h.2.1).mp h
      exact (HXP6S3Aux.col_eq_at_level hirr (by have := h.2.1; omega) h2).symm
    · rintro rfl
      exact (key _ hpos.1 hpos.2).mpr hal
  unfold P1OF.sliceOf
  rw [show {s | P1OF.InSlice χ s a} = {col χ a} from Set.ext hs, csInf_singleton]

theorem isCl_iff (C : Finset V) : P1OF.IsCl χ 1 (C.image fun a => (a, 1)) ↔ C ∈ clusters χ := by
  have hinj : Function.Injective (fun a : V => ((a, 1) : V × ℕ)) := fun a b h => (Prod.mk.inj h).1
  have h1 : P1OF.gammaP χ 1 = (gammaC χ).image (fun f => f.image fun a => (a, 1)) := by
    rw [P1MKB.gammaP_eq_gammaM_swap, P1MK.gamma_one]
    exact congrArg _ (HXP1CAux.gamma_swap (χ := χ))
  unfold P1OF.IsCl
  rw [h1, Finset.card_image_of_injective _ hinj, Finset.mem_image]
  constructor
  · rintro ⟨⟨D, hD, he⟩, hc⟩
    have hDC : D = C := Finset.image_injective hinj he
    subst hDC
    apply HXP6S3Aux.mem_clusters_iff.mpr
    exact ⟨hD, fun E hE hCE => Finset.eq_of_subset_of_card_le hCE (hc ▸ (F60.gamma_pure cs χ E hE).1)⟩
  · intro hC
    exact ⟨⟨C, (HXP6S3Aux.mem_clusters_iff.mp hC).1, rfl⟩, HXP6S3Aux.card_of_mem_clusters hC⟩

theorem lex_asymm' {s t : List ℕ} (h : List.Lex (· < ·) s t) : ¬ List.Lex (· < ·) t s := by
  intro h'
  have h1 : s < t := List.lex_lt.1 h
  have h2 : t < s := List.lex_lt.1 h'
  exact lt_asymm h1 h2

/-- An exchange of `k ∈ C` for an earlier letter gives an earlier set. -/
theorem before_exchange {ρ : V → ℕ} {C : Finset V} {x k : V} (hinj : Set.InjOn ρ ↑(insert x C)) (hk : k ∈ C) (hx : x ∉ C)
    (h : ρ x < ρ k) : Before ρ (insert x (C.erase k)) C := by
  unfold Before
  have hkS : k ∉ C.erase k := Finset.notMem_erase k C
  have hxS : x ∉ C.erase k := fun h => hx (Finset.mem_of_mem_erase h)
  have e : C = insert k (C.erase k) := (Finset.insert_erase hk).symm
  have hn : ∀ u, u ∈ insert x C → u ∉ C.erase k → ρ u ∉ (C.erase k).image ρ := by
    intro u hu huS h
    obtain ⟨s, hs, hsu⟩ := Finset.mem_image.mp h
    exact huS (hinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hs))) (Finset.mem_coe.mpr hu) hsu ▸ hs)
  conv_rhs => rw [e]
  rw [Finset.image_insert, Finset.image_insert]
  exact P1F3R.lex_insert_lt _ _ rfl _ _ (hn x (Finset.mem_insert_self _ _) hxS) (hn k (Finset.mem_insert_of_mem hk) hkS) h

/-- no exchange of a letter outside `A` for an earlier letter is a cluster. -/
def LocalFirst (χ : Bicolouring cs) (ρ : V → ℕ) (A C : Finset V) : Prop :=
  C ∈ clusters χ ∧ A ⊆ C ∧ ∀ k ∈ C, k ∉ A → ∀ x ∈ aPos cs, insert x (C.erase k) ∈ clusters χ → ¬ ρ x < ρ k

/-- no exchange of a letter outside `A` for a later letter is a cluster. -/
def LocalLast (χ : Bicolouring cs) (ρ : V → ℕ) (A C : Finset V) : Prop :=
  C ∈ clusters χ ∧ A ⊆ C ∧ ∀ k ∈ C, k ∉ A → ∀ x ∈ aPos cs, insert x (C.erase k) ∈ clusters χ → ¬ ρ k < ρ x

theorem exch_notin {C : Finset V} (hC : C ∈ clusters χ) {k x : V} (hk : k ∈ C) (hxk : x ≠ k)
    (hcl : insert x (C.erase k) ∈ clusters χ) : x ∉ C := by
  intro h
  have h1 := HXP6S3Aux.card_of_mem_clusters hcl
  have h2 := HXP6S3Aux.card_of_mem_clusters hC
  rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hxk, h⟩), Finset.card_erase_of_mem hk] at h1
  have h3 := Finset.card_pos.mpr ⟨k, hk⟩
  omega

/-- A first cluster is locally first. -/
theorem local_of_first {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : IsFirstOver χ ρ A C) : LocalFirst χ ρ A C := by
  obtain ⟨hCc, hAC, hfirst⟩ := hC
  refine ⟨hCc, hAC, fun k hkC hkA x hx1 hcl hlt => ?_⟩
  have hxC := exch_notin hCc hkC (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hcl
  have h1 := before_exchange (ρ := ρ) (hρ.1.mono (by
    intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu
    · exact hx1
    · exact cluster_labels hCc hu)) hkC hxC hlt
  refine lex_asymm' h1 (hfirst _ hcl (fun a ha => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hkA (h ▸ ha), hAC ha⟩)) ?_)
  intro h
  exact hxC (h ▸ Finset.mem_insert_self _ _)

/-- A last cluster is locally last. -/
theorem local_of_last {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : IsLastOver χ ρ A C) : LocalLast χ ρ A C := by
  obtain ⟨hCc, hAC, hlast⟩ := hC
  refine ⟨hCc, hAC, fun k hkC hkA x hx1 hcl hlt => ?_⟩
  have hxC := exch_notin hCc hkC (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hcl
  have hkx : k ∉ insert x (C.erase k) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hxC (h ▸ hkC)
    · exact Finset.notMem_erase k C h
  have e : C = insert k ((insert x (C.erase k)).erase x) := by
    rw [Finset.erase_insert (fun h => hxC (Finset.mem_of_mem_erase h)), Finset.insert_erase hkC]
  have h1 := before_exchange (ρ := ρ) (C := insert x (C.erase k)) (hρ.1.mono (by
    intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu
    · exact cluster_labels hCc hkC
    · exact cluster_labels hcl hu)) (Finset.mem_insert_self _ _) hkx hlt
  rw [← e] at h1
  refine lex_asymm' h1 (hlast _ hcl (fun a ha => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hkA (h ▸ ha), hAC ha⟩)) ?_)
  intro h
  exact hxC (h ▸ Finset.mem_insert_self _ _)

/-- every positive root
orthogonal to `L_A` pairs nonnegatively with every letter of the first cluster over `A`. -/
theorem local_nonneg (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : LocalFirst χ ρ A C)
    {q : V} (hq : q ∈ positiveRoots cs) (hqA : ∀ a ∈ A, G q (l a) = 0) : ∀ c ∈ C, 0 ≤ G q (l c) := by
  obtain ⟨hCc, hAC, hfirst⟩ := hC
  have hord : P1OF.IsLabOrd cs χ 1 (fun a => ρ a.1) := by
    constructor
    · intro a ha b hb he
      have ha' := (P1MK.label_one cs a).1 ha
      have hb' := (P1MK.label_one cs b).1 hb
      exact Prod.ext (hρ.1 ha'.1 hb'.1 he) (ha'.2.trans hb'.2.symm)
    · intro a ha b hb he
      have ha' := (P1MK.label_one cs a).1 ha
      have hb' := (P1MK.label_one cs b).1 hb
      apply hρ.2 _ ha'.1 _ hb'.1
      rw [← pos_col hirr ha'.1, ← pos_col hirr hb'.1]
      convert he using 2
      · exact Prod.ext rfl ha'.2.symm
      · exact Prod.ext rfl hb'.2.symm
  have hmin : P1F3R.MinOver χ 1 (fun a => ρ a.1) (C.image fun a => (a, 1)) (A.image fun a => (a, 1)) := by
    intro k hk hkA x hx hlt hcl
    obtain ⟨k, hkC, rfl⟩ := Finset.mem_image.1 hk
    clear hk
    obtain ⟨x, n⟩ := x
    obtain ⟨hx1, hx2⟩ := (P1MK.label_one cs (x, n)).1 hx
    simp only at hx1 hx2 hlt
    subst hx2
    have hkA' : k ∉ A := fun h => hkA (Finset.mem_image_of_mem _ h)
    have e : insert (x, 1) ((C.image fun a : V => ((a, 1) : V × ℕ)).erase (k, 1)) = (insert x (C.erase k)).image fun a => (a, 1) := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨h1, c, hc, rfl⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨c, Or.inr ⟨fun h => h1 (by rw [h]), hc⟩, rfl⟩
      · rintro ⟨c, rfl | ⟨h1, hc⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => h1 (Prod.mk.inj h).1, c, hc, rfl⟩
    have hcl' : insert x (C.erase k) ∈ clusters χ := by
      rw [← isCl_iff, ← e]
      convert hcl
    exact hfirst k hkC hkA' x hx1 hcl' hlt
  have h1 := P1MIN5.wall_nonneg cs hirr χ 1 le_rfl (fun a => ρ a.1) hord _ _ ((isCl_iff C).mpr hCc) (Finset.image_subset_image hAC) hmin q hq (by
    intro a ha
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rw [lam_l]; exact hqA a ha')
  intro c hc
  have h2 := h1 (c, 1) (Finset.mem_image_of_mem _ hc)
  rwa [lam_l] at h2

theorem first_nonneg (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : IsFirstOver χ ρ A C)
    {q : V} (hq : q ∈ positiveRoots cs) (hqA : ∀ a ∈ A, G q (l a) = 0) : ∀ c ∈ C, 0 ≤ G q (l c) :=
  local_nonneg hirr hρ (local_of_first hρ hC) hq hqA

end D2P

/-! Layer D: one exchange `C → D` (`a` out, `j` in, wall root `r > 0`): signs of `r`, folds, and the gallery signs. -/

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data terminal_iff zero_pairing_for_compat compat_of_near wall_at_label cluster_labels extend_face single_wall_pair exchange_labels wall_symm supports_diff support_at_clusters root_exchange across_for_face g_unique from Library.Steps.P6dom
open private gram_lower gramBounds identity_partner_self crossing_changes_outgoing from Library.Steps.P6lkgen

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ
local notation "l" => P6V.lpt χ

/-- One exchange: `C` loses `a`, `D` gains `j`, and `r` is the positive wall root. -/
structure Ex (χ : Bicolouring cs) (C D : Finset V) (a j r : V) : Prop where
  hC : C ∈ clusters χ
  hD : D ∈ clusters χ
  wall : IsWall χ C D r
  out : C \ D = {a}
  inn : D \ C = {j}
  bad : ¬ Compat χ a j

theorem Ex.symm (hirr : IsIrreducible M) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r) : Ex χ D C j a r :=
  ⟨h.hD, h.hC, wall_symm h.hC h.hD h.wall, h.inn, h.out, fun hc => h.bad ((compat_symm (χ := χ)
    (cluster_labels h.hD (Finset.mem_sdiff.mp (h.inn.symm ▸ Finset.mem_singleton_self j)).1)
    (cluster_labels h.hC (Finset.mem_sdiff.mp (h.out.symm ▸ Finset.mem_singleton_self a)).1)).mp hc)⟩

theorem exists_ex {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) : ∃ D j r, Ex χ C D a j r := by
  obtain ⟨D, hD, r, hr, hout⟩ := wall_at_label hC ha
  obtain ⟨j, hj, hbad⟩ := exchange_labels hC hD hr hout
  exact ⟨D, j, r, hC, hD, hr, hout, hj, hbad⟩

section
variable {C D : Finset (B →₀ ℝ)} {a j r : B →₀ ℝ}

theorem Ex.a_mem (h : Ex χ C D a j r) : a ∈ C ∧ a ∉ D := Finset.mem_sdiff.mp (h.out.symm ▸ Finset.mem_singleton_self a)
theorem Ex.j_mem (h : Ex χ C D a j r) : j ∈ D ∧ j ∉ C := Finset.mem_sdiff.mp (h.inn.symm ▸ Finset.mem_singleton_self j)
theorem Ex.old (h : Ex χ C D a j r) {c : V} (hc : c ∈ C) (hca : c ≠ a) : c ∈ D := by
  by_contra hn
  exact hca (Finset.mem_singleton.mp (h.out ▸ Finset.mem_sdiff.mpr ⟨hc, hn⟩))
theorem Ex.new (h : Ex χ C D a j r) {c : V} (hc : c ∈ D) (hca : c ≠ j) : c ∈ C := by
  by_contra hn
  exact hca (Finset.mem_singleton.mp (h.inn ▸ Finset.mem_sdiff.mpr ⟨hc, hn⟩))
theorem Ex.perp (h : Ex χ C D a j r) {c : V} (hc : c ∈ C) (hca : c ≠ a) : G r (l c) = 0 := by
  rw [comm]; exact h.wall.2.2.2 c (Finset.mem_inter.mpr ⟨hc, h.old hc hca⟩)
theorem Ex.perp' (h : Ex χ C D a j r) {c : V} (hc : c ∈ D) (hca : c ≠ j) : G r (l c) = 0 := by
  rw [comm]; exact h.wall.2.2.2 c (Finset.mem_inter.mpr ⟨h.new hc hca, hc⟩)
theorem Ex.root (h : Ex χ C D a j r) : r ∈ positiveRoots cs := h.wall.2.2.1

theorem Ex.eqD (h : Ex χ C D a j r) : D = insert j (C.erase a) := by
  ext c
  rw [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hc
    by_cases hcj : c = j
    · exact Or.inl hcj
    · exact Or.inr ⟨fun e => h.a_mem.2 (e ▸ hc), h.new hc hcj⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact h.j_mem.1
    · exact h.old h2 h1

/-- The two exchanged letters lie on opposite sides of the wall. -/
theorem Ex.opp (hirr : IsIrreducible M) (h : Ex χ C D a j r) : G r (l a) * G r (l j) < 0 := by
  obtain ⟨p, s, hs⟩ := support_at_clusters (cs := cs) hirr χ
  obtain ⟨t, ht, hpos⟩ := supports_diff hirr hs h.hC h.hD h.wall h.out
  obtain ⟨t', ht', hpos'⟩ := supports_diff hirr hs h.hD h.hC (wall_symm h.hC h.hD h.wall) h.inn
  have hr0 := F16.Glue.root_ne_zero cs h.root.1
  have e : t' = -t := by
    have h1 : (t' + t) • r = 0 := by rw [add_smul, ← ht, ← ht']; abel
    have := (smul_eq_zero.mp h1).resolve_right hr0
    linarith
  rw [e] at hpos'
  have h2 : 0 < (t * G r (l a)) * (-t * G r (l j)) := mul_pos hpos hpos'
  have h3 : (t * G r (l a)) * (-t * G r (l j)) = -(t * t) * (G r (l a) * G r (l j)) := by ring
  rw [h3] at h2
  by_contra hn
  have := mul_nonneg (mul_self_nonneg t) (not_lt.mp hn)
  linarith

theorem Ex.ne (h : Ex χ C D a j r) : a ≠ j := fun e => h.a_mem.2 (e ▸ h.j_mem.1)

theorem Ex.lab (h : Ex χ C D a j r) : a ∈ aPos cs ∧ j ∈ aPos cs :=
  ⟨cluster_labels h.hC h.a_mem.1, cluster_labels h.hD h.j_mem.1⟩

/-- `β_a` on the letters of `D` is given by the reflected vector, when `(r, l_a) > 0`. -/
theorem Ex.cross_g (hirr : IsIrreducible M) (h : Ex χ C D a j r) (hpos : 0 < G r (l a)) :
    P6DOM.IsG χ D a (l a - (2 * G r (l a)) • r) := by
  refine crossing_changes_outgoing hirr h.hC h.hD h.wall h.out (fun b hb => ?_)
  have hbj : b = j := by
    rw [h.inn] at hb; exact Finset.mem_singleton.mp hb
  rw [hbj]
  have := h.opp hirr
  by_contra hn
  have := mul_nonneg hpos.le (not_lt.mp hn)
  linarith

/-- The side of the wall is the order of the two letters. -/
theorem Ex.lt_of_pos (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) (hpos : 0 < G r (l a)) :
    ρ a < ρ j := by
  by_contra hn
  have h1 := h.cross_g hirr hpos j h.j_mem.1
  rw [beta_le hρ h.lab.2 h.lab.1 (not_lt.mp hn), map_sub, map_smul, smul_eq_mul, comm (l j) r] at h1
  have := h.opp hirr
  linarith

theorem Ex.pos_iff (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) :
    0 < G r (l a) ↔ ρ a < ρ j := by
  refine ⟨h.lt_of_pos hirr hρ, fun hlt => ?_⟩
  by_contra hn
  have h1 := h.opp hirr
  have h2 : 0 < G r (l j) := by
    by_contra h3
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hn) (not_lt.mp h3)
    linarith
  exact lt_asymm hlt ((h.symm hirr).lt_of_pos hirr hρ h2)

theorem Ex.neg_iff (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) :
    G r (l a) < 0 ↔ ρ j < ρ a := by
  rw [← (h.symm hirr).pos_iff hirr hρ]
  have h1 := h.opp hirr
  constructor
  · intro h2
    by_contra h3
    have := mul_nonneg_of_nonpos_of_nonpos h2.le (not_lt.mp h3)
    linarith
  · intro h2
    by_contra h3
    have := mul_nonneg (not_lt.mp h3) h2.le
    linarith

/-- The columns of the two letters differ by at least two. -/
theorem Ex.gap (hirr : IsIrreducible M) (h : Ex χ C D a j r) (hle : col χ j ≤ col χ a) : col χ j + 2 ≤ col χ a := by
  by_contra hn
  exact (h.symm hirr).bad (compat_of_near hirr h.lab.2 h.lab.1 h.ne.symm hle (by omega))

theorem sp_perp {p : V → Prop} (h : Ex χ C D a j r) (hp : ¬ p a) {x : V} (hx : x ∈ Sp χ C p) : G r x = 0 :=
  sp_pair (G r) (fun c hc hpc => h.perp hc fun e => hp (e ▸ hpc)) hx

theorem sp_perp' {p : V → Prop} (h : Ex χ C D a j r) (hp : ¬ p j) {x : V} (hx : x ∈ Sp χ D p) : G r x = 0 :=
  sp_pair (G r) (fun c hc hpc => h.perp' hc fun e => hp (e ▸ hpc)) hx

/-- **Fold, columns**: when the partner element changes, `r` pairs to zero outside the interval of the exchange. -/
theorem fold_col (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) {F : Finset V}
    (hF : F ∈ clusters χ) {T T' : W} (hT : Partner χ C F T) (hT' : Partner χ D F T')
    (hr : ∀ v, σ T' v = σ T v - (2 * G r (σ T v)) • r) {b : V} (hb : b ∈ F)
    (hout : (ρ b < ρ a ∧ ρ b < ρ j) ∨ (ρ a ≤ ρ b ∧ ρ j ≤ ρ b)) : G r (σ T (l b)) = 0 := by
  obtain ⟨y, _, hy, hy2, _⟩ := root_letter (χ := χ) hirr h.root
  have e1 := split_col hirr hρ h.hC hF hT hb
  have e2 := split_col hirr hρ h.hD hF hT' hb
  set κ := G r (σ T (l b)) with hκ
  have e3 : Q cs χ T' (l b) - Q cs χ T (l b) = (2 * κ) • l y := by
    apply N_inj cs χ
    rw [map_sub, NQ, NQ, map_smul, ← hy, hr (l b), ← hκ]; abel
  have hyr : G r (l y) = 1 / 2 := by rw [comm]; exact hy2
  rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have f1 := sp_perp h (p := fun c => ρ c ≤ ρ b) (not_le.mpr h1) e1.1
    have f2 := sp_perp' h (p := fun c => ρ c ≤ ρ b) (not_le.mpr h2) e2.1
    have f3 := congrArg (G r) e3
    rw [map_sub, map_smul, smul_eq_mul, hyr] at f3
    rw [map_sub] at f1 f2
    linarith
  · have f1 := sp_perp h (p := fun c => ¬ ρ c ≤ ρ b) (not_not.mpr h1) e1.2
    have f2 := sp_perp' h (p := fun c => ¬ ρ c ≤ ρ b) (not_not.mpr h2) e2.2
    have f3 := congrArg (fun v => G r (σ γ v)) e3
    simp only [map_sub, map_smul, smul_eq_mul] at f3
    have f4 : σ γ (l y) = l y - r := by
      have : N cs χ (l y) = r := hy.symm
      rw [N_ap] at this
      rw [← this]; abel
    rw [f4, map_sub, hyr, root_unit h.root.1, f1, f2] at f3
    linarith

/-- **Fold, rows**, for the exchange on the column side. -/
theorem fold_row (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) {E : Finset V}
    (hE : E ∈ clusters χ) {T T' : W} (hT : Partner χ E C T) (hT' : Partner χ E D T')
    (hr : ∀ v, σ T'⁻¹ v = σ T⁻¹ v - (2 * G r (σ T⁻¹ v)) • r) {b : V} (hb : b ∈ E)
    (hout : (ρ b ≤ ρ a ∧ ρ b ≤ ρ j) ∨ (ρ a < ρ b ∧ ρ j < ρ b)) : G r (σ T⁻¹ (l b)) = 0 := by
  obtain ⟨y, _, hy, hy2, _⟩ := root_letter (χ := χ) hirr h.root
  have e1 := split_row hirr hρ hE h.hC hT hb
  have e2 := split_row hirr hρ hE h.hD hT' hb
  have hyr : G r (l y) = 1 / 2 := by rw [comm]; exact hy2
  set κ := G r (σ T⁻¹ (l b)) with hκ
  have e3 : Q cs χ T (σ T⁻¹ (l b)) - Q cs χ T' (σ T'⁻¹ (l b)) = (2 * κ) • l y := by
    apply N_inj cs χ
    rw [map_sub, NQ, NQ, map_smul, ← hy, ap_inv, ap_inv, hr (l b), ← hκ]; abel
  have f3 := congrArg (G r) e3
  rw [map_sub, map_smul, smul_eq_mul, hyr] at f3
  rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have f1 := sp_perp h (p := fun c => ρ c < ρ b) (not_lt.mpr h1) e1.2
    have f2 := sp_perp' h (p := fun c => ρ c < ρ b) (not_lt.mpr h2) e2.2
    linarith
  · have f1 := sp_perp h (p := fun c => ¬ ρ c < ρ b) (not_not.mpr h1) e1.1
    have f2 := sp_perp' h (p := fun c => ¬ ρ c < ρ b) (not_not.mpr h2) e2.1
    have f4 := congrArg (G r) (hr (l b))
    rw [map_sub, map_smul, smul_eq_mul, root_unit h.root.1, ← hκ] at f4
    rw [map_sub] at f1 f2
    linarith

/-- **No fold, columns**: `r` pairs to zero inside the interval of the exchange (`j < a`). -/
theorem nofold_col (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) {F : Finset V}
    (hF : F ∈ clusters χ) {T : W} (hT : Partner χ C F T) (hT' : Partner χ D F T) {b : V} (hb : b ∈ F)
    (h1 : ρ j ≤ ρ b) (h2 : ρ b < ρ a) : G r (σ T (l b)) = 0 := by
  have e1 := split_col hirr hρ h.hC hF hT hb
  have e2 := split_col hirr hρ h.hD hF hT' hb
  have f1 := sp_perp h (p := fun c => ρ c ≤ ρ b) (not_le.mpr h2) e1.1
  have f2 := sp_perp' h (p := fun c => ¬ ρ c ≤ ρ b) (not_not.mpr h1) e2.2
  have f3 : σ T (l b) = (l b - Q cs χ T (l b)) + σ γ (Q cs χ T (l b)) := by
    have g1 := NQ cs χ T (l b)
    rw [N_ap] at g1
    have g2 : σ T (l b) = l b - (Q cs χ T (l b) - σ γ (Q cs χ T (l b))) := by rw [g1]; abel
    rw [g2]; abel
  rw [f3, map_add, f1, f2, add_zero]

/-- **No fold, rows** (`j < a`). -/
theorem nofold_row (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) (h : Ex χ C D a j r) {E : Finset V}
    (hE : E ∈ clusters χ) {T : W} (hT : Partner χ E C T) (hT' : Partner χ E D T) {b : V} (hb : b ∈ E)
    (h1 : ρ j < ρ b) (h2 : ρ b ≤ ρ a) : G r (σ T⁻¹ (l b)) = 0 := by
  have e1 := split_row hirr hρ hE h.hC hT hb
  have e2 := split_row hirr hρ hE h.hD hT' hb
  have f1 := sp_perp h (p := fun c => ρ c < ρ b) (not_lt.mpr h2) e1.2
  have f2 := sp_perp' h (p := fun c => ¬ ρ c < ρ b) (not_not.mpr h1) e2.1
  rw [map_sub] at f2
  linarith

end

/-- The Gram pairing of two vectors `g^C_b`, `g^C_c` lies between the two values of `β`. -/
theorem gram_up (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C : Finset V} (hC : C ∈ clusters χ) {b c g g' : V}
    (hb : b ∈ aPos cs) (hc : c ∈ aPos cs) (hbc : ρ b < ρ c) (htop : col χ c ≤ col χ b + χ.order) (hg : P6DOM.IsG χ C b g)
    (hg' : P6DOM.IsG χ C c g') : G g g' ≤ beta χ b c := by
  have h1 := rho_col hρ hb hc hbc.le
  by_cases h2 : col χ b + 2 ≤ col χ c
  · rw [beta, ite_eq_left h2]
    exact (gramBounds hirr C hC b hb c hc h2 htop g g' hg hg').2
  · have hne : b ≠ c := fun e => by rw [e] at hbc; exact lt_irrefl _ hbc
    have hcomp := compat_of_near hirr hb hc hne h1 (by omega)
    rw [beta, ite_eq_right h2]
    exact ((gram_identity (χ := χ) hirr C hC b hb c hc g g' hg hg').1 (Or.inr hcomp)).le

theorem gram_lo (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {b c g g' : V}
    (hb : b ∈ aPos cs) (hc : c ∈ aPos cs) (hne : b ≠ c) (hg : P6DOM.IsG χ C b g)
    (hg' : P6DOM.IsG χ C c g') : G (l b) (l c) ≤ G g g' := gram_lower hirr hC hb hc hne hg hg'

theorem sign_col (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r)
    (hja : ρ j < ρ a) {F : Finset V} (hF : F ∈ clusters χ) {T : W} (hT : Partner χ C F T) (hT' : Partner χ D F T) {b : V}
    (hb : b ∈ F) : (ρ a ≤ ρ b → G r (σ T (l b)) ≤ 0) ∧ (ρ b < ρ j → 0 ≤ G r (σ T (l b))) := by
  have hb' := cluster_labels hF hb
  have hjpos : 0 < G r (l j) := ((h.symm hirr).pos_iff hirr hρ).mpr hja
  have hgj := (h.symm hirr).cross_g hirr hjpos
  have hgb : P6DOM.IsG χ C b (σ T (l b)) := fun c hc => hT c hc b hb
  have hgb' := hT' j h.j_mem.1 b hb
  have e : G (σ T (l b)) (l j - (2 * G r (l j)) • r) = beta χ b j - 2 * G r (l j) * G r (σ T (l b)) := by
    rw [map_sub, map_smul, smul_eq_mul, comm _ (l j), hgb', comm _ r]
  constructor
  · intro hab
    have hjb : ρ j < ρ b := lt_of_lt_of_le hja hab
    have hne : b ≠ j := fun e => by rw [e] at hjb; exact lt_irrefl _ hjb
    have h1 := gram_lo hirr h.hC hb' h.lab.2 hne hgb hgj
    rw [e, beta_le hρ h.lab.2 hb' hjb.le, comm (l b)] at h1
    by_contra hn
    have := mul_pos hjpos (not_le.mp hn)
    linarith
  · intro hbj
    have h2 := h.gap hirr (rho_col hρ h.lab.2 h.lab.1 hja.le)
    have h3 := col_le_top (χ := χ) hirr h.lab.1
    have h1 := gram_up hirr hρ h.hC hb' h.lab.2 hbj (by omega) hgb hgj
    rw [e] at h1
    by_contra hn
    have := mul_neg_of_pos_of_neg hjpos (not_le.mp hn)
    linarith

/-- `β_a(l_(Re)) = ± β_e(l_a)`. -/
theorem beta_swap (hirr : IsIrreducible M) {a e : V} (ha : a ∈ aPos cs) (he : e ∈ aPos cs) :
    beta χ a (Rphi χ e) = eps χ e * beta χ e a := by
  have ha1 := col_le_top (χ := χ) hirr ha
  by_cases hT : SUP1.Terminal χ e
  · have h1 := (terminal_iff hirr he).mp hT
    obtain ⟨k, rfl⟩ := T_last hT
    have h2 : col χ (Rphi χ (last χ k)) ≤ 1 := by
      rw [R_T hT, ← first_last]; exact col_first k
    rw [beta, beta, ite_eq_right (by omega), ite_eq_right (by omega), l_T hT, eps_T hT, map_neg, comm]
    ring
  · rw [eps_N hT, one_mul, beta, beta, col_R hirr he hT]
    by_cases h1 : col χ a ≤ col χ e
    · have hTa : ¬ SUP1.Terminal χ a := fun h => hT ((terminal_iff hirr he).mpr (((terminal_iff hirr ha).mp h).trans h1))
      rw [ite_eq_left (by omega), ite_eq_right (by omega), l_N hT, l_N hTa, isometry, comm]
    · rw [ite_eq_right (by omega)]
      by_cases h2 : col χ e + 2 ≤ col χ a
      · rw [ite_eq_left h2, comm]
      · rw [ite_eq_right h2]
        have h3 := law1 hirr he ha hT
        have h4 := le_antisymm (h3.2 (by omega)) (h3.1 (by omega))
        rw [d_diff hT, map_sub, LinearMap.sub_apply, sub_eq_zero] at h4
        rw [h4, comm]

/-- **Gallery signs, rows**, for the exchange `C → D` on the column side, `j < a`, and an unchanged partner element. -/
theorem sign_row (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r)
    (hja : ρ j < ρ a) {E : Finset V} (hE : E ∈ clusters χ) {T : W} (hT : Partner χ E C T) (hT' : Partner χ E D T) {b : V}
    (hb : b ∈ E) : (ρ a < ρ b → G r (σ T⁻¹ (l b)) ≤ 0) ∧ (ρ b ≤ ρ j → 0 ≤ G r (σ T⁻¹ (l b))) := by
  have hb' := cluster_labels hE hb
  obtain ⟨z, hz⟩ := rot_element hirr h.hD
  have hRD := image_cluster hirr h.hD
  have haneg : G r (l a) < 0 := (h.neg_iff hirr hρ).mpr hja
  have hjpos : 0 < G r (l j) := ((h.symm hirr).pos_iff hirr hρ).mpr hja
  have hgj := (h.symm hirr).cross_g hirr hjpos
  have tr : ∀ (x v : V), x ∈ aPos cs → (∀ c ∈ D, G (l c) v = beta χ c x) →
      P6DOM.IsG χ (D.image (Rphi χ)) x (σ z⁻¹ v) := by
    intro x v hx hv d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    rw [beta_swap hirr hx (cluster_labels h.hD hc), ← hv c hc, ← iso cs z, ap_inv, hz c hc, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  have hua : ∀ c ∈ D, G (l c) (l a - (2 * G r (l a)) • r) = beta χ c a := by
    intro c hc
    rw [map_sub, map_smul, smul_eq_mul]
    by_cases hcj : c = j
    · subst hcj
      have h1 := hgj a h.a_mem.1
      rw [map_sub, map_smul, smul_eq_mul] at h1
      rw [← h1, comm (l c) (l a), comm (l c) r, comm (l a) r]; ring
    · have h1 := identity_partner_self hirr h.hC a h.a_mem.1 c (h.new hc hcj)
      rw [comm (l c) r, h.perp' hc hcj, mul_zero, sub_zero, comm, ← h1]
      simp
  have hwb : ∀ E' : Finset V, Partner χ E E' T → ∀ c ∈ E', G (l c) (σ T⁻¹ (l b)) = beta χ c b := by
    intro E' hE' c hc
    rw [← hE' b hb c hc, ← adj, comm]
  have hga := tr a _ h.lab.1 hua
  have hgb := tr b _ hb' (hwb D hT')
  have e : G (σ z⁻¹ (σ T⁻¹ (l b))) (σ z⁻¹ (l a - (2 * G r (l a)) • r)) = beta χ a b - 2 * G r (l a) * G r (σ T⁻¹ (l b)) := by
    rw [iso, map_sub, map_smul, smul_eq_mul, comm _ (l a), hwb C hT a h.a_mem.1, comm _ r]
  constructor
  · intro hab
    have h2 := h.gap hirr (rho_col hρ h.lab.2 h.lab.1 hja.le)
    have h3 := col_le_top (χ := χ) hirr hb'
    have h1 := gram_up hirr hρ hRD h.lab.1 hb' hab (by omega) hga hgb
    rw [comm, e] at h1
    by_contra hn
    have := mul_neg_of_neg_of_pos haneg (not_le.mp hn)
    linarith
  · intro hbj
    have hba : ρ b < ρ a := lt_of_le_of_lt hbj hja
    have hne : b ≠ a := fun e => by rw [e] at hba; exact lt_irrefl _ hba
    have h1 := gram_lo hirr hRD hb' h.lab.1 hne hgb hga
    rw [e, beta_le hρ hb' h.lab.1 hba.le] at h1
    by_contra hn
    have := mul_pos_of_neg_of_neg haneg (not_le.mp hn)
    linarith

end D2P

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data cluster_labels extend_face from Library.Steps.P6dom

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ
local notation "l" => P6V.lpt χ

theorem refl_ap {r : V} {g : W} (h : IsRootReflection cs r g) (v : V) : σ g v = v - (2 * G r v) • r := by
  obtain ⟨w, i, rfl, rfl⟩ := h
  have h1 : σ (cs.simple i) (σ w⁻¹ v) = σ w⁻¹ v - (2 * G (simpleRoot i) (σ w⁻¹ v)) • simpleRoot i := by
    rw [F16.Glue.geometricRepresentation_simple_apply]
  rw [mul_ap, mul_ap, h1, map_sub, map_smul, ap_inv, adj]

/-- A linear map that vanishes on the letters of a cluster is zero. -/
theorem cluster_zero (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) (f : V →ₗ[ℝ] ℝ) (h : ∀ c ∈ C, f (l c) = 0) (v : V) :
    f v = 0 := by
  have := cluster_ext (χ := χ) hirr hC (f := f) (g := 0) (fun c hc => by rw [h c hc]; rfl)
  rw [this]; rfl

end D2P

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data cluster_labels extend_face from Library.Steps.P6dom
open private identity_partner_self from Library.Steps.P6lkgen

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ
local notation "l" => P6V.lpt χ

theorem key_inj {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    (h : (C.image ρ).sort (· ≤ ·) = (D.image ρ).sort (· ≤ ·)) : C = D := by
  have h1 : C.image ρ = D.image ρ := by
    have := congrArg List.toFinset h
    simpa only [Finset.sort_toFinset] using this
  have sub : ∀ {C D : Finset V}, C ∈ clusters χ → D ∈ clusters χ → C.image ρ = D.image ρ → C ⊆ D := by
    intro C D hC hD h1 c hc
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp (h1 ▸ Finset.mem_image_of_mem ρ hc)
    exact hρ.1 (cluster_labels hD hd) (cluster_labels hC hc) he ▸ hd
  exact (sub hC hD h1).antisymm (sub hD hC h1.symm)

/-- The first cluster over a face exists. -/
theorem exists_first {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A : Finset V} (hA : A ∈ gammaC χ) : ∃ C, IsFirstOver χ ρ A C := by
  obtain ⟨D, hD, hAD⟩ := extend_face hA
  obtain ⟨C, hC, hmin⟩ := ((clusters χ).filter (A ⊆ ·)).exists_min_image (fun C => (C.image ρ).sort (· ≤ ·))
    ⟨D, Finset.mem_filter.mpr ⟨hD, hAD⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC
  refine ⟨C, h1, h2, fun C' hC' hA' hne => ?_⟩
  have h3 := hmin C' (Finset.mem_filter.mpr ⟨hC', hA'⟩)
  exact List.lex_lt.2 (lt_of_le_of_ne h3 fun e => hne (key_inj hρ h1 hC' e).symm)

/-- The last cluster over a face exists. -/
theorem exists_last {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A : Finset V} (hA : A ∈ gammaC χ) : ∃ C, IsLastOver χ ρ A C := by
  obtain ⟨D, hD, hAD⟩ := extend_face hA
  obtain ⟨C, hC, hmax⟩ := ((clusters χ).filter (A ⊆ ·)).exists_max_image (fun C => (C.image ρ).sort (· ≤ ·))
    ⟨D, Finset.mem_filter.mpr ⟨hD, hAD⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC
  refine ⟨C, h1, h2, fun C' hC' hA' hne => ?_⟩
  have h3 := hmax C' (Finset.mem_filter.mpr ⟨hC', hA'⟩)
  exact List.lex_lt.2 (lt_of_le_of_ne h3 fun e => hne (key_inj hρ hC' h1 e))

end D2P

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data terminal_iff compat_of_near cluster_labels extend_face support_at_clusters from Library.Steps.P6dom

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ
local notation "l" => P6V.lpt χ

/-! ### The exchange of the colours -/

local notation "sw" => P1C.swapC

theorem sw_gamma : gammaC (sw χ) = gammaC χ := HXP1CAux.gamma_swap cs χ

theorem sw_prod (e : Bool) : (sw χ).prod e = χ.prod (!e) := HXP1CAux.swap_prod cs χ e

theorem sw_order : (sw χ).order = χ.order := by
  unfold Bicolouring.order
  rw [sw_prod, sw_prod]
  have e1 := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ true)
  have e2 := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)
  change orderOf (χ.prod false * χ.prod true) = orderOf (χ.prod true * χ.prod false)
  rw [← orderOf_inv, mul_inv_rev, e1, e2]

theorem lpt_swap (a : V) : lpt (sw χ) a = -l a := by
  rw [← lam_l (χ := χ), ← lam_l (χ := sw χ)]
  unfold TWU.lamV
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← neg_smul]
  congr 1
  unfold TWU.epsCol
  rw [show (sw χ).colour i = !χ.colour i from rfl]
  cases χ.colour i <;> simp

theorem clusters_swap : clusters (sw χ) = clusters χ := by
  ext C
  rw [HXP6S3Aux.mem_clusters_iff, HXP6S3Aux.mem_clusters_iff]
  unfold HXT61.IsCluster
  rw [sw_gamma]

/-- Exchange of the colours reverses the columns. -/
theorem col_swap (hirr : IsIrreducible M) : ∀ n, ∀ a ∈ aPos cs, col χ a = n → col (sw χ) a + col χ a = χ.order + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    have hl := (column_data (χ := χ) hirr ha).2
    have hor : (sw χ).order = χ.order := sw_order
    rcases n with _ | _ | n
    · rw [hn] at hl
      obtain ⟨i, hi, rfl⟩ := (F44.Bridge.mem_lev_zero χ _).mp hl
      have h1 := (col_last (χ := sw χ) hirr i).2 (by change (!χ.colour i) = true; rw [hi]; rfl)
      have h2 : last (sw χ) i = -simpleRoot i := by
        unfold last; rw [ite_eq_left (by change (!χ.colour i) = true; rw [hi]; rfl)]
      rw [h2, hor] at h1
      rw [h1, hn]
    · rw [hn] at hl
      obtain ⟨i, hi, rfl⟩ := (F44.Bridge.mem_lev_one χ _).mp hl
      have h1 := (col_last (χ := sw χ) hirr i).1 (by change (!χ.colour i) = false; rw [hi]; rfl)
      have h2 : last (sw χ) i = simpleRoot i := by
        unfold last; rw [ite_eq_right (by change ¬ (!χ.colour i) = true; rw [hi]; simp)]
      rw [h2, hor] at h1
      rw [h1, hn]
    · obtain ⟨b, hb, rfl⟩ := (F44.Bridge.rphi_bijOn cs χ).surjOn ha
      have hT : ¬ SUP1.Terminal χ b := by
        intro hT
        obtain ⟨k, rfl⟩ := T_last hT
        rw [R_T hT, ← first_last] at hn
        have := col_first (χ := χ) k
        omega
      have h1 := col_R hirr hb hT
      have h2 := ih n (by omega) b hb (by omega)
      have hT' : ¬ SUP1.Terminal (sw χ) (Rphi χ b) := by
        intro hT'
        obtain ⟨k, hk⟩ := T_last hT'
        have h3 : last (sw χ) k = if χ.colour k = false then -simpleRoot k else simpleRoot k := by
          unfold last
          rw [show (sw χ).colour k = !χ.colour k from rfl]
          cases χ.colour k <;> simp
        have := col_first (χ := χ) k
        rw [← h3, ← hk] at this
        omega
      have h4 : Rphi (sw χ) (Rphi χ b) = b := by
        rw [R_N hT', R_N hT, sw_prod, sw_prod, ← mul_ap]
        have : χ.prod (!true) * χ.prod (!false) * (χ.prod true * χ.prod false) = 1 := by
          have e1 := F44.Bridge.prod_mul_self cs χ true
          have e2 := F44.Bridge.prod_mul_self cs χ false
          change χ.prod false * χ.prod true * (χ.prod true * χ.prod false) = 1
          rw [mul_assoc, ← mul_assoc (χ.prod true), e1, one_mul, e2]
        rw [this, F16.Glue.geometricRepresentation_one_apply]
      have h5 := col_R (χ := sw χ) hirr ha hT'
      rw [h4] at h5
      omega

/-- The reversed letter order. -/
noncomputable def rev (cs : CoxeterSystem M W) (ρ : V → ℕ) (a : V) : ℕ := (aPos cs).sup ρ - ρ a

theorem rev_lt {ρ : V → ℕ} {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) : rev cs ρ a < rev cs ρ b ↔ ρ b < ρ a := by
  have h1 := Finset.le_sup (f := ρ) ha
  have h2 := Finset.le_sup (f := ρ) hb
  unfold rev
  omega

theorem rev_order (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) : IsLetterOrder (sw χ) (rev cs ρ) := by
  constructor
  · intro a ha b hb he
    apply hρ.1 ha hb
    have h1 := Finset.le_sup (f := ρ) (Finset.mem_coe.mp ha)
    have h2 := Finset.le_sup (f := ρ) (Finset.mem_coe.mp hb)
    unfold rev at he
    omega
  · intro a ha b hb he
    rw [rev_lt ha hb]
    apply hρ.2 b hb a ha
    have h1 := col_swap (χ := χ) hirr _ a ha rfl
    have h2 := col_swap (χ := χ) hirr _ b hb rfl
    omega

theorem local_swap {ρ : V → ℕ} {A C : Finset V} (h : LocalLast χ ρ A C) : LocalFirst (sw χ) (rev cs ρ) A C := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [clusters_swap]; exact h1, h2, fun k hk hkA x hx hcl => ?_⟩
  rw [clusters_swap] at hcl
  rw [rev_lt hx (cluster_labels h1 hk)]
  exact h3 k hk hkA x hx hcl

/-- **The last cluster over a face**: every positive root orthogonal to `L_A` pairs nonpositively with its letters. -/
theorem local_nonpos (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : LocalLast χ ρ A C)
    {q : V} (hq : q ∈ positiveRoots cs) (hqA : ∀ a ∈ A, G q (l a) = 0) : ∀ c ∈ C, G q (l c) ≤ 0 := by
  intro c hc
  have h := local_nonneg hirr (rev_order hirr hρ) (local_swap hC) hq (fun a ha => by rw [lpt_swap, map_neg, hqA a ha, neg_zero]) c hc
  rw [lpt_swap, map_neg] at h
  linarith

/-! ### Exchanges as walls -/

theorem ex_of {C : Finset V} (hC : C ∈ clusters χ) {k x : V} (hk : k ∈ C) (hx : x ∉ C)
    (hcl : insert x (C.erase k) ∈ clusters χ) : ∃ r, Ex χ C (insert x (C.erase k)) k x r := by
  obtain ⟨D, j, r, h⟩ := exists_ex (χ := χ) hC hk
  have hxk : x ≠ k := fun e => hx (e ▸ hk)
  have hkD : k ∉ insert x (C.erase k) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hxk h.symm
    · exact Finset.notMem_erase k C h
  have hin : C ∩ insert x (C.erase k) = C.erase k := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact absurd h1 hx
      · exact h2
    · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inr ⟨h1, h2⟩⟩
  refine ⟨r, hC, hcl, ⟨fun e => hkD (e ▸ hk), ?_, h.root, ?_⟩, ?_, ?_, ?_⟩
  · have e : C ∩ insert x (C.erase k) = C.erase k := hin
    have h1 := Finset.card_erase_add_one hk
    convert h1 using 3
  · intro b hb
    have hb' : b ∈ C.erase k := by rw [← hin]; convert hb
    rw [comm]
    exact h.perp (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb')
  · ext c
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hck
      exact h2 (Or.inr ⟨hck, h1⟩)
    · rintro rfl
      exact ⟨hk, fun h => hkD (by simpa using h)⟩
  · ext c
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · rfl
      · exact absurd h1.2 h2
    · rintro rfl
      exact ⟨Or.inl rfl, hx⟩
  · intro hcomp
    have hface : insert x C ∈ gammaC χ := by
      have hCs := (F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1
      have hDs := (F16.CpfApi.mem_gammaC_iff χ _).mp (HXP6S3Aux.mem_clusters_iff.mp hcl).1
      have hxa := cluster_labels hcl (Finset.mem_insert_self _ _)
      have hka := cluster_labels hC hk
      have key : ∀ b ∈ C, Compat χ x b := by
        intro b hb
        by_cases hbk : b = k
        · rw [hbk]; exact (compat_symm hka hxa).mp hcomp
        · exact hDs.2 x (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbk, hb⟩))
            fun e => hx (e ▸ hb)
      refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hxa
        · exact cluster_labels hC hb
      · intro b hb c hc hbc
        rcases Finset.mem_insert.mp hb with rfl | hb <;> rcases Finset.mem_insert.mp hc with rfl | hc
        · exact absurd rfl hbc
        · exact key c hc
        · exact (compat_symm hxa (cluster_labels hC (by assumption))).mp (key b (by assumption))
        · exact hCs.2 b hb c hc hbc
    have h1 := (F60.gamma_pure cs χ _ hface).1
    rw [Finset.card_insert_of_notMem hx, HXP6S3Aux.card_of_mem_clusters hC] at h1
    omega

/-- The free dual roots of a locally first cluster: positive, and positive on their letter. -/
theorem first_dual (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : LocalFirst χ ρ A C)
    {a : V} (ha : a ∈ C) (haA : a ∉ A) : ∃ r ∈ positiveRoots cs, 0 < G r (l a) ∧ ∀ c ∈ C, c ≠ a → G r (l c) = 0 := by
  obtain ⟨D, j, r, h⟩ := exists_ex (χ := χ) hC.1 ha
  refine ⟨r, h.root, ?_, fun c hc hca => h.perp hc hca⟩
  rw [h.pos_iff hirr hρ]
  have h1 := hC.2.2 a ha haA j h.lab.2 (by have := h.hD; rwa [h.eqD] at this)
  exact lt_of_le_of_ne (not_lt.mp h1) fun e => h.ne (hρ.1 h.lab.1 h.lab.2 e)

/-- The free dual roots of a locally last cluster: positive roots that are negative on their letter. -/
theorem last_dual (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : LocalLast χ ρ A C)
    {a : V} (ha : a ∈ C) (haA : a ∉ A) : ∃ r ∈ positiveRoots cs, G r (l a) < 0 ∧ ∀ c ∈ C, c ≠ a → G r (l c) = 0 := by
  obtain ⟨D, j, r, h⟩ := exists_ex (χ := χ) hC.1 ha
  refine ⟨r, h.root, ?_, fun c hc hca => h.perp hc hca⟩
  rw [h.neg_iff hirr hρ]
  have h1 := hC.2.2 a ha haA j h.lab.2 (by have := h.hD; rwa [h.eqD] at this)
  exact lt_of_le_of_ne (not_lt.mp h1) fun e => h.ne (hρ.1 h.lab.1 h.lab.2 e.symm)

/-- The expansion of a residual vector in the free dual roots. -/
theorem dual_expand (hirr : IsIrreducible M) {A C : Finset V} (hC : C ∈ clusters χ) {r : V → V}
    (hr : ∀ a ∈ C, a ∉ A → G (r a) (l a) ≠ 0 ∧ ∀ c ∈ C, c ≠ a → G (r a) (l c) = 0) {q : V} (hq : ∀ a ∈ A, G q (l a) = 0) :
    q = ∑ a ∈ C \ A, (G q (l a) / G (r a) (l a)) • r a := by
  have h : G q = G (∑ a ∈ C \ A, (G q (l a) / G (r a) (l a)) • r a) := by
    apply cluster_ext (χ := χ) hirr hC
    intro c hc
    rw [map_sum, LinearMap.sum_apply]
    by_cases hcA : c ∈ A
    · rw [hq c hcA]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
      rw [map_smul, LinearMap.smul_apply, (hr a h1 h2).2 c hc (fun e => h2 (e ▸ hcA)), smul_zero]
    · rw [Finset.sum_eq_single c]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hr c hc hcA).1]
      · intro a ha hac
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
        rw [map_smul, LinearMap.smul_apply, (hr a h1 h2).2 c hc hac.symm, smul_zero]
      · intro hn; exact absurd (Finset.mem_sdiff.mpr ⟨hc, hcA⟩) hn
  rw [← sub_eq_zero]
  apply self_zero cs
  have h1 : G (q - ∑ a ∈ C \ A, (G q (l a) / G (r a) (l a)) • r a) = 0 := by rw [map_sub, sub_eq_zero]; exact h
  rw [h1]; rfl

/-! ### Locally first = first -/

/-- Two clusters whose cones share a point that is interior to the first cone are equal. -/
theorem sep (hirr : IsIrreducible M) {C C' : Finset V} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) {x y : V → ℝ}
    (hx : ∀ b ∈ C, 0 < x b) (hy : ∀ b ∈ C', 0 ≤ y b) (h : ∑ b ∈ C, x b • l b = ∑ b ∈ C', y b • l b) : C = C' := by
  obtain ⟨p, s, hs⟩ := support_at_clusters (cs := cs) hirr χ
  have e1 : ∀ D ∈ clusters χ, ∀ E : Finset V, E ∈ clusters χ → ∀ z : V → ℝ, (∀ b ∈ E, 0 ≤ z b) →
      G (p D) (∑ b ∈ E, z b • l b) ≤ G (p E) (∑ b ∈ E, z b • l b) := by
    intro D hD E hE z hz
    rw [map_sum, map_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hz b hb)
    have hb' := cluster_labels hE hb
    rw [(hs E hE b hb').1 hb]
    by_cases hbD : b ∈ D
    · exact ((hs D hD b hb').1 hbD).le
    · exact ((hs D hD b hb').2 hbD).le
  have h1 := e1 C hC C' hC' y hy
  rw [← h] at h1
  have hsub : C ⊆ C' := by
    intro b hb
    by_contra hbC
    have h2 : G (p C') (∑ b ∈ C, x b • l b) < G (p C) (∑ b ∈ C, x b • l b) := by
      rw [map_sum, map_sum]
      apply Finset.sum_lt_sum
      · intro c hc
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hx c hc).le
        have hc' := cluster_labels hC hc
        rw [(hs C hC c hc').1 hc]
        by_cases hcD : c ∈ C'
        · exact ((hs C' hC' c hc').1 hcD).le
        · exact ((hs C' hC' c hc').2 hcD).le
      · refine ⟨b, hb, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hb' := cluster_labels hC hb
        rw [(hs C hC b hb').1 hb]
        exact mul_lt_mul_of_pos_left ((hs C' hC' b hb').2 hbC) (hx b hb)
    exact absurd h1 (not_le.mpr h2)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hC'])

/-- There is only one locally first cluster over a face. -/
theorem local_unique (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C C' : Finset V} (hC : LocalFirst χ ρ A C)
    (hC' : LocalFirst χ ρ A C') : C = C' := by
  set y : V := ∑ b ∈ C \ A, l b with hy
  have hspan : y ∈ Submodule.span ℝ (Set.range (fun b : C' => l b)) := by
    rw [HXP6JUAux.span_lpt_of_cluster (χ := χ) hirr hC'.1]; trivial
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  set g : V → ℝ := fun b => if h : b ∈ C' then f ⟨b, h⟩ else 0 with hg
  have hgf : ∑ b ∈ C', g b • l b = y := by
    rw [← hf, ← Finset.sum_coe_sort C']
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hg, b.2, dite_true, Subtype.coe_eta]
  set N : ℝ := 1 + ∑ a ∈ A, |g a| with hN
  have hN0 : 0 < N := by
    have := Finset.sum_nonneg fun a (_ : a ∈ A) => abs_nonneg (g a)
    linarith
  have hgN : ∀ a ∈ A, 0 ≤ g a + N := by
    intro a ha
    have h1 := Finset.single_le_sum (f := fun a => |g a|) (fun a _ => abs_nonneg _) ha
    have h2 := neg_abs_le (g a)
    linarith
  have hpos : ∀ c ∈ C', c ∉ A → 0 ≤ g c := by
    intro c hc hcA
    obtain ⟨r, hr, hr1, hr2⟩ := first_dual hirr hρ hC' hc hcA
    have h1 : G r y = g c * G r (l c) := by
      rw [← hgf, map_sum, Finset.sum_eq_single c]
      · rw [map_smul, smul_eq_mul]
      · intro d hd hdc; rw [map_smul, hr2 d hd hdc, smul_zero]
      · intro hn; exact absurd hc hn
    have h2 : 0 ≤ G r y := by
      rw [hy, map_sum]
      refine Finset.sum_nonneg fun b hb => ?_
      exact local_nonneg hirr hρ hC hr (fun a ha => hr2 a (hC'.2.1 ha) fun e => hcA (e ▸ ha)) b (Finset.mem_sdiff.mp hb).1
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 hr1
  refine sep hirr hC.1 hC'.1 (x := fun b => if b ∈ A then N else 1) (y := fun b => g b + if b ∈ A then N else 0) ?_ ?_ ?_
  · intro b _
    split_ifs
    · exact hN0
    · exact one_pos
  · intro b hb
    split_ifs with h
    · exact hgN b h
    · rw [add_zero]; exact hpos b hb h
  · have h1 : ∑ b ∈ C, (if b ∈ A then N else 1) • l b = N • ∑ b ∈ A, l b + y := by
      rw [← Finset.sum_sdiff hC.2.1, hy, add_comm, Finset.smul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb]
      · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_sdiff.mp hb).2, one_smul]
    have h2 : ∑ b ∈ C', (g b + if b ∈ A then N else 0) • l b = N • ∑ b ∈ A, l b + y := by
      simp only [add_smul]
      rw [Finset.sum_add_distrib, hgf, ← Finset.sum_sdiff hC'.2.1, Finset.smul_sum, add_comm]
      congr 1
      rw [Finset.sum_eq_zero, zero_add]
      · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb]
      · intro b hb; rw [ite_eq_right (Finset.mem_sdiff.mp hb).2, zero_smul]
    rw [h1, h2]

theorem local_unique_last (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C C' : Finset V} (hC : LocalLast χ ρ A C)
    (hC' : LocalLast χ ρ A C') : C = C' :=
  local_unique hirr (rev_order hirr hρ) (local_swap hC) (local_swap hC')

theorem face_of_sub {A C : Finset V} (hC : C ∈ clusters χ) (h : A ⊆ C) : A ∈ gammaC χ := by
  have hCs := (F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1
  exact (F16.CpfApi.mem_gammaC_iff χ A).mpr ⟨h.trans hCs.1, fun a ha b hb => hCs.2 a (h ha) b (h hb)⟩

/-- a locally first cluster over `A` is the first cluster over `A`. -/
theorem first_iff_local (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} :
    IsFirstOver χ ρ A C ↔ LocalFirst χ ρ A C := by
  refine ⟨local_of_first hρ, fun h => ?_⟩
  obtain ⟨C0, h0⟩ := exists_first hρ (face_of_sub h.1 h.2.1)
  rw [local_unique hirr hρ h (local_of_first hρ h0)]; exact h0

/-- The same for the last cluster. -/
theorem last_iff_local (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} :
    IsLastOver χ ρ A C ↔ LocalLast χ ρ A C := by
  refine ⟨local_of_last hρ, fun h => ?_⟩
  obtain ⟨C0, h0⟩ := exists_last hρ (face_of_sub h.1 h.2.1)
  rw [local_unique_last hirr hρ h (local_of_last hρ h0)]; exact h0

end D2P

namespace D2P

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux D2INT
open private column_data terminal_iff compat_of_near cluster_labels from Library.Steps.P6dom
open private identity_partner_self from Library.Steps.P6lkgen

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γ" => P1L61.gam χ
local notation "l" => P6V.lpt χ

/-- The moved space of `w`. -/
noncomputable def Mov {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    Submodule ℝ (B →₀ ℝ) :=
  LinearMap.range (LinearMap.id - F16.CoxeterSystem.geometricRepresentation cs w)

/-- The cone of the positive roots in the moved space of `w`. -/
noncomputable def ConeMov {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    Submodule NNReal (B →₀ ℝ) :=
  Submodule.span NNReal {q | q ∈ positiveRoots cs ∧ q ∈ Mov cs w}

/-- A vector orthogonal to the fixed space lies in the moved space. -/
theorem mem_mov {w : W} {x : V} (h : ∀ v, σ w v = v → G x v = 0) : x ∈ Mov cs w := by
  have h0 : LinearMap.ker (LinearMap.id - σ w) ⊓ Mov cs w = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h1, y, hy⟩
    have h1' : σ w v = v := (sub_eq_zero.mp h1).symm
    have h2 := iso cs w v y
    rw [h1'] at h2
    have hy' : y - σ w y = v := hy
    refine (Submodule.mem_bot ℝ).mpr (self_zero cs ?_)
    conv_lhs => arg 2; rw [← hy']
    rw [map_sub, h2, sub_self]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (LinearMap.id - σ w)) (Mov cs w)
  rw [h0, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.id - σ w)
  have htop : LinearMap.ker (LinearMap.id - σ w) ⊔ Mov cs w = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h1, ← h2, add_comm]; rfl
  obtain ⟨f, hf, m, ⟨y, hy⟩, he⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ _)
  have hf' : σ w f = f := (sub_eq_zero.mp hf).symm
  have hy' : y - σ w y = m := hy
  have h3 := h f hf'
  have h4 := iso cs w f y
  rw [hf'] at h4
  have h5 : f = 0 := by
    apply self_zero cs
    rw [← he, map_add, LinearMap.add_apply, comm m f, ← hy', map_sub, h4, sub_self, add_zero] at h3
    exact h3
  rw [← he, h5, zero_add]
  exact ⟨y, hy⟩

theorem mov_perp {w : W} {x : V} (h : x ∈ Mov cs w) {v : V} (hv : σ w v = v) : G x v = 0 := by
  obtain ⟨y, hy⟩ := h
  have hy' : y - σ w y = x := hy
  have h2 := iso cs w v y
  rw [hv] at h2
  rw [← hy', comm, map_sub, h2, sub_self]

/-- Fewer fixed vectors, more moved vectors. -/
theorem mov_mono {w w' : W} (h : ∀ v, σ w v = v → σ w' v = v) : Mov cs w' ≤ Mov cs w :=
  fun _ hx => mem_mov fun v hv => mov_perp hx (h v hv)

theorem cone_mono {w w' : W} (h : ∀ v, σ w v = v → σ w' v = v) : ConeMov cs w' ≤ ConeMov cs w :=
  Submodule.span_mono fun _ hq => ⟨hq.1, mov_mono h hq.2⟩

theorem cone_add {w : W} {x r : V} {t : ℝ} (hx : x ∈ ConeMov cs w) (hr : r ∈ positiveRoots cs) (hr' : r ∈ Mov cs w) (ht : 0 ≤ t) :
    x + t • r ∈ ConeMov cs w := by
  refine Submodule.add_mem _ hx ?_
  have h1 : t • r = (⟨t, ht⟩ : NNReal) • r := rfl
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hr, hr'⟩)

theorem htop' (hirr : IsIrreducible M) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r) : col χ a ≤ col χ j + χ.order := by
  by_contra hn
  have h1 := col_le_top (χ := χ) hirr h.lab.1
  have h2 : col χ j = 0 := by omega
  have h3 : col χ a = χ.order + 1 := by omega
  have hj := (column_data (χ := χ) hirr h.lab.2).2
  rw [h2] at hj
  obtain ⟨i, hi, hje⟩ := (F44.Bridge.mem_lev_zero χ _).mp hj
  have hT : SUP1.Terminal χ a := (terminal_iff hirr h.lab.1).mpr (by omega)
  obtain ⟨k, hka⟩ := T_last hT
  have hk : χ.colour k = true := by
    cases hc : χ.colour k
    · have := (col_last (χ := χ) hirr k).1 hc
      rw [← hka] at this; omega
    · rfl
  have ha' : a = -simpleRoot k := by rw [hka]; unfold last; rw [ite_eq_left hk]
  apply (h.symm hirr).bad
  rw [hje, F49.C1Api.compat_neg_simple cs χ i a h.lab.1, ha']
  have hki : k ≠ i := fun e => by rw [e, hi] at hk; exact absurd hk (by simp)
  simp [simpleRoot, hki]

/-- **Fold, inside the interval of the exchange**: the pairing is nonpositive (`j < a`). -/
theorem fold_sign (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r)
    (hja : ρ j < ρ a) {F : Finset V} (hF : F ∈ clusters χ) {T T' : W} (hT : Partner χ C F T) (hT' : Partner χ D F T')
    (hr : ∀ v, σ T' v = σ T v - (2 * G r (σ T v)) • r) {b : V} (hb : b ∈ F) (h1 : ρ j ≤ ρ b) (h2 : ρ b < ρ a) :
    G r (σ T (l b)) ≤ 0 := by
  have hb' := cluster_labels hF hb
  have haneg : G r (l a) < 0 := (h.neg_iff hirr hρ).mpr hja
  have hga : P6DOM.IsG χ D a (l a) := by
    intro c hc
    by_cases hcj : c = j
    · rw [hcj, beta_le hρ h.lab.2 h.lab.1 hja.le]
    · have h3 := identity_partner_self hirr h.hC c (h.new hc hcj) a h.a_mem.1
      rw [← h3]; simp
  have hgb : P6DOM.IsG χ D b (σ T' (l b)) := fun c hc => hT' c hc b hb
  have h3 := gram_up hirr hρ h.hD hb' h.lab.1 h2 (by
    have := htop' hirr h
    have := rho_col hρ h.lab.2 hb' h1
    omega) hgb hga
  rw [hr, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, comm _ (l a), hT a h.a_mem.1 b hb] at h3
  by_contra hn
  have := mul_neg_of_pos_of_neg (not_le.mp hn) haneg
  linarith

/-- In a fold the pairing is nonpositive on all columns. -/
theorem fold_nonpos (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r)
    (hja : ρ j < ρ a) {F : Finset V} (hF : F ∈ clusters χ) {T T' : W} (hT : Partner χ C F T) (hT' : Partner χ D F T')
    (hr : ∀ v, σ T' v = σ T v - (2 * G r (σ T v)) • r) {b : V} (hb : b ∈ F) : G r (σ T (l b)) ≤ 0 := by
  by_cases h1 : ρ b < ρ j
  · exact (fold_col hirr hρ h hF hT hT' hr hb (Or.inl ⟨h1.trans hja, h1⟩)).le
  · by_cases h2 : ρ b < ρ a
    · exact fold_sign hirr hρ h hja hF hT hT' hr hb (not_lt.mp h1) h2
    · exact (fold_col hirr hρ h hF hT hT' hr hb (Or.inr ⟨not_lt.mp h2, not_lt.mp h1⟩)).le

theorem split_T (T : W) (v : V) : σ T v = (v - Q cs χ T v) + σ γ (Q cs χ T v) := by
  have g1 := NQ cs χ T v
  rw [N_ap] at g1
  have g2 : σ T v = v - (Q cs χ T v - σ γ (Q cs χ T v)) := by rw [g1]; abel
  rw [g2]; abel

/-- In a fold `r` is orthogonal to `Fix T` (`T` belongs to the later cluster). -/
theorem fold_fix (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r)
    (hja : ρ j < ρ a) {F : Finset V} (hF : F ∈ clusters χ) {T T' : W} (hT : Partner χ C F T) (hT' : Partner χ D F T')
    (hr : ∀ v, σ T' v = σ T v - (2 * G r (σ T v)) • r) {v : V} (hv : σ T v = v) : G r v = 0 := by
  have hP : ∀ w, G r (w - Q cs χ T w) = 0 := by
    refine cluster_zero hirr hF (G r ∘ₗ (LinearMap.id - Q cs χ T)) (fun c hc => ?_)
    change G r (l c - Q cs χ T (l c)) = 0
    have e1 := split_col hirr hρ h.hC hF hT hc
    by_cases hca : ρ c < ρ a
    · exact sp_perp h (p := fun d => ρ d ≤ ρ c) (not_le.mpr hca) e1.1
    · have f2 := fold_col hirr hρ h hF hT hT' hr hc (Or.inr ⟨not_lt.mp hca, hja.le.trans (not_lt.mp hca)⟩)
      have f1 := sp_perp h (p := fun d => ¬ ρ d ≤ ρ c) (not_not.mpr (not_lt.mp hca)) e1.2
      rw [split_T (χ := χ), map_add, f1, add_zero] at f2
      exact f2
  have := hP v
  rwa [(Q_zero cs χ).mpr hv, sub_zero] at this

/-- In a fold `r` is orthogonal to `Fix (γ T'⁻¹)` (`T'` belongs to the earlier cluster). -/
theorem fold_fix' (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r)
    (hja : ρ j < ρ a) {F : Finset V} (hF : F ∈ clusters χ) {T T' : W} (hT : Partner χ C F T) (hT' : Partner χ D F T')
    (hr : ∀ v, σ T' v = σ T v - (2 * G r (σ T v)) • r) {y : V} (hy : σ T' y = σ γ y) : G r (σ γ y) = 0 := by
  have hQ : ∀ w, G r (σ γ (Q cs χ T' w)) = 0 := by
    refine cluster_zero hirr hF (G r ∘ₗ σ γ ∘ₗ Q cs χ T') (fun c hc => ?_)
    change G r (σ γ (Q cs χ T' (l c))) = 0
    have e1 := split_col hirr hρ h.hD hF hT' hc
    by_cases hca : ρ c < ρ j
    · have f1 := sp_perp' h (p := fun d => ρ d ≤ ρ c) (not_le.mpr hca) e1.1
      have f2 := fold_col hirr hρ h hF hT hT' hr hc (Or.inl ⟨hca.trans hja, hca⟩)
      have f3 : G r (σ T' (l c)) = 0 := by rw [hr, map_sub, map_smul, f2]; simp
      rw [split_T (χ := χ), map_add, f1, zero_add] at f3
      exact f3
    · exact sp_perp' h (p := fun d => ¬ ρ d ≤ ρ c) (not_not.mpr (not_lt.mp hca)) e1.2
  have h1 : Q cs χ T' y = y := by
    apply N_inj cs χ
    rw [NQ, N_ap, hy]
  have := hQ y
  rwa [h1] at this

/-- The dichotomy at one exchange. -/
theorem fold_or (hirr : IsIrreducible M) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r) {F : Finset V} (hF : F ∈ clusters χ) {T T' : W}
    (hT : Partner χ C F T) (hT' : Partner χ D F T') : T' = T ∨ ∀ v, σ T' v = σ T v - (2 * G r (σ T v)) • r := by
  rcases HXP6S3Aux.partners_across_wall hirr h.hC hF h.wall hT hT' with he | he
  · exact Or.inl he
  · right
    intro v
    rw [← refl_ap he, ← mul_ap, inv_mul_cancel_right]

theorem before_of_ex {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {C D : Finset V} {a j r : V} (h : Ex χ C D a j r) (hja : ρ j < ρ a) :
    Before ρ D C := by
  rw [h.eqD]
  exact before_exchange (hρ.1.mono (by
    intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu
    · exact h.lab.2
    · exact cluster_labels h.hC hu)) h.a_mem.1 h.j_mem.2 hja

/-! ### The two ends of the gallery -/

theorem first_local (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) : LocalFirst χ ρ ∅ (first χ) := by
  refine ⟨first_cluster hirr, Finset.empty_subset _, fun k hk _ x hx hcl hlt => ?_⟩
  have hxk : x ≠ k := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  apply exch_notin (first_cluster (χ := χ) hirr) hk hxk hcl
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  have h1 := rho_col hρ hx (first_mem i) hlt.le
  have h2 := col_first (χ := χ) i
  have h3 := (column_data (χ := χ) hirr hx).2
  have h4 : col χ x = 0 ∨ col χ x = 1 := by omega
  rcases h4 with h4 | h4
  · rw [h4] at h3
    obtain ⟨m, hm, rfl⟩ := (F44.Bridge.mem_lev_zero χ _).mp h3
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by rw [ite_eq_left hm]⟩
  · rw [h4] at h3
    obtain ⟨m, hm, rfl⟩ := (F44.Bridge.mem_lev_one χ _).mp h3
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by rw [ite_eq_right (by rw [hm]; simp)]⟩

theorem col_last_ge (hirr : IsIrreducible M) (k : B) : χ.order ≤ col χ (last χ k) :=
  (terminal_iff hirr (last_mem k)).mp (last_T k)

theorem last_cluster (hirr : IsIrreducible M) : Finset.univ.image (last χ) ∈ clusters χ := by
  apply cluster_of
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact last_mem i
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    have h1 := col_last_ge (χ := χ) hirr i
    have h2 := col_last_ge (χ := χ) hirr k
    have h3 := col_le_top (χ := χ) hirr (last_mem (χ := χ) i)
    have h4 := col_le_top (χ := χ) hirr (last_mem (χ := χ) k)
    rcases le_total (col χ (last χ i)) (col χ (last χ k)) with h | h
    · exact compat_of_near hirr (last_mem i) (last_mem k) hne h (by omega)
    · exact (compat_symm (last_mem k) (last_mem i)).mp (compat_of_near hirr (last_mem k) (last_mem i) hne.symm h (by omega))
  · rw [Finset.card_image_of_injective _ last_inj, Finset.card_univ]

theorem last_local (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) : LocalLast χ ρ ∅ (Finset.univ.image (last χ)) := by
  refine ⟨last_cluster hirr, Finset.empty_subset _, fun k hk _ x hx hcl hlt => ?_⟩
  have hxk : x ≠ k := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  apply exch_notin (last_cluster (χ := χ) hirr) hk hxk hcl
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  have h1 := rho_col hρ (last_mem i) hx hlt.le
  obtain ⟨m, rfl⟩ := T_last ((terminal_iff hirr hx).mpr ((col_last_ge hirr i).trans h1))
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- `(1 - T) l_b` lies in the cone of the positive roots of the moved space of `T`. -/
theorem cone_lower (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {F : Finset V} (hF : F ∈ clusters χ) :
    ∀ C ∈ clusters χ, ∀ T : W, Partner χ C F T → ∀ b ∈ F, l b - σ T (l b) ∈ ConeMov cs T := by
  by_contra hcon
  have hne : ((clusters χ).filter fun C => ¬ ∀ T : W, Partner χ C F T → ∀ b ∈ F, l b - σ T (l b) ∈ ConeMov cs T).Nonempty := by
    push Not at hcon
    obtain ⟨C, hC, T, hT, b, hb, hn⟩ := hcon
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, fun h => hn (h T hT b hb)⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ (fun C => (C.image ρ).sort (· ≤ ·)) hne
  obtain ⟨hCc, hbad⟩ := Finset.mem_filter.mp hC
  apply hbad
  intro T hT b hb
  by_cases hloc : LocalFirst χ ρ ∅ C
  · have e := local_unique hirr hρ hloc (first_local hirr hρ)
    have h1 : σ T (l b) = l b := by
      apply HXP6JUAux.eq_of_cluster_pairings hirr hCc
      intro c hc
      rw [hT c hc b hb, beta, ite_eq_right, comm]
      rw [e] at hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      have := col_first (χ := χ) i
      omega
    rw [h1, sub_self]
    exact Submodule.zero_mem _
  · have : ∃ k ∈ C, ∃ x ∈ aPos cs, insert x (C.erase k) ∈ clusters χ ∧ ρ x < ρ k := by
      by_contra hn
      push Not at hn
      exact hloc ⟨hCc, Finset.empty_subset _, fun k hk _ x hx hcl => not_lt.mpr (hn k hk x hx hcl)⟩
    obtain ⟨k, hk, x, hx, hcl, hlt⟩ := this
    obtain ⟨r, h⟩ := ex_of hCc hk (exch_notin hCc hk (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hcl) hcl
    obtain ⟨T', hT'⟩ := HXP6S3Aux.partner_exists hirr h.hD hF
    have hgood : l b - σ T' (l b) ∈ ConeMov cs T' := by
      by_contra hn
      have h2 := hmin _ (Finset.mem_filter.mpr ⟨h.hD, fun h' => hn (h' T' hT' b hb)⟩)
      exact absurd (List.lex_lt.1 (before_of_ex hρ h hlt)) (not_lt.mpr h2)
    rcases fold_or hirr h hF hT hT' with he | hr
    · rwa [he] at hgood
    · have h2 := fold_nonpos hirr hρ h hlt hF hT hT' hr hb
      have h3 : ∀ v, σ T v = v → G r v = 0 := fun v hv => fold_fix hirr hρ h hlt hF hT hT' hr hv
      have h4 : ∀ v, σ T v = v → σ T' v = v := fun v hv => by rw [hr, hv, h3 v hv]; simp
      have h5 : l b - σ T (l b) = (l b - σ T' (l b)) + (-(2 * G r (σ T (l b)))) • r := by
        rw [hr, neg_smul]; abel
      rw [h5]
      exact cone_add (cone_mono h4 hgood) h.root (mem_mov h3) (by linarith)

/-- outside the last two columns, `(T - γ) l_b` lies in the cone of the positive roots of the moved
space of `γ T⁻¹`. -/
theorem cone_upper (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {F : Finset V} (hF : F ∈ clusters χ) :
    ∀ C ∈ clusters χ, ∀ T : W, Partner χ C F T → ∀ b ∈ F, col χ b < χ.order →
      σ T (l b) - σ γ (l b) ∈ ConeMov cs (P1L61.gam χ * T⁻¹) := by
  by_contra hcon
  have hne : ((clusters χ).filter fun C => ¬ ∀ T : W, Partner χ C F T → ∀ b ∈ F, col χ b < χ.order →
      σ T (l b) - σ γ (l b) ∈ ConeMov cs (P1L61.gam χ * T⁻¹)).Nonempty := by
    push Not at hcon
    obtain ⟨C, hC, T, hT, b, hb, hbc, hn⟩ := hcon
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, fun h => hn (h T hT b hb hbc)⟩⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image _ (fun C => (C.image ρ).sort (· ≤ ·)) hne
  obtain ⟨hDc, hbad⟩ := Finset.mem_filter.mp hD
  apply hbad
  intro T' hT' b hb hbc
  by_cases hloc : LocalLast χ ρ ∅ D
  · have e := local_unique_last hirr hρ hloc (last_local hirr hρ)
    have h1 : σ T' (l b) = σ γ (l b) := by
      apply HXP6JUAux.eq_of_cluster_pairings hirr hDc
      intro c hc
      have hc' := cluster_labels hDc hc
      rw [e] at hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      have h2 := col_last_ge (χ := χ) hirr i
      have hb' := cluster_labels hF hb
      rw [hT' _ (by rw [e]; exact hc) b hb, beta_gt hirr hρ hc' hb' (hρ.2 b hb' _ hc' (by omega))]
    rw [h1, sub_self]
    exact Submodule.zero_mem _
  · have : ∃ k ∈ D, ∃ x ∈ aPos cs, insert x (D.erase k) ∈ clusters χ ∧ ρ k < ρ x := by
      by_contra hn
      push Not at hn
      exact hloc ⟨hDc, Finset.empty_subset _, fun k hk _ x hx hcl => not_lt.mpr (hn k hk x hx hcl)⟩
    obtain ⟨k, hk, x, hx, hcl, hlt⟩ := this
    obtain ⟨r, h0⟩ := ex_of hDc hk (exch_notin hDc hk (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hcl) hcl
    have h := h0.symm hirr
    obtain ⟨T, hT⟩ := HXP6S3Aux.partner_exists hirr h.hC hF
    have hgood : σ T (l b) - σ γ (l b) ∈ ConeMov cs (P1L61.gam χ * T⁻¹) := by
      by_contra hn
      have h2 := hmax _ (Finset.mem_filter.mpr ⟨h.hC, fun h' => hn (h' T hT b hb hbc)⟩)
      exact absurd (List.lex_lt.1 (before_of_ex hρ h hlt)) (not_lt.mpr h2)
    rcases fold_or hirr h hF hT hT' with he | hr
    · rwa [← he] at hgood
    · have h2 := fold_nonpos hirr hρ h hlt hF hT hT' hr hb
      have hfix : ∀ v, σ (P1L61.gam χ * T'⁻¹) v = v → σ T' (σ T'⁻¹ v) = σ γ (σ T'⁻¹ v) ∧ σ γ (σ T'⁻¹ v) = v := by
        intro v hv
        rw [mul_ap] at hv
        exact ⟨by rw [ap_inv, hv], hv⟩
      have h3 : ∀ v, σ (P1L61.gam χ * T'⁻¹) v = v → G r v = 0 := by
        intro v hv
        obtain ⟨h4, h5⟩ := hfix v hv
        have := fold_fix' hirr hρ h hlt hF hT hT' hr h4
        rwa [h5] at this
      have h4 : ∀ v, σ (P1L61.gam χ * T'⁻¹) v = v → σ (P1L61.gam χ * T⁻¹) v = v := by
        intro v hv
        have h5 := h3 v hv
        have h6 := hr (σ T'⁻¹ v)
        rw [ap_inv] at h6
        have h7 := congrArg (G r) h6
        rw [h5, map_sub, map_smul, smul_eq_mul, root_unit h.root.1] at h7
        have h8 : G r (σ T (σ T'⁻¹ v)) = 0 := by linarith
        rw [h8, mul_zero, zero_smul, sub_zero] at h6
        have h9 : σ T⁻¹ v = σ T'⁻¹ v := by
          conv_lhs => rw [h6]
          rw [inv_ap]
        rw [mul_ap, h9, (hfix v hv).2]
      have h5 : σ T' (l b) - σ γ (l b) = (σ T (l b) - σ γ (l b)) + (-(2 * G r (σ T (l b)))) • r := by
        rw [hr, neg_smul]; abel
      rw [h5]
      exact cone_add (cone_mono h4 hgood) h.root (mem_mov h3) (by linarith)

end D2P

namespace D2FIRST

open F1 F16 P6V Classical P6SEC3 D2INT D2P

/-- The free dual roots of `C` over `A`, with the sign `e` (`1`: first cluster, `-1`: last cluster), are the positive simple roots of
the parabolic that fixes `L_A`: `r a` is a positive root, `e * (r a, l_a) > 0`, `r a` is orthogonal to the other vectors of `C`; the
`r a` are independent; each positive root orthogonal to `L_A` is a combination of them with coefficients `≥ 0`. -/
def DualSimple {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (e : ℝ) (A C : Finset (B →₀ ℝ)) : Prop :=
  ∃ r : (B →₀ ℝ) → (B →₀ ℝ),
    (∀ a ∈ C \ A, r a ∈ positiveRoots cs ∧ 0 < e * F16.CoxeterMatrix.geometricForm M (r a) (lpt χ a) ∧
      ∀ c ∈ C, c ≠ a → F16.CoxeterMatrix.geometricForm M (r a) (lpt χ c) = 0) ∧
    LinearIndependent ℝ (fun a : ↥(C \ A) => r a) ∧
    ∀ q ∈ positiveRoots cs, (∀ a ∈ A, F16.CoxeterMatrix.geometricForm M q (lpt χ a) = 0) →
      ∃ m : (B →₀ ℝ) → ℝ, (∀ a ∈ C \ A, 0 ≤ m a) ∧ q = ∑ a ∈ C \ A, m a • r a

def UNIT_D2FIRST : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs,
      (∀ ρ : (B →₀ ℝ) → ℕ, IsLetterOrder χ ρ →
        (∀ A ∈ gammaC χ, (∃! C, IsFirstOver χ ρ A C) ∧ ∃! C, IsLastOver χ ρ A C) ∧
        (∀ A C, (IsFirstOver χ ρ A C ↔ LocalFirst χ ρ A C) ∧ (IsLastOver χ ρ A C ↔ LocalLast χ ρ A C)) ∧
        ∀ A C, (IsFirstOver χ ρ A C → DualSimple χ 1 A C) ∧ (IsLastOver χ ρ A C → DualSimple χ (-1) A C)) ∧
      ∀ C ∈ clusters χ, ∀ F ∈ clusters χ, ∀ T : W, Partner χ C F T → ∀ b ∈ F,
        (lpt χ b - CoxeterSystem.geometricRepresentation cs T (lpt χ b) ∈ ConeMov cs T) ∧
        (col χ b < χ.order → CoxeterSystem.geometricRepresentation cs T (lpt χ b) -
          CoxeterSystem.geometricRepresentation cs (P1L61.gam χ) (lpt χ b) ∈ ConeMov cs (P1L61.gam χ * T⁻¹))

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem dual_simple (hirr : IsIrreducible M) {e : ℝ} (he : e = 1 ∨ e = -1) {A C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    (h1 : ∀ a ∈ C, a ∉ A → ∃ r ∈ positiveRoots cs, 0 < e * F16.CoxeterMatrix.geometricForm M r (lpt χ a) ∧
      ∀ c ∈ C, c ≠ a → F16.CoxeterMatrix.geometricForm M r (lpt χ c) = 0)
    (h2 : ∀ q ∈ positiveRoots cs, (∀ a ∈ A, F16.CoxeterMatrix.geometricForm M q (lpt χ a) = 0) →
      ∀ c ∈ C, 0 ≤ e * F16.CoxeterMatrix.geometricForm M q (lpt χ c)) : DualSimple χ e A C := by
  choose! r hr using h1
  have hne : ∀ a ∈ C, a ∉ A → F16.CoxeterMatrix.geometricForm M (r a) (lpt χ a) ≠ 0 := by
    intro a ha haA h
    have := (hr a ha haA).2.1
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨r, fun a ha => hr a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg c
    obtain ⟨hc, hcA⟩ := Finset.mem_sdiff.mp c.2
    have h3 := congrArg (fun v => F16.CoxeterMatrix.geometricForm M v (lpt χ c)) hg
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply] at h3
    rw [Finset.sum_eq_single c] at h3
    · exact (smul_eq_zero.mp h3).resolve_right (hne c hc hcA)
    · intro d _ hd
      obtain ⟨hdC, hdA⟩ := Finset.mem_sdiff.mp d.2
      rw [(hr d hdC hdA).2.2 c hc (fun h => hd (Subtype.ext h.symm)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q hq hqA
    refine ⟨_, ?_, dual_expand hirr hC (r := r) (fun a ha haA => ⟨hne a ha haA, (hr a ha haA).2.2⟩) hqA⟩
    intro a ha
    obtain ⟨haC, haA⟩ := Finset.mem_sdiff.mp ha
    have h3 := h2 q hq hqA a haC
    have h4 := (hr a haC haA).2.1
    rcases he with rfl | rfl
    · rw [one_mul] at h3 h4
      exact div_nonneg h3 h4.le
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)

theorem exists_letterOrder (χ : Bicolouring cs) : ∃ ρ : (B →₀ ℝ) → ℕ, IsLetterOrder χ ρ := by
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (aPos cs ≃ Fin N) := ⟨_, ⟨(aPos cs).equivFin⟩⟩
  refine ⟨fun a => if h : a ∈ aPos cs then col χ a * N + (e ⟨a, h⟩ : ℕ) else 0, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ aPos cs := ha
    have hb' : b ∈ aPos cs := hb
    simp only [ha', hb', dite_eq_left] at hab
    have h1 := (e ⟨a, ha'⟩).isLt
    have h2 := (e ⟨b, hb'⟩).isLt
    have h3 : ((e ⟨a, ha'⟩ : Fin N) : ℕ) = (e ⟨b, hb'⟩ : ℕ) := by
      have := congrArg (· % N) hab
      simpa [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    exact congrArg Subtype.val (e.injective (Fin.ext h3))
  · intro a ha b hb hab
    simp only [ha, hb, dite_eq_left]
    have h1 := (e ⟨a, ha⟩).isLt
    calc col χ a * N + (e ⟨a, ha⟩ : ℕ) < col χ a * N + N := by omega
      _ = (col χ a + 1) * N := by ring
      _ ≤ col χ b * N := Nat.mul_le_mul_right _ hab
      _ ≤ _ := Nat.le_add_right _ _

/-- the sign of the first cluster is false for the last cluster over each face that is not a
cluster (some positive root orthogonal to `L_A` pairs negatively with a letter). -/
theorem plant_last (hirr : IsIrreducible M) {ρ : (B →₀ ℝ) → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset (B →₀ ℝ)}
    (hC : IsLastOver χ ρ A C) (hA : A.card < Fintype.card B) :
    ¬ ∀ q ∈ positiveRoots cs, (∀ a ∈ A, F16.CoxeterMatrix.geometricForm M q (lpt χ a) = 0) →
      ∀ c ∈ C, 0 ≤ F16.CoxeterMatrix.geometricForm M q (lpt χ c) := by
  intro h
  obtain ⟨a, ha, haA⟩ : ∃ a ∈ C, a ∉ A := by
    by_contra hn
    push Not at hn
    have := Finset.card_le_card (show C ⊆ A from hn)
    rw [HXP6S3Aux.card_of_mem_clusters hC.1] at this
    omega
  obtain ⟨r, hr, h1, h2⟩ := last_dual hirr hρ (local_of_last hρ hC) ha haA
  exact absurd (h r hr (fun b hb => h2 b (hC.2.1 hb) fun e => haA (e ▸ hb)) a ha) (not_le.mpr h1)

end

theorem unitProof_D2FIRST : UNIT_D2FIRST := by
  intro B W _ M _ _ cs hirr χ
  refine ⟨fun ρ hρ => ⟨fun A hA => ⟨?_, ?_⟩, fun A C => ⟨first_iff_local hirr hρ, last_iff_local hirr hρ⟩, fun A C => ⟨fun hC => ?_, fun hC => ?_⟩⟩,
    fun C hC F hF T hT b hb => ?_⟩
  · obtain ⟨C, hC⟩ := exists_first hρ hA
    exact ⟨C, hC, fun D hD => local_unique hirr hρ (local_of_first hρ hD) (local_of_first hρ hC)⟩
  · obtain ⟨C, hC⟩ := exists_last hρ hA
    exact ⟨C, hC, fun D hD => local_unique_last hirr hρ (local_of_last hρ hD) (local_of_last hρ hC)⟩
  · have hl := local_of_first hρ hC
    refine dual_simple hirr (Or.inl rfl) hC.1 (fun a ha haA => ?_) (fun q hq hqA c hc => ?_)
    · obtain ⟨r, h1, h2, h3⟩ := first_dual hirr hρ hl ha haA
      exact ⟨r, h1, by rwa [one_mul], h3⟩
    · rw [one_mul]; exact local_nonneg hirr hρ hl hq hqA c hc
  · have hl := local_of_last hρ hC
    refine dual_simple hirr (Or.inr rfl) hC.1 (fun a ha haA => ?_) (fun q hq hqA c hc => ?_)
    · obtain ⟨r, h1, h2, h3⟩ := last_dual hirr hρ hl ha haA
      exact ⟨r, h1, by linarith, h3⟩
    · have := local_nonpos hirr hρ hl hq hqA c hc
      linarith
  · obtain ⟨ρ, hρ⟩ := exists_letterOrder χ
    exact ⟨cone_lower hirr hρ hF C hC T hT b hb, cone_upper hirr hρ hF C hC T hT b hb⟩

end D2FIRST
