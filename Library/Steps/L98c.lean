/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.L98b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L98N
open Finset L93Core

variable {B : Type} [Fintype B] [DecidableEq B]

/-- One root length, for a datum: the product is symmetric, it is at most one for different roots, and the form has no kernel. -/
structure Sim (Φ : Datum B) : Prop where
  symm : ∀ β ∈ Φ.R, ∀ γ ∈ Φ.R, val (Φ.cor β) γ = val (Φ.cor γ) β
  le1 : ∀ β ∈ Φ.R, ∀ γ ∈ Φ.R, γ ≠ β → val (Φ.cor β) γ ≤ 1
  pd : ∀ x : B → ℤ, ∑ i, x i * val (Φ.cor (Pi.single i 1)) x = 0 → x = 0

/-- The integral form. -/
def ip (Φ : Datum B) : (B → ℤ) →ₗ[ℤ] (B → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => ∑ i, x i * val (Φ.cor (Pi.single i 1)) y)
    (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun x y y' => by simp only [val_add, mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp only [val_smul, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)

theorem ip_def (Φ : Datum B) (x y : B → ℤ) : ip Φ x y = ∑ i, x i * val (Φ.cor (Pi.single i 1)) y := rfl

/-- The simple root. -/
abbrev e (i : B) : B → ℤ := Pi.single i 1

theorem sum_e (x : B → ℤ) : ∑ i, x i • e i = x := by
  funext j; simp [Finset.sum_apply, Pi.single_apply]

variable {Φ : Datum B}

theorem ip_e (i : B) (y : B → ℤ) : ip Φ (e i) y = val (Φ.cor (e i)) y := by
  rw [ip_def]; simp [Pi.single_apply]

theorem ip_left (x y : B → ℤ) : ip Φ x y = ∑ i, x i * ip Φ (e i) y := by
  rw [ip_def]; exact Finset.sum_congr rfl fun i _ => by rw [ip_e]

variable (S : Sim Φ)
include S

theorem ip_comm (x y : B → ℤ) : ip Φ x y = ip Φ y x := by
  have h : ∀ i j, ip Φ (e i) (e j) = ip Φ (e j) (e i) := fun i j => by
    rw [ip_e, ip_e]; exact S.symm _ (Φ.simple_mem i) _ (Φ.simple_mem j)
  have h1 : ∀ x y : B → ℤ, ip Φ x y = ∑ i, ∑ j, x i * (y j * ip Φ (e i) (e j)) := by
    intro x y
    rw [ip_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← sum_e y]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  rw [h1, h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h]; ring

theorem ip_root {β : B → ℤ} (hβ : β ∈ Φ.R) (y : B → ℤ) : ip Φ β y = val (Φ.cor β) y := by
  have h : ∀ i, ip Φ β (e i) = val (Φ.cor β) (e i) := by
    intro i
    rw [ip_comm S, ip_e]; exact S.symm _ (Φ.simple_mem i) _ hβ
  conv_lhs => rw [← sum_e y]
  rw [map_sum]
  unfold L93Core.val
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, h, val_single]

theorem ip_self {β : B → ℤ} (hβ : β ∈ Φ.R) : ip Φ β β = 2 := by rw [ip_root S hβ, Φ.cor_self β hβ]

theorem rf_eq {β : B → ℤ} (hβ : β ∈ Φ.R) (y : B → ℤ) : rf Φ β y = y - ip Φ β y • β := by rw [ip_root S hβ]; rfl

theorem ip_le {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (h : γ ≠ β) : ip Φ β γ ≤ 1 := by
  rw [ip_root S hβ]; exact S.le1 β hβ γ hγ h

theorem ip_ge {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (h : γ ≠ -β) : -1 ≤ ip Φ β γ := by
  have h1 := ip_le S hβ (neg_mem Φ hγ) (fun h2 => h (by rw [← h2, neg_neg]))
  rw [map_neg] at h1; omega

theorem ip_neg_self {β : B → ℤ} (hβ : β ∈ Φ.R) : ip Φ β (-β) = -2 := by rw [map_neg, ip_self S hβ]

theorem eq_of_two {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (h : ip Φ β γ = 2) : γ = β := by
  by_contra hc; have := ip_le S hβ hγ hc; omega

theorem eq_of_neg_two {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (h : ip Φ β γ = -2) : γ = -β := by
  by_contra hc; have := ip_ge S hβ hγ hc; omega

/-- The five values of a product. -/
theorem ip_cases {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) :
    ip Φ β γ = 0 ∨ ip Φ β γ = 1 ∨ ip Φ β γ = -1 ∨ (ip Φ β γ = 2 ∧ γ = β) ∨ (ip Φ β γ = -2 ∧ γ = -β) := by
  by_cases h1 : γ = β
  · rw [h1, ip_self S hβ]; simp
  by_cases h2 : γ = -β
  · rw [h2, ip_neg_self S hβ]; simp
  have := ip_le S hβ hγ h1; have := ip_ge S hβ hγ h2
  omega

omit S in
theorem rf_neg_self {β : B → ℤ} (hβ : β ∈ Φ.R) : rf Φ β β = -β := by
  unfold rf; rw [Φ.cor_self β hβ, two_smul]; abel

/-- A functional after a reflection. -/
theorem fun_rf {δ : B → ℤ} (hδ : δ ∈ Φ.R) (F : (B → ℤ) →ₗ[ℤ] ℤ) (γ : B → ℤ) : F (rf Φ δ γ) = F γ - ip Φ δ γ * F δ := by
  rw [rf_eq S hδ, map_sub, map_smul, smul_eq_mul]

theorem ip_rf {δ : B → ℤ} (hδ : δ ∈ Φ.R) (γ : B → ℤ) : ip Φ δ (rf Φ δ γ) = - ip Φ δ γ := by
  rw [fun_rf S hδ, ip_self S hδ]; ring

omit S in
/-- The sum over a stable set does not change under the reflection. -/
theorem sum_st {Q : Finset (B → ℤ)} {δ : B → ℤ} (hδ : δ ∈ Φ.R) (hQ : ∀ γ ∈ Q, rf Φ δ γ ∈ Q) (f : (B → ℤ) → ℤ) :
    ∑ γ ∈ Q, f (rf Φ δ γ) = ∑ γ ∈ Q, f γ :=
  Finset.sum_nbij' (rf Φ δ) (rf Φ δ) hQ hQ (fun γ _ => rf_rf Φ hδ γ) (fun γ _ => rf_rf Φ hδ γ) (fun _ _ => rfl)

/-- **A pairing.** -/
theorem pairing {Q : Finset (B → ℤ)} {δ : B → ℤ} (hδ : δ ∈ Φ.R) (hQ : ∀ γ ∈ Q, rf Φ δ γ ∈ Q) (F : (B → ℤ) →ₗ[ℤ] ℤ) :
    2 * ∑ γ ∈ Q, F γ * ip Φ δ γ = F δ * ∑ γ ∈ Q, ip Φ δ γ ^ 2 := by
  have h1 := sum_st hδ hQ (fun γ => F γ * ip Φ δ γ)
  have h2 : ∀ γ, F (rf Φ δ γ) * ip Φ δ (rf Φ δ γ) = -(F γ * ip Φ δ γ) + F δ * ip Φ δ γ ^ 2 := by
    intro γ; rw [fun_rf S hδ, ip_rf S hδ]; ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
  linarith

/-- **A sum that is zero**: a weight that the reflection keeps. -/
theorem flat_zero {Q : Finset (B → ℤ)} {δ : B → ℤ} (hδ : δ ∈ Φ.R) (hQ : ∀ γ ∈ Q, rf Φ δ γ ∈ Q) (f : (B → ℤ) → ℤ)
    (hf : ∀ γ ∈ Q, f (rf Φ δ γ) = f γ) : ∑ γ ∈ Q, f γ * ip Φ δ γ = 0 := by
  have h1 := sum_st hδ hQ (fun γ => f γ * ip Φ δ γ)
  have h2 : ∑ γ ∈ Q, f (rf Φ δ γ) * ip Φ δ (rf Φ δ γ) = - ∑ γ ∈ Q, f γ * ip Φ δ γ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun γ hγ => by rw [hf γ hγ, ip_rf S hδ]; ring
  have h3 : ∑ γ ∈ Q, f (rf Φ δ γ) * ip Φ δ (rf Φ δ γ) = ∑ γ ∈ Q, f γ * ip Φ δ γ := h1
  linarith

/-- The kernel of the form is zero. -/
theorem ip_nd {x : B → ℤ} (h : ∀ y, ip Φ y x = 0) : x = 0 := S.pd x (h x)

/-- **The energy from the marks**, for a set `Q` of roots that is stable under its simple reflections; `θ` is a dominant root of `Q`. -/
theorem energy {Q : Finset (B → ℤ)} (hQR : Q ⊆ Φ.R) (hneg : ∀ γ ∈ Q, -γ ∈ Q) {θ : B → ℤ} (hθ : θ ∈ Q) (h0 : ∀ i, 0 ≤ θ i)
    (hs : ∀ i, θ i ≠ 0 → e i ∈ Q ∧ ∀ γ ∈ Q, rf Φ (e i) γ ∈ Q) (hd : ∀ γ ∈ Q, (∀ i, 0 ≤ γ i) → 0 ≤ ip Φ θ γ) :
    ∑ γ ∈ Q, ip Φ θ γ ^ 2 = 4 * (1 + ∑ i, θ i) := by
  set Qp := Q.filter (fun β => ∀ i, 0 ≤ β i) with hQp
  have hθR := hQR hθ
  have hhalf : ∑ γ ∈ Q, ip Φ θ γ ^ 2 = 2 * ∑ γ ∈ Qp, ip Φ θ γ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun β => ∀ i, 0 ≤ β i), two_mul]
    congr 1
    refine Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun γ _ => by rw [map_neg]; ring)
    · intro γ hγ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      refine Finset.mem_filter.mpr ⟨hneg γ h1, fun i => ?_⟩
      have := ((Φ.sign γ (hQR h1)).resolve_left h2) i
      simp only [Pi.neg_apply]; linarith
    · intro γ hγ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      refine Finset.mem_filter.mpr ⟨hneg γ h1, fun h3 => pos_ne_neg Φ (hQR h1) h2 (fun i => ?_)⟩
      have := h3 i
      simp only [Pi.neg_apply] at this; linarith
  -- the sum of the positive roots has product two with each simple root of `Q`
  have hrho : ∀ i, θ i ≠ 0 → ∑ γ ∈ Qp, ip Φ (e i) γ = 2 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hs i hi
    have hiQ : e i ∈ Qp := Finset.mem_filter.mpr ⟨h1, fun j => by by_cases h : j = i <;> simp [h]⟩
    rw [← Finset.add_sum_erase _ _ hiQ, ip_self S (Φ.simple_mem i)]
    have h3 : ∀ γ ∈ Qp.erase (e i), rf Φ (e i) γ ∈ Qp.erase (e i) := by
      intro γ hγ
      obtain ⟨g1, g2⟩ := Finset.mem_erase.mp hγ
      obtain ⟨g3, g4⟩ := Finset.mem_filter.mp g2
      have g5 := rf_pos Φ i (β := γ) (Finset.mem_erase.mpr ⟨g1, Finset.mem_filter.mpr ⟨hQR g3, g4⟩⟩)
      obtain ⟨g6, g7⟩ := Finset.mem_erase.mp g5
      exact Finset.mem_erase.mpr ⟨g6, Finset.mem_filter.mpr ⟨h2 γ g3, (Finset.mem_filter.mp g7).2⟩⟩
    have h4 := flat_zero S (Φ.simple_mem i) h3 (fun _ => 1) (fun _ _ => rfl)
    simp only [one_mul] at h4
    rw [h4]; norm_num
  have h1 : ∑ γ ∈ Qp, ip Φ θ γ = 2 * ∑ i, θ i := by
    have : ∀ γ ∈ Qp, ip Φ θ γ = ∑ i, θ i * ip Φ (e i) γ := fun γ _ => ip_left θ γ
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    by_cases hi : θ i = 0
    · rw [hi]; ring
    · rw [hrho i hi]; ring
  have h2 : ∀ γ ∈ Qp, ip Φ θ γ ^ 2 = ip Φ θ γ + if γ = θ then 2 else 0 := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    by_cases hc : γ = θ
    · rw [hc, ip_self S hθR, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hc, add_zero]
      have k1 := ip_le S hθR (hQR g1) hc
      have k2 := hd γ g1 g2
      have : ip Φ θ γ = 0 ∨ ip Φ θ γ = 1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
  have hθp : θ ∈ Qp := Finset.mem_filter.mpr ⟨hθ, h0⟩
  rw [hhalf, Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1, Finset.sum_ite_eq', ite_eq_left hθp]
  ring

/-- **One value of the energy.** `Q` is a stable set, `θ` a root whose simple parts `e i`, `i ∈ supp θ`, are roots that keep `Q`, as `θ` does. -/
theorem same {Q : Finset (B → ℤ)} {θ : B → ℤ} (hθ : θ ∈ Φ.R) (hθQ : ∀ γ ∈ Q, rf Φ θ γ ∈ Q) (hs : ∀ i, θ i ≠ 0 → ∀ γ ∈ Q, rf Φ (e i) γ ∈ Q) :
    ∀ i, θ i ≠ 0 → ∑ γ ∈ Q, ip Φ (e i) γ ^ 2 = ∑ γ ∈ Q, ip Φ θ γ ^ 2 := by
  set w := ∑ γ ∈ Q, ip Φ θ γ ^ 2 with hw
  let z : B → ℤ := fun i => θ i * (w - ∑ γ ∈ Q, ip Φ (e i) γ ^ 2)
  have hz : z = 0 := by
    refine ip_nd S fun y => ?_
    have h1 := pairing S hθ hθQ (ip Φ y)
    have h2 : 2 * ∑ γ ∈ Q, ip Φ y γ * ip Φ θ γ = ∑ i, θ i * (ip Φ y (e i) * ∑ γ ∈ Q, ip Φ (e i) γ ^ 2) := by
      have : ∀ γ ∈ Q, ip Φ y γ * ip Φ θ γ = ∑ i, θ i * (ip Φ y γ * ip Φ (e i) γ) := fun γ _ => by
        rw [ip_left θ γ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : θ i = 0
      · simp [hi]
      · rw [← Finset.mul_sum, ← pairing S (Φ.simple_mem i) (hs i hi) (ip Φ y)]; ring
    rw [h1, ip_comm S y θ, ip_left θ y] at h2
    rw [ip_comm S, ip_left z y, ← hw] at *
    have h3 : ∑ i, z i * ip Φ (e i) y = (∑ i, θ i * ip Φ (e i) y) * w - ∑ i, θ i * (ip Φ y (e i) * ∑ γ ∈ Q, ip Φ (e i) γ ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [ip_comm S y (e i)]; ring
    rw [h3, h2, sub_self]
  intro i hi
  have h := congrFun hz i
  simp only [z, Pi.zero_apply] at h
  have := (mul_eq_zero.mp h).resolve_left hi
  linarith

/-! ### The bound of the marks -/

section Marks
variable {θ : B → ℤ} (hθ : θ ∈ Φ.R) (h1 : ∀ i, 1 ≤ θ i) (hmax : ∀ γ ∈ Φ.R, ∀ i, γ i ≤ θ i)

include hθ hmax in
theorem dom (i : B) : 0 ≤ ip Φ (e i) θ := by
  have h2 := hmax _ (rf_mem Φ (Φ.simple_mem i) hθ) i
  rw [rf_eq S (Φ.simple_mem i)] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
  change 0 ≤ ip Φ (Pi.single i 1) θ
  omega

include hθ hmax in
theorem dom_pos {γ : B → ℤ} (h : ∀ i, 0 ≤ γ i) : 0 ≤ ip Φ θ γ := by
  rw [ip_comm S, ip_left]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (dom S hθ hmax i)

include hθ h1 hmax in
/-- The energy of each simple root is four times the sum of all marks. -/
theorem energy_simple (i : B) : ∑ γ ∈ Φ.R, ip Φ (e i) γ ^ 2 = 4 * (1 + ∑ i, θ i) := by
  have h2 := same S hθ (fun γ h => rf_mem Φ hθ h) (fun i _ γ h => rf_mem Φ (Φ.simple_mem i) h) i (by have := h1 i; omega)
  rw [h2]
  exact energy S (Finset.Subset.refl _) (fun γ h => neg_mem Φ h) hθ (fun i => by have := h1 i; omega)
    (fun i _ => ⟨Φ.simple_mem i, fun γ h => rf_mem Φ (Φ.simple_mem i) h⟩) (fun γ _ h => dom_pos S hθ hmax h)

omit S in
/-- The coordinate, as a functional. -/
def co (c : B) : (B → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj c

include hθ h1 hmax in
/-- **A formula for a mark**: `2 h = m_c (∑_{γ_c > 0} (α_c, γ) + ∑_{γ_c = m_c} (α_c, γ))`. -/
theorem mark_formula (c : B) : 2 * (1 + ∑ i, θ i) =
    θ c * (∑ γ ∈ Φ.R.filter (fun γ => 0 < γ c), ip Φ (e c) γ + ∑ γ ∈ Φ.R.filter (fun γ => γ c = θ c), ip Φ (e c) γ) := by
  have hc := h1 c
  have e1 := pairing S (Φ.simple_mem c) (fun γ h => rf_mem Φ (Φ.simple_mem c) h) (co c)
  rw [energy_simple S hθ h1 hmax] at e1
  have e2 : co c (Pi.single c 1) = 1 := by simp [co]
  rw [e2] at e1
  -- the remainders modulo the mark give zero
  have e3 : ∀ i, i ≠ c → ∑ γ ∈ Φ.R, (γ c % θ c) * ip Φ (e i) γ = 0 := by
    intro i hi
    refine flat_zero S (Φ.simple_mem i) (fun γ h => rf_mem Φ (Φ.simple_mem i) h) (fun γ => γ c % θ c) (fun γ _ => ?_)
    rw [rf_eq S (Φ.simple_mem i)]
    simp [Ne.symm hi]
  have e4 : ∑ γ ∈ Φ.R, (γ c % θ c) * ip Φ θ γ = 0 := by
    refine flat_zero S hθ (fun γ h => rf_mem Φ hθ h) (fun γ => γ c % θ c) (fun γ _ => ?_)
    rw [rf_eq S hθ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact Int.sub_mul_emod_self_right _ _ _
  have e5 : ∑ γ ∈ Φ.R, (γ c % θ c) * ip Φ (e c) γ = 0 := by
    have : ∀ γ ∈ Φ.R, (γ c % θ c) * ip Φ θ γ = ∑ i, θ i * ((γ c % θ c) * ip Φ (e i) γ) := fun γ _ => by
      rw [ip_left θ γ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm] at e4
    simp only [← Finset.mul_sum] at e4
    rw [Finset.sum_eq_single c (fun i _ hi => by rw [e3 i hi, mul_zero]) (fun h => absurd (Finset.mem_univ c) h)] at e4
    exact (mul_eq_zero.mp e4).resolve_left (by omega)
  -- the quotients
  have e6 : ∀ γ ∈ Φ.R, γ c / θ c = (if γ c = θ c then 1 else 0) - (if 0 < (-γ) c then 1 else 0) := by
    intro γ hγ
    have g1 := hmax γ hγ c
    have g2 := hmax _ (neg_mem Φ hγ) c
    simp only [Pi.neg_apply] at g2 ⊢
    by_cases k1 : γ c = θ c
    · have : γ c / θ c = 1 := by rw [k1, Int.ediv_self (by omega)]
      rw [this, ite_eq_left k1, ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_right k1]
      by_cases k2 : 0 < - γ c
      · rw [ite_eq_left k2]
        have : γ c / θ c = -1 := by
          rw [Int.ediv_eq_iff_of_pos (by omega)]
          constructor <;> nlinarith
        rw [this]; norm_num
      · rw [ite_eq_right k2, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; norm_num
  have e7 : ∑ γ ∈ Φ.R, co c γ * ip Φ (e c) γ = θ c * ∑ γ ∈ Φ.R, (γ c / θ c) * ip Φ (e c) γ := by
    have g : ∑ γ ∈ Φ.R, co c γ * ip Φ (e c) γ = ∑ γ ∈ Φ.R, (γ c % θ c) * ip Φ (e c) γ + ∑ γ ∈ Φ.R, θ c * ((γ c / θ c) * ip Φ (e c) γ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have := Int.emod_add_mul_ediv (γ c) (θ c)
      change γ c * ip Φ (e c) γ = _
      linear_combination (-(ip Φ (e c) γ)) * this
    rw [g, e5, zero_add, Finset.mul_sum]
  have e8 : ∑ γ ∈ Φ.R, (γ c / θ c) * ip Φ (e c) γ =
      ∑ γ ∈ Φ.R.filter (fun γ => 0 < γ c), ip Φ (e c) γ + ∑ γ ∈ Φ.R.filter (fun γ => γ c = θ c), ip Φ (e c) γ := by
    rw [Finset.sum_congr rfl fun γ hγ => by rw [e6 γ hγ, sub_mul], Finset.sum_sub_distrib]
    have g1 : ∑ γ ∈ Φ.R, (if 0 < (-γ) c then (1 : ℤ) else 0) * ip Φ (e c) γ = - ∑ γ ∈ Φ.R.filter (fun γ => 0 < γ c), ip Φ (e c) γ := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) (fun γ h => neg_mem Φ h) (fun γ h => neg_mem Φ h) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun γ _ => ?_)
      rw [map_neg]; split_ifs <;> simp
    rw [g1, Finset.sum_filter (fun γ : B → ℤ => γ c = θ c)]
    simp only [ite_mul, one_mul, zero_mul]
    ring
  rw [e7, e8] at e1
  linarith

include hθ h1 hmax in
/-- The last sum of the formula is positive. -/
theorem top_pos (c : B) : 1 ≤ ∑ γ ∈ Φ.R.filter (fun γ => γ c = θ c), ip Φ (e c) γ := by
  set Q := Φ.R.filter (fun γ => γ c = θ c) with hQ
  have hc := h1 c
  have e3 : ∀ i, i ≠ c → ∑ γ ∈ Q, ip Φ (e i) γ = 0 := by
    intro i hi
    have := flat_zero S (Q := Q) (Φ.simple_mem i) (fun γ h => by
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨rf_mem Φ (Φ.simple_mem i) g1, ?_⟩
      rw [rf_eq S (Φ.simple_mem i)]
      simpa [Ne.symm hi] using g2) (fun _ => 1) (fun _ _ => rfl)
    simpa using this
  have e4 : ∑ γ ∈ Q, ip Φ θ γ = θ c * ∑ γ ∈ Q, ip Φ (e c) γ := by
    rw [Finset.sum_congr rfl fun γ _ => ip_left θ γ, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_eq_single c (fun i _ hi => by rw [e3 i hi, mul_zero]) (fun h => absurd (Finset.mem_univ c) h)
  have e5 : 2 ≤ ∑ γ ∈ Q, ip Φ θ γ := by
    have hθQ : θ ∈ Q := Finset.mem_filter.mpr ⟨hθ, rfl⟩
    rw [← ip_self S hθ]
    refine Finset.single_le_sum (f := fun γ => ip Φ θ γ) (fun γ hγ => ?_) hθQ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    refine dom_pos S hθ hmax ?_
    rcases Φ.sign γ g1 with h | h
    · exact h
    · have := h c; omega
  rw [e4] at e5
  by_contra hcon
  have : θ c * ∑ γ ∈ Q, ip Φ (e c) γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  omega

/-- The roots with no `α_c` that `α_c` raises. -/
def Ac (Φ : Datum B) (c : B) : Finset (B → ℤ) := Φ.R.filter (fun γ => γ c = 0 ∧ ip Φ (e c) γ = -1)

omit S in
/-- They and `α_c` span the space, when the diagram is connected. -/
theorem card_Ac (S : Sim Φ) (conn : ∀ T : Finset B, T.Nonempty → T ≠ Finset.univ → ∃ i, i ∉ T ∧ ∃ j ∈ T, ip Φ (e i) (e j) ≠ 0) (c : B) :
    Fintype.card B ≤ (Ac Φ c).card + 1 := by
  classical
  let U : Submodule ℝ (B → ℝ) := Submodule.span ℝ (((insert (e c) (Ac Φ c)).image cst : Finset (B → ℝ)) : Set (B → ℝ))
  have hin : ∀ γ ∈ insert (e c) (Ac Φ c), cst γ ∈ U := fun γ h => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h))
  have hstab : ∀ i, i ≠ c → ip Φ (e c) (e i) = 0 → U.map (rR Φ i) ≤ U := by
    intro i hi h0
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, h, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
    rw [rR_cst]
    apply hin
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · rw [rf_eq S (Φ.simple_mem i), ip_comm S, h0, zero_smul, sub_zero]; exact Finset.mem_insert_self _ _
    · obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.mp hγ
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨rf_mem Φ (Φ.simple_mem i) g1, ?_, ?_⟩)
      · rw [rf_eq S (Φ.simple_mem i)]; simpa [Ne.symm hi] using g2
      · rw [fun_rf S (Φ.simple_mem i), h0, mul_zero, sub_zero, g3]
  have hall : ∀ i, cst (e i) ∈ U := by
    by_contra! hc
    obtain ⟨b, hb⟩ := hc
    let T : Finset B := Finset.univ.filter (fun i => cst (e i) ∈ U)
    obtain ⟨i, hi, j, hj, h⟩ := conn T ⟨c, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hin _ (Finset.mem_insert_self _ _)⟩
      (fun h => hb ((Finset.mem_filter.mp (h ▸ Finset.mem_univ b : b ∈ T)).2))
    apply hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    have hj' := (Finset.mem_filter.mp hj).2
    have hic : i ≠ c := fun h => hi (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hin _ (Finset.mem_insert_self _ _)⟩)
    by_cases h0 : ip Φ (e c) (e i) = 0
    · have h2 := hstab i hic h0 ⟨_, hj', rfl⟩
      rw [rR_cst, rf_eq S (Φ.simple_mem i)] at h2
      have h3 := U.sub_mem hj' h2
      have h4 : cst (e j) - cst (e j - ip Φ (e i) (e j) • e i) = (ip Φ (e i) (e j) : ℝ) • cst (e i) := by
        funext k; simp only [cst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      rw [h4] at h3
      exact (U.smul_mem_iff (by exact_mod_cast h)).mp h3
    · apply hin
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Φ.simple_mem i, by simp [Ne.symm hic], ?_⟩)
      -- the product of two simple roots is not positive
      have h5 : ip Φ (e c) (e i) ≤ 0 := by
        have h6 := Φ.sign _ (rf_mem Φ (Φ.simple_mem c) (Φ.simple_mem i))
        rw [rf_eq S (Φ.simple_mem c)] at h6
        rcases h6 with h6 | h6
        · have := h6 c; simp [Ne.symm hic] at this; exact this
        · have := h6 i; simp [hic] at this
      have h7 : -1 ≤ ip Φ (e c) (e i) := ip_ge S (Φ.simple_mem c) (Φ.simple_mem i) (fun h => by
        have := congrFun h i; simp [hic] at this)
      omega
  have htop : U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x = ∑ i, x i • cst (e i : B → ℤ) := by
      funext j; simp [cst, Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact U.sum_mem fun i _ => U.smul_mem _ (hall i)
  have h1 : Module.finrank ℝ U ≤ ((insert (e c) (Ac Φ c)).image cst).card := finrank_span_finset_le_card _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  exact h1.trans (Finset.card_image_le.trans (Finset.card_insert_le _ _))

omit S in
/-- The first sum of the formula. -/
theorem sum_pos_ge (S : Sim Φ) (c : B) : 2 + ((Ac Φ c).card : ℤ) ≤ ∑ γ ∈ Φ.R.filter (fun γ => 0 < γ c), ip Φ (e c) γ := by
  classical
  have hcR := Φ.simple_mem c
  set v : (B → ℤ) → ℤ := fun γ => ip Φ (e c) γ with hv
  set χ : (B → ℤ) → ℤ := fun γ => if 0 < γ c then 1 else 0 with hχ
  have a0 : ∑ γ ∈ Φ.R.filter (fun γ => 0 < γ c), ip Φ (e c) γ = ∑ γ ∈ Φ.R, χ γ * v γ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun γ _ => by simp only [hχ, hv]; split_ifs <;> simp
  have a1 := sum_st hcR (fun γ h => rf_mem Φ hcR h) (fun γ => χ γ * v γ)
  have a2 : ∑ γ ∈ Φ.R, χ (rf Φ (e c) γ) * v (rf Φ (e c) γ) = - ∑ γ ∈ Φ.R, χ (rf Φ (e c) γ) * v γ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun γ _ => by simp only [hv]; rw [ip_rf S hcR]; ring
  let κ : (B → ℤ) → ℤ := fun γ => if γ ∈ Ac Φ c then 1 else 0
  have a3 : ∑ γ ∈ Φ.R, κ γ = (Ac Φ c).card := by
    simp only [κ]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext γ; simp only [Finset.mem_filter, Ac]; tauto
  have a4 : ∑ γ ∈ Φ.R, κ (rf Φ (e c) γ) = (Ac Φ c).card := by rw [sum_st hcR (fun γ h => rf_mem Φ hcR h) κ, a3]
  have a5 : ∀ γ ∈ Φ.R, κ γ + κ (rf Φ (e c) γ) + ((if γ = e c then 2 else 0) + (if γ = -e c then 2 else 0)) ≤ χ γ * v γ - χ (rf Φ (e c) γ) * v γ := by
    intro γ hγ
    have hr : (rf Φ (e c) γ) c = γ c - v γ := by rw [rf_eq S hcR]; simp [hv]
    have hvr : v (rf Φ (e c) γ) = - v γ := ip_rf S hcR γ
    have hmem : ∀ δ ∈ Φ.R, (δ ∈ Ac Φ c ↔ δ c = 0 ∧ v δ = -1) := fun δ hδ => by simp only [Ac, Finset.mem_filter, hδ, true_and, hv]
    have hne : (e c : B → ℤ) ≠ -e c := fun h => by have := congrFun h c; simp at this
    simp only [κ, hχ, hmem γ hγ, hmem _ (rf_mem Φ hcR hγ), hr, hvr]
    rcases ip_cases S hcR hγ with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    all_goals have hvv : v γ = _ := h
    · have e1 : γ ≠ e c := fun h2 => by rw [h2, hv] at hvv; simp only [ip_self S hcR] at hvv; omega
      have e2 : γ ≠ -e c := fun h2 => by rw [h2, hv] at hvv; simp only [ip_neg_self S hcR] at hvv; omega
      rw [hvv]; simp [e1, e2]
    · have e1 : γ ≠ e c := fun h2 => by rw [h2, hv] at hvv; simp only [ip_self S hcR] at hvv; omega
      have e2 : γ ≠ -e c := fun h2 => by rw [h2, hv] at hvv; simp only [ip_neg_self S hcR] at hvv; omega
      rw [hvv]; simp only [e1, e2, ite_false, and_true, show ¬((1 : ℤ) = -1) by decide, show ¬(-(-1 : ℤ) = -1) by decide, and_false]
      split_ifs <;> omega
    · have e1 : γ ≠ e c := fun h2 => by rw [h2, hv] at hvv; simp only [ip_self S hcR] at hvv; omega
      have e2 : γ ≠ -e c := fun h2 => by rw [h2, hv] at hvv; simp only [ip_neg_self S hcR] at hvv; omega
      rw [hvv]; simp only [e1, e2, ite_false, and_true, show ¬((1 : ℤ) = -1) by decide, show ¬(-(-1 : ℤ) = -1) by decide, and_false]
      split_ifs <;> omega
    · have hγc : γ c = 1 := by rw [h']; simp
      rw [hvv, hγc]; simp [h', hne]
    · have hγc : γ c = -1 := by rw [h']; simp
      rw [hvv, hγc]; simp [h', Ne.symm hne]
  have a6 := Finset.sum_le_sum a5
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, a3, a4, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left hcR, ite_eq_left (neg_mem Φ hcR), Finset.sum_sub_distrib] at a6
  rw [a0]
  have a7 : ∑ γ ∈ Φ.R, χ (rf Φ (e c) γ) * v (rf Φ (e c) γ) = ∑ γ ∈ Φ.R, χ γ * v γ := a1
  linarith

include hθ h1 hmax in
/-- **The bound of the marks.** One root length, a connected diagram with `n` nodes, `h` the sum of all marks: `m_c (n + 2) ≤ 2 h` for each node. -/
theorem mark_le (conn : ∀ T : Finset B, T.Nonempty → T ≠ Finset.univ → ∃ i, i ∉ T ∧ ∃ j ∈ T, ip Φ (e i) (e j) ≠ 0) (c : B) :
    θ c * (Fintype.card B + 2) ≤ 2 * (1 + ∑ i, θ i) := by
  rw [mark_formula S hθ h1 hmax c]
  refine mul_le_mul_of_nonneg_left ?_ (by have := h1 c; omega)
  have g1 := card_Ac S conn c
  have g2 := sum_pos_ge S c
  have g3 := top_pos S hθ h1 hmax c
  have g4 : (Fintype.card B : ℤ) ≤ (Ac Φ c).card + 1 := by exact_mod_cast g1
  linarith

end Marks

end L98N

namespace L98N
open Finset L93Core

variable {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B}

/-- The highest root `θ`, the simple roots `K` orthogonal to it (all but one), and the highest root `θ'` of the roots orthogonal to `θ`. -/
structure Perp (Φ : Datum B) (θ θ' : B → ℤ) (K : Finset B) : Prop where
  S : Sim Φ
  mem : θ ∈ Φ.R
  one : ∀ i, 1 ≤ θ i
  max : ∀ γ ∈ Φ.R, ∀ i, γ i ≤ θ i
  K_iff : ∀ i, i ∈ K ↔ ip Φ (e i) θ = 0
  K_card : K.card + 1 = Fintype.card B
  mem' : θ' ∈ Φ.R
  orth : ip Φ θ θ' = 0
  one' : ∀ i ∈ K, 1 ≤ θ' i
  max' : ∀ γ ∈ Φ.R, ip Φ θ γ = 0 → ∀ i ∈ K, γ i ≤ θ' i

variable {θ θ' : B → ℤ} {K : Finset B} (H : Perp Φ θ θ' K)
include H

namespace Perp

/-- A vector orthogonal to `θ` has its simple parts in `K`. -/
theorem supp {x : B → ℤ} (h : ip Φ θ x = 0) : ∀ i, i ∉ K → x i = 0 := by
  have h1 : (Finset.univ \ K).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]; have := H.K_card; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
  have hout : ∀ i, i ∉ K ↔ i = r := by
    intro i
    have : i ∈ Finset.univ \ K ↔ i ∈ ({r} : Finset B) := by rw [hr]
    simpa using this
  rw [ip_comm H.S, ip_left, Finset.sum_eq_single r (fun i _ hi => by
    have : i ∈ K := by by_contra h2; exact hi ((hout i).mp h2)
    rw [(H.K_iff i).mp this, mul_zero]) (fun h => absurd (Finset.mem_univ r) h)] at h
  intro i hi
  rw [(hout i).mp hi]
  exact (mul_eq_zero.mp h).resolve_right (fun h2 => ((hout r).mpr rfl) ((H.K_iff r).mpr h2))

theorem supp' : ∀ i, i ∉ K → θ' i = 0 := H.supp H.orth

/-- The diagram is connected: `θ` has all simple parts, and all but one simple root are orthogonal to it. -/
theorem conn (T : Finset B) (h1 : T.Nonempty) (h2 : T ≠ Finset.univ) : ∃ i, i ∉ T ∧ ∃ j ∈ T, ip Φ (e i) (e j) ≠ 0 := by
  by_contra! hc
  have S := H.S
  -- a part of the diagram inside `K` that is orthogonal to the rest is empty
  have key : ∀ T' : Finset B, (∀ i ∈ T', i ∈ K) → (∀ i ∈ T', ∀ j, j ∉ T' → ip Φ (e i) (e j) = 0) → T' = ∅ := by
    intro T' h3 h4
    let z : B → ℤ := fun i => if i ∈ T' then θ i else 0
    have hz : z = 0 := by
      apply S.pd
      change ip Φ z z = 0
      rw [ip_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ T'
      · have h5 : ip Φ (e i) z = ip Φ (e i) θ := by
          rw [← sum_e z, ← sum_e θ, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, map_smul]
          by_cases hj : j ∈ T'
          · simp [z, hj]
          · rw [h4 i hi j hj]; simp
        rw [h5, (H.K_iff i).mp (h3 i hi), mul_zero]
      · simp [z, hi]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := congrFun hz i
    simp only [z, hi, ite_true, Pi.zero_apply] at this
    have := H.one i
    omega
  have h1' : (Finset.univ \ K).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]; have := H.K_card; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1'
  have hin : ∀ i, i ≠ r → i ∈ K := by
    intro i hi
    by_contra h3
    have : i ∈ Finset.univ \ K := by simp [h3]
    rw [hr] at this; exact hi (Finset.mem_singleton.mp this)
  by_cases hrT : r ∈ T
  · have h3 := key (Finset.univ \ T) (fun i hi => hin i (fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hrT)))
      (fun i hi j hj => hc i (Finset.mem_sdiff.mp hi).2 j (by by_contra h4; exact hj (by simp [h4])))
    exact h2 (Finset.eq_univ_iff_forall.mpr fun i => by
      by_contra h4; have : i ∈ Finset.univ \ T := by simp [h4]
      rw [h3] at this; simp at this)
  · have h3 := key T (fun i hi => hin i (fun h => hrT (h ▸ hi))) (fun i hi j hj => by rw [ip_comm S]; exact hc j hj i hi)
    exact h1.ne_empty h3

omit H in
/-- The roots with product one with `θ`. -/
def L (Φ : Datum B) (θ : B → ℤ) : Finset (B → ℤ) := Φ.R.filter (fun γ => ip Φ θ γ = 1)

theorem L_st {δ : B → ℤ} (hδ : δ ∈ Φ.R) (h0 : ip Φ θ δ = 0) : ∀ γ ∈ L Φ θ, rf Φ δ γ ∈ L Φ θ := by
  intro γ hγ
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨rf_mem Φ hδ h1, by rw [fun_rf H.S hδ, h0, mul_zero, sub_zero, h2]⟩

theorem K_orth {i : B} (hi : i ∈ K) : ip Φ θ (e i) = 0 := by rw [ip_comm H.S]; exact (H.K_iff i).mp hi

/-- One second moment for the simple roots orthogonal to `θ`. -/
theorem W_eq {i : B} (hi : i ∈ K) : ∑ γ ∈ L Φ θ, ip Φ (e i) γ ^ 2 = ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 :=
  same H.S H.mem' (H.L_st H.mem' H.orth) (fun j hj => H.L_st (Φ.simple_mem j) (H.K_orth (by by_contra h; exact hj (H.supp' j h)))) i
    (by have := H.one' i hi; omega)

/-- The second moment of a vector orthogonal to `θ`. -/
theorem quad {x : B → ℤ} (h : ip Φ θ x = 0) : 2 * ∑ γ ∈ L Φ θ, ip Φ x γ ^ 2 = ip Φ x x * ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
  have h1 : ∀ γ ∈ L Φ θ, ip Φ x γ ^ 2 = ∑ i, x i * (ip Φ x γ * ip Φ (e i) γ) := fun γ _ => by
    rw [pow_two]; nth_rewrite 2 [ip_left x γ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  have h2 : ∀ i, 2 * ∑ γ ∈ L Φ θ, x i * (ip Φ x γ * ip Φ (e i) γ) = x i * ip Φ (e i) x * ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
    intro i
    by_cases hi : i ∈ K
    · have h3 := pairing H.S (Φ.simple_mem i) (H.L_st (Φ.simple_mem i) (H.K_orth hi)) (ip Φ x)
      rw [H.W_eq hi] at h3
      rw [← Finset.mul_sum, ip_comm H.S (e i) x, mul_assoc, ← h3]; ring
    · rw [H.supp h i hi]; simp
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, ← ip_left]

/-- The number of roots with product one with `θ`. -/
theorem card_L : (L Φ θ).card + 2 = (2 : ℤ) * ∑ i, θ i := by
  have S := H.S
  have h1 := energy S (Finset.Subset.refl _) (fun γ h => neg_mem Φ h) H.mem (fun i => by have := H.one i; omega)
    (fun i _ => ⟨Φ.simple_mem i, fun γ h => rf_mem Φ (Φ.simple_mem i) h⟩) (fun γ _ h => dom_pos S H.mem H.max h)
  have hne : θ ≠ -θ := fun h => by
    have h2 := ip_self S H.mem; rw [h] at h2; nth_rewrite 1 [← h] at h2; rw [ip_neg_self S H.mem] at h2; omega
  have h2 : ∀ γ ∈ Φ.R, ip Φ θ γ ^ 2 = ((if ip Φ θ γ = 1 then 1 else 0) + (if ip Φ θ (-γ) = 1 then 1 else 0)) +
      ((if γ = θ then 4 else 0) + (if γ = -θ then 4 else 0)) := by
    intro γ hγ
    rw [map_neg]
    rcases ip_cases S H.mem hγ with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · have e1 : γ ≠ θ := fun h2 => by rw [h2, ip_self S H.mem] at h; omega
      have e2 : γ ≠ -θ := fun h2 => by rw [h2, ip_neg_self S H.mem] at h; omega
      rw [h]; simp [e1, e2]
    · have e1 : γ ≠ θ := fun h2 => by rw [h2, ip_self S H.mem] at h; omega
      have e2 : γ ≠ -θ := fun h2 => by rw [h2, ip_neg_self S H.mem] at h; omega
      rw [h]; simp [e1, e2]
    · have e1 : γ ≠ θ := fun h2 => by rw [h2, ip_self S H.mem] at h; omega
      have e2 : γ ≠ -θ := fun h2 => by rw [h2, ip_neg_self S H.mem] at h; omega
      rw [h]; simp [e1, e2]
    · rw [h, h']; simp [hne]
    · rw [h, h']; simp [Ne.symm hne]
  have h3 : ∑ γ ∈ Φ.R, (if ip Φ θ γ = 1 then (1 : ℤ) else 0) = (L Φ θ).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have h4 : ∑ γ ∈ Φ.R, (if ip Φ θ (-γ) = 1 then (1 : ℤ) else 0) = (L Φ θ).card := by
    rw [← h3]
    exact Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) (fun γ h => neg_mem Φ h) (fun γ h => neg_mem Φ h) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h4, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left H.mem, ite_eq_left (neg_mem Φ H.mem)] at h1
  linarith

/-- The first relation: `|L| + 16 = 3 W`. -/
theorem rel1 {lam : B → ℤ} (hl : lam ∈ L Φ θ) : ((L Φ θ).card : ℤ) + 16 = 3 * ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
  have S := H.S
  obtain ⟨hR, h1⟩ := Finset.mem_filter.mp hl
  have h1' : ip Φ lam θ = 1 := by rw [ip_comm S, h1]
  have h2 := H.quad (x := (2 : ℤ) • lam - θ) (by rw [map_sub, map_smul, h1, ip_self S H.mem]; norm_num)
  have h3 : ip Φ ((2 : ℤ) • lam - θ) ((2 : ℤ) • lam - θ) = 6 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ip_self S hR, ip_self S H.mem, h1, h1']; norm_num
  have hm : θ - lam ∈ Φ.R := by have := rf_mem Φ hR H.mem; rwa [rf_eq S hR, h1', one_smul] at this
  have hne : lam ≠ θ - lam := fun h => by
    have h4 := ip_self S hR
    nth_rewrite 2 [h] at h4
    rw [map_sub, h1', ip_self S hR] at h4; omega
  have h4 : ∀ γ ∈ L Φ θ, ip Φ ((2 : ℤ) • lam - θ) γ ^ 2 = 1 + ((if γ = lam then 8 else 0) + (if γ = θ - lam then 8 else 0)) := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    have e0 : ip Φ ((2 : ℤ) • lam - θ) γ = 2 * ip Φ lam γ - 1 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, g2]
    rw [e0]
    by_cases e1 : γ = lam
    · rw [e1, ip_self S hR]; simp [hne]
    by_cases e2 : γ = θ - lam
    · have : ip Φ lam (θ - lam) = -1 := by rw [map_sub, h1', ip_self S hR]; norm_num
      rw [e2, this]; simp [Ne.symm hne]
    rcases ip_cases S hR g1 with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]; simp [e1, e2]
    · rw [h]; simp [e1, e2]
    · exfalso
      -- then `γ + lam` is a root with product two with `θ`
      have k1 := rf_mem Φ hR g1
      rw [rf_eq S hR, h, neg_one_smul, sub_neg_eq_add] at k1
      have k2 := eq_of_two S H.mem k1 (by rw [map_add, g2, h1]; norm_num)
      exact e2 (by rw [← k2]; abel)
    · exact absurd h' e1
    · exfalso; rw [h', map_neg, h1] at g2; omega
  have hm' : θ - lam ∈ L Φ θ := Finset.mem_filter.mpr ⟨hm, by rw [map_sub, h1, ip_self S H.mem]; norm_num⟩
  rw [Finset.sum_congr rfl h4, h3, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left hl, ite_eq_left hm'] at h2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  linarith

/-- For a simple root orthogonal to `θ`: the coordinates of `2 γ - θ` give the second moment. -/
theorem coord {k : B} (hk : k ∈ K) : ∑ γ ∈ L Φ θ, (2 * γ k - θ k) * ip Φ (e k) γ = ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
  have h1 := pairing H.S (Φ.simple_mem k) (H.L_st (Φ.simple_mem k) (H.K_orth hk)) (co k)
  have h2 := flat_zero H.S (Φ.simple_mem k) (H.L_st (Φ.simple_mem k) (H.K_orth hk)) (fun _ => θ k) (fun _ _ => rfl)
  rw [H.W_eq hk] at h1
  have e2 : co k (Pi.single k 1) = 1 := by simp [co]
  rw [e2, one_mul, Finset.mul_sum] at h1
  rw [← h1, ← sub_zero (∑ γ ∈ L Φ θ, 2 * _), ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  change _ = 2 * (γ k * ip Φ (e k) γ) - θ k * ip Φ (e k) γ
  ring

/-- The second relation: `3 |L| = W (n - 1)`. -/
theorem rel2 : 3 * ((L Φ θ).card : ℤ) = K.card * ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
  have S := H.S
  have h1 : ∀ γ ∈ L Φ θ, (3 : ℤ) = ∑ k ∈ K, (2 * γ k - θ k) * ip Φ (e k) γ := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    have g3 : ip Φ γ θ = 1 := by rw [ip_comm S, g2]
    have h0 : ip Φ θ ((2 : ℤ) • γ - θ) = 0 := by rw [map_sub, map_smul, g2, ip_self S H.mem]; norm_num
    have h3 : ip Φ ((2 : ℤ) • γ - θ) γ = 3 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ip_self S g1, g2]; norm_num
    rw [← h3, ip_left, ← Finset.sum_subset (Finset.subset_univ K) (fun i _ hi => by rw [H.supp h0 i hi, zero_mul])]
    exact Finset.sum_congr rfl fun k _ => by simp
  have h2 : ∑ γ ∈ L Φ θ, (3 : ℤ) = 3 * (L Φ θ).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [← h2, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun k hk => H.coord hk, Finset.sum_const, nsmul_eq_mul]

/-- The third relation: the sums of the marks of `θ` and of `θ'` differ by `W / 2`. -/
theorem rel3 (hK : K.Nonempty) : 2 * ∑ i, θ i = 2 * ∑ i, θ' i + ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
  have S := H.S
  obtain ⟨k, hk⟩ := hK
  have h1 := energy_simple S H.mem H.one H.max k
  have h2 := same S (Q := Φ.R) H.mem' (fun γ h => rf_mem Φ H.mem' h) (fun i _ γ h => rf_mem Φ (Φ.simple_mem i) h) k (by have := H.one' k hk; omega)
  rw [h2] at h1
  set P := Φ.R.filter (fun γ => ip Φ θ γ = 0) with hP
  have hPst : ∀ δ ∈ Φ.R, ip Φ θ δ = 0 → ∀ γ ∈ P, rf Φ δ γ ∈ P := by
    intro δ hδ h0 γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨rf_mem Φ hδ g1, by rw [fun_rf S hδ, h0, mul_zero, sub_zero, g2]⟩
  have hin : ∀ i, θ' i ≠ 0 → i ∈ K := fun i hi => by by_contra h; exact hi (H.supp' i h)
  have hθ'P : θ' ∈ P := Finset.mem_filter.mpr ⟨H.mem', H.orth⟩
  have h3 := energy S (Q := P) (Finset.filter_subset _ _)
    (fun γ h => by obtain ⟨g1, g2⟩ := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨neg_mem Φ g1, by rw [map_neg, g2, neg_zero]⟩)
    hθ'P (fun i => by by_cases hi : i ∈ K; · have := H.one' i hi; omega
                      · rw [H.supp' i hi])
    (fun i hi => ⟨Finset.mem_filter.mpr ⟨Φ.simple_mem i, H.K_orth (hin i hi)⟩, hPst _ (Φ.simple_mem i) (H.K_orth (hin i hi))⟩)
    (fun γ hγ hp => by
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
      rw [ip_comm S, ip_left]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : i ∈ K
      · refine mul_nonneg (hp i) ?_
        obtain ⟨g3, g4⟩ := Finset.mem_filter.mp (hPst _ (Φ.simple_mem i) (H.K_orth hi) θ' hθ'P)
        have g5 := H.max' _ g3 g4 i hi
        rw [rf_eq S (Φ.simple_mem i)] at g5
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at g5
        change 0 ≤ ip Φ (Pi.single i 1) θ'
        omega
      · rw [H.supp g2 i hi, zero_mul])
  -- the roots by their product with `θ`
  have h4 : ∀ γ ∈ Φ.R, ip Φ θ' γ ^ 2 = (if ip Φ θ γ = 0 then ip Φ θ' γ ^ 2 else 0) +
      ((if ip Φ θ γ = 1 then ip Φ θ' γ ^ 2 else 0) + (if ip Φ θ (-γ) = 1 then ip Φ θ' (-γ) ^ 2 else 0)) := by
    intro γ hγ
    have k0 : ip Φ θ' θ = 0 := by rw [ip_comm S, H.orth]
    rw [map_neg, map_neg]
    rcases ip_cases S H.mem hγ with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rw [h, h', k0]; simp
    · rw [h, h', map_neg, k0]; simp
  have h5 : ∑ γ ∈ Φ.R, (if ip Φ θ (-γ) = 1 then ip Φ θ' (-γ) ^ 2 else 0) = ∑ γ ∈ Φ.R, (if ip Φ θ γ = 1 then ip Φ θ' γ ^ 2 else 0) :=
    Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) (fun γ h => neg_mem Φ h) (fun γ h => neg_mem Φ h) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, Finset.sum_add_distrib, h5, ← Finset.sum_filter, ← Finset.sum_filter, h3] at h1
  change _ + (∑ γ ∈ L Φ θ, _ + ∑ γ ∈ L Φ θ, _) = _ at h1
  linarith

/-- **Each mark of `θ'` divides `W / 2`.** -/
theorem dvd {k : B} (hk : k ∈ K) : 2 * θ' k ∣ ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
  have S := H.S
  set f : (B → ℤ) → ℤ := fun γ => (2 * γ k - θ k) % (2 * θ' k) with hf
  have e3 : ∀ i ∈ K, i ≠ k → ∑ γ ∈ L Φ θ, f γ * ip Φ (e i) γ = 0 := by
    intro i hi hik
    refine flat_zero S (Φ.simple_mem i) (H.L_st (Φ.simple_mem i) (H.K_orth hi)) f (fun γ _ => ?_)
    simp only [hf]
    rw [rf_eq S (Φ.simple_mem i)]
    simp [Ne.symm hik]
  have e4 : ∑ γ ∈ L Φ θ, f γ * ip Φ θ' γ = 0 := by
    refine flat_zero S H.mem' (H.L_st H.mem' H.orth) f (fun γ _ => ?_)
    simp only [hf]
    rw [rf_eq S H.mem']
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show 2 * (γ k - ip Φ θ' γ * θ' k) - θ k = (2 * γ k - θ k) - ip Φ θ' γ * (2 * θ' k) by ring]
    exact Int.sub_mul_emod_self_right _ _ _
  have e5 : ∑ γ ∈ L Φ θ, f γ * ip Φ (e k) γ = 0 := by
    have : ∀ γ ∈ L Φ θ, f γ * ip Φ θ' γ = ∑ i, θ' i * (f γ * ip Φ (e i) γ) := fun γ _ => by
      rw [ip_left θ' γ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm] at e4
    simp only [← Finset.mul_sum] at e4
    rw [Finset.sum_eq_single k (fun i _ hi => by
      by_cases hiK : i ∈ K
      · rw [e3 i hiK hi, mul_zero]
      · rw [H.supp' i hiK, zero_mul]) (fun h => absurd (Finset.mem_univ k) h)] at e4
    exact (mul_eq_zero.mp e4).resolve_left (by have := H.one' k hk; omega)
  rw [← H.coord hk]
  have g : ∑ γ ∈ L Φ θ, (2 * γ k - θ k) * ip Φ (e k) γ =
      ∑ γ ∈ L Φ θ, f γ * ip Φ (e k) γ + ∑ γ ∈ L Φ θ, (2 * θ' k) * (((2 * γ k - θ k) / (2 * θ' k)) * ip Φ (e k) γ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have := Int.emod_add_mul_ediv (2 * γ k - θ k) (2 * θ' k)
    simp only [hf]
    linear_combination (-(ip Φ (e k) γ)) * this
  rw [g, e5, zero_add, ← Finset.mul_sum]
  exact dvd_mul_right _ _

/-- **One number for all.** `n` is the number of nodes, `h = 1 + ∑ θ_i`, `h' = 1 + ∑ θ'_i`. There is a number `w` with `h = 3 w - 6`, `h' = 2 w - 6`,
`w (10 - n) = 24`; each mark of `θ'` divides `w`; twice each mark of `θ` is at most `w`. -/
theorem numbers {lam : B → ℤ} (hl : lam ∈ L Φ θ) :
    ∃ w : ℤ, 1 + ∑ i, θ i = 3 * w - 6 ∧ 1 + ∑ i, θ' i = 2 * w - 6 ∧ w * (10 - Fintype.card B) = 24 ∧ (∀ k ∈ K, θ' k ∣ w) ∧ ∀ c, 2 * θ c ≤ w := by
  have S := H.S
  have hK : K.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : θ' = 0 := funext fun i => H.supp' i (by rw [h]; simp)
    have h2 := ip_self S H.mem'
    rw [h1, map_zero] at h2; omega
  have r0 := H.card_L
  have r1 := H.rel1 hl
  have r2 := H.rel2
  have r3 := H.rel3 hK
  set W := ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 with hW
  have hn : (K.card : ℤ) + 1 = Fintype.card B := by exact_mod_cast H.K_card
  refine ⟨∑ i, θ i - ∑ i, θ' i, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hw : W = 2 * (∑ i, θ i - ∑ i, θ' i) := by linarith
    set w := ∑ i, θ i - ∑ i, θ' i with hwdef
    rw [← hn]
    rw [hw] at r2 r1
    have h3 : ((L Φ θ).card : ℤ) = 6 * w - 16 := by linarith
    rw [h3] at r2
    have h4 : 2 * (w * (10 - ((K.card : ℤ) + 1)) - 24) = 0 := by linear_combination r2
    push_cast
    linarith
  · intro k hk
    have h1 := H.dvd hk
    have hw : W = 2 * (∑ i, θ i - ∑ i, θ' i) := by linarith
    rw [← hW, hw] at h1
    exact (mul_dvd_mul_iff_left (by norm_num)).mp h1
  · intro c
    have hw : W = 2 * (∑ i, θ i - ∑ i, θ' i) := by linarith
    set w := ∑ i, θ i - ∑ i, θ' i with hwdef
    have h1 := mark_le S H.mem H.one H.max H.conn c
    have h5 : ((L Φ θ).card : ℤ) = 6 * w - 16 := by linarith
    have h2 : w * (10 - (Fintype.card B : ℤ)) = 24 := by
      rw [hw, h5, show (K.card : ℤ) = Fintype.card B - 1 by linarith] at r2
      have : 2 * (w * (10 - (Fintype.card B : ℤ)) - 24) = 0 := by linear_combination r2
      omega
    set h := 1 + ∑ i, θ i with hh
    have h3 : h = 3 * w - 6 := by linarith
    have hhp : 0 < h := by
      have : 0 ≤ ∑ i, θ i := Finset.sum_nonneg fun i _ => by have := H.one i; omega
      omega
    have hwp : 0 < w := by linarith
    -- `(n + 2) w = 4 h`
    have h4 : ((Fintype.card B : ℤ) + 2) * w = 4 * h := by rw [h3]; linear_combination -h2
    have h6 : θ c * (4 * h) ≤ (2 * h) * w := by
      rw [← h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 hwp.le
    have h7 : (2 * h) * (2 * θ c) ≤ (2 * h) * w := by linarith
    exact le_of_mul_le_mul_left h7 (by linarith)

end Perp
end L98N

namespace L98
open Module Polynomial

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq ι]

/-- The sign at zero: `(-1)^dim Z wh(I, Z)(0) ≥ 0`, and it is positive for an arrangement with common part zero. -/
theorem wh_sign (f : ι → Submodule K V) (hf : ∀ i, finrank K V ≤ finrank K (f i) + 1) (I : Finset ι) :
    ∀ Z : Submodule K V, 0 ≤ (-1 : ℤ) ^ finrank K Z * (wh f I Z).eval 0 ∧
      ((∀ i ∈ I, ¬ Z ≤ f i) → Z ⊓ I.inf f = ⊥ → 0 < (-1 : ℤ) ^ finrank K Z * (wh f I Z).eval 0) := by
  have hcut : ∀ (i : ι) (Z : Submodule K V), ¬ Z ≤ f i → finrank K (Z ⊓ f i : Submodule K V) + 1 = finrank K Z := by
    intro i Z h
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq (f i) Z
    have h6 : finrank K (f i ⊔ Z : Submodule K V) ≤ finrank K V := Submodule.finrank_le _
    have h7 : f i < f i ⊔ Z := lt_of_le_of_ne le_sup_left fun h8 => h (by rw [h8]; exact le_sup_right)
    have h8 := Submodule.finrank_lt_finrank_of_lt h7
    have h9 := hf i
    rw [inf_comm] at h5
    omega
  induction I using Finset.induction_on with
  | empty =>
    intro Z
    have h1 : wh f ∅ Z = X ^ finrank K Z := by
      unfold wh
      rw [Finset.powerset_empty, Finset.sum_singleton, Finset.inf_empty, inf_top_eq, Finset.card_empty, pow_zero, one_mul]
    rw [h1]
    rcases Nat.eq_zero_or_pos (finrank K Z) with h | h
    · rw [h]; simp
    · constructor
      · simp [h.ne']
      · intro _ h2
        rw [Finset.inf_empty, inf_top_eq] at h2
        rw [h2, finrank_bot] at h; omega
  | insert a I ha ih =>
    intro Z
    by_cases h : Z ≤ f a
    · rw [wh_zero f (Finset.mem_insert_self a I) h]
      exact ⟨by simp, fun h1 _ => absurd h (h1 a (Finset.mem_insert_self a I))⟩
    · have hd := hcut a Z h
      obtain ⟨a1, a2⟩ := ih Z
      obtain ⟨b1, b2⟩ := ih (Z ⊓ f a)
      have e : (-1 : ℤ) ^ finrank K Z * (wh f (insert a I) Z).eval 0 =
          (-1 : ℤ) ^ finrank K Z * (wh f I Z).eval 0 + (-1 : ℤ) ^ finrank K (Z ⊓ f a : Submodule K V) * (wh f I (Z ⊓ f a)).eval 0 := by
        rw [wh_insert f ha, eval_sub, ← hd, pow_succ]; ring
      rw [e]
      refine ⟨add_nonneg a1 b1, fun h1 h2 => ?_⟩
      by_cases h3 : Z ⊓ I.inf f = ⊥
      · exact add_pos_of_pos_of_nonneg (a2 (fun i hi => h1 i (Finset.mem_insert_of_mem hi)) h3) b1
      · refine add_pos_of_nonneg_of_pos a1 (b2 (fun i hi h4 => h3 ?_) ?_)
        · -- then the cut by `f a` is the cut by `f i`
          have h5 : Z ⊓ f a = Z ⊓ f i := by
            refine Submodule.eq_of_le_of_finrank_eq (le_inf inf_le_left h4) ?_
            have := hcut i Z (h1 i (Finset.mem_insert_of_mem hi)); omega
          rw [eq_bot_iff, ← h2]
          refine le_inf inf_le_left ?_
          rw [Finset.inf_insert]
          refine le_inf ?_ inf_le_right
          have h6 : Z ⊓ I.inf f ≤ Z ⊓ f i := inf_le_inf le_rfl (Finset.inf_le hi)
          rw [← h5] at h6
          exact h6.trans inf_le_right
        · rw [Finset.inf_insert, ← inf_assoc] at h2; exact h2

theorem wh_ne_zero (f : ι → Submodule K V) (hf : ∀ i, finrank K V ≤ finrank K (f i) + 1) (I : Finset ι) (Z : Submodule K V)
    (h1 : ∀ i ∈ I, ¬ Z ≤ f i) (h2 : Z ⊓ I.inf f = ⊥) : (wh f I Z).eval 0 ≠ 0 := by
  intro h
  have := ((wh_sign f hf I) Z).2 h1 h2
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

end L98

namespace L98A

/-- The `i`-th number: `q + 1, 2 q - 1, 2 q + 1, 3 q - 1, ...` for `i = 1, 2, 3, 4, ...`. -/
def g (q i : ℕ) : ℕ := (i / 2 + 1) * q - 1 + (if i % 2 = 1 then 2 else 0)

theorem g_even {q : ℕ} (k : ℕ) : g q (2 * k) = (k + 1) * q - 1 := by
  unfold g; rw [show 2 * k / 2 = k by omega, ite_eq_right (by omega), add_zero]

theorem g_odd {q : ℕ} (hq : 1 ≤ q) (k : ℕ) : g q (2 * k + 1) = (k + 1) * q + 1 := by
  unfold g; rw [show (2 * k + 1) / 2 = k by omega, ite_eq_left (by omega)]
  have : 1 ≤ (k + 1) * q := Nat.mul_pos (Nat.succ_pos k) hq
  omega

theorem g_mono {q : ℕ} (hq : 3 ≤ q) : StrictMono (g q) := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  · rw [g_even, g_odd (by omega)]
    have : 1 ≤ (k + 1) * q := Nat.mul_pos (Nat.succ_pos k) (by omega)
    omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, g_even, g_odd (by omega)]
    have : (k + 1 + 1) * q = (k + 1) * q + q := by ring
    omega

variable {K : Type} [Fintype K]

/-- **The numbers are good.** -/
theorem g_mem {mk' : K → ℕ} (h1 : ∀ i, 1 ≤ mk' i) {q n : ℕ} (hn : Fintype.card K + 1 = n) (hs : ((1 + ∑ i, mk' i : ℕ) : ℤ) = 4 * q - 6)
    (hq : (q : ℤ) * (10 - n) = 12) (hd : ∀ i, mk' i ∣ 2 * q) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 4 ≤ n) : g q i ∈ L98H.TT q mk' := by
  have hsum : Fintype.card K ≤ ∑ i, mk' i := by
    have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : K => 1) (g := mk') fun i _ => h1 i
    simpa using this
  have hq2 : 3 ≤ q := by rw [Nat.cast_add, Nat.cast_one] at hs; omega
  -- `q (6 - i) ≥ 12` for each `i ≤ n - 4`, with equality only at the end
  have hle : (12 : ℤ) ≤ q * (6 - i) := by
    rw [← hq]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlt : i + 4 ≠ n → (12 : ℤ) + q ≤ q * (6 - i) := by
    intro h
    have : (q : ℤ) * (10 - n) + q ≤ q * (6 - i) := by
      rw [← mul_add_one]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  -- the number is congruent to one or minus one modulo `q`
  have hcop : IsCoprime (g q i : ℤ) (q : ℤ) := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
    · rw [g_even, Nat.cast_sub (Nat.mul_pos (Nat.succ_pos k) (by omega))]
      exact ⟨-1, k + 1, by push_cast; ring⟩
    · rw [g_odd (by omega)]
      exact ⟨1, -(k + 1), by push_cast; ring⟩
  have hcop' : ∀ j, Nat.Coprime (g q i) (mk' j) := by
    intro j
    rcases Nat.even_or_odd q with he | ho
    · -- `q` is even: the number is odd
      have h2 : IsCoprime (g q i : ℤ) 2 := hcop.of_isCoprime_of_dvd_right (by obtain ⟨r, hr⟩ := he; exact ⟨r, by rw [hr]; push_cast; ring⟩)
      have h3 : Nat.Coprime (g q i) (2 * q) := Nat.isCoprime_iff_coprime.mp (by push_cast; exact h2.mul_right hcop)
      exact h3.coprime_dvd_right (hd j)
    · -- `q` is odd: then it divides 3, so the sum of the marks is their number, and each mark is one
      have h2 : ∃ r : ℤ, 10 - (n : ℤ) = 4 * r := by
        have h3 : Even ((q : ℤ) * (10 - n)) := by rw [hq]; decide
        have h4 : ¬ Even (q : ℤ) := by rw [Int.not_even_iff_odd]; exact_mod_cast ho
        obtain ⟨a, ha⟩ := (Int.even_mul.mp h3).resolve_left h4
        have h5 : (q : ℤ) * a = 6 := by rw [ha] at hq; linarith
        have h6 : Even ((q : ℤ) * a) := by rw [h5]; decide
        obtain ⟨b, hb⟩ := (Int.even_mul.mp h6).resolve_left h4
        exact ⟨b, by omega⟩
      obtain ⟨r, hr⟩ := h2
      have h3 : (q : ℤ) * r = 3 := by rw [hr] at hq; linarith
      have hr1 : 1 ≤ r := by
        by_contra hc
        have : (q : ℤ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      have h4 : (q : ℤ) ≤ 3 := by
        rw [← h3]; exact le_mul_of_one_le_right (by omega) hr1
      have h5 : q = 3 := by omega
      have h6 : r = 1 := by rw [h5] at h3; push_cast at h3; omega
      have h7 : ∑ i, mk' i = ∑ i : K, 1 := by
        have h8 : ∑ i, mk' i = Fintype.card K := by rw [Nat.cast_add, Nat.cast_one, h5] at hs; omega
        rw [h8]; simp
      have h8 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : K => 1) (g := mk') fun i _ => h1 i).mp h7.symm j (Finset.mem_univ j)
      rw [← h8]; exact Nat.coprime_one_right _
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hcop'⟩
  · -- greater than `q`
    have h2 : g q 1 ≤ g q i := (g_mono hq2).monotone hi1
    have h3 : g q 1 = q + 1 := by have := g_odd (q := q) (by omega) 0; simpa using this
    omega
  · -- smaller than the sum
    have h2 : (g q i : ℤ) < 4 * q - 6 := by
      obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
      · rw [g_even, Nat.cast_sub (Nat.mul_pos (Nat.succ_pos k) (by omega))]
        push_cast at hle ⊢
        linarith
      · rw [g_odd (by omega)]
        by_cases he : 2 * k + 1 + 4 = n
        · -- the last index is odd: then 4 divides `q`
          have h3 : (q : ℤ) * (5 - 2 * k) = 12 := by rw [← hq, ← he]; push_cast; ring
          have h4 : ¬ Even (5 - 2 * (k : ℤ)) := by rw [Int.not_even_iff_odd]; exact ⟨2 - k, by ring⟩
          have h5 : Even ((q : ℤ) * (5 - 2 * k)) := by rw [h3]; decide
          obtain ⟨a, ha⟩ := (Int.even_mul.mp h5).resolve_right h4
          have h6 : a * (5 - 2 * k) = 6 := by rw [ha] at h3; linarith
          have h7 : Even (a * (5 - 2 * (k : ℤ))) := by rw [h6]; decide
          obtain ⟨b, hb⟩ := (Int.even_mul.mp h7).resolve_right h4
          have h8 : (4 : ℤ) ≤ q := by omega
          push_cast
          linarith
        · have h3 := hlt he
          push_cast at h3 ⊢
          have : (3 : ℤ) ≤ q := by exact_mod_cast hq2
          linarith
    rw [← hs] at h2
    exact_mod_cast h2

/-- **The lower bound of the count.** -/
theorem count_ge {mk' : K → ℕ} (h1 : ∀ i, 1 ≤ mk' i) {q n : ℕ} (hn : Fintype.card K + 1 = n) (hs : ((1 + ∑ i, mk' i : ℕ) : ℤ) = 4 * q - 6)
    (hq : (q : ℤ) * (10 - n) = 12) (hd : ∀ i, mk' i ∣ 2 * q) : n ≤ (L98H.TT q mk').card + 4 := by
  by_cases h4 : n ≤ 4
  · omega
  have hsum : Fintype.card K ≤ ∑ i, mk' i := by
    have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : K => 1) (g := mk') fun i _ => h1 i
    simpa using this
  have hq2 : 3 ≤ q := by rw [Nat.cast_add, Nat.cast_one] at hs; omega
  have h5 : ((Finset.Icc 1 (n - 4)).image (g q)).card = n - 4 := by
    rw [Finset.card_image_of_injective _ (g_mono hq2).injective, Nat.card_Icc]; omega
  have h6 : (Finset.Icc 1 (n - 4)).image (g q) ⊆ L98H.TT q mk' := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h7, h8⟩ := Finset.mem_Icc.mp hi
    exact g_mem h1 hn hs hq hd h7 (by omega)
  have := Finset.card_le_card h6
  omega

end L98A

namespace L98K
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F L98G L98H
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

section one
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0)

omit [DecidableEq B] in
theorem sv_zero {s : B → ℝ} : sv s (0 : B → ℤ) = 0 := by ext j; rw [sv_apply]; simp

include m h0 in
/-- The integral form of a root model with one root length. -/
theorem sim [Nonempty B] : L98N.Sim Φ where
  symm β hβ γ hγ := pr_symm m h0 hβ hγ
  le1 β hβ γ hγ hne := pr_le m h0 hβ hγ hne
  pd x hx := by
    have h1 : sv s x = ∑ i, (x i : ℝ) • sv s (Pi.single i 1) := by
      conv_lhs => unfold sv
      exact Finset.sum_congr rfl fun i _ => by rw [sv_single, smul_smul]
    have h2 : ((∑ i, x i * val (Φ.cor (Pi.single i 1)) x : ℤ) : ℝ) * s0 ^ 2 = 2 * Bf (sv s x) (sv s x) := by
      nth_rewrite 2 [h1]
      rw [map_sum, Finset.mul_sum]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_assoc, pr_form m h0 (Φ.simple_mem i) x, F16.Glue.geometricForm_comm (sv s x)]; ring
    rw [hx, Int.cast_zero, zero_mul] at h2
    by_contra hne
    have h3 := F16.Glue.geometricForm_pos cs (sv s x) (fun h => hne (sv_inj m.pos (h.trans sv_zero.symm)))
    linarith

include m in
/-- The space of a finite system has no vector on all mirrors. -/
theorem all_mirrors : (⊤ : 𝒮) ⊓ (IX cs ⊤).inf (PRINTBR.fixSp cs) = ⊥ := by
  rw [top_inf_eq, eq_bot_iff]
  intro x hx
  have h1 : ∀ i, Bf (α i) x = 0 := by
    intro i
    obtain ⟨r, hr, h2⟩ := root_mirror m (Φ.simple_mem i)
    have h3 : x ∈ PRINTBR.fixSp cs r := by
      by_cases h : (⊤ : 𝒮) ≤ PRINTBR.fixSp cs r
      · exact h trivial
      · exact (Finset.inf_le (f := PRINTBR.fixSp cs) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, h⟩)) hx
    have h4 := (h2 x).mp h3
    rw [sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
    exact (mul_eq_zero.mp h4).resolve_left (m.pos i).ne'
  rw [Submodule.mem_bot]
  by_contra hne
  have h2 := F16.Glue.geometricForm_pos cs x hne
  have h3 : Bf x x = 0 := by
    have h4 : x = ∑ i, x i • α i := by
      ext j
      rw [Finset.sum_apply']
      simp [F16.simpleRoot, Finsupp.single_apply]
    nth_rewrite 1 [h4]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
  linarith

variable {mk : B → ℕ}

include m in
/-- No point: for `t` prime to the marks and smaller than `1 +` their sum, `chi` of the whole arrangement is zero at `t`. -/
theorem wh_zero_of_lt {t : ℕ} (ht0 : t ≠ 0) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) (ht : t < 1 + ∑ i, mk i) :
    (L98.wh (PRINTBR.fixSp cs) (IX cs ⊤) ⊤).eval (t : ℤ) = 0 := by
  have : NeZero t := ⟨ht0⟩
  have hf := top_flat cs
  rw [wh_eval m t hm hmp hmax hco hf (fun r hr => IX_refl hr), pts_eq t hf]
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy
  have ht : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
  have hP := (core Φ ht hm hmp hmax (fun i => Nat.isCoprime_iff_coprime.mpr (hco i)) (L93Glue.lift t y)).2
  have hd := mf_dim m t y
  rw [hy, finrank_top, Module.finrank_finsupp_self] at hd
  rcases hP with ⟨S, h2, h3⟩ | ⟨S, h2, h3⟩
  · have h4 : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    have h5 : 1 + ∑ i ∈ S, mk i ≤ t := by exact_mod_cast h3
    rw [h4] at h5; omega
  · have := Finset.card_le_univ S; omega

end one

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B)
  {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1)
  {Φ' : Datum K}

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K
local notation "BK" => F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K)

variable (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

/-- The extension by zero. -/
noncomputable def xt (K : Set B) (c : K → ℤ) : B → ℤ := fun i => if h : i ∈ K then c ⟨i, h⟩ else 0

omit [Fintype (F13.restrictMatrix M K).Group] in
theorem emb_sv (c : K → ℤ) : emb (sv (fun i : K => s i) c) = sv s (xt K c) := by
  ext j
  rw [sv_apply]
  by_cases h : j ∈ K
  · rw [show emb (sv (fun i : K => s i) c) j = sv (fun i : K => s i) c ⟨j, h⟩ from emb_in K _ ⟨j, h⟩, sv_apply]
    simp [xt, h]
  · rw [emb_out K _ h]; simp [xt, h]

include m m' in
/-- A root of the parabolic system is a root of the large system. -/
theorem xt_mem {c : K → ℤ} (h : c ∈ Φ'.R) : xt K c ∈ Φ.R := by
  obtain ⟨w, i, h1⟩ := (m'.mem c).mp h
  refine (m.mem _).mpr ⟨F13.Para.psi cs K w, i, ?_⟩
  rw [← emb_sv, h1, map_smul]
  congr 1
  have h2 := F13.Para.psi_embed cs K w (F16.simpleRoot i)
  have h3 : emb (F16.simpleRoot i) = α (i : B) := F13.Para.embed_single K i 1
  rw [h3] at h2
  exact h2.symm

omit [Fintype (F13.restrictMatrix M K).Group] in
include hK in
theorem tv_emb (z : K →₀ ℝ) : Bf (tv s mk) (emb z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | single k a =>
    have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
    rw [F13.Para.embed_single]
    have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • α (k : B) := by simp [F16.simpleRoot]
    rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]

include m h0 hm hmax hK hc m' in
/-- A root orthogonal to the highest root is a root of the parabolic system. -/
theorem perp_root {γ : B → ℤ} (hγ : γ ∈ Φ.R) (h : val (Φ.cor (fun i => (mk i : ℤ))) γ = 0) :
    ∃ β ∈ Φ'.R, ∀ i : K, γ i = β i := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs := s0_pos m h0
  obtain ⟨p, hp1, hp2⟩ := perp_mirror m h0 hm hmax K hK hγ h
  obtain ⟨β, hβ, h3⟩ := mirror_root m' hp1
  obtain ⟨y, hy⟩ := perp_range m h0 hm K hK hc ((pr_zero m h0 hm γ).mp h)
  have fe : ∀ u v : K →₀ ℝ, Bf (emb u) (emb v) = BK u v := fun u v => F13.Para.form_embed M K u v
  set u := sv (fun i : K => s i) β with hu
  have hker : ∀ x, BK u x = 0 → BK y x = 0 := by
    intro x hx
    have h4 := (hp2 x).mp ((h3 x).mpr hx)
    rw [← hy, fe] at h4; exact h4
  have huu : BK u u = s0 ^ 2 := bf_self m' (fun i => h0 i) hβ
  have hyy : BK y y = s0 ^ 2 := by rw [← fe, hy]; exact bf_self m h0 hγ
  have hs2 : (s0 ^ 2 : ℝ) ≠ 0 := (pow_pos hs 2).ne'
  set c := BK u y / s0 ^ 2 with hcdef
  have hcu : BK u y = c * s0 ^ 2 := by rw [hcdef]; field_simp
  have h5 : BK u (y - c • u) = 0 := by rw [map_sub, map_smul, smul_eq_mul, huu, hcu]; ring
  have h6 : y - c • u = 0 := by
    by_contra hne
    have h7 := F16.Glue.geometricForm_pos cK (y - c • u) hne
    have h8 : BK (y - c • u) (y - c • u) = 0 := by
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply] at h5 ⊢
      have h9 := hker (y - c • u) (by simp only [map_sub, map_smul]; exact h5)
      simp only [map_sub, map_smul] at h9
      simp only [smul_eq_mul] at h5 h9 ⊢
      linear_combination h9 - c * h5
    linarith
  have h7 : y = c • u := sub_eq_zero.mp h6
  have h8 : c * c = 1 := by
    rw [h7] at hyy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, huu] at hyy
    exact mul_right_cancel₀ hs2 (by linarith)
  have h9 : ∀ i : K, (γ i : ℝ) = c * β i := by
    intro i
    have h10 := DFunLike.congr_fun hy (i : B)
    rw [emb_in, h7, sv_apply, Finsupp.smul_apply, hu, sv_apply, smul_eq_mul] at h10
    exact mul_right_cancel₀ (m.pos (i : B)).ne' (by rw [← h10]; ring)
  rcases mul_self_eq_one_iff.mp h8 with h10 | h10
  · exact ⟨β, hβ, fun i => by have := h9 i; rw [h10, one_mul] at this; exact_mod_cast this⟩
  · refine ⟨-β, neg_mem Φ' hβ, fun i => ?_⟩
    have := h9 i; rw [h10, neg_one_mul] at this
    rw [Pi.neg_apply]; exact_mod_cast this

include m h0 hm hmp hmax hK hc m' hm' hmp' hmax' in
/-- **The bridge.** -/
theorem perp : L98N.Perp Φ (fun i => (mk i : ℤ)) (xt K (fun i => (mk' i : ℤ))) K.toFinset := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have S := sim m h0
  have hs := s0_pos m h0
  have hx := xt_mem m K m' hm'
  exact {
    S := S
    mem := hm
    one := fun i => by have := hmp i; omega
    max := hmax
    K_iff := fun i => by
      rw [Set.mem_toFinset, L98N.ip_e, pr_zero m h0 (Φ.simple_mem i), sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_eq_zero,
        or_iff_right hs.ne', hK]
      rfl
    K_card := by rw [Set.toFinset_card]; exact hc
    mem' := hx
    orth := by
      rw [L98N.ip_root S hm, pr_zero m h0 hm, ← emb_sv]
      exact tv_emb K hK _
    one' := fun i hi => by
      have h1 : i ∈ K := Set.mem_toFinset.mp hi
      have := hmp' ⟨i, h1⟩
      simp only [xt, h1, dite_true]; omega
    max' := fun γ hγ h i hi => by
      have h1 : i ∈ K := Set.mem_toFinset.mp hi
      rw [L98N.ip_root S hm] at h
      obtain ⟨β, hβ, h2⟩ := perp_root m h0 hm hmax K hK hc m' hγ h
      have h3 := h2 ⟨i, h1⟩
      simp only [xt, h1, dite_true]
      rw [h3]; exact hmax' β hβ _ }

omit [DecidableEq B] in
theorem sum_xt (c : K → ℤ) : ∑ i, xt K c i = ∑ i, c i := by
  rw [← Finset.sum_subset (Finset.subset_univ K.toFinset) (fun i _ hi => by simp only [xt, Set.mem_toFinset.not.mp hi, dite_false]),
    Finset.sum_subtype K.toFinset (p := fun i => i ∈ K) (fun i => Set.mem_toFinset) (xt K c)]
  exact Finset.sum_congr rfl fun i _ => by simp [xt]

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- **The number `q`.** Each mark is at most `q`, `1 + ∑ m'_i = 4 q - 6`, `q (10 - n) = 12`, each `m'_i` divides `2 q`. -/
theorem q_exists : ∃ q : ℕ, (∀ i, mk i ≤ q) ∧ ((1 + ∑ i, mk' i : ℕ) : ℤ) = 4 * q - 6 ∧ (q : ℤ) * (10 - Fintype.card B) = 12 ∧ ∀ i, mk' i ∣ 2 * q := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have S := sim m h0
  have H := perp m h0 hm hmp hmax K hK hc m' hm' hmp' hmax'
  obtain ⟨w, _, h2, h3, h4, h5⟩ := H.numbers (lam := -l) (Finset.mem_filter.mpr ⟨neg_mem Φ hl, by rw [map_neg, L98N.ip_root S hm, hp]; norm_num⟩)
  rw [sum_xt] at h2
  have hw0 : 0 < w := by obtain ⟨i⟩ := hB; have := h5 i; have := hmp i; push_cast at *; omega
  have hs : (0 : ℤ) ≤ ∑ i, (mk' i : ℤ) := Finset.sum_nonneg fun i _ => by omega
  -- `w` is even
  have he : Even w := by
    by_contra ho
    obtain ⟨a, ha⟩ := (Int.even_mul.mp (show Even (w * (10 - (Fintype.card B : ℤ))) by rw [h3]; decide)).resolve_left ho
    have k1 : w * a = 12 := by rw [ha] at h3; linarith
    obtain ⟨b, hb⟩ := (Int.even_mul.mp (show Even (w * a) by rw [k1]; decide)).resolve_left ho
    have k2 : w * b = 6 := by rw [hb] at k1; linarith
    obtain ⟨c, hc'⟩ := (Int.even_mul.mp (show Even (w * b) by rw [k2]; decide)).resolve_left ho
    have k3 : w * c = 3 := by rw [hc'] at k2; linarith
    have k4 : 1 ≤ c := by
      by_contra hc2
      have : w * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le (by omega)
      omega
    have k5 : w ≤ 3 := by rw [← k3]; exact le_mul_of_one_le_right hw0.le k4
    linarith
  obtain ⟨q, hq⟩ := he
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = r := ⟨q.toNat, by omega⟩
  refine ⟨r, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · have := h5 i; push_cast at this; omega
  · push_cast; linarith
  · rw [hq] at h3; linarith
  · have := h4 i (Set.mem_toFinset.mpr i.2)
    simp only [xt, i.2, dite_true] at this
    have h6 : ((mk' i : ℕ) : ℤ) ∣ ((2 * r : ℕ) : ℤ) := by push_cast; rw [two_mul, ← hq]; exact this
    exact_mod_cast h6

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- **The upper bound of the count.** If more than `n - 4` numbers are good, then `C = 0`, and `chi(θ^⊥)` is zero at zero, which is false. -/
theorem count_le (h4 : 4 ≤ Fintype.card B) (T : Finset ℕ) (hT : ∀ t ∈ T, (∀ i, mk i < t) ∧ (∀ i, Nat.Coprime t (mk' i)) ∧ t < 1 + ∑ i, mk' i) :
    T.card + 4 ≤ Fintype.card B := by
  by_contra hcon
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hf := top_flat cK
  obtain ⟨f, hf1, hf2⟩ : ∃ f : (F13.restrictMatrix M K).Group → Submodule ℝ (K →₀ ℝ), (∀ r ∈ IX cK ⊤, f r = PRINTBR.fixSp cK r) ∧ ∀ r, r ∉ IX cK ⊤ → f r = ⊤ :=
    ⟨fun r => if r ∈ IX cK ⊤ then PRINTBR.fixSp cK r else ⊤, fun r hr => ite_eq_left hr, fun r hr => ite_eq_right hr⟩
  have hfI : ∀ S ⊆ IX cK ⊤, S.inf f = S.inf (PRINTBR.fixSp cK) := fun S hS => Finset.inf_congr rfl fun r hr => hf1 r (hS hr)
  have hdim : ∀ r, Module.finrank ℝ (K →₀ ℝ) ≤ Module.finrank ℝ (f r) + 1 := fun r => by
    by_cases hr : r ∈ IX cK ⊤
    · rw [hf1 r hr]; exact L98Q.mirror_dim m' (IX_refl hr)
    · rw [hf2 r hr, finrank_top]; omega
  set P := LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))) with hP
  have hdeg : (L98.whIn (PRINTBR.fixSp cK) (IX cK ⊤) ⊤ P).natDegree ≤ Fintype.card B - 4 := by
    refine L98Q.whIn_deg _ _ _ _ _ fun S hS h => ?_
    have h5 := L98Q.codim_three f hdim (IX cK ⊤) ⊤ P (not_top m h0 hm K hK hc hl hp) (fun i hi j hj => by
      rw [hf1 i hi, hf1 j hj]; exact codim_two m h0 hm hmax K hK hc hl hp (IX_refl hi) (IX_refl hj)) S hS (by rw [hfI S hS]; exact h)
    rw [hfI S hS, finrank_top, Module.finrank_finsupp_self] at h5
    omega
  have hzero : L98.whIn (PRINTBR.fixSp cK) (IX cK ⊤) ⊤ P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image fun t : ℕ => (t : ℤ)) ?_ ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h5, h6, h7⟩ := hT t ht
      have ht0 : t ≠ 0 := by obtain ⟨i⟩ := hB; have := h5 i; omega
      have : NeZero t := ⟨ht0⟩
      exact whIn_zero m' t hm' hmp' hmax' h6 hf (fun r hr => IX_refl hr) (weight m h0 hm hmax K hK hc hl hp h5)
        (wh_zero_of_lt m' ht0 hm' hmp' hmax' h6 h7)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective]; omega
  have h5 := congrArg (Polynomial.eval 0) (L98.section_identity (PRINTBR.fixSp cK) (IX cK ⊤) ⊤ (BK (sv (fun i : K => s i) (cf K mk l))))
  rw [← hP, hzero, mul_zero, add_zero, eval_mul, eval_X, zero_mul] at h5
  refine L98.wh_ne_zero f hdim (IX cK ⊤) ⊤ (fun r hr => by rw [hf1 r hr]; exact (Finset.mem_filter.mp hr).2.2) ?_ ?_
  · rw [hfI _ le_rfl]; exact all_mirrors m'
  · have h6 : L98.wh f (IX cK ⊤) ⊤ = L98.wh (PRINTBR.fixSp cK) (IX cK ⊤) ⊤ := by
      unfold L98.wh
      exact Finset.sum_congr rfl fun S hS => by rw [hfI S (Finset.mem_powerset.mp hS)]
    rw [h6]; exact h5.symm

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- **The count.** `Mx` is the greatest mark. The numbers `t` with `Mx < t < 1 + ∑ m'_i` that are prime to each `m'_i` are `n - 4`. -/
theorem count {Mx : ℕ} (hMx : ∀ i, mk i ≤ Mx) (hMx' : ∃ i, mk i = Mx) : (TT Mx mk').card + 4 = Fintype.card B := by
  obtain ⟨q, h1, h2, h3, h4⟩ := q_exists m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax'
  have hlow := L98A.count_ge hmp' hc h2 h3 h4
  have hsub : TT q mk' ⊆ TT Mx mk' := by
    intro t ht
    obtain ⟨h5, h6⟩ := Finset.mem_filter.mp ht
    obtain ⟨h7, h8⟩ := Finset.mem_Ioo.mp h5
    obtain ⟨i, hi⟩ := hMx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by have := h1 i; omega, h8⟩, h6⟩
  have hle := Finset.card_le_card hsub
  -- the number of nodes is at least 4
  have hn : 4 ≤ Fintype.card B := by
    by_contra hn
    have hs : Fintype.card K ≤ ∑ i, mk' i := by
      have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : K => 1) (g := mk') fun i _ => hmp' i
      simpa using this
    have h5 : (q : ℤ) * 7 ≤ 12 := by rw [← h3]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h2
    omega
  have hup := count_le m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hn (TT Mx mk') (fun t ht => by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.mp ht
    obtain ⟨h7, h8⟩ := Finset.mem_Ioo.mp h5
    exact ⟨fun i => lt_of_le_of_lt (hMx i) h7, h6, h8⟩)
  omega

end L98K

namespace L98N
open Finset L93Core

variable {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B} {θ θ' : B → ℤ} {K : Finset B} (H : Perp Φ θ θ' K)

namespace Perp

/-- The roots orthogonal to `θ`. -/
def P0 (Φ : Datum B) (θ : B → ℤ) : Finset (B → ℤ) := Φ.R.filter (fun γ => ip Φ θ γ = 0)

include H

theorem P0_st {δ : B → ℤ} (hδ : δ ∈ Φ.R) (h0 : ip Φ θ δ = 0) : ∀ γ ∈ P0 Φ θ, rf Φ δ γ ∈ P0 Φ θ := by
  intro γ hγ
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨rf_mem Φ hδ h1, by rw [fun_rf H.S hδ, h0, mul_zero, sub_zero, h2]⟩

theorem P0_eq {i : B} (hi : i ∈ K) : ∑ γ ∈ P0 Φ θ, ip Φ (e i) γ ^ 2 = ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 :=
  same H.S H.mem' (H.P0_st H.mem' H.orth) (fun j hj => H.P0_st (Φ.simple_mem j) (H.K_orth (by by_contra h; exact hj (H.supp' j h)))) i
    (by have := H.one' i hi; omega)

/-- The second moment of a vector orthogonal to `θ` over the roots orthogonal to `θ`. -/
theorem P0_quad {x : B → ℤ} (h : ip Φ θ x = 0) : 2 * ∑ γ ∈ P0 Φ θ, ip Φ x γ ^ 2 = ip Φ x x * ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := by
  have h1 : ∀ γ ∈ P0 Φ θ, ip Φ x γ ^ 2 = ∑ i, x i * (ip Φ x γ * ip Φ (e i) γ) := fun γ _ => by
    rw [pow_two]; nth_rewrite 2 [ip_left x γ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  have h2 : ∀ i, 2 * ∑ γ ∈ P0 Φ θ, x i * (ip Φ x γ * ip Φ (e i) γ) = x i * ip Φ (e i) x * ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := by
    intro i
    by_cases hi : i ∈ K
    · have h3 := pairing H.S (Φ.simple_mem i) (H.P0_st (Φ.simple_mem i) (H.K_orth hi)) (ip Φ x)
      rw [H.P0_eq hi] at h3
      rw [← Finset.mul_sum, ip_comm H.S (e i) x, mul_assoc, ← h3]; ring
    · rw [H.supp h i hi]; simp
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, ← ip_left]

/-- The number of roots orthogonal to `θ`. -/
theorem P0_card : 4 * ((P0 Φ θ).card : ℤ) = K.card * ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := by
  have S := H.S
  have h1 : ∀ γ ∈ P0 Φ θ, (2 : ℤ) = ∑ k ∈ K, γ k * ip Φ (e k) γ := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    rw [← ip_self S g1, ip_left, ← Finset.sum_subset (Finset.subset_univ K) (fun i _ hi => by rw [H.supp g2 i hi, zero_mul])]
  have h2 : ∑ γ ∈ P0 Φ θ, (2 : ℤ) = 2 * (P0 Φ θ).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : ∀ k ∈ K, 2 * ∑ γ ∈ P0 Φ θ, γ k * ip Φ (e k) γ = ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := by
    intro k hk
    have h4 := pairing S (Φ.simple_mem k) (H.P0_st (Φ.simple_mem k) (H.K_orth hk)) (co k)
    have e2 : co k (Pi.single k 1) = 1 := by simp [co]
    rw [e2, one_mul, H.P0_eq hk] at h4
    exact h4
  have h5 : 2 * ∑ γ ∈ P0 Φ θ, (2 : ℤ) = K.card * ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := by
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
  rw [h2] at h5
  linarith

/-- **A sum of two roots.** `l1`, `l2` are orthogonal roots with product `-1` with `θ`, and there are at most 8 nodes. Then `l1 - l2` is a sum of two roots
orthogonal to `θ`. -/
theorem two_sum (hn : Fintype.card B ≤ 8) {l1 l2 : B → ℤ} (h1 : l1 ∈ Φ.R) (h2 : l2 ∈ Φ.R) (p1 : ip Φ θ l1 = -1) (p2 : ip Φ θ l2 = -1)
    (p3 : ip Φ l1 l2 = 0) : ∃ δ ∈ Φ.R, ip Φ θ δ = 0 ∧ l1 - l2 - δ ∈ Φ.R ∧ ip Φ θ (l1 - l2 - δ) = 0 := by
  have S := H.S
  have p3' : ip Φ l2 l1 = 0 := by rw [ip_comm S, p3]
  set x := l1 - l2 with hx
  have hθx : ip Φ θ x = 0 := by rw [hx, map_sub, p1, p2]; norm_num
  have hxx : ip Φ x x = 4 := by
    simp only [hx, map_sub, LinearMap.sub_apply, ip_self S h1, ip_self S h2, p3, p3']; norm_num
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ ∈ P0 Φ θ, 2 ≤ ip Φ x δ := by
    by_contra! hc
    have h3 : ∀ γ ∈ P0 Φ θ, ip Φ x γ ^ 2 ≤ 1 := by
      intro γ hγ
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
      have h4 := hc γ hγ
      have h5 := hc (-γ) (Finset.mem_filter.mpr ⟨neg_mem Φ g1, by rw [map_neg, g2, neg_zero]⟩)
      rw [map_neg] at h5
      nlinarith
    have h4 : ∑ γ ∈ P0 Φ θ, ip Φ x γ ^ 2 ≤ (P0 Φ θ).card := by
      have := Finset.sum_le_sum h3
      simpa using this
    have h5 := H.P0_quad hθx
    have h6 := H.P0_card
    rw [hxx] at h5
    have h7 : 0 < ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := by
      have h8 := Finset.single_le_sum (f := fun γ => ip Φ θ' γ ^ 2) (fun γ _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨H.mem', H.orth⟩ : θ' ∈ P0 Φ θ)
      simp only [ip_self S H.mem'] at h8
      change _ ≤ ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 at h8
      linarith
    have h9 : (K.card : ℤ) ≤ 7 := by have := H.K_card; omega
    have h10 : (K.card : ℤ) * ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 ≤ 7 * ∑ γ ∈ P0 Φ θ, ip Φ θ' γ ^ 2 := mul_le_mul_of_nonneg_right h9 h7.le
    linarith
  obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hδ
  have e0 : ip Φ x δ = ip Φ l1 δ - ip Φ l2 δ := by rw [hx, map_sub, LinearMap.sub_apply]
  have n1 : δ ≠ l1 := fun h => by rw [h, p1] at g2; omega
  have n2 : δ ≠ -l2 := fun h => by rw [h, map_neg, p2] at g2; omega
  have k1 := ip_le S h1 g1 n1
  have k2 := ip_ge S h2 g1 n2
  have k3 : ip Φ l1 δ = 1 := by omega
  have k4 : ip Φ l2 δ = -1 := by omega
  refine ⟨δ, g1, g2, ?_, by rw [map_sub, hθx, g2]; norm_num⟩
  have m1 := rf_mem Φ g1 h1
  rw [rf_eq S g1, ip_comm S δ l1, k3, one_smul] at m1
  have m2 := rf_mem Φ h2 m1
  rw [rf_eq S h2, map_sub, p3', k4, zero_sub, neg_neg, one_smul] at m2
  rwa [hx, show l1 - l2 - δ = l1 - δ - l2 by abel]

end Perp
end L98N

namespace L98T
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F L98G L98H L98K
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

section general
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}

include m in
/-- The bound, for the Whitney sum: a value that is not zero needs the weight of `dim X + 1` marks, the mark one of the extra node included. -/
theorem wh_bound {t : ℕ} (ht0 : t ≠ 0) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (h : (L98.wh (PRINTBR.fixSp cs) (IX cs X) X).eval (t : ℤ) ≠ 0) :
    (∃ S : Finset B, Module.finrank ℝ X ≤ S.card ∧ 1 + ∑ i ∈ S, mk i ≤ t) ∨
    (∃ S : Finset B, Module.finrank ℝ X + 1 ≤ S.card ∧ ∑ i ∈ S, mk i ≤ t) := by
  have : NeZero t := ⟨ht0⟩
  rw [wh_eval m t hm hmp hmax hco hX (fun r hr => IX_refl hr), pts_eq t hX] at h
  have h1 : (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).Nonempty := by
    rw [← Finset.card_pos]; exact Nat.pos_of_ne_zero (by exact_mod_cast h)
  obtain ⟨y, hy⟩ := h1
  have hy' := (Finset.mem_filter.mp hy).2
  have ht : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
  have hP := (core Φ ht hm hmp hmax (fun i => Nat.isCoprime_iff_coprime.mpr (hco i)) (L93Glue.lift t y)).2
  have hd := mf_dim m t y
  rw [hy'] at hd
  rcases hP with ⟨S, h2, h3⟩ | ⟨S, h2, h3⟩
  · exact Or.inl ⟨S, by omega, by exact_mod_cast h3⟩
  · exact Or.inr ⟨S, by omega, by exact_mod_cast h3⟩

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq ι]

/-- The Whitney sum has the leading coefficient one. -/
theorem wh_coeff (f : ι → Submodule F V) (I : Finset ι) (Z : Submodule F V) (h : ∀ i ∈ I, ¬ Z ≤ f i) :
    (L98.wh f I Z).coeff (Module.finrank F Z) = 1 ∧ (L98.wh f I Z).natDegree ≤ Module.finrank F Z := by
  constructor
  · unfold L98.wh
    rw [finsetSum_coeff, Finset.sum_eq_single ∅]
    · rw [Finset.card_empty, pow_zero, one_mul, Finset.inf_empty, inf_top_eq, coeff_X_pow_self]
    · intro S hS hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 : Z ⊓ S.inf f < Z := by
        refine lt_of_le_of_ne inf_le_left fun h2 => h i (Finset.mem_powerset.mp hS hi) ?_
        rw [← h2]; exact inf_le_right.trans (Finset.inf_le hi)
      have h2 := Submodule.finrank_lt_finrank_of_lt h1
      have h3 : ((-1 : ℤ[X]) ^ S.card * X ^ Module.finrank F (Z ⊓ S.inf f : Submodule F V)) =
          C ((-1) ^ S.card) * X ^ Module.finrank F (Z ⊓ S.inf f : Submodule F V) := by simp
      rw [h3, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro h1; exact absurd (Finset.empty_mem_powerset I) h1
  · unfold L98.wh
    refine natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
    have h3 : ((-1 : ℤ[X]) ^ S.card * X ^ Module.finrank F (Z ⊓ S.inf f : Submodule F V)) =
        C ((-1) ^ S.card) * X ^ Module.finrank F (Z ⊓ S.inf f : Submodule F V) := by simp
    rw [h3]
    exact (natDegree_C_mul_X_pow_le _ _).trans (Submodule.finrank_mono inf_le_left)

/-- If no plane (and not the space itself) cuts `Z` down into `H`, each flat in `H` has codimension at least 2. -/
theorem codim_two' (f : ι → Submodule F V) (hf : ∀ i, Module.finrank F V ≤ Module.finrank F (f i) + 1) (I : Finset ι) (Z H : Submodule F V)
    (h0 : ¬ Z ≤ H) (h1 : ∀ i ∈ I, ¬ Z ⊓ f i ≤ H) :
    ∀ S ⊆ I, Z ⊓ S.inf f ≤ H → Module.finrank F (Z ⊓ S.inf f : Submodule F V) + 2 ≤ Module.finrank F Z := by
  intro S hS h
  obtain ⟨T, h3, h4, h5⟩ := L98Q.flat_two f hf Z S
  rw [← h4] at h
  by_contra hc
  have h6 : T.card ≤ 1 := by omega
  rcases T.eq_empty_or_nonempty with h7 | ⟨i, hi⟩
  · rw [h7, Finset.inf_empty, inf_top_eq] at h; exact h0 h
  · have h7 : T = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => Finset.card_le_one.mp h6 j hj i hi⟩
    rw [h7, Finset.inf_singleton] at h
    exact h1 i (hS (h3 (by rw [h7]; exact Finset.mem_singleton_self i))) h

end general

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B)
  {l1 l2 : B → ℤ} (hl1 : l1 ∈ Φ.R) (hl2 : l2 ∈ Φ.R) (hp1 : val (Φ.cor (fun i => (mk i : ℤ))) l1 = -1)
  (hp2 : val (Φ.cor (fun i => (mk i : ℤ))) l2 = -1) (h12 : val (Φ.cor l1) l2 = 0)
  {Φ' : Datum K}

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K
local notation "BK" => F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K)

variable (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

omit [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hK hc in
/-- The restriction to the nodes of `θ^⊥` of a vector orthogonal to `θ`. -/
theorem emb_perp {x : B → ℤ} (hx : Bf (tv s mk) (sv s x) = 0) : emb (sv (fun i : K => s i) (fun i => x i)) = sv s x := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy⟩ := perp_range m h0 hm K hK hc hx
  rw [← hy]; congr 1; ext i
  rw [sv_apply, ← emb_in K y i, hy, sv_apply]

/-- The flat on which `θ`, `l1`, `l2` vanish. -/
noncomputable abbrev XA3 (M : CoxeterMatrix B) (s : B → ℝ) (mk : B → ℕ) (l1 l2 : B → ℤ) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterMatrix.geometricForm M (tv s mk)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s l1)) ⊓
    LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s l2))

include m in
theorem a3_flat {β γ δ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hδ : δ ∈ Φ.R) :
    P2T1.IsFlat cs (LinearMap.ker (Bf (sv s β)) ⊓ LinearMap.ker (Bf (sv s γ)) ⊓ LinearMap.ker (Bf (sv s δ))) := by
  obtain ⟨r1, h1, h2⟩ := root_mirror m hβ
  obtain ⟨r2, h3, h4⟩ := root_mirror m hγ
  obtain ⟨r3, h5, h6⟩ := root_mirror m hδ
  refine ⟨{r1, r2, r3}, by simp [h1, h3, h5], ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Submodule.mem_iInf, forall_eq_or_imp, forall_eq]
  rw [Submodule.mem_inf, Submodule.mem_inf, and_assoc]
  exact and_congr (h2 x).symm (and_congr (h4 x).symm (h6 x).symm)

/-- The root `l1 + θ + l2`, orthogonal to `θ`. -/
def dl (mk : B → ℕ) (l1 l2 : B → ℤ) : B → ℤ := l1 + (fun i => (mk i : ℤ)) + l2

/-! #### Integer facts -/

theorem int_one {u v : ℤ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (hv1 : -1 ≤ v) (hv2 : v ≤ 1) {c0 c1 : ℝ}
    (e1 : (u : ℝ) + v = 2 * c0 + c1) (e2 : (u : ℝ) - v = 2 * c1) (e3 : (2 : ℝ) = c0 * (u + v) + c1 * u) : c1 = 0 := by
  interval_cases u <;> interval_cases v <;> push_cast at e1 e2 e3 <;> linarith

theorem int_two {u v : ℤ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (hv1 : -1 ≤ v) (hv2 : v ≤ 1) {a b : ℝ}
    (e1 : (1 : ℝ) = 2 * a + b * (u + v)) (e2 : (u : ℝ) = a * (u + v) + 2 * b) (e3 : (2 : ℝ) = b * (u - v)) : False := by
  interval_cases u <;> interval_cases v <;> push_cast at e1 e2 e3 <;> linarith

include m h0 hm hl1 hl2 hp1 hp2 h12 in
theorem dl_mem (hB : Nonempty B) : dl mk l1 l2 ∈ Φ.R ∧ val (Φ.cor (fun i => (mk i : ℤ))) (dl mk l1 l2) = 0 := by
  have h1 := Φ.refl_mem _ hm _ hl1
  rw [hp1, neg_one_smul, sub_neg_eq_add] at h1
  have h2 := Φ.refl_mem _ hl2 _ h1
  rw [val_add, pr_symm m h0 hl2 hl1, h12, pr_symm m h0 hl2 hm, hp2, zero_add, neg_one_smul, sub_neg_eq_add] at h2
  exact ⟨h2, by unfold dl; rw [val_add, val_add, hp1, hp2, Φ.cor_self _ hm]; norm_num⟩

theorem sv_add (s : B → ℝ) (c d : B → ℤ) : sv s (c + d) = sv s c + sv s d := by
  ext j; simp only [Finsupp.add_apply, sv_apply, Pi.add_apply]; push_cast; ring

include m h0 hm hl1 hl2 hp1 hp2 h12 in
/-- The products with `l1 + θ + l2` and `l1 - l2`, in the scale of the form. -/
theorem prods (hB : Nonempty B) : 2 * Bf (sv s (dl mk l1 l2)) (sv s (dl mk l1 l2)) = 2 * s0 ^ 2 ∧ 2 * Bf (sv s (dl mk l1 l2)) (sv s (l1 - l2)) = 0 ∧
    2 * Bf (sv s l1) (sv s (dl mk l1 l2)) = s0 ^ 2 ∧ 2 * Bf (sv s l1) (sv s (l1 - l2)) = 2 * s0 ^ 2 ∧
    Bf (tv s mk) (sv s (dl mk l1 l2)) = 0 ∧ Bf (tv s mk) (sv s (l1 - l2)) = 0 := by
  obtain ⟨d1, d2⟩ := dl_mem m h0 hm hl1 hl2 hp1 hp2 h12 hB
  have e0 := bf_self m h0 d1
  have q1 := pr_form m h0 d1 (l1 - l2)
  have q2 := pr_form m h0 hl1 (dl mk l1 l2)
  have q3 := pr_form m h0 hl1 (l1 - l2)
  have hs1 : val (Φ.cor (dl mk l1 l2)) l1 = 1 := by
    rw [pr_symm m h0 d1 hl1]; unfold dl; rw [val_add, val_add, Φ.cor_self _ hl1, pr_symm m h0 hl1 hm, hp1, h12]; norm_num
  have hs2 : val (Φ.cor (dl mk l1 l2)) l2 = 1 := by
    rw [pr_symm m h0 d1 hl2]; unfold dl; rw [val_add, val_add, Φ.cor_self _ hl2, pr_symm m h0 hl2 hm, hp2, pr_symm m h0 hl2 hl1, h12]; norm_num
  rw [val_sub, hs1, hs2] at q1
  rw [pr_symm m h0 hl1 d1, hs1] at q2
  rw [val_sub, Φ.cor_self _ hl1, h12] at q3
  refine ⟨by rw [e0], by rw [← q1]; simp, by rw [← q2]; simp, by rw [← q3]; norm_num, (pr_zero m h0 hm _).mp d2, (pr_zero m h0 hm _).mp ?_⟩
  rw [val_sub, hp1, hp2]; norm_num

include m h0 hm hl1 hl2 hp1 hp2 in
/-- The products with a root orthogonal to `θ`. -/
theorem prods_root (hB : Nonempty B) {β : B → ℤ} (hβ : β ∈ Φ.R) (h : Bf (tv s mk) (sv s β) = 0) :
    ∃ u v : ℤ, -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧ 2 * Bf (sv s β) (sv s l1) = u * s0 ^ 2 ∧ 2 * Bf (sv s β) (sv s l2) = v * s0 ^ 2 ∧
      2 * Bf (sv s β) (sv s (dl mk l1 l2)) = (u + v) * s0 ^ 2 ∧ 2 * Bf (sv s β) (sv s (l1 - l2)) = (u - v) * s0 ^ 2 ∧
      2 * Bf (sv s β) (sv s β) = 2 * s0 ^ 2 := by
  have h1 := (pr_zero m h0 hm β).mpr h
  have key : ∀ l ∈ Φ.R, val (Φ.cor (fun i => (mk i : ℤ))) l = -1 → -1 ≤ val (Φ.cor β) l ∧ val (Φ.cor β) l ≤ 1 := by
    intro l hl hp
    refine ⟨pr_ge m h0 hβ hl fun e => ?_, pr_le m h0 hβ hl fun e => ?_⟩
    · rw [e, val_neg, h1] at hp; norm_num at hp
    · rw [e, h1] at hp; norm_num at hp
  obtain ⟨a1, a2⟩ := key l1 hl1 hp1
  obtain ⟨a3, a4⟩ := key l2 hl2 hp2
  have q1 := pr_form m h0 hβ l1
  have q2 := pr_form m h0 hβ l2
  have q3 := pr_form m h0 hβ (dl mk l1 l2)
  have q4 := pr_form m h0 hβ (l1 - l2)
  have h2 : val (Φ.cor β) (fun i => (mk i : ℤ)) = 0 := by rw [pr_symm m h0 hβ hm, h1]
  refine ⟨_, _, a1, a2, a3, a4, q1.symm, q2.symm, ?_, ?_, by rw [bf_self m h0 hβ]⟩
  · rw [← q3]; unfold dl; rw [val_add, val_add, h2]; push_cast; ring
  · rw [← q4, val_sub]; push_cast; ring

/-- The plane of `l1 + θ + l2` in the space of `θ^⊥`. -/
noncomputable abbrev Yd (M : CoxeterMatrix B) (K : Set B) [Fintype K] (s : B → ℝ) (mk : B → ℕ) (l1 l2 : B → ℤ) : Submodule ℝ (K →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K) (sv (fun i : K => s i) (fun i => dl mk l1 l2 i)))

omit [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hK hc in
theorem bk_perp {x : B → ℤ} (hx : Bf (tv s mk) (sv s x) = 0) (y : K →₀ ℝ) :
    BK (sv (fun i : K => s i) (fun i => x i)) y = Bf (sv s x) (emb y) := by
  have fe : ∀ u v : K →₀ ℝ, Bf (emb u) (emb v) = BK u v := fun u v => F13.Para.form_embed M K u v
  rw [← fe, emb_perp m h0 hm K hK hc hx]

include m h0 hm hK hc hl1 hl2 hp1 hp2 h12 in
/-- On `Y` the planes of `2 l1 + θ` and of `l1 - l2` are equal. -/
theorem ker_eq : Yd M K s mk l1 l2 ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l1))) =
    Yd M K s mk l1 l2 ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (fun i => (l1 - l2) i))) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, _, _, _, p5, p6⟩ := prods m h0 hm hl1 hl2 hp1 hp2 h12 hB
  ext x
  rw [Submodule.mem_inf, Submodule.mem_inf]
  refine and_congr_right fun hx => ?_
  have h1 : Bf (sv s (dl mk l1 l2)) (emb x) = 0 := by rw [← bk_perp m h0 hm K hK hc p5]; exact hx
  have h2 := tv_emb (s := s) (mk := mk) K hK x
  have h3 : sv s (dl mk l1 l2) = sv s l1 + tv s mk + sv s l2 := by unfold dl; rw [sv_add, sv_add]
  rw [h3, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h2, add_zero] at h1
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ker_cf m h0 hm K hK hc hl1 hp1 x, bk_perp m h0 hm K hK hc p6, sv_sub, map_sub, LinearMap.sub_apply]
  constructor <;> intro h4 <;> linarith

include m h0 hm hmax hK hc hl1 hl2 hp1 hp2 h12 in
/-- A mirror of `θ^⊥` that contains the cut contains `Y`. -/
theorem hY {p : (F13.restrictMatrix M K).Group} (hp : (cK).IsReflection p)
    (h : Yd M K s mk l1 l2 ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l1))) ≤ PRINTBR.fixSp cK p) : Yd M K s mk l1 l2 ≤ PRINTBR.fixSp cK p := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs := pow_pos (s0_pos m h0) 2
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := prods m h0 hm hl1 hl2 hp1 hp2 h12 hB
  obtain ⟨β, hβ, g1, g2⟩ := mirror_perp m h0 hm hmax K hK hp
  obtain ⟨u, v, a1, a2, a3, a4, q1, q2, q3, q4, q5⟩ := prods_root m h0 hm hl1 hl2 hp1 hp2 hB hβ g1
  let f : Fin 2 → (K →₀ ℝ) →ₗ[ℝ] ℝ := ![(Bf (sv s (dl mk l1 l2))).comp emb, (Bf (sv s l1)).comp emb]
  have h7 : (Bf (sv s β)).comp emb ∈ Submodule.span ℝ (Set.range f) := by
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have e1 : Bf (sv s (dl mk l1 l2)) (emb x) = 0 := hx 0
    have e2 : Bf (sv s l1) (emb x) = 0 := hx 1
    exact (g2 x).mp (h ⟨(bk_perp m h0 hm K hK hc p5 x).trans e1, (ker_cf m h0 hm K hK hc hl1 hp1 x).mpr e2⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at h7
  obtain ⟨c, h8⟩ := h7
  rw [Fin.sum_univ_two] at h8
  have h9 : ∀ w : B →₀ ℝ, Bf (tv s mk) w = 0 → Bf (sv s β) w = c 0 * Bf (sv s (dl mk l1 l2)) w + c 1 * Bf (sv s l1) w := by
    intro w hw
    obtain ⟨y, rfl⟩ := perp_range m h0 hm K hK hc hw
    exact (LinearMap.congr_fun h8 y).symm
  have k1 := h9 _ p5
  have k2 := h9 _ p6
  have k3 := h9 _ g1
  have c5 := F16.Glue.geometricForm_comm (M := M) (sv s (dl mk l1 l2)) (sv s β)
  have c6 := F16.Glue.geometricForm_comm (M := M) (sv s l1) (sv s β)
  rw [c5, c6] at k3
  have h10 : c 1 = 0 := by
    refine int_one a1 a2 a3 a4 (c0 := c 0) ?_ ?_ ?_
    · apply mul_right_cancel₀ hs.ne'; linear_combination 2 * k1 - q3 + c 0 * p1 + c 1 * p3
    · apply mul_right_cancel₀ hs.ne'; linear_combination 2 * k2 - q4 + c 0 * p2 + c 1 * p4
    · apply mul_right_cancel₀ hs.ne'; linear_combination 2 * k3 - q5 + c 0 * q3 + c 1 * q1
  intro x hx
  have hx' : Bf (sv s (dl mk l1 l2)) (emb x) = 0 := by rw [← bk_perp m h0 hm K hK hc p5]; exact hx
  rw [g2, h9 _ (tv_emb K hK x), h10, zero_mul, add_zero, hx', mul_zero]

include m h0 hm hmax hK hc hl1 hl2 hp1 hp2 h12 in
/-- **No mirror of `θ^⊥` cuts `Y` down into the plane of `l1 - l2`.** -/
theorem codim_one {p : (F13.restrictMatrix M K).Group} (hp : (cK).IsReflection p) :
    ¬ Yd M K s mk l1 l2 ⊓ PRINTBR.fixSp cK p ≤ LinearMap.ker (BK (sv (fun i : K => s i) (fun i => (l1 - l2) i))) := by
  intro h
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs := pow_pos (s0_pos m h0) 2
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := prods m h0 hm hl1 hl2 hp1 hp2 h12 hB
  obtain ⟨β, hβ, g1, g2⟩ := mirror_perp m h0 hm hmax K hK hp
  obtain ⟨u, v, a1, a2, a3, a4, q1, q2, q3, q4, q5⟩ := prods_root m h0 hm hl1 hl2 hp1 hp2 hB hβ g1
  let f : Fin 2 → (K →₀ ℝ) →ₗ[ℝ] ℝ := ![(Bf (sv s (dl mk l1 l2))).comp emb, (Bf (sv s β)).comp emb]
  have h7 : (Bf (sv s l1)).comp emb ∈ Submodule.span ℝ (Set.range f) := by
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have e1 : Bf (sv s (dl mk l1 l2)) (emb x) = 0 := hx 0
    have e2 : Bf (sv s β) (emb x) = 0 := hx 1
    have e3 : x ∈ Yd M K s mk l1 l2 := (bk_perp m h0 hm K hK hc p5 x).trans e1
    have e4 : x ∈ Yd M K s mk l1 l2 ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l1))) := by
      rw [ker_eq m h0 hm K hK hc hl1 hl2 hp1 hp2 h12]
      exact ⟨e3, h ⟨e3, (g2 x).mpr e2⟩⟩
    exact (ker_cf m h0 hm K hK hc hl1 hp1 x).mp e4.2
  rw [Submodule.mem_span_range_iff_exists_fun] at h7
  obtain ⟨c, h8⟩ := h7
  rw [Fin.sum_univ_two] at h8
  have h9 : ∀ w : B →₀ ℝ, Bf (tv s mk) w = 0 → Bf (sv s l1) w = c 0 * Bf (sv s (dl mk l1 l2)) w + c 1 * Bf (sv s β) w := by
    intro w hw
    obtain ⟨y, rfl⟩ := perp_range m h0 hm K hK hc hw
    exact (LinearMap.congr_fun h8 y).symm
  have k1 := h9 _ p5
  have k2 := h9 _ p6
  have k3 := h9 _ g1
  have c5 := F16.Glue.geometricForm_comm (M := M) (sv s (dl mk l1 l2)) (sv s β)
  have c6 := F16.Glue.geometricForm_comm (M := M) (sv s l1) (sv s β)
  rw [c5, c6] at k3
  refine int_two a1 a2 a3 a4 (a := c 0) (b := c 1) ?_ ?_ ?_
  · apply mul_right_cancel₀ hs.ne'; linear_combination 2 * k1 - p3 + c 0 * p1 + c 1 * q3
  · apply mul_right_cancel₀ hs.ne'; linear_combination 2 * k3 - q1 + c 0 * q3 + c 1 * q5
  · apply mul_right_cancel₀ hs.ne'; linear_combination 2 * k2 - p4 + c 0 * p2 + c 1 * q4

include m h0 hm hmp hmax hK hc hl1 hl2 hp1 hp2 h12 m' hm' hmp' hmax' in
/-- **The weight bound.** All marks of `θ^⊥` are one. `l1 - l2` is a sum of two roots of `θ^⊥`, so each coefficient of each conjugate is between `-2` and `2`. -/
theorem weight2 (hone : ∀ i, mk' i = 1) (hn : Fintype.card B ≤ 8) {t : ℕ} (ht : 3 ≤ t) :
    Wt cK (fun i : K => s i) t (fun i => (l1 - l2) i) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have S := sim m h0
  have H := perp m h0 hm hmp hmax K hK hc m' hm' hmp' hmax'
  obtain ⟨δ, h1, h2, h3, h4⟩ := H.two_sum hn hl1 hl2 (by rw [L98N.ip_root S hm, hp1]) (by rw [L98N.ip_root S hm, hp2]) (by rw [L98N.ip_root S hl1, h12])
  rw [L98N.ip_root S hm] at h2 h4
  obtain ⟨β1, g1, g2⟩ := perp_root m h0 hm hmax K hK hc m' h1 h2
  obtain ⟨β2, g3, g4⟩ := perp_root m h0 hm hmax K hK hc m' h3 h4
  have h5 : (fun i : K => (l1 - l2) i) = β1 + β2 := by
    funext i
    have e1 := g2 i; have e2 := g4 i
    simp only [Pi.sub_apply, Pi.add_apply] at *
    omega
  have key : ∀ (w : (F13.restrictMatrix M K).Group), ∀ β ∈ Φ'.R, ∃ e ∈ Φ'.R, sv (fun i : K => s i) e = F16.CoxeterSystem.geometricRepresentation cK w (sv (fun i : K => s i) β) := by
    intro w β hβ
    obtain ⟨v, j, h6⟩ := (m'.mem β).mp hβ
    obtain ⟨e, he⟩ := m'.act (w * v) j
    exact ⟨e, (m'.mem e).mpr ⟨w * v, j, by rw [he, map_smul]⟩, by rw [he, h6, map_smul, map_smul, F16.Glue.geometricRepresentation_mul_apply]⟩
  intro w d hd i hdiv
  obtain ⟨e1, k1, k2⟩ := key w β1 g1
  obtain ⟨e2, k3, k4⟩ := key w β2 g3
  have h7 : d = e1 + e2 := sv_inj m'.pos (by rw [hd, h5, sv_add, sv_add, map_add, k2, k4])
  have b1 := hmax' _ k1 i
  have b2 := hmax' _ (neg_mem Φ' k1) i
  have b3 := hmax' _ k3 i
  have b4 := hmax' _ (neg_mem Φ' k3) i
  rw [hone i] at b1 b2 b3 b4
  simp only [Pi.neg_apply] at b2 b4
  have h8 : d i = e1 i + e2 i := by rw [h7]; rfl
  refine Int.eq_zero_of_abs_lt_dvd hdiv ?_
  rw [abs_lt]; push_cast at *; omega

include m h0 hm hK hc in
theorem X_map (h5 : Bf (tv s mk) (sv s (dl mk l1 l2)) = 0) :
    XA3 M s mk l1 l2 = (Yd M K s mk l1 l2).map emb ⊓ LinearMap.ker (Bf (sv s l1)) := by
  have h3 : sv s (dl mk l1 l2) = sv s l1 + tv s mk + sv s l2 := by unfold dl; rw [sv_add, sv_add]
  apply le_antisymm
  · rintro x ⟨⟨h1, h2⟩, h4⟩
    obtain ⟨y, rfl⟩ := perp_range m h0 hm K hK hc h1
    have g1 : Bf (tv s mk) (emb y) = 0 := h1
    have g2 : Bf (sv s l1) (emb y) = 0 := h2
    have g4 : Bf (sv s l2) (emb y) = 0 := h4
    refine ⟨⟨y, (bk_perp m h0 hm K hK hc h5 y).trans ?_, rfl⟩, h2⟩
    rw [h3, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, g1, g2, g4]; norm_num
  · rintro _ ⟨⟨y, hy, rfl⟩, h2⟩
    have g1 := tv_emb (s := s) (mk := mk) K hK y
    have g2 : Bf (sv s l1) (emb y) = 0 := h2
    have g3 : Bf (sv s (dl mk l1 l2)) (emb y) = 0 := (bk_perp m h0 hm K hK hc h5 y).symm.trans hy
    rw [h3, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, g1, g2, zero_add, zero_add] at g3
    exact ⟨⟨g1, g2⟩, g3⟩

include m h0 hm hmp hmax hK hc hl1 hl2 hp1 hp2 h12 m' hm' hmp' hmax' in
/-- **The flat `ker θ ∩ ker l1 ∩ ker l2` when all marks of `θ^⊥` are one.** Then `n = 6`, and `chi(A^X, t) = (t - 1) ∏ (t - q)`, `3 ≤ q ≤ n - 2`. -/
theorem a3_zero (hone : ∀ i, mk' i = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) :
    Fintype.card B = 6 ∧ ∀ t : ℤ, P2T1.chiX cs μ (XA3 M s mk l1 l2) t = (t - 1) * ∏ q ∈ Finset.Icc 3 (Fintype.card B - 2), (t - (q : ℕ)) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  -- the number of nodes
  have hsum : ∑ i, mk' i = Fintype.card K := by simp [hone]
  obtain ⟨q, _, h2, h3, _⟩ := q_exists m h0 hm hmp hmax K hK hc hl1 hp1 m' hm' hmp' hmax'
  rw [hsum] at h2
  have hn : Fintype.card B = 6 := by
    have h4 : (Fintype.card B : ℤ) = 4 * q - 6 := by rw [← h2]; push_cast; omega
    rw [h4] at h3
    have h5 : (q : ℤ) * (4 - q) = 3 := by linarith
    have h6 : (q : ℤ) < 4 := by
      by_contra h7
      have : (q : ℤ) * (4 - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have h7 : (0 : ℤ) ≤ q := by omega
    generalize (q : ℤ) = r at *
    interval_cases r <;> omega
  refine ⟨hn, ?_⟩
  obtain ⟨d1, d2⟩ := dl_mem m h0 hm hl1 hl2 hp1 hp2 h12 hB
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := prods m h0 hm hl1 hl2 hp1 hp2 h12 hB
  have hs := pow_pos (s0_pos m h0) 2
  set Y := Yd M K s mk l1 l2 with hYdef
  set s' : K → ℝ := fun i => s i with hs'
  -- `Y` is a flat of dimension `n - 2`
  obtain ⟨β, hβ, hβ2⟩ := perp_root m h0 hm hmax K hK hc m' d1 d2
  have hdK : (fun i : K => dl mk l1 l2 i) = β := funext hβ2
  have hYf : P2T1.IsFlat cK Y := by
    obtain ⟨r, hr, h4⟩ := root_mirror m' hβ
    refine ⟨{r}, by simp [hr], ?_⟩
    ext x
    simp only [Finset.mem_singleton, Submodule.mem_iInf, forall_eq]
    rw [h4, ← hdK]; rfl
  have hYd : Module.finrank ℝ Y + 2 = Fintype.card B := by
    have h4 := LinearMap.finrank_range_add_finrank_ker (BK (sv s' (fun i => dl mk l1 l2 i)))
    have h5 : LinearMap.range (BK (sv s' (fun i => dl mk l1 l2 i))) = ⊤ := by
      rw [LinearMap.range_eq_top]
      apply LinearMap.surjective
      intro h6
      have h7 := bf_self m' (fun i => h0 i) hβ
      rw [← hdK, h6, LinearMap.zero_apply] at h7
      exact hs.ne h7
    rw [h5, finrank_top, Module.finrank_self, Module.finrank_finsupp_self] at h4
    change _ + Module.finrank ℝ Y = _ at h4
    omega
  set P := L98.wh (PRINTBR.fixSp cK) (IX cK Y) Y with hP
  have hIX : ∀ r ∈ IX cK Y, ¬ Y ≤ PRINTBR.fixSp cK r := fun r hr => (Finset.mem_filter.mp hr).2.2
  -- the numbers `1, ..., n - 2` are zeros of `P`
  have hPz : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ Fintype.card B → P.eval (t : ℤ) = 0 := by
    intro t h4 h5
    by_contra h6
    rcases wh_bound m' (by omega) hm' hmp' hmax' (fun i => by rw [hone i]; exact Nat.coprime_one_right t) hYf h6 with ⟨S, h7, h8⟩ | ⟨S, h7, h8⟩
    · simp only [hone, Finset.sum_const, smul_eq_mul, mul_one] at h8; omega
    · simp only [hone, Finset.sum_const, smul_eq_mul, mul_one] at h8; omega
  obtain ⟨hc1, hc2⟩ := wh_coeff (PRINTBR.fixSp cK) (IX cK Y) Y hIX
  let T : Finset ℤ := (Finset.Icc 3 (Fintype.card B - 2)).image fun t : ℕ => (t : ℤ)
  have hTc : T.card = Fintype.card B - 4 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hTm : ∀ x ∈ T, ∃ t : ℕ, 3 ≤ t ∧ t + 2 ≤ Fintype.card B ∧ x = t := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h4, h5⟩ := Finset.mem_Icc.mp ht
    exact ⟨t, h4, by omega, rfl⟩
  have h1T : (1 : ℤ) ∉ insert (2 : ℤ) T := by
    intro h; rcases Finset.mem_insert.mp h with h | h
    · norm_num at h
    · obtain ⟨t, h4, _, h5⟩ := hTm 1 h; omega
  have h2T : (2 : ℤ) ∉ T := fun h => by obtain ⟨t, h4, _, h5⟩ := hTm 2 h; omega
  have hPF : P = (Polynomial.X - 1) * (Polynomial.X - C 2) * ∏ x ∈ T, (Polynomial.X - C x) := by
    have h4 : (insert (1 : ℤ) (insert 2 T)).card = Module.finrank ℝ Y := by
      rw [Finset.card_insert_of_notMem h1T, Finset.card_insert_of_notMem h2T, hTc]; omega
    have h5 := L98Q.eq_C_mul_prod (p := P) (insert 1 (insert 2 T)) (by rw [h4]; exact hc2) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact_mod_cast hPz 1 le_rfl (by omega)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact_mod_cast hPz 2 (by omega) (by omega)
      · obtain ⟨t, h6, h7, rfl⟩ := hTm x hx
        exact hPz t (by omega) h7)
    rw [h4, hc1, Finset.prod_insert h1T, Finset.prod_insert h2T] at h5
    rw [h5]; simp only [map_one, one_mul]; ring
  -- the part in the plane of `l1 - l2`
  set H := LinearMap.ker (BK (sv s' (fun i => (l1 - l2) i))) with hH
  obtain ⟨f, hf1, hf2⟩ : ∃ f : (F13.restrictMatrix M K).Group → Submodule ℝ (K →₀ ℝ), (∀ r ∈ IX cK Y, f r = PRINTBR.fixSp cK r) ∧ ∀ r, r ∉ IX cK Y → f r = ⊤ :=
    ⟨fun r => if r ∈ IX cK Y then PRINTBR.fixSp cK r else ⊤, fun r hr => ite_eq_left hr, fun r hr => ite_eq_right hr⟩
  have hfI : ∀ S ⊆ IX cK Y, S.inf f = S.inf (PRINTBR.fixSp cK) := fun S hS => Finset.inf_congr rfl fun r hr => hf1 r (hS hr)
  have hdim : ∀ r, Module.finrank ℝ (K →₀ ℝ) ≤ Module.finrank ℝ (f r) + 1 := fun r => by
    by_cases hr : r ∈ IX cK Y
    · rw [hf1 r hr]; exact L98Q.mirror_dim m' (IX_refl hr)
    · rw [hf2 r hr, finrank_top]; omega
  have hcod : ∀ p, (cK).IsReflection p → ¬ Y ⊓ PRINTBR.fixSp cK p ≤ H := fun p hp => codim_one m h0 hm hmax K hK hc hl1 hl2 hp1 hp2 h12 hp
  have hY0 : ¬ Y ≤ H := by
    obtain ⟨r, hr, _⟩ := root_mirror m' hβ
    exact fun h => hcod r hr (inf_le_left.trans h)
  have hdeg : (L98.whIn (PRINTBR.fixSp cK) (IX cK Y) Y H).natDegree ≤ T.card := by
    refine L98Q.whIn_deg _ _ _ _ _ fun S hS h => ?_
    have h5 := codim_two' f hdim (IX cK Y) Y H hY0 (fun i hi => by rw [hf1 i hi]; exact hcod i (IX_refl hi)) S hS (by rw [hfI S hS]; exact h)
    rw [hfI S hS] at h5
    omega
  have hC := L98Q.eq_C_mul_prod (p := L98.whIn (PRINTBR.fixSp cK) (IX cK Y) Y H) T hdeg (by
    intro x hx
    obtain ⟨t, h6, h7, rfl⟩ := hTm x hx
    have : NeZero t := ⟨by omega⟩
    exact whIn_zero m' t hm' hmp' hmax' (fun i => by rw [hone i]; exact Nat.coprime_one_right t) hYf (fun r hr => IX_refl hr)
      (weight2 m h0 hm hmp hmax K hK hc hl1 hl2 hp1 hp2 h12 m' hm' hmp' hmax' hone (by omega) h6) (hPz t (by omega) h7))
  have hG := L98.last_zero_one (L98.section_identity (PRINTBR.fixSp cK) (IX cK Y) Y (BK (sv s' (fun i => (l1 - l2) i)))) hPF hC (by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
    obtain ⟨t, h6, _, rfl⟩ := hTm x hx
    simp only [eval_sub, eval_X, eval_C, zero_sub, ne_eq, neg_eq_zero]
    exact_mod_cast (by omega : t ≠ 0))
  -- back to `X`
  have hX := a3_flat m hm hl1 hl2
  have h9 := wh_eq m h0 hm hmax K hK hc hl1 hp1 Y (fun p hpr h => hY m h0 hm hmax K hK hc hl1 hl2 hp1 hp2 h12 hpr h) (X_map m h0 hm K hK hc p5)
  intro t
  rw [chiX_eq_wh m hm hmp hmax hμ hX]
  unfold IX
  rw [h9, ker_eq m h0 hm K hK hc hl1 hl2 hp1 hp2 h12]
  change (L98.wh (PRINTBR.fixSp cK) (IX cK Y) (Y ⊓ H)).eval t = _
  rw [hG, Finset.prod_image fun _ _ _ _ h => Nat.cast_injective h]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_prod]

end L98T

namespace L98U
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F L98G L98H L98J L98K L98T
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0)

include m in
theorem conj_root {β : B → ℤ} (hβ : β ∈ Φ.R) (w : W) : ∃ l ∈ Φ.R, sv s l = σ w (sv s β) := by
  obtain ⟨v, j, h1⟩ := (m.mem β).mp hβ
  obtain ⟨l, hl⟩ := m.act (w * v) j
  exact ⟨l, (m.mem l).mpr ⟨w * v, j, by rw [hl, map_smul]⟩, by rw [hl, h1, map_smul, map_smul, F16.Glue.geometricRepresentation_mul_apply]⟩

include m h0 in
theorem val_conj [Nonempty B] {β γ β' γ' : B → ℤ} (hβ : β ∈ Φ.R) (hβ' : β' ∈ Φ.R) (w : W) (e1 : sv s β' = σ w (sv s β))
    (e2 : sv s γ' = σ w (sv s γ)) : val (Φ.cor β') γ' = val (Φ.cor β) γ := by
  have h1 := pr_form m h0 hβ' γ'
  have h2 := pr_form m h0 hβ γ
  rw [e1, e2, F16.Glue.geometricForm_geometricRepresentation] at h1
  have hs := pow_pos (s0_pos m h0) 2
  have : (val (Φ.cor β') γ' : ℝ) = val (Φ.cor β) γ := mul_right_cancel₀ hs.ne' (h1.trans h2.symm)
  exact_mod_cast this

variable {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)

include m h0 hm in

theorem a3_conj (I : Irr Φ) {β1 β2 β3 : B → ℤ} (h1 : β1 ∈ Φ.R) (h2 : β2 ∈ Φ.R) (h3 : β3 ∈ Φ.R)
    (p1 : val (Φ.cor β2) β1 = -1) (p3 : val (Φ.cor β2) β3 = -1) (p13 : val (Φ.cor β1) β3 = 0) :
    ∃ (w : W) (l1 l2 : B → ℤ), l1 ∈ Φ.R ∧ l2 ∈ Φ.R ∧ val (Φ.cor (fun i => (mk i : ℤ))) l1 = -1 ∧ val (Φ.cor (fun i => (mk i : ℤ))) l2 = -1 ∧
      val (Φ.cor l1) l2 = 0 ∧
      (LinearMap.ker (Bf (sv s β2)) ⊓ LinearMap.ker (Bf (sv s β1)) ⊓ LinearMap.ker (Bf (sv s β3))).map (σ w) = XA3 M s mk l1 l2 := by
  have hB : Nonempty B := I.ne
  obtain ⟨w, hw⟩ := root_conj m h0 I h2 hm
  obtain ⟨l1, hl1, e1⟩ := conj_root m h1 w
  obtain ⟨l2, hl2, e2⟩ := conj_root m h3 w
  refine ⟨w, l1, l2, hl1, hl2, ?_, ?_, ?_, ?_⟩
  · rw [val_conj m h0 h2 hm w hw.symm e1, p1]
  · rw [val_conj m h0 h2 hm w hw.symm e2, p3]
  · rw [val_conj m h0 h1 hl1 w e1 e2, p13]
  · ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, ⟨⟨k2, k1⟩, k3⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change Bf (sv s fun i => (mk i : ℤ)) (σ w y) = 0
        rw [← hw, F16.Glue.geometricForm_geometricRepresentation]; exact k2
      · rw [e1, F16.Glue.geometricForm_geometricRepresentation]; exact k1
      · rw [e2, F16.Glue.geometricForm_geometricRepresentation]; exact k3
    · rintro ⟨⟨k2, k1⟩, k3⟩
      refine ⟨σ w⁻¹ x, ⟨⟨?_, ?_⟩, ?_⟩, F16.Glue.geometricRepresentation_apply_inv_apply cs w x⟩
      · rw [← F16.Glue.geometricForm_geometricRepresentation cs w, hw, F16.Glue.geometricRepresentation_apply_inv_apply]; exact k2
      · rw [← F16.Glue.geometricForm_geometricRepresentation cs w, ← e1, F16.Glue.geometricRepresentation_apply_inv_apply]; exact k1
      · rw [← F16.Glue.geometricForm_geometricRepresentation cs w, ← e2, F16.Glue.geometricRepresentation_apply_inv_apply]; exact k3

variable (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B) {Φ' : Datum K}
  (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

include m h0 hm hmp hmax hK hc m' hm' hmp' hmax' in

theorem a3_all (hirr : F16.IsIrreducible M) (hone : ∀ i, mk' i = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {β1 β2 β3 : B → ℤ} (h1 : β1 ∈ Φ.R) (h2 : β2 ∈ Φ.R) (h3 : β3 ∈ Φ.R)
    (p1 : val (Φ.cor β2) β1 = -1) (p3 : val (Φ.cor β2) β3 = -1) (p13 : val (Φ.cor β1) β3 = 0) :
    Fintype.card B = 6 ∧ ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (Bf (sv s β2)) ⊓ LinearMap.ker (Bf (sv s β1)) ⊓ LinearMap.ker (Bf (sv s β3))) t =
      (t - 1) * ∏ q ∈ Finset.Icc 3 (Fintype.card B - 2), (t - (q : ℕ)) := by
  have I := irr_of_model m hirr
  obtain ⟨w, l1, l2, hl1, hl2, q1, q2, q12, hmap⟩ := a3_conj m h0 hm I h1 h2 h3 p1 p3 p13
  obtain ⟨hn, hX⟩ := a3_zero m h0 hm hmp hmax K hK hc hl1 hl2 q1 q2 q12 m' hm' hmp' hmax' hone hμ
  refine ⟨hn, fun t => ?_⟩

  have hchi : P2T1.chiX cs μ ((LinearMap.ker (Bf (sv s β2)) ⊓ LinearMap.ker (Bf (sv s β1)) ⊓ LinearMap.ker (Bf (sv s β3))).map (σ w)) t =
      P2T1.chiX cs μ (LinearMap.ker (Bf (sv s β2)) ⊓ LinearMap.ker (Bf (sv s β1)) ⊓ LinearMap.ker (Bf (sv s β3))) t :=
    HXP2L6AAux.sum_below_tr cs hμ w (a3_flat m h2 h1 h3) (fun z k => z * t ^ k)
  rw [← hchi, hmap]
  exact hX t

include m h0 hm hmp hmax hK hc m' hm' hmp' hmax' in
/-- The count, for an irreducible system: a pair of roots with product `-1` gives the root `l`. -/
theorem count_irr (hirr : F16.IsIrreducible M) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hp : val (Φ.cor β) γ = -1)
    {Mx : ℕ} (hMx : ∀ i, mk i ≤ Mx) (hMx' : ∃ i, mk i = Mx) : (TT Mx mk').card + 4 = Fintype.card B := by
  obtain ⟨w, l, hl, hp', _⟩ := a2_conj m h0 hm (irr_of_model m hirr) hβ hγ hp
  exact count m h0 hm hmp hmax K hK hc hl hp' m' hm' hmp' hmax' hMx hMx'

end L98U

namespace L98N
open Finset L93Core

variable {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B} {θ θ' : B → ℤ} {K : Finset B} (H : Perp Φ θ θ' K)

namespace Perp

/-- The roots with product 2 with `v`. -/
def F2 (Φ : Datum B) (v : B → ℤ) : Finset (B → ℤ) := Φ.R.filter (fun γ => ip Φ v γ = 2)

include H

/-- The products of `δ` with the roots of `L` are `-1`, `0` or `1`. -/
theorem L_prod {δ : B → ℤ} (hδ : δ ∈ Φ.R) (h0 : ip Φ θ δ = 0) {γ : B → ℤ} (hγ : γ ∈ L Φ θ) : -1 ≤ ip Φ δ γ ∧ ip Φ δ γ ≤ 1 := by
  have S := H.S
  obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
  refine ⟨ip_ge S hδ g1 fun e => ?_, ip_le S hδ g1 fun e => ?_⟩
  · rw [e, map_neg, h0] at g2; omega
  · rw [e, h0] at g2; omega

/-- **The number of roots with product 2 with `v`.** `2 #F = W + 4`, so `#F = w + 2`. -/
theorem F2_card {δ : B → ℤ} (hδ : δ ∈ Φ.R) (h0 : ip Φ θ δ = 0) :
    2 * ((F2 Φ (θ + δ)).card : ℤ) = ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 + 4 := by
  have S := H.S
  have h0' : ip Φ δ θ = 0 := by rw [ip_comm S, h0]
  -- the roots of `L` with product one with `δ`
  set L1 := (L Φ θ).filter (fun γ => ip Φ δ γ = 1) with hL1
  have e1 := flat_zero S hδ (H.L_st hδ h0) (fun _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at e1
  have e2 := H.quad h0
  rw [ip_self S hδ] at e2
  have e3 : ∀ γ ∈ L Φ θ, ip Φ δ γ ^ 2 + ip Φ δ γ = 2 * (if ip Φ δ γ = 1 then 1 else 0) := by
    intro γ hγ
    obtain ⟨a1, a2⟩ := H.L_prod hδ h0 hγ
    rcases (show ip Φ δ γ = -1 ∨ ip Φ δ γ = 0 ∨ ip Φ δ γ = 1 by omega) with h | h | h <;> rw [h] <;> norm_num
  have e4 : 2 * (L1.card : ℤ) = ∑ γ ∈ L Φ θ, ip Φ θ' γ ^ 2 := by
    have := Finset.sum_congr rfl e3
    rw [Finset.sum_add_distrib, e1, add_zero, ← Finset.mul_sum, ← Finset.sum_filter] at this
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith

  have hne : θ ≠ δ := fun h => by have := ip_self S H.mem; rw [h] at this; nth_rewrite 2 [← h] at this; rw [ip_comm S, h0] at this; omega
  have hF : F2 Φ (θ + δ) = insert θ (insert δ L1) := by
    ext γ
    simp only [F2, Finset.mem_filter, Finset.mem_insert, hL1, L, map_add, LinearMap.add_apply]
    constructor
    · rintro ⟨g1, g2⟩
      by_cases e5 : γ = θ
      · exact Or.inl e5
      by_cases e6 : γ = δ
      · exact Or.inr (Or.inl e6)
      have k1 := ip_le S H.mem g1 e5
      have k2 := ip_le S hδ g1 e6
      exact Or.inr (Or.inr ⟨⟨g1, by omega⟩, by omega⟩)
    · rintro (rfl | rfl | ⟨⟨g1, g2⟩, g3⟩)
      · exact ⟨H.mem, by rw [ip_self S H.mem, h0']; norm_num⟩
      · exact ⟨hδ, by rw [h0, ip_self S hδ]; norm_num⟩
      · exact ⟨g1, by rw [g2, g3]; norm_num⟩
  have hθ : θ ∉ insert δ L1 := by
    simp only [Finset.mem_insert, hL1, Finset.mem_filter, L]
    rintro (h | ⟨⟨_, h⟩, _⟩)
    · exact hne h
    · rw [ip_self S H.mem] at h; omega
  have hδ' : δ ∉ L1 := by
    simp only [hL1, Finset.mem_filter, L]
    rintro ⟨⟨_, h⟩, _⟩; rw [h0] at h; omega
  rw [hF, Finset.card_insert_of_notMem hθ, Finset.card_insert_of_notMem hδ']
  push_cast
  linarith

/-- **The pairs.** With `γ` also `v - γ` has product 2 with `v`. -/
theorem F2_pair {δ : B → ℤ} (hδ : δ ∈ Φ.R) (h0 : ip Φ θ δ = 0) {γ : B → ℤ} (hγ : γ ∈ F2 Φ (θ + δ)) : θ + δ - γ ∈ F2 Φ (θ + δ) := by
  have S := H.S
  have h0' : ip Φ δ θ = 0 := by rw [ip_comm S, h0]
  obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
  have hvv : ip Φ (θ + δ) (θ + δ) = 4 := by
    simp only [map_add, LinearMap.add_apply, ip_self S H.mem, ip_self S hδ, h0, h0']; norm_num
  refine Finset.mem_filter.mpr ⟨?_, by rw [map_sub, hvv, g2]; norm_num⟩
  by_cases e5 : γ = θ
  · rw [e5, show θ + δ - θ = δ by abel]; exact hδ
  by_cases e6 : γ = δ
  · rw [e6, show θ + δ - δ = θ by abel]; exact H.mem
  have k1 := ip_le S H.mem g1 e5
  have k2 := ip_le S hδ g1 e6
  rw [map_add, LinearMap.add_apply] at g2
  have k3 : ip Φ θ γ = 1 := by omega
  have k4 : ip Φ δ γ = 1 := by omega
  have m1 := rf_mem Φ g1 H.mem
  rw [rf_eq S g1, ip_comm S γ θ, k3, one_smul] at m1
  have m2 := rf_mem Φ hδ m1
  rw [rf_eq S hδ, map_sub, h0', k4, zero_sub, neg_one_smul, sub_neg_eq_add] at m2
  rwa [show θ + δ - γ = θ - γ + δ by abel]

/-- **The frame.** Two roots of `F` that are not equal and not a pair have product 1; the vectors `2 γ - v` are orthogonal to `v` and to each other, with norm 4. -/
theorem F2_frame {δ : B → ℤ} (hδ : δ ∈ Φ.R) (h0 : ip Φ θ δ = 0) {γ γ' : B → ℤ} (hγ : γ ∈ F2 Φ (θ + δ)) (hγ' : γ' ∈ F2 Φ (θ + δ))
    (h1 : γ' ≠ γ) (h2 : γ' ≠ θ + δ - γ) :
    ip Φ γ γ' = 1 ∧ ip Φ ((2 : ℤ) • γ - (θ + δ)) ((2 : ℤ) • γ' - (θ + δ)) = 0 ∧ ip Φ ((2 : ℤ) • γ - (θ + δ)) (θ + δ) = 0 ∧
      ip Φ ((2 : ℤ) • γ - (θ + δ)) ((2 : ℤ) • γ - (θ + δ)) = 4 := by
  have S := H.S
  have h0' : ip Φ δ θ = 0 := by rw [ip_comm S, h0]
  obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
  obtain ⟨g3, g4⟩ := Finset.mem_filter.mp hγ'
  obtain ⟨g5, _⟩ := Finset.mem_filter.mp (H.F2_pair hδ h0 hγ)
  have hvv : ip Φ (θ + δ) (θ + δ) = 4 := by
    simp only [map_add, LinearMap.add_apply, ip_self S H.mem, ip_self S hδ, h0, h0']; norm_num
  have k1 := ip_le S g1 g3 h1
  have k2 := ip_le S g5 g3 h2
  rw [map_sub, LinearMap.sub_apply, g4] at k2
  have k3 : ip Φ γ γ' = 1 := by omega
  have c1 : ip Φ γ (θ + δ) = 2 := by rw [ip_comm S, g2]
  have c2 : ip Φ γ' (θ + δ) = 2 := by rw [ip_comm S, g4]
  have c3 : ip Φ γ' γ = 1 := by rw [ip_comm S, k3]
  refine ⟨k3, ?_, ?_, ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, k3, c1, g4, hvv]; norm_num
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c1, hvv]; norm_num
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ip_self S g1, c1, g2, hvv]; norm_num

end Perp
end L98N

namespace L98CU
open F1 F16 L93Core L93Glue

def CLAUSE_NUM : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (Φ : Datum B) (θ θ' : B → ℤ) (K : Finset B), L98N.Perp Φ θ θ' K →
    ∀ lam ∈ L98N.Perp.L Φ θ, ∃ w : ℤ, 1 + ∑ i, θ i = 3 * w - 6 ∧ 1 + ∑ i, θ' i = 2 * w - 6 ∧ w * (10 - Fintype.card B) = 24 ∧
      (∀ k ∈ K, θ' k ∣ w) ∧ ∀ c, 2 * θ c ≤ w

def CLAUSE_COUNT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (l : B → ℤ), l ∈ Φ.R → val (Φ.cor (fun i => (mk i : ℤ))) l = -1 →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (Mx : ℕ), (∀ i, mk i ≤ Mx) → (∃ i, mk i = Mx) → (L98H.TT Mx mk').card + 4 = Fintype.card B

def CLAUSE2C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (l : B → ℤ), l ∈ Φ.R → val (Φ.cor (fun i => (mk i : ℤ))) l = -1 →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ), P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' →
    ∀ (Mx : ℕ), (∀ i, mk i ≤ Mx) → (∃ i, mk i = Mx) →
    ∀ (e : Fin (Fintype.card K) → ℕ), (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t = ∏ i, (t - e i)) →
    ∃ a b : ℤ, (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t =
        (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (L98G.XA2 M s mk l) t = (t - 1) * (t - (a + b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)

def CLAUSE4C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R →
    (∀ i, 1 ≤ mk i) → (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ), P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' →
    ∀ (Mx : ℕ), (∀ i, mk i ≤ Mx) → (∃ i, mk i = Mx) →
    ∀ (e : Fin (Fintype.card K) → ℕ), (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t = ∏ i, (t - e i)) →
    ∀ (β γ : B → ℤ), β ∈ Φ.R → γ ∈ Φ.R → val (Φ.cor β) γ = -1 →
    ∃ a b : ℤ, (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t =
        (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s β)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s γ))) t =
        (t - 1) * (t - (a + b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)

def CLAUSE_A3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (l1 l2 : B → ℤ), l1 ∈ Φ.R → l2 ∈ Φ.R → val (Φ.cor (fun i => (mk i : ℤ))) l1 = -1 → val (Φ.cor (fun i => (mk i : ℤ))) l2 = -1 →
    val (Φ.cor l1) l2 = 0 →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) → (∀ i, mk' i = 1) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    Fintype.card B = 6 ∧ ∀ t : ℤ, P2T1.chiX cs μ (L98T.XA3 M s mk l1 l2) t = (t - 1) * ∏ q ∈ Finset.Icc 3 (Fintype.card B - 2), (t - ((q : ℕ) : ℤ))

def CLAUSE_A3ALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R →
    (∀ i, 1 ≤ mk i) → (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) → (∀ i, mk' i = 1) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (β1 β2 β3 : B → ℤ), β1 ∈ Φ.R → β2 ∈ Φ.R → β3 ∈ Φ.R → val (Φ.cor β2) β1 = -1 → val (Φ.cor β2) β3 = -1 → val (Φ.cor β1) β3 = 0 →
    Fintype.card B = 6 ∧ ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s β2)) ⊓
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s β1)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s β3))) t =
      (t - 1) * ∏ q ∈ Finset.Icc 3 (Fintype.card B - 2), (t - ((q : ℕ) : ℤ))

def CLAUSE_FRAME : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (Φ : Datum B) (θ θ' : B → ℤ) (K : Finset B), L98N.Perp Φ θ θ' K →
    ∀ δ ∈ Φ.R, L98N.ip Φ θ δ = 0 →
      2 * ((L98N.Perp.F2 Φ (θ + δ)).card : ℤ) = ∑ γ ∈ L98N.Perp.L Φ θ, L98N.ip Φ θ' γ ^ 2 + 4 ∧
      (∀ γ ∈ L98N.Perp.F2 Φ (θ + δ), θ + δ - γ ∈ L98N.Perp.F2 Φ (θ + δ)) ∧
      ∀ γ ∈ L98N.Perp.F2 Φ (θ + δ), ∀ γ' ∈ L98N.Perp.F2 Φ (θ + δ), γ' ≠ γ → γ' ≠ θ + δ - γ →
        L98N.ip Φ γ γ' = 1 ∧ L98N.ip Φ ((2 : ℤ) • γ - (θ + δ)) ((2 : ℤ) • γ' - (θ + δ)) = 0 ∧
        L98N.ip Φ ((2 : ℤ) • γ - (θ + δ)) (θ + δ) = 0 ∧ L98N.ip Φ ((2 : ℤ) • γ - (θ + δ)) ((2 : ℤ) • γ - (θ + δ)) = 4

def UNIT_L98C : Prop := CLAUSE_NUM ∧ CLAUSE_COUNT ∧ CLAUSE2C ∧ CLAUSE4C ∧ CLAUSE_A3 ∧ CLAUSE_A3ALL ∧ CLAUSE_FRAME

theorem unitProof_L98C : UNIT_L98C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B _ _ Φ θ θ' K H lam hl
    exact H.numbers hl
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc l hl hp Φ' m' mk' hm' hmp' hmax' Mx hMx hMx'
    exact L98K.count m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hMx hMx'
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc l hl hp Φ' m' mk' hm' hmp' hmax' μ hμ μ' hμ' Mx hMx hMx' e he
    exact L98H.last_zero_marks m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hμ hμ' hMx
      (L98K.count m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hMx hMx') e he
  · intro B W _ _ _ _ _ M cs hirr s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc Φ' m' mk' hm' hmp' hmax' μ hμ μ' hμ' Mx hMx hMx' e he β γ hβ hγ hp
    exact L98J.last_zero_all m h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hirr hμ hμ' hMx
      (L98U.count_irr m h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hirr hβ hγ hp hMx hMx') e he hβ hγ hp
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc l1 l2 hl1 hl2 hp1 hp2 h12 Φ' m' mk' hm' hmp' hmax' hone μ hμ
    exact L98T.a3_zero m h0 hm hmp hmax K hK hc hl1 hl2 hp1 hp2 h12 m' hm' hmp' hmax' hone hμ
  · intro B W _ _ _ _ _ M cs hirr s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc Φ' m' mk' hm' hmp' hmax' hone μ hμ β1 β2 β3 h1 h2 h3 p1 p3 p13
    exact L98U.a3_all m h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hirr hone hμ h1 h2 h3 p1 p3 p13
  · intro B _ _ Φ θ θ' K H δ hδ h0
    exact ⟨H.F2_card hδ h0, fun γ hγ => H.F2_pair hδ h0 hγ, fun γ hγ γ' hγ' h1 h2 => H.F2_frame hδ h0 hγ hγ' h1 h2⟩

end L98CU
