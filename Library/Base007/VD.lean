/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Defs
public import Library.Base007.Bridge
public import Library.Base002.CoxParabolicLongest
public import Library.Base002.CoxGeom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.VD

open DoubleCoset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (suggested): `⋂_{t ∈ T} W_{S-t} ⊆ W_{S-T}` (any `T`, also empty or infinite). -/
theorem mem_parabolic_compl_of_forall (cs : CoxeterSystem M W) (T : Set B) (x : W)
    (hx : ∀ t ∈ T, x ∈ maxParabolic cs t) : x ∈ parabolic cs Tᶜ := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced x
  have hinj : Function.Injective cs.simple := F2.CoxGeom.simple_injective cs
  have hlet : ∀ i ∈ ω, i ∈ Tᶜ := by
    intro i hi hiT
    have hm : cs.simple i ∈ F2.CoxParabolic.parabolic cs ({i}ᶜ : Set B) :=
      F2.CoxParabolic.simple_mem_parabolic_of_isReduced cs ω hω (hx i hiT) i hi
    exact ((F2.CoxParabolic.simple_mem_parabolic_iff cs hinj).mp hm) (Set.mem_singleton i)
  exact F2.CoxParabolic.wordProd_mem_parabolic cs hlet

/-- (suggested): `W_J (a y) W_K = W_J y W_K` for `a ∈ W_J`. -/
theorem doubleCoset_mul_left (cs : CoxeterSystem M W) (J K : Set B) (a y : W) (ha : a ∈ parabolic cs J) :
    doubleCoset (a * y) (parabolic cs J : Set W) (parabolic cs K : Set W) =
      doubleCoset y (parabolic cs J : Set W) (parabolic cs K : Set W) := by
  refine (F7.Bridge.doubleCoset_eq_iff (parabolic cs J) (parabolic cs K) (a * y) y).mpr ?_
  exact ⟨a⁻¹, inv_mem ha, 1, one_mem _, by group⟩

theorem tuple_lemma' (cs : CoxeterSystem M W) (hDC : DCFacts cs) (J T : Set B) (y y' : W)
    (h : ∀ t ∈ T, doubleCoset y (parabolic cs J : Set W) (maxParabolic cs t : Set W) =
      doubleCoset y' (parabolic cs J : Set W) (maxParabolic cs t : Set W)) :
    doubleCoset y (parabolic cs J : Set W) (parabolic cs Tᶜ : Set W) =
      doubleCoset y' (parabolic cs J : Set W) (parabolic cs Tᶜ : Set W) := by
  obtain ⟨a, ha, u, rfl, hu, -⟩ := hDC.exists_mul J y
  obtain ⟨a', ha', u', rfl, hu', -⟩ := hDC.exists_mul J y'
  have hT : ∀ t ∈ T, u⁻¹ * u' ∈ maxParabolic cs t := by
    intro t ht
    have h1 : doubleCoset (a * u) (parabolic cs J : Set W) (parabolic cs ({t}ᶜ : Set B) : Set W) =
        doubleCoset (a' * u') (parabolic cs J : Set W) (parabolic cs ({t}ᶜ : Set B) : Set W) := h t ht
    rw [doubleCoset_mul_left cs J {t}ᶜ a u ha, doubleCoset_mul_left cs J {t}ᶜ a' u' ha'] at h1
    exact hDC.mul_mem J {t}ᶜ u u' hu hu' h1
  have hmem : u⁻¹ * u' ∈ parabolic cs Tᶜ := mem_parabolic_compl_of_forall cs T (u⁻¹ * u') hT
  rw [doubleCoset_mul_left cs J Tᶜ a u ha, doubleCoset_mul_left cs J Tᶜ a' u' ha']
  refine (F7.Bridge.doubleCoset_eq_iff (parabolic cs J) (parabolic cs Tᶜ) u u').mpr ?_
  exact ⟨1, one_mem _, u⁻¹ * u', hmem, by group⟩

theorem coxvd' (cs : CoxeterSystem M W) (hDC : DCFacts cs) (A T : Set B) (y y' : W)
    (h : ∀ i ∈ A, ∀ t ∈ T,
      doubleCoset y (maxParabolic cs i : Set W) (maxParabolic cs t : Set W) =
        doubleCoset y' (maxParabolic cs i : Set W) (maxParabolic cs t : Set W)) :
    doubleCoset y (parabolic cs Aᶜ : Set W) (parabolic cs Tᶜ : Set W) =
      doubleCoset y' (parabolic cs Aᶜ : Set W) (parabolic cs Tᶜ : Set W) := by
  have hA : ∀ t ∈ T, doubleCoset y (parabolic cs Aᶜ : Set W) (maxParabolic cs t : Set W) =
      doubleCoset y' (parabolic cs Aᶜ : Set W) (maxParabolic cs t : Set W) := by
    intro t ht
    have hi : ∀ i ∈ A,
        doubleCoset y⁻¹ (parabolic cs ({t}ᶜ : Set B) : Set W) (maxParabolic cs i : Set W) =
          doubleCoset y'⁻¹ (parabolic cs ({t}ᶜ : Set B) : Set W) (maxParabolic cs i : Set W) := by
      intro i hi
      exact (F7.Bridge.doubleCoset_eq_inv_iff (maxParabolic cs i) (maxParabolic cs t) y y').mp
        (h i hi t ht)
    have h2 := tuple_lemma' cs hDC {t}ᶜ A y⁻¹ y'⁻¹ hi
    have h3 := (F7.Bridge.doubleCoset_eq_inv_iff (parabolic cs ({t}ᶜ : Set B)) (parabolic cs Aᶜ)
      y⁻¹ y'⁻¹).mp h2
    simp only [inv_inv] at h3
    exact h3
  exact tuple_lemma' cs hDC Aᶜ T y y' hA

end F7.VD
