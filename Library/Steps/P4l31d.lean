/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.P4l41c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L31D

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Lemma 3.1 (d) of the earlier paper on fixed complexes and reflection traces, first clause:** `Z(w) = Φ ∩ Mov(w^2)`. -/
def UNIT_P4L31D : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    RP Q {x | grp Q w x = x ∨ grp Q w x = -x} =
      {α | α ∈ roots Q.cs ∧ ∀ x : Q.B →₀ ℝ, grp Q (w * w) x = x → bf Q α x = 0}

end P4L31D

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HXP4L31DAux

theorem sq_apply (Q : CoxFactor) (w : Q.G) (x : Q.B →₀ ℝ) : grp Q (w * w) x = grp Q w (grp Q w x) := by
  unfold grp
  rw [map_mul]
  rfl

end HXP4L31DAux

theorem P4L31D.unitProof_P4L31D : P4L31D.UNIT_P4L31D := by
  intro Q w
  ext α
  constructor
  · rintro ⟨hα, h⟩
    refine ⟨hα, fun x hx => ?_⟩
    have hk : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply]
      change grp Q (w * w) x - x = 0
      rw [hx, sub_self]
    rw [← (COR152.unitProof_C152.1 Q w).2] at hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hk
    have hy' : grp Q w y = y := by
      have := LinearMap.mem_ker.mp hy
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    have hz' : grp Q w z = -z := by
      have := LinearMap.mem_ker.mp hz
      rw [LinearMap.add_apply, LinearMap.id_apply] at this
      exact eq_neg_of_add_eq_zero_left this
    have e1 := h y (Or.inl hy')
    have e2 := h z (Or.inr hz')
    unfold bf at e1 e2 ⊢
    rw [map_add, e1, e2, add_zero]
  · rintro ⟨hα, h⟩
    refine ⟨hα, fun x hx => h x ?_⟩
    rw [HXP4L31DAux.sq_apply]
    rcases hx with hx | hx
    · rw [hx, hx]
    · rw [hx, map_neg, hx, neg_neg]
