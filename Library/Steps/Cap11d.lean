/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP11D

open RSV1
open scoped InnerProductSpace

/-- Theorem 1.1 (c), second clause: γ_T = γ_{T \_E U} γ_U. -/
def UNIT_CAP11D : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (U T : Submodule ℝ V), (∀ v : V, γ v = v → v = 0) → U ≤ T →
      ∀ cT cK cU : V →ₗ[ℝ] V,
        (∀ x : V, x - cT x ∈ T ∧ ∀ w ∈ T, eulerForm γ (x - cT x) w = ⟪x, w⟫_ℝ) →
        (∀ x : V, (x - cK x ∈ T ∧ ∀ u ∈ U, eulerForm γ (x - cK x) u = 0) ∧
          ∀ w ∈ T, (∀ u ∈ U, eulerForm γ w u = 0) → eulerForm γ (x - cK x) w = ⟪x, w⟫_ℝ) →
        (∀ x : V, x - cU x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - cU x) w = ⟪x, w⟫_ℝ) →
          ∀ x : V, cT x = cK (cU x)

end CAP11D

theorem CAP11D.unitProof_CAP11D : CAP11D.UNIT_CAP11D := by
  intro V _ _ _ γ U T hfix hUT cT cK cU hcT hcK hcU x
  let E := RSV1.eulerForm γ
  have hAdd (a b w : V) : E (a + b) w = E a w + E b w := by
    simp only [E, RSV1.eulerForm, map_add, inner_add_left]
  have hSub (a b w : V) : E (a - b) w = E a w - E b w := by
    simp only [E, RSV1.eulerForm, map_sub, inner_sub_left]
  have hSym (a b : V) : E a b + E b a = inner ℝ a b :=
    (RSV1.unitProof_RSV1 V γ hfix).2.1 a b

  let u := x - cU x
  let k := cU x - cK (cU x)
  let y := u + k
  have hu : u ∈ U := (hcU x).1
  have hk : k ∈ T := (hcK (cU x)).1.1
  have hy : y ∈ T := T.add_mem (hUT hu) hk
  have hSplit (w : V) : E y w = E u w + E k w := hAdd u k w
  have hyU (w : V) (hw : w ∈ U) : E y w = inner ℝ x w := by
    have hwu : E u w = inner ℝ x w := (hcU x).2 w hw
    have hwk : E k w = 0 := (hcK (cU x)).1.2 w hw
    rw [hSplit w, hwu, hwk, add_zero]
  have hyK (w : V) (hw : w ∈ T) (hwU : ∀ v ∈ U, E w v = 0) :
      E y w = inner ℝ x w := by
    have hwu : E u w = inner ℝ u w := by
      simpa only [hwU u hu, add_zero] using hSym u w
    have hwk : E k w = inner ℝ (cU x) w := (hcK (cU x)).2 w hw hwU
    rw [hSplit w, hwu, hwk, ← inner_add_left]
    change inner ℝ (x - cU x + cU x) w = inner ℝ x w
    rw [sub_add_cancel]

  have hyT (w : V) (hw : w ∈ T) : E y w = inner ℝ x w := by
    -- Apply the U compression to the resolvent of w to split w.
    let p := RSV1.resolvent γ w - cU (RSV1.resolvent γ w)
    have hp : p ∈ U := (hcU (RSV1.resolvent γ w)).1
    have hpE (v : V) (hv : v ∈ U) : E p v = E w v :=
      (hcU (RSV1.resolvent γ w)).2 v hv
    have hwp : w - p ∈ T := T.sub_mem hw (hUT hp)
    have hwpU (v : V) (hv : v ∈ U) : E (w - p) v = 0 := by
      rw [hSub, hpE v hv, sub_self]
    calc
      E y w = E y (w - p) + E y p := by
        simp only [E, RSV1.eulerForm, inner_sub_right, sub_add_cancel]
      _ = inner ℝ x (w - p) + inner ℝ x p := by rw [hyK (w - p) hwp hwpU, hyU p hp]
      _ = inner ℝ x w := by rw [← inner_add_right, sub_add_cancel]

  let d := (x - cT x) - y
  have hdT : d ∈ T := T.sub_mem (hcT x).1 hy
  have hd : E d d = 0 := by
    change E ((x - cT x) - y) d = 0
    have hTd : E (x - cT x) d = inner ℝ x d := (hcT x).2 d hdT
    rw [hSub, hTd, hyT d hdT, sub_self]
  have hd0 : d = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
    simpa only [hd, add_zero] using (hSym d d).symm)
  have heq : x - cT x = y := sub_eq_zero.mp hd0
  have hcomp : y = x - cK (cU x) := by
    simp only [y, u, k, sub_add_sub_cancel]
  exact sub_right_inj.mp (heq.trans hcomp)
