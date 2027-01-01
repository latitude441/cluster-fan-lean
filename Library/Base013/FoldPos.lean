/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.FoldPos

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Bilinear expansion of `B` over two families of vectors (internal). -/
theorem form_sum_sum {ι₁ ι₂ : Type*} (s : Finset ι₁) (t : Finset ι₂) (f : ι₁ → ℝ) (g : ι₂ → ℝ)
    (a : ι₁ → B →₀ ℝ) (b : ι₂ → B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (∑ i ∈ s, f i • a i) (∑ j ∈ t, g j • b j) =
      ∑ i ∈ s, ∑ j ∈ t, f i * g j * CoxeterMatrix.geometricForm M (a i) (b j) := by
  rw [LinearMap.BilinForm.sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.BilinForm.sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  ring

/-- **The fold** (export). For finite `W`, a set `T` with `ι T` disjoint from `T`, `ι` preserving `M` on `T`, and
`u - ι u` the only pair `x, ι y` (`x, y ∈ T`) with label `≠ 2`: the folded form
`B(v, v) - cos (π / M u (ι u)) (v u)²` is positive on the nonzero vectors supported on `T`. -/
theorem fold_pos [Finite W] (cs : CoxeterSystem M W) (ι : B → B) (u : B) (T : Finset B) (hu : u ∈ T)
    (hdisj : ∀ x ∈ T, ι x ∉ T) (hM : ∀ x ∈ T, ∀ y ∈ T, M (ι x) (ι y) = M x y)
    (hedge : ∀ x ∈ T, ∀ y ∈ T, M x (ι y) ≠ 2 → x = u ∧ y = u) :
    ∀ v : B →₀ ℝ, v.support ⊆ T → v ≠ 0 →
      0 < CoxeterMatrix.geometricForm M v v - Real.cos (Real.pi / (M u (ι u) : ℝ)) * v u ^ 2 := by
  intro v hsupp hv0
  have hvT : v = ∑ x ∈ T, v x • simpleRoot x := by
    conv_lhs => rw [Glue.eq_sum_simpleRoot v]
    apply Finset.sum_subset hsupp
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_smul]
  set v' : B →₀ ℝ := ∑ x ∈ T, v x • simpleRoot (ι x) with hv'
  -- `B(v', v') = B(v, v)` (`hM`)
  have h1 : CoxeterMatrix.geometricForm M v' v' = CoxeterMatrix.geometricForm M v v := by
    rw [hv', form_sum_sum]
    conv_rhs => rw [hvT, form_sum_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [Glue.geometricForm_simpleRoot_simpleRoot, Glue.geometricForm_simpleRoot_simpleRoot, hM x hx y hy]
  -- `B(v, v') = -cos (π / M u (ι u)) (v u)²` (`hedge`: every other cross term has label `2`)
  have h2 : CoxeterMatrix.geometricForm M v v' =
      -Real.cos (Real.pi / (M u (ι u) : ℝ)) * v u ^ 2 := by
    have e : CoxeterMatrix.geometricForm M v v' = CoxeterMatrix.geometricForm M
        (∑ x ∈ T, v x • simpleRoot x) (∑ x ∈ T, v x • simpleRoot (ι x)) := by
      rw [← hvT]
    rw [e, form_sum_sum, Finset.sum_eq_single u, Finset.sum_eq_single u]
    · rw [Glue.geometricForm_simpleRoot_simpleRoot]; ring
    · intro y hy hyu
      rw [Glue.geometricForm_simpleRoot_of_eq_two, mul_zero]
      by_contra h
      exact hyu (hedge u hu y hy h).2
    · intro h; exact absurd hu h
    · intro x hx hxu
      apply Finset.sum_eq_zero
      intro y hy
      rw [Glue.geometricForm_simpleRoot_of_eq_two, mul_zero]
      by_contra h
      exact hxu (hedge x hx y hy h).1
    · intro h; exact absurd hu h
  -- `w = v + v' ≠ 0`: at a point `x` of `supp v ⊆ T`, `v' x = 0` (`ι T` is disjoint from `T`)
  have hw : v + v' ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra h
      apply hv0
      ext x
      by_contra hx
      exact h ⟨x, by simpa using hx⟩
    have hxT : x ∈ T := hsupp (Finsupp.mem_support_iff.mpr hx)
    intro h0
    have hcoord := congrArg (fun f : B →₀ ℝ => f x) h0
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hcoord
    have hv'x : v' x = 0 := by
      classical
      rw [hv', Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro y hy
      have hne : ι y ≠ x := by
        intro h
        apply hdisj y hy
        rw [h]
        exact hxT
      simp [simpleRoot, hne]
    rw [hv'x, add_zero] at hcoord
    exact hx hcoord

  have hpos := Glue.geometricForm_pos cs (v + v') hw
  have hexp : CoxeterMatrix.geometricForm M (v + v') (v + v') =
      CoxeterMatrix.geometricForm M v v + CoxeterMatrix.geometricForm M v v' +
        CoxeterMatrix.geometricForm M v' v + CoxeterMatrix.geometricForm M v' v' := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [hexp, Glue.geometricForm_comm v' v, h1, h2] at hpos
  linarith

end F13.FoldPos
