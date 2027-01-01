/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base048.Basic
public import Library.Base016.Main
public import Library.Base016.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48.XApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## Exports -/

/-- `x_a - σ(c) x_a = a`. -/
theorem xv_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (F16.one_sub_cox_bijective cs χ).2 a

/-- `x_a` is THE solution of `x - σ(c) x = a`. -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a x : B →₀ ℝ) :
    xv χ a = x ↔ x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a := by
  constructor
  · rintro rfl
    exact xv_spec cs χ a
  · intro h
    have hinj := (F16.one_sub_cox_bijective cs χ).1.1
    apply hinj
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [xv_spec cs χ a, h]

theorem xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    xv χ (a + b) = xv χ a + xv χ b := by
  refine (xv_eq_iff cs χ _ _).2 ?_
  rw [map_add, ← sub_add_sub_comm, xv_spec cs χ a, xv_spec cs χ b]

theorem xv_smul [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r : ℝ) (a : B →₀ ℝ) :
    xv χ (r • a) = r • xv χ a := by
  refine (xv_eq_iff cs χ _ _).2 ?_
  rw [map_smul, ← smul_sub, xv_spec cs χ a]

theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (-a) = -xv χ a := by
  refine (xv_eq_iff cs χ _ _).2 ?_
  rw [map_neg, neg_sub_neg, ← neg_sub, xv_spec cs χ a]

theorem xv_ne_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ≠ 0) : xv χ a ≠ 0 := by
  intro h
  apply ha
  have := xv_spec cs χ a
  rw [h, map_zero, sub_zero] at this
  exact this.symm

/-- `x_{σ(c) v} = σ(c) x_v`. -/
theorem xv_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v) := by
  refine (xv_eq_iff cs χ _ _).2 ?_
  rw [← map_sub, xv_spec cs χ v]

/-- the key identity `B(u, σ(c) x_v) = -B(x_u, v)`. -/
theorem geometricForm_cox_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v)) =
      -F16.CoxeterMatrix.geometricForm M (xv χ u) v := by
  have hu := xv_spec cs χ u
  have hv := xv_spec cs χ v
  conv_lhs => rw [← hu]
  conv_rhs => rw [← hv]
  simp only [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_geometricRepresentation]
  ring

/-- `2 B(x, x - σ(c) x) = B(x - σ(c) x, x - σ(c) x)`. -/
theorem two_mul_form_sub [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M x
        (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) =
      F16.CoxeterMatrix.geometricForm M
        (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)
        (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) := by
  simp only [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_geometricRepresentation]
  rw [F16.Glue.geometricForm_comm (M := M)
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) x]
  ring

/-- `B(x_r, r) = 1/2` for a root `r`. -/
theorem geometricForm_xv_self [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {r : B →₀ ℝ} (hr : r ∈ roots cs) : F16.CoxeterMatrix.geometricForm M (xv χ r) r = 1 / 2 := by
  have h1 : F16.CoxeterMatrix.geometricForm M r r = 1 := by
    obtain ⟨w, i, rfl⟩ := hr
    exact F16.Glue.geometricForm_root_self cs w i
  have h := two_mul_form_sub cs χ (xv χ r)
  rw [xv_spec cs χ r, h1] at h
  linarith

end F48.XApi
