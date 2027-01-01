/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base016.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace Pairing

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem pairing [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B →₀ ℝ) (k : B) :
    CoxeterMatrix.geometricForm M (xv χ b) (simpleRoot k) =
        (if χ.colour k then -1 else 1) * CoxeterSystem.geometricRepresentation cs (χ.prod true) b k / 2 ∧
      CoxeterSystem.geometricRepresentation cs (χ.prod true) b k =
        b k - (if χ.colour k then 2 * CoxeterMatrix.geometricForm M b (simpleRoot k) else 0) := by

  have hx : xv χ b - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) = b :=
    (F16.one_sub_cox_bijective cs (Glue.toF16 χ)).2 b
  -- (ii) apply `σ(c_b)`; `σ(c_b) σ(c_b c_w) = σ(c_w)` since `c_b c_b = 1`.
  have hmul : ∀ (u v : W) (y : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (u * v) y =
      CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs v y) := by
    intro u v y
    rw [map_mul]
    rfl
  have h3 : CoxeterSystem.geometricRepresentation cs (χ.prod true)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) =
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ b) := by
    rw [← hmul, ← mul_assoc, Glue.prod_mul_self, one_mul]
  have h2 : CoxeterSystem.geometricRepresentation cs (χ.prod true) (xv χ b) -
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ b) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) b := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod true)) hx
    rwa [map_sub, h3] at h

  have h4 := DFunLike.congr_fun h2 k
  rw [Finsupp.sub_apply, Glue.prod_apply_apply cs χ true (xv χ b) k,
    Glue.prod_apply_apply cs χ false (xv χ b) k,
    Glue.geometricForm_comm (M := M) (simpleRoot k) (xv χ b)] at h4
  -- (iv) the second conjunct.
  have h5 := Glue.prod_apply_apply cs χ true b k
  rw [Glue.geometricForm_comm (M := M) (simpleRoot k) b] at h5
  cases hk : χ.colour k
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h4 h5 ⊢
    constructor
    · linarith
    · linarith
  · simp only [hk, Bool.true_eq_false, ↓reduceIte] at h4 h5 ⊢
    constructor
    · linarith
    · linarith

end Exports

end Pairing

end F36
