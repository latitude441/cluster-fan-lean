/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace Transpose

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `[α_t] σ(w) x = B(x, σ(w⁻¹) ω_t)`. -/
theorem transpose [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (w : W) (x : B →₀ ℝ) (t : B) :
    CoxeterSystem.geometricRepresentation cs w x t =
      CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs w⁻¹ (ω t)) := by

  have h := Glue.geometricForm_geometricRepresentation cs w x
    (CoxeterSystem.geometricRepresentation cs w⁻¹ (ω t))
  rw [Glue.geometricRepresentation_apply_inv_apply] at h
  rw [← h, Glue.form_fundamentalWeight hω]

/-- `w = c^k`, `x = α_s`, `k ∈ ℤ`. For every Coxeter system
with fundamental weights and every bicolouring: `[α_t] σ(c^k) α_s = B(α_s, σ(c^{-k}) ω_t)`. -/
theorem transpose_cox [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s t : B) (k : ℤ) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      CoxeterMatrix.geometricForm M (simpleRoot s)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (-k)) (ω t)) := by
  -- `(c ^ k)⁻¹ = c ^ (-k)` and (a) at `w = c ^ k`, `x = α_s`.
  rw [zpow_neg]
  exact transpose cs hω _ (simpleRoot s) t

end Exports

end Transpose

end F29
