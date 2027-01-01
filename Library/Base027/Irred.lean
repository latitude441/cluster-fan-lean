/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace Irred

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- j ∈ J}` stable under every `σ(s_j)`,
`j ∈ J`: `U = 0` or `U = V_J`. -/
theorem irred [Finite W] (cs : CoxeterSystem M W) (J : Set B) (hJ : ((coxeterGraph M).induce J).Connected)
    (U : Submodule ℝ (B →₀ ℝ)) (hUJ : U ≤ Submodule.span ℝ (simpleRoot '' J))
    (hU : ∀ j ∈ J, ∀ u ∈ U, CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ U) :
    U = ⊥ ∨ U = Submodule.span ℝ (simpleRoot '' J) := by
  -- Key identity: `σ(s_j) u - u = -(2 B(α_j, u)) α_j`, so `(2 B(α_j, u)) α_j = u - σ(s_j) u ∈ U`.
  have hkey : ∀ j ∈ J, ∀ u ∈ U,
      (2 * CoxeterMatrix.geometricForm M (simpleRoot j) u) • simpleRoot j ∈ U := by
    intro j hj u hu
    have h1 := U.sub_mem hu (hU j hj u hu)
    rw [Glue.geometricRepresentation_simple_apply, sub_sub_cancel] at h1
    exact h1
  -- Hence `B(α_j, u) ≠ 0` for some `u ∈ U` puts `α_j` in `U`.
  have hroot : ∀ j ∈ J, ∀ u ∈ U, CoxeterMatrix.geometricForm M (simpleRoot j) u ≠ 0 →
      simpleRoot j ∈ U := by
    intro j hj u hu hne
    have h2 : (2 * CoxeterMatrix.geometricForm M (simpleRoot j) u) ≠ 0 := mul_ne_zero two_ne_zero hne
    have h3 := U.smul_mem (2 * CoxeterMatrix.geometricForm M (simpleRoot j) u)⁻¹ (hkey j hj u hu)
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
  by_cases hA : ∃ j ∈ J, simpleRoot j ∈ U
  · -- Case A: some `α_{j0} ∈ U`; it spreads along the connected induced graph.
    obtain ⟨j0, hj0, hj0U⟩ := hA
    -- one edge `a - b` of the induced graph: `B(α_b, α_a) ≤ -1/2 ≠ 0`
    have hstep : ∀ a b : J, ((coxeterGraph M).induce J).Adj a b →
        simpleRoot (a : B) ∈ U → simpleRoot (b : B) ∈ U := by
      intro a b hab ha
      have hba : (coxeterGraph M).Adj (b : B) (a : B) := (SimpleGraph.induce_adj.mp hab).symm
      obtain ⟨hne, h2⟩ := (Glue.coxeterGraph_adj_iff M (b : B) (a : B)).mp hba
      have hle := Glue.geometricForm_simpleRoot_le_neg_half (M := M) hne h2
      exact hroot b b.2 (simpleRoot (a : B)) ha (by intro h; linarith)
    -- along a walk
    have hwalk : ∀ (a b : J) (p : ((coxeterGraph M).induce J).Walk a b),
        simpleRoot (a : B) ∈ U → simpleRoot (b : B) ∈ U := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha => ih (hstep _ _ hadj ha)
    have hall : ∀ j ∈ J, simpleRoot j ∈ U := by
      intro j hj
      obtain ⟨p⟩ := hJ.preconnected ⟨j0, hj0⟩ ⟨j, hj⟩
      exact hwalk _ _ p hj0U
    right
    apply le_antisymm hUJ
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hall j hj
  · -- Case B: no `α_j` (`j ∈ J`) in `U`: then `U ⊥ V_J`, and `U ≤ V_J` with `B` positive definite gives `U = 0`.
    left
    rw [Submodule.eq_bot_iff]
    intro u hu
    have horth : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) u = 0 := by
      intro j hj
      by_contra hne
      exact hA ⟨j, hj, hroot j hj u hu hne⟩
    have hspan : ∀ x ∈ Submodule.span ℝ (simpleRoot '' J), CoxeterMatrix.geometricForm M x u = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        exact horth j hj
      | zero => simp
      | add x y _ _ hx hy => rw [LinearMap.map_add₂, hx, hy, add_zero]
      | smul a x _ hx => rw [LinearMap.map_smul₂, hx, smul_zero]
    have huu := hspan u (hUJ hu)
    by_contra hne
    have hpos := Glue.geometricForm_pos cs u hne
    linarith

end Exports

end Irred

end F27
