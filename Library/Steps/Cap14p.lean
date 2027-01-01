/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP14P

open RSV2
open scoped InnerProductSpace

/-- Theorem 1.4 (a), "In particular": `Kr_f = γ u(f)⁻¹` lies in the pointwise stabiliser of `X_f` in every group containing `γ`
and the `t_a`, `a ∈ f`. -/
def UNIT_CAP14P : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      ∀ W : Subgroup (V ≃ₗᵢ[ℝ] V), γ ∈ W → (∀ i, tR (b i) ∈ W) →
        γ * (prodR b)⁻¹ ∈ W ∧
        ∀ x ∈ Submodule.span ℝ (Set.range fun i => LinearMap.adjoint (resolvent γ) (b i)), (γ * (prodR b)⁻¹) x = x

end CAP14P

theorem CAP14P.unitProof_CAP14P : CAP14P.UNIT_CAP14P := by
  intro V _ _ _ γ k b hγ hb hTriangular W hγW hReflections
  constructor
  · have hProd : RSV2.prodR b ∈ W := by
      unfold RSV2.prodR
      exact W.list_prod_mem (List.forall_mem_ofFn_iff.mpr hReflections)
    exact W.mul_mem hγW (W.inv_mem hProd)
  · intro x hx
    obtain ⟨-, -, -, -, -, -, hFix⟩ :=
      RSV2.unitProof_RSV2 V γ k b hγ hb hTriangular
    apply (RSV2.mem_fixSp (γ * (RSV2.prodR b)⁻¹) x).mp
    rwa [hFix, Submodule.map_span, ← Set.range_comp]
