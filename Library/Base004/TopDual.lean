/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base001.Main
public import Library.Base002.CsContract
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.TopDual

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- (suggested): a finite free `ℤ`-module and its dual have the same rank (dual basis). -/
theorem finrank_dual_eq (M : Type*) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M] :
    Module.finrank ℤ (Module.Dual ℤ M) = Module.finrank ℤ M := by
  classical
  -- a basis of a finite module over a nontrivial ring has a finite index (Mathlib `Module.Finite.finite_basis`)
  have : Finite (Module.Free.ChooseBasisIndex ℤ M) :=
    Module.Finite.finite_basis (Module.Free.chooseBasis ℤ M)
  -- the dual-basis equivalence `M ≃ₗ[ℤ] Dual ℤ M` of a finite basis (Mathlib `Basis.toDualEquiv`)
  exact ((Module.Free.chooseBasis ℤ M).toDualEquiv.finrank_eq).symm

/-- (suggested): a Cohen–Macaulay complex has no reduced homology one below its dimension (Reisner's
condition at the empty face; `lk_X ∅ = X`). -/
theorem homology_below_dim (X : Finset (Finset V)) (hX : IsCM X) :
    Subsingleton (homology X (dim X - 1)) := by
  have h := hX.2 ∅ hX.1.1 (dim X - 1)
  rw [F1.Sphere.link_empty] at h
  exact h (by omega)

theorem completion_top' [Fintype V] (huct : TopUCTProp V) (Δ : Finset (Finset V)) (N : ℤ)
    (W : Finset V) (hΔ : IsHomologySphere Δ N)
    (hsum : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1)
    (hK : IsCM (induced Δ W)) (hL : IsCM (induced Δ Wᶜ)) :
    (∀ i : ℤ, Nonempty (homology (induced Δ W) i ≃ₗ[ℤ] cohomology (induced Δ Wᶜ) (N - 1 - i))) ∧
      (Module.Finite ℤ (homology (induced Δ W) (dim (induced Δ W))) ∧
        Module.Free ℤ (homology (induced Δ W) (dim (induced Δ W)))) ∧
      (Module.Finite ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ))) ∧
        Module.Free ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ)))) ∧
      Nonempty (homology (induced Δ W) (dim (induced Δ W)) ≃ₗ[ℤ]
        Module.Dual ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ)))) ∧
      Module.finrank ℤ (homology (induced Δ W) (dim (induced Δ W))) =
        Module.finrank ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ))) := by

  obtain ⟨hKfin, hKfree, -⟩ := huct (induced Δ W) (dim (induced Δ W)) hK.1
    (F2.CsContract.card_le_dim_add_one _) (homology_below_dim _ hK)
  obtain ⟨hLfin, hLfree, ⟨eL⟩⟩ := huct (induced Δ Wᶜ) (dim (induced Δ Wᶜ)) hL.1
    (F2.CsContract.card_le_dim_add_one _) (homology_below_dim _ hL)
  -- Alexander duality at `i = p`, with `N - 1 - p = q`, then `H~^q(L) ≅ Hom(H~_q(L), ℤ)`
  have hdual : Nonempty (homology (induced Δ W) (dim (induced Δ W)) ≃ₗ[ℤ]
      Module.Dual ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ)))) := by
    obtain ⟨e⟩ := F1.alexander_duality Δ N hΔ W (dim (induced Δ W))
    have h : N - 1 - dim (induced Δ W) = dim (induced Δ Wᶜ) := by omega
    rw [h] at e
    exact ⟨e.trans eL⟩
  refine ⟨fun i => F1.alexander_duality Δ N hΔ W i, ⟨hKfin, hKfree⟩, ⟨hLfin, hLfree⟩, hdual, ?_⟩
  obtain ⟨e⟩ := hdual
  rw [e.finrank_eq]
  exact finrank_dual_eq _

end F4.TopDual
