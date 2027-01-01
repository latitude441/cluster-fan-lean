/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7pflat

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4T22H

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- Theorem 2.2 (a) of the fourth paper in homology form, for the full complex at `m = 1`. -/
def UNIT_P4T22H : Prop :=
  ∀ (Q : CoxFactor),
    (∀ i : ℤ, i ≠ dim (cpf Q.cs Q.chi) → Subsingleton (homology (cpf Q.cs Q.chi) i)) ∧
    dim (cpf Q.cs Q.chi) = (Fintype.card Q.B : ℤ) - 1 ∧
    Module.Free ℤ (homology (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) ∧
    Module.Finite ℤ (homology (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) ∧
    Module.finrank ℤ (homology (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) =
      (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B

end P4T22H

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem P4T22H.unitProof_P4T22H : P4T22H.UNIT_P4T22H := by
  classical
  intro Q
  have hflat : P2T1.IsFlat Q.cs (⊤ : Submodule ℝ (Q.B →₀ ℝ)) :=
    ⟨∅, by simp, by simp⟩
  have hcomplex : P7PFLAT.cpfFlat Q (⊤ : Submodule ℝ (Q.B →₀ ℝ)) = cpf Q.cs Q.chi := by
    ext S
    simp [P7PFLAT.cpfFlat]
  have hrank : Module.finrank ℝ (⊤ : Submodule ℝ (Q.B →₀ ℝ)) = Fintype.card Q.B := by
    rw [finrank_top, Module.finrank_finsupp_self]
  have hdim := P4THIVLat.cpfDim Q
  have h := P7PFLAT.unitProof_P7PFLAT Q ⊤ hflat
  rw [hcomplex, hrank, ← hdim] at h
  exact ⟨h.1, hdim, h.2⟩
