/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.Challenge
public import Library.Steps.L73foldx
public import Library.Steps.Fussfanab
public import Library.Steps.Fussroot
public import Library.Steps.Clspace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The hypotheses of the main theorems can hold

=== HAND PROOF
All eight theorems speak of a finite irreducible Coxeter system with a two-colouring. `system`: the group of type `A_n` is finite, its diagram is connected, and its nodes have the colouring by parity. `small_case` and `large_case`: type `A_3` with `m = 1` is a case of
part (1) of Theorem A of the geometry paper; type `A_4` with `m = 2` is a case of part (2), because its rank is 4 and `m` is not 1. `atlas`: the exchange graph of the first matrix exists for each two-coloured system (`CLCHART.unitProof_CLSPACE`).

=== FIDELITY
These are not statements of the papers. They show that no main theorem is true only because its hypotheses contradict each other.
-/

namespace ClusterFan.Hypotheses

open ClusterFan.Challenge

/-- For each `n ≥ 1` there is a finite irreducible Coxeter system of type `A_n`, and it has a two-colouring. -/
theorem system (n : ℕ) (hn : 0 < n) : ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A n) W),
    Nonempty (F16.Bicolouring cs) ∧ F16.IsIrreducible (CoxeterMatrix.A n) := by
  let cs := (CoxeterMatrix.A n).toCoxeterSystem
  haveI : Finite (CoxeterMatrix.A n).Group := FOLDB.finite_A cs
  have h : F16.IsIrreducible (CoxeterMatrix.A n) := FUSSFIX.irr_typeA hn
  exact ⟨_, inferInstance, inferInstance, cs, FUSSROOT.col_A cs, h⟩

/-- The hypotheses of the Main Theorem, of Theorems A to D of the fan paper and of Theorems A to C of the geometry paper hold: type `A_3`. -/
theorem hypotheses : ∃ (B : Type) (W : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Group W),
    Finite W ∧ ∃ (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (_ : F16.Bicolouring cs), F16.IsIrreducible M := by
  obtain ⟨W, i1, i2, cs, ⟨χ⟩, h2⟩ := system 3 (by norm_num)
  exact ⟨Fin 3, W, inferInstance, inferInstance, i1, i2, _, cs, χ, h2⟩

/-- Theorem A (1) of the geometry paper has cases: type `A_3`, `m = 1`. -/
theorem small_case : Small (CoxeterMatrix.A 3) 1 := Or.inr (Or.inl ⟨Equiv.refl _, fun _ _ => rfl⟩)

/-- Theorem A (2) of the geometry paper has cases: type `A_4`, `m = 2`. -/
theorem large_case : ¬ Small (CoxeterMatrix.A 4) 2 := by
  rintro (h | ⟨e, -⟩ | ⟨h, -⟩)
  · simp at h
  · have := Fintype.card_congr e; simp at this
  · norm_num at h

/-- The exchange graphs of Theorem B of the geometry paper exist for each two-coloured Coxeter system. -/
theorem atlas {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) :
    ∃ (A : CLCHART.TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), ∀ i j, A.v s₀ (e₀ i) (e₀ j) = CLCHART.v0 χ i j :=
  CLCHART.unitProof_CLSPACE.1 B (CLCHART.v0 χ)

end ClusterFan.Hypotheses
