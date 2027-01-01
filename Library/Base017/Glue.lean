/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Defs
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F8.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F8 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F8.parabolic cs J := rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

end Bridges

section Form

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F8.Bridge.geometricForm_single_single (M := M) i j a b

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 :=
  F8.Bridge.simpleRoot_ne_zero i

theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricReflection_apply (M := M) i v

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F8.Bridge.simple_mem_parabolic cs hi

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F8.Bridge.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F8.Bridge.mem_parabolic_iff_exists_wordProd_eq cs

theorem gram_diag (k : B) : -cos (π / M k k) = 1 :=
  F8.PD.gram_diag (M := M) k

theorem gram_of_eq_zero {k l : B} (h : M k l = 0) : -cos (π / M k l) = -1 :=
  F8.PD.gram_of_eq_zero (M := M) h

/-- labels `≥ 2` or `0 = ∞`. -/
theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 :=
  F8.PD.gram_nonpos (M := M) hkl

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F8.PD.gram_le_neg_half (M := M) hkl h2

/-- Adjacency in the Coxeter graph: -/
theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff (M := M)

end Form

section Finite

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

theorem posDef [Finite W] (cs : CoxeterSystem M W) : PosDef M :=
  fun v hv => F8.geometricForm_pos cs v hv

/-- for finite `W` no label is `∞` (`0`). -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F8.coxeterMatrix_ne_zero cs i j

/-- the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F8.coxeterGraph_isAcyclic cs

/-- a proper 2-colouring of the Coxeter graph. -/
theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F8.exists_bipartition cs

end Finite

end Glue

end F17
