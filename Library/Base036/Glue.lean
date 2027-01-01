/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Basic
public import Library.Base025.Glue
public import Library.Base027.Glue
public import Library.Base013.Glue
public import Library.Base019.Glue
public import Library.Base008.Main
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace Glue

open Real

/-! ## 1. rfl bridges -/

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F25 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F25.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F25 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F25.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F25 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F25.CoxeterSystem.geometricRepresentation cs := rfl

theorem coxeterGraph_eq_F25 (M : CoxeterMatrix B) : coxeterGraph M = F25.coxeterGraph M := rfl

theorem simpleRoot_eq_F25 (i : B) : simpleRoot i = F25.simpleRoot i := rfl

theorem roots_eq_F25 (cs : CoxeterSystem M W) : roots cs = F25.roots cs := rfl

theorem isIrreducible_iff_F25 (M : CoxeterMatrix B) : IsIrreducible M ↔ F25.IsIrreducible M := Iff.rfl

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem coxeterGraph_eq_F16 (M : CoxeterMatrix B) : coxeterGraph M = F16.coxeterGraph M := rfl

theorem simpleRoot_eq_F16 (i : B) : simpleRoot i = F16.simpleRoot i := rfl

theorem roots_eq_F16 (cs : CoxeterSystem M W) : roots cs = F16.roots cs := rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

theorem geometricForm_eq_F27 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F27.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F27 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F27.CoxeterSystem.geometricRepresentation cs := rfl

theorem coxeterGraph_eq_F27 (M : CoxeterMatrix B) : coxeterGraph M = F27.coxeterGraph M := rfl

theorem simpleRoot_eq_F27 (i : B) : simpleRoot i = F27.simpleRoot i := rfl

theorem roots_eq_F27 (cs : CoxeterSystem M W) : roots cs = F27.roots cs := rfl

theorem isIrreducible_iff_F27 (M : CoxeterMatrix B) : IsIrreducible M ↔ F27.IsIrreducible M := Iff.rfl

theorem chebN_eq_F27 [DecidableEq B] (M : CoxeterMatrix B) : chebN M = F27.chebN M := rfl

theorem pathSet_eq_F27 [Fintype B] (M : CoxeterMatrix B) (s t : B) : pathSet M s t = F27.pathSet M s t := rfl

theorem pathWeight_eq_F27 [Fintype B] (M : CoxeterMatrix B) (s t : B) :
    pathWeight M s t = F27.pathWeight M s t := rfl

theorem detPoly_eq_F27 [DecidableEq B] (M : CoxeterMatrix B) (X : Finset B) : detPoly M X = F27.detPoly M X := rfl

theorem holeRho_eq_F27 [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (s t : B) (l : ℤ) :
    holeRho M s t l = F27.holeRho M s t l := rfl

theorem restrictMatrix_eq_F13 (M : CoxeterMatrix B) (K : Set B) : restrictMatrix M K = F13.restrictMatrix M K := rfl

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem roots_eq_F8 (cs : CoxeterSystem M W) : roots cs = F8.roots cs := rfl

theorem geometricForm_eq_F19 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F19.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F19 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F19.CoxeterSystem.geometricRepresentation cs := rfl

theorem coxeterGraph_eq_F19 (M : CoxeterMatrix B) : coxeterGraph M = F19.coxeterGraph M := rfl

theorem simpleRoot_eq_F19 (i : B) : simpleRoot i = F19.simpleRoot i := rfl

theorem roots_eq_F19 (cs : CoxeterSystem M W) : roots cs = F19.roots cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

def toF25 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F25.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF27 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F27.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def ofF16 {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF16_toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF16 (toF16 χ) = χ := rfl

theorem toF25_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF25 χ).colour = χ.colour := rfl

theorem toF16_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF16 χ).colour = χ.colour := rfl

theorem toF27_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF27 χ).colour = χ.colour := rfl

theorem prod_eq_F25 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF25 χ).prod b := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

theorem prod_eq_F27 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF27 χ).prod b := rfl

end Bridges

section BridgesType

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : xv χ = F16.xv (toF16 χ) := rfl

end BridgesType

section Layer

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F25.Glue.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F25.Glue.coxeterMatrix_ne_zero cs i j

theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F25.Glue.coxeterGraph_isAcyclic cs

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F25.Glue.exists_bipartition cs

/-- The adjacency criterion of the Coxeter graph. -/
theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F25.Glue.coxeterGraph_adj_iff

/-- The Gram entries `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M i j) :=
  F25.Glue.geometricForm_simpleRoot_simpleRoot i j

/-- The form is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F25.Glue.geometricForm_comm u v

/-- `c_e² = 1` (the simple reflections of one colour commute and are involutions). -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F25.Glue.prod_mul_self (toF25 χ) b

/-- `(σ(c_e) v)_j = v_j - 2 B(α_j, v)` for
`χ.colour j = e`, and `v_j` otherwise. -/
theorem prod_apply_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ)
    (j : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j =
      if χ.colour j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j :=
  F25.Glue.prod_apply_apply cs (toF25 χ) e v j

end Layer

section Ball

variable {B : Type*}

theorem left_mem_pathSet [Fintype B] (M : CoxeterMatrix B) (s t : B) : s ∈ pathSet M s t := by
  simp [pathSet]

theorem right_mem_pathSet [Fintype B] (M : CoxeterMatrix B) (s t : B) : t ∈ pathSet M s t := by
  simp [pathSet]

theorem mem_ballSet_iff [Fintype B] (M : CoxeterMatrix B) (s t : B) (l : ℕ) (x : B) :
    x ∈ ballSet M s t l ↔ ∃ p ∈ pathSet M s t, (coxeterGraph M).dist p x ≤ l := by
  simp [ballSet]

theorem pathSet_subset_ballSet [Fintype B] (M : CoxeterMatrix B) (s t : B) (l : ℕ) :
    pathSet M s t ⊆ ballSet M s t l := by
  intro p hp
  exact (mem_ballSet_iff M s t l p).mpr ⟨p, hp, by simp⟩

theorem left_mem_ballSet [Fintype B] (M : CoxeterMatrix B) (s t : B) (l : ℕ) : s ∈ ballSet M s t l :=
  pathSet_subset_ballSet M s t l (left_mem_pathSet M s t)

theorem right_mem_ballSet [Fintype B] (M : CoxeterMatrix B) (s t : B) (l : ℕ) : t ∈ ballSet M s t l :=
  pathSet_subset_ballSet M s t l (right_mem_pathSet M s t)

/-- The entries of `restrictMatrix M K` are the entries of `M`. -/
theorem restrictMatrix_apply (M : CoxeterMatrix B) (K : Set B) (i j : K) :
    restrictMatrix M K i j = M (i : B) (j : B) := rfl

/-- The Coxeter graph of `M|_K` is the subgraph of the Coxeter graph of `M` induced on `K`. -/
theorem coxeterGraph_restrictMatrix (M : CoxeterMatrix B) (K : Set B) :
    coxeterGraph (restrictMatrix M K) = (coxeterGraph M).induce K := by
  ext i j
  simp only [coxeterGraph, SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, Function.Embedding.subtype_apply,
    ne_eq, Subtype.ext_iff, restrictMatrix_apply]

end Ball

end Glue

end F36
