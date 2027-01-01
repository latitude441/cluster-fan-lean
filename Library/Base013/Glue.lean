/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Basic
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base007.Main
public import Library.Base008.Main
public import Library.Base008.Bridge
public import Library.Base002.CoxGeomRep
public import Library.Base002.CoxParabolicPort

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13

open Real

section F9Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The roots `Φ = {σ(w) α_i : -/
def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

/-- `v` is nonnegative: -/
def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

def positiveRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonneg β}

def IsRootReflection (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) : Prop :=
  ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β ∧
    t = w * cs.simple i * w⁻¹

/-- `M` is irreducible: -/
def IsIrreducible (M : CoxeterMatrix B) : Prop :=
  Nonempty B ∧ (coxeterGraph M).Connected

/-- `u` is the longest element `w₀(K)` of `W_K`:
`longest cs K` is the `Classical.epsilon` of this predicate. -/
def IsLongest (cs : CoxeterSystem M W) (K : Set B) (u : W) : Prop :=
  u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u

/-- `v` is nonpositive: -/
def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

def negativeRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonpos β}

end F9Defs

section Chambers

variable {B : Type*}

/-- The closed fundamental chamber `C̄ = {x : -/
def closedChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) x}

/-- The open fundamental chamber `C = {x : -/
def openChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x}

def wallIndices (M : CoxeterMatrix B) (x : B →₀ ℝ) : Set B :=
  {i | CoxeterMatrix.geometricForm M (simpleRoot i) x = 0}

end Chambers

namespace Glue

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F9.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq_port (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F2.CoxGeom.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F9.CoxeterMatrix.geometricReflection M := rfl

theorem geometricReflection_eq_port (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F2.CoxGeom.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F9 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F9.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F9 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F9.parabolic cs J := rfl

theorem parabolic_eq_F7 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F7.parabolic cs J := rfl

theorem parabolic_eq_port (cs : CoxeterSystem M W) (J : Set B) :
    parabolic cs J = F2.CoxParabolic.parabolic cs J := rfl

theorem longest_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F9.longest cs K := rfl

theorem longest_eq_F7 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F7.longest cs K := rfl

theorem opp_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F9.opp cs K := rfl

theorem opp_eq_F7 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F7.opp cs K := rfl

theorem coxeterGraph_eq_F9 (M : CoxeterMatrix B) : coxeterGraph M = F9.coxeterGraph M := rfl

theorem coxeterGraph_eq_F7 (M : CoxeterMatrix B) : coxeterGraph M = F7.coxeterGraph M := rfl

theorem simpleRoot_eq_F9 (i : B) : simpleRoot i = F9.simpleRoot i := rfl

theorem roots_eq_F9 (cs : CoxeterSystem M W) : roots cs = F9.roots cs := rfl

theorem isNonneg_iff_F9 (v : B →₀ ℝ) : IsNonneg v ↔ F9.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F9 (cs : CoxeterSystem M W) : positiveRoots cs = F9.positiveRoots cs := rfl

theorem isRootReflection_iff_F9 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F9.IsRootReflection cs β t := Iff.rfl

theorem isIrreducible_iff_F9 (M : CoxeterMatrix B) : IsIrreducible M ↔ F9.IsIrreducible M := Iff.rfl

theorem isLongest_iff_F9 (cs : CoxeterSystem M W) (K : Set B) (u : W) :
    IsLongest cs K u ↔ F9.IsLongest cs K u := Iff.rfl

theorem isNonpos_iff_F9 (v : B →₀ ℝ) : IsNonpos v ↔ F9.IsNonpos v := Iff.rfl

theorem negativeRoots_eq_F9 (cs : CoxeterSystem M W) : negativeRoots cs = F9.negativeRoots cs := rfl

theorem closedChamber_eq_F9 (M : CoxeterMatrix B) : closedChamber M = F9.closedChamber M := rfl

theorem openChamber_eq_F9 (M : CoxeterMatrix B) : openChamber M = F9.openChamber M := rfl

theorem wallIndices_eq_F9 (M : CoxeterMatrix B) (x : B →₀ ℝ) : wallIndices M x = F9.wallIndices M x := rfl

theorem longest_eq_epsilon (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K = Classical.epsilon (IsLongest cs K) := rfl

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF7 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F7.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

/-- `c_b(univ) = c_b`: -/
theorem prodOn_univ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prodOn Finset.univ b = χ.prod b := rfl

/-- `h(univ) = h`. -/
theorem orderOn_univ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.orderOn Finset.univ = χ.order := rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F9.Glue.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F9.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F9.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F9.Glue.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F9.Glue.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F9.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F9.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F9.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F9.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F9.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F9.Glue.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F9.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F9.Glue.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F9.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F9.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F9.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F9.Glue.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F9.Glue.simple_injective cs

/-- `orderOf (s_i s_j) = M i j`. -/
theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F9.Glue.orderOf_simple_mul_simple cs i j

theorem orderOf_simple (cs : CoxeterSystem M W) (i : B) : orderOf (cs.simple i) = 2 :=
  F9.Glue.orderOf_simple cs i

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F9.Glue.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F9.Glue.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F9.Glue.simple_mem_parabolic_iff cs

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F9.Glue.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F9.Glue.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F9.Glue.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F9.Glue.mem_parabolic_iff_exists_wordProd_eq cs

theorem existsUnique_isLongest [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ∃! u : W, IsLongest cs K u :=
  F9.Glue.existsUnique_isLongest cs K

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β) :=
  F9.Glue.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F9.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonpos_of_length_gt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F9.Glue.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F9.Glue.conj_eq_of_root_eq cs h

/-- the root reflection `s_β` acts as `v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_conj_apply cs w i v

/-- positive roots ↔ reflections. -/
theorem rootReflection_bijective (cs : CoxeterSystem M W) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t :=
  F9.Glue.rootReflection_bijective cs

theorem longest_roots [Finite W] (cs : CoxeterSystem M W) (w₀ : W) (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j :=
  F9.Glue.longest_roots cs w₀ hw₀

/-- for finite `W` the canonical form is positive definite. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F9.Glue.geometricForm_pos cs v hv

/-- for finite `W` no label is `∞` (`0`). -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F9.Glue.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F9.Glue.coxeterGraph_isAcyclic cs

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F9.Glue.exists_bipartition cs

theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M :=
  F9.Glue.exists_mem_closedChamber cs x

/-- each orbit meets `C̄` once. -/
theorem eq_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F9.Glue.eq_of_mem_closedChamber cs hx hwx

theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamber M) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (wallIndices M x) :=
  F9.Glue.fix_iff_mem_parabolic cs hx w

theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ openChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ openChamber M) : w = 1 :=
  F9.Glue.eq_one_of_mem_openChamber cs hx hwx

end F8Lemmas

section F2Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem wordProd_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {ω : List B}
    (hω : ∀ i ∈ ω, i ∈ J) : cs.wordProd ω ∈ parabolic cs J :=
  F2.CoxParabolic.wordProd_mem_parabolic cs hω

theorem parabolic_mono (cs : CoxeterSystem M W) {J J' : Set B} (h : J ⊆ J') :
    parabolic cs J ≤ parabolic cs J' :=
  F2.CoxParabolic.parabolic_mono cs h

theorem exists_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) : ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F2.CoxParabolic.exists_wordProd_eq_of_mem_parabolic cs hw

theorem exists_isReduced_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hw

theorem simple_mem_parabolic_of_isLeftDescent (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) {i : B} (hi : cs.IsLeftDescent w i) : cs.simple i ∈ parabolic cs J :=
  F2.CoxParabolic.simple_mem_parabolic_of_isLeftDescent cs hw hi

theorem simple_mem_parabolic_of_isReduced (cs : CoxeterSystem M W) {J : Set B} :
    ∀ ω : List B, cs.IsReduced ω → cs.wordProd ω ∈ parabolic cs J →
      ∀ i ∈ ω, cs.simple i ∈ parabolic cs J :=
  F2.CoxParabolic.simple_mem_parabolic_of_isReduced cs

theorem exists_rightDescent_mem_of_mem_parabolic_of_ne_one (cs : CoxeterSystem M W) {J : Set B}
    {v : W} (hv : v ∈ parabolic cs J) (hv₁ : v ≠ 1) : ∃ i ∈ J, cs.IsRightDescent v i :=
  F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hv hv₁

end F2Lemmas

section F7F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K ∈ parabolic cs K ∧
      (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
      cs.length (longest cs K) =
        Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
      longest cs K * longest cs K = 1 ∧
      (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K) :=
  F7.longest_spec cs K hK

theorem opp_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (∀ i ∈ K, opp cs K i ∈ K ∧
        longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
      (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
      (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j) :=
  F7.opp_spec cs K hK

theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) :=
  F7.longest_univ_spec cs

theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) :=
  F7.opp_univ_spec cs

theorem bip_preserve_or_swap {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (φ : G ≃g G) :
    (∀ v, c (φ v) = c v) ∨ (∀ v, c (φ v) ≠ c v) :=
  F7.bip_preserve_or_swap G hG c hc φ

theorem bip_swap_ne {V : Type*} (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hswap : ∀ v, c (φ v) ≠ c v) : ∀ v, φ v ≠ v :=
  F7.bip_swap_ne G c φ hswap

theorem bip_swap_card_even {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) :=
  F7.bip_swap_card_even G c φ hinv hswap

theorem bip_coxeterGraph {B' : Type*} [Fintype B'] (M' : CoxeterMatrix B')
    (hconn : (coxeterGraph M').Connected) (c : B' → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M' i j = 2) (σ : B' → B') (hσ : Function.Involutive σ)
    (hM : ∀ i j, M' (σ i) (σ j) = M' i j) :
    ((∀ i, c (σ i) = c i) ∨ (∀ i, c (σ i) ≠ c i)) ∧
      ((∀ i, c (σ i) ≠ c i) → (∀ i, σ i ≠ i) ∧ Even (Fintype.card B')) :=
  F7.bip_coxeterGraph M' hconn c hc σ hσ hM

/-- `σ(w₀) α_i = -α_{ι i}` for finite `W`. -/
theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) :=
  F9.longest_simpleRoot cs i

theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j :=
  F9.opp_univ_involutive cs

theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F9.lemmaCC cs hirr (toF9 χ)

end F7F9Lemmas

/-! ## 6. Small new lemmas (proved here) -/

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A parabolic subgroup of a finite Coxeter group is finite. -/
theorem finite_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) : Finite (parabolic cs K) :=
  inferInstance

/-- `w₀(K)` satisfies `IsLongest cs K` (`W_K` finite). -/
theorem isLongest_longest (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    IsLongest cs K (longest cs K) :=
  ⟨(longest_spec cs K hK).1, (longest_spec cs K hK).2.1⟩

/-- `w₀(K)² = 1` (`W_K` finite). -/
theorem longest_mul_self (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K * longest cs K = 1 :=
  (longest_spec cs K hK).2.2.2.2.1

/-- `w₀(K)⁻¹ = w₀(K)` (`W_K` finite). -/
theorem longest_inv (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (longest cs K)⁻¹ = longest cs K :=
  inv_eq_of_mul_eq_one_right (longest_mul_self cs K hK)

/-- `s_i` and `s_{ι_K i}` are conjugate (by `w₀(K)`), for `i ∈ K`, `W_K` finite. -/
theorem isConj_simple_opp (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) {i : B}
    (hi : i ∈ K) : IsConj (cs.simple i) (cs.simple (opp cs K i)) := by
  refine isConj_iff.mpr ⟨longest cs K, ?_⟩
  rw [longest_inv cs K hK]
  exact ((opp_spec cs K hK).1 i hi).2

/-- Adjacency in the Coxeter graph: `i ≠ j` and `M i j ≠ 2`. -/
theorem coxeterGraph_adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, h⟩
    · exact ⟨hij, by rw [M.symmetric]; exact h⟩
  · rintro ⟨hij, h⟩
    exact ⟨hij, Or.inl h⟩

/-- The Coxeter graph of the restricted matrix is the induced subgraph. -/
theorem coxeterGraph_restrict (M : CoxeterMatrix B) (K : Set B) :
    coxeterGraph (restrictMatrix M K) = (coxeterGraph M).induce K := by
  ext i j
  simp only [coxeterGraph, SimpleGraph.fromRel_adj, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply, ne_eq, Subtype.ext_iff]
  rfl

/-- `K` is connected iff the restricted matrix is irreducible. -/
theorem isConnectedOn_iff_isIrreducible (M : CoxeterMatrix B) (K : Finset B) :
    IsConnectedOn M K ↔ IsIrreducible (restrictMatrix M (K : Set B)) := by
  unfold IsConnectedOn IsIrreducible
  rw [coxeterGraph_restrict]
  exact ⟨fun h => ⟨h.nonempty, h⟩, fun h => h.2⟩

/-- Two distinct nodes of one colour have `M i j = 2`. -/
theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F9.Glue.coxeterMatrix_eq_two_of_colour_eq (toF9 χ) hij h

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F9.Glue.colour_ne_of_adj (toF9 χ) h

end New

section FormHelpers

variable {B : Type*} {M : CoxeterMatrix B}

/-- `M i j = 2` gives `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  simp [Real.cos_pi_div_two]

/-- `M i j = 3` gives `B(α_i, α_j) = -1/2`. -/
theorem geometricForm_simpleRoot_of_eq_three {i j : B} (h : M i j = 3) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  push_cast
  rw [Real.cos_pi_div_three]

/-- Off the diagonal, `B(α_i, α_j) ≤ 0` (`cos (π / m) ≥ 0` for `m ≥ 2`, and `cos 0 = 1` for the label `0 = ∞`). -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, neg_nonpos]
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · rw [h0]; simp
  · apply Real.cos_nonneg_of_mem_Icc
    have hm : (2 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 2 ≤ M i j)
    constructor
    · have : 0 ≤ π / (M i j : ℝ) := div_nonneg Real.pi_pos.le (by linarith)
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2` (`cos (π / m) ≥ 1/2` for `m ≥ 3`, `cos 0 = 1`). -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -(1 / 2) := by
  rw [geometricForm_simpleRoot_simpleRoot, neg_le_neg_iff]
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · rw [h0]; norm_num
  · have hm : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i j)
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact div_nonneg Real.pi_pos.le (by linarith)
    · linarith [Real.pi_pos, show π / 3 ≤ π by linarith [Real.pi_pos]]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

/-- Every `v : B →₀ ℝ` is `∑_{i ∈ supp v} v i • α_i`. -/
theorem eq_sum_simpleRoot (v : B →₀ ℝ) : v = ∑ i ∈ v.support, v i • simpleRoot i := by
  conv_lhs => rw [← Finsupp.sum_single v]
  simp [Finsupp.sum, simpleRoot, Finsupp.smul_single]

/-- Bilinear expansion of `B` on finite combinations of simple roots. -/
theorem geometricForm_sum_sum (s t : Finset B) (f g : B → ℝ) :
    CoxeterMatrix.geometricForm M (∑ i ∈ s, f i • simpleRoot i) (∑ j ∈ t, g j • simpleRoot j) =
      ∑ i ∈ s, ∑ j ∈ t, f i * g j * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
  simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end FormHelpers

end Glue

end F13
