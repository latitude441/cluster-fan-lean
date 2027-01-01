/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base035.Basic
public import Library.Base025.Main
public import Library.Base019.Main
public import Library.Base013.MainOpt
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F35.Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F25 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F25.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F25 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F25.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F25 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F25.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F8.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricForm_eq_F19 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F19.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F19 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F19.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F25 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F25.parabolic cs J := rfl

theorem parabolic_eq_F8 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F8.parabolic cs J := rfl

theorem parabolic_eq_F16 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F16.parabolic cs J := rfl

theorem parabolic_eq_F19 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F19.parabolic cs J := rfl

theorem parabolic_eq_F13 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F13.parabolic cs J := rfl

theorem simpleRoot_eq_F25 (i : B) : simpleRoot i = F25.simpleRoot i := rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem simpleRoot_eq_F19 (i : B) : simpleRoot i = F19.simpleRoot i := rfl

theorem roots_eq_F25 (cs : CoxeterSystem M W) : roots cs = F25.roots cs := rfl

theorem roots_eq_F8 (cs : CoxeterSystem M W) : roots cs = F8.roots cs := rfl

theorem roots_eq_F19 (cs : CoxeterSystem M W) : roots cs = F19.roots cs := rfl

theorem isRootReflection_iff_F25 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F25.IsRootReflection cs β t := Iff.rfl

theorem isRootReflection_iff_F8 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F8.IsRootReflection cs β t := Iff.rfl

theorem coxeterGraph_eq_F25 (M : CoxeterMatrix B) : coxeterGraph M = F25.coxeterGraph M := rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

theorem coxeterGraph_eq_F19 (M : CoxeterMatrix B) : coxeterGraph M = F19.coxeterGraph M := rfl

theorem isIrreducible_iff_F25 (M : CoxeterMatrix B) : IsIrreducible M ↔ F25.IsIrreducible M := Iff.rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

theorem isNonneg_iff_F8 (v : B →₀ ℝ) : IsNonneg v ↔ F8.IsNonneg v := Iff.rfl

theorem isNonpos_iff_F8 (v : B →₀ ℝ) : IsNonpos v ↔ F8.IsNonpos v := Iff.rfl

theorem isNonneg_iff_F19 (v : B →₀ ℝ) : IsNonneg v ↔ F19.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F8 (cs : CoxeterSystem M W) : positiveRoots cs = F8.positiveRoots cs := rfl

theorem positiveRoots_eq_F19 (cs : CoxeterSystem M W) : positiveRoots cs = F19.positiveRoots cs := rfl

theorem wallIndices_eq_F25 (M : CoxeterMatrix B) (x : B →₀ ℝ) : wallIndices M x = F25.wallIndices M x := rfl

theorem isFundamentalWeights_iff_F25 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F25.IsFundamentalWeights M ω := Iff.rfl

theorem isFundamentalWeights_iff_F8 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F8.IsFundamentalWeights M ω := Iff.rfl

theorem closedChamberOn_eq_F25 (M : CoxeterMatrix B) (J : Set B) :
    closedChamberOn M J = F25.closedChamberOn M J := rfl

theorem closedChamberOn_univ_eq_F8 (M : CoxeterMatrix B) :
    closedChamberOn M Set.univ = F8.closedChamber M :=
  F25.Glue.closedChamberOn_univ_eq_F8 M

def toF25 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F25.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF25 {cs : CoxeterSystem M W} (χ : F25.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF25_toF25 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF25 (toF25 χ) = χ := rfl

theorem toF25_ofF25 {cs : CoxeterSystem M W} (χ : F25.Bicolouring cs) : toF25 (ofF25 χ) = χ := rfl

theorem toF25_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF25 χ).colour = χ.colour := rfl

theorem prod_eq_F25 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF25 χ).prod b := rfl

theorem coxElt_eq_F25 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    coxElt χ = F25.coxElt (toF25 χ) := rfl

/-- `coxElt χ` is `c = c_b c_w = χ.prod true * χ.prod false`. -/
theorem coxElt_eq [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    coxElt χ = χ.prod true * χ.prod false := rfl

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem toF16_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF16 χ).colour = χ.colour := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F25.Glue.geometricForm_single_single i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F25.Glue.geometricForm_comm u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F25.Glue.geometricForm_simpleRoot_simpleRoot i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F25.Glue.geometricForm_simpleRoot_self i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F25.Glue.geometricReflection_apply i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F25.Glue.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F25.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F25.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- (I) `σ` preserves `B` (form invariance). -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F25.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F25.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F25.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F25.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F25.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F25.Glue.geometricRepresentation_apply_injective cs w

/-- `B(σ(w) u, v) = B(u, σ(w⁻¹) v)` (adjoint form of the invariance). -/
theorem geometricForm_geometricRepresentation_left (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u) v =
      CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w⁻¹ v) :=
  F25.Glue.geometricForm_geometricRepresentation_left cs w u v

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F25.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- `B(σ w α_i, σ w α_i) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F25.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 :=
  F25.Glue.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  F25.Glue.simpleRoot_apply_of_ne h

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 :=
  F25.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F25.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F25.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F25.Glue.geometricRepresentation_mem_roots cs w hβ

/-- `-σ(w) α_i` is a root (it is `σ(w s_i) α_i`). -/
theorem neg_mem_roots_of (cs : CoxeterSystem M W) (w : W) (i : B) :
    -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs :=
  F25.Glue.neg_mem_roots_of cs w i

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F25.Glue.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F25.Glue.orderOf_simple_mul_simple cs i j

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F25.Glue.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F25.Glue.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F25.Glue.simple_mem_parabolic_iff cs

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F25.Glue.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F25.Glue.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F25.Glue.parabolic_le_iff cs

/-- `W_J ≤ W_K` for `J ⊆ K`. -/
theorem parabolic_mono (cs : CoxeterSystem M W) {J K : Set B} (h : J ⊆ K) : parabolic cs J ≤ parabolic cs K :=
  F25.Glue.parabolic_mono cs h

/-- `W_J` is the set of products of words in the letters of `J`. -/
theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F25.Glue.mem_parabolic_iff_exists_wordProd_eq cs

theorem exists_isReduced_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F25.Glue.exists_isReduced_wordProd_eq_of_mem_parabolic cs hw

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((∀ i, 0 ≤ β i) ∨ ∀ i, β i ≤ 0) ∧ ¬ ((∀ i, 0 ≤ β i) ∧ ∀ i, β i ≤ 0) :=
  F25.Glue.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F25.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    ∀ j, 0 ≤ CoxeterSystem.geometricRepresentation cs w (simpleRoot i) j :=
  F25.Glue.nonneg_of_length_lt cs w i h

/-- a right descent `i` of `w` makes `σ(w) α_i`
nonpositive. -/
theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ j, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) j ≤ 0 :=
  F25.Glue.nonpos_of_length_gt cs w i h

/-- `σ` is faithful. -/
theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F25.Glue.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F25.Glue.conj_eq_of_root_eq cs h

/-- `σ(w s_i w⁻¹)` is the reflection along `β = σ(w) α_i`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F25.Glue.geometricRepresentation_conj_apply cs w i v

/-- for finite `W`, `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F25.Glue.geometricForm_pos cs v hv

/-- for finite `W` every entry of `M` is `≠ 0`. -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F25.Glue.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F25.Glue.coxeterGraph_isAcyclic cs

/-- a bipartition into two classes of pairwise commuting simple reflections. -/
theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F25.Glue.exists_bipartition cs

/-- every `x` has a `W`-translate in `C̄ = C̄_univ`. -/
theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M Set.univ :=
  F25.Glue.exists_mem_closedChamber cs x

/-- if `x` and `σ(w) x` lie in `C̄`, then `σ(w) x = x`. -/
theorem eq_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M Set.univ)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M Set.univ) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F25.Glue.eq_of_mem_closedChamber cs hx hwx

/-- Steinberg / Chevalley: for `x ∈ C̄`, `σ(w) x = x` iff `w ∈ W_{J(x)}`. -/
theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamberOn M Set.univ) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (wallIndices M x) :=
  F25.Glue.fix_iff_mem_parabolic cs hx w

/-- `σ(w)` maps a point of the open chamber into the open chamber only for `w = 1`. -/
theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hwx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x)) : w = 1 :=
  F25.Glue.eq_one_of_mem_openChamber cs hx hwx

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F25.Glue.exists_isFundamentalWeights cs

theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') : ω = ω' :=
  F25.Glue.isFundamentalWeights_unique cs hω hω'

/-- the pointwise fixer of `{ω_t : t ∈ T}` is `W_{B \ T}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F25.Glue.fixer_fundamentalWeights cs hω T w

theorem form_self_of_mem_roots (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterMatrix.geometricForm M β β = 1 :=
  F25.Glue.form_self_of_mem_roots cs hβ

theorem eq_one_or_eq_neg_one_of_eq_smul (cs : CoxeterSystem M W) {β γ : B →₀ ℝ}
    (hβ : β ∈ roots cs) (hγ : γ ∈ roots cs) {c : ℝ} (h : β = c • γ) : c = 1 ∨ c = -1 :=
  F25.Glue.eq_one_or_eq_neg_one_of_eq_smul cs hβ hγ h

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : ∀ j, 0 ≤ β j) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i :=
  F25.Glue.eq_simpleRoot_of_support cs hβ hnn i hsupp

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v :=
  F25.Glue.simple_apply_simple_apply cs i v

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F25.Glue.simple_apply_apply_of_ne cs i v h

theorem simple_apply_of_form_eq_zero (cs : CoxeterSystem M W) {i : B} {x : B →₀ ℝ}
    (h : CoxeterMatrix.geometricForm M (simpleRoot i) x = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x :=
  F25.Glue.simple_apply_of_form_eq_zero cs h

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F25.Glue.form_eq_sum v x

theorem form_nonpos_of_nonpos {v x : B →₀ ℝ} (hv : ∀ i, v i ≤ 0) (hx : x ∈ closedChamberOn M Set.univ) :
    CoxeterMatrix.geometricForm M v x ≤ 0 :=
  F25.Glue.form_nonpos_of_nonpos hv hx

theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l :=
  F25.Glue.apply_coord_eq_sum f v l

theorem geometricForm_sum_sum (S : Finset B) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) =
      ∑ k ∈ S, ∑ l ∈ S, -cos (π / M k l) :=
  F25.Glue.geometricForm_sum_sum S

theorem sum_simpleRoot_ne_zero {S : Finset B} {k : B} (hk : k ∈ S) :
    (∑ l ∈ S, simpleRoot l) ≠ 0 :=
  F25.Glue.sum_simpleRoot_ne_zero hk

/-- if every vertex of `S` has two distinct neighbours in `S`, then
`B(Σ_S α, Σ_S α) ≤ 0`. -/
theorem geometricForm_sum_nonpos (S : Finset B)
    (hS : ∀ k ∈ S, ∃ x y : B, x ≠ y ∧ x ∈ S ∧ y ∈ S ∧
      (coxeterGraph M).Adj k x ∧ (coxeterGraph M).Adj k y) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) ≤ 0 :=
  F25.Glue.geometricForm_sum_nonpos S hS

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F25.Glue.coxeterGraph_adj_iff

theorem gram_of_eq_zero {k l : B} (h : M k l = 0) : -cos (π / M k l) = -1 :=
  F25.Glue.gram_of_eq_zero h

theorem gram_diag (k : B) : -cos (π / M k k) = 1 :=
  F25.Glue.gram_diag k

theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 :=
  F25.Glue.gram_nonpos hkl

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F25.Glue.gram_le_neg_half hkl h2

end F8Lemmas

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `C̄_J` membership, unfolded (FaithfulDefs `mem_chamberOn`). -/
theorem mem_closedChamberOn_iff (J : Set B) (x : B →₀ ℝ) :
    x ∈ closedChamberOn M J ↔ ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x :=
  F25.Glue.mem_closedChamberOn_iff J x

/-- `C̄_∅ = V` (FaithfulDefs `chamberOn_empty`). -/
theorem closedChamberOn_empty : closedChamberOn M (∅ : Set B) = Set.univ :=
  F25.Glue.closedChamberOn_empty

/-- `C̄_K ⊆ C̄_J` for `J ⊆ K`. -/
theorem closedChamberOn_anti {J K : Set B} (h : J ⊆ K) : closedChamberOn M K ⊆ closedChamberOn M J :=
  F25.Glue.closedChamberOn_anti h

/-- `W_J` moves only the coordinates in `J`: `(σ(w) v)_i = v_i` for `w ∈ W_J` and `i ∉ J`. -/
theorem parabolic_apply_apply_of_notMem (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) {i : B} (hi : i ∉ J) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w v i = v i :=
  F25.Glue.parabolic_apply_apply_of_notMem cs hw hi v

theorem apply_eq_self_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ}
    (hJ : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) {w : W} (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F25.Glue.apply_eq_self_of_mem_parabolic cs hJ hw

/-- The `i`-th coordinate of `σ(s_i) v` is `v_i - 2 B(α_i, v)`. -/
theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v :=
  F25.Glue.simple_apply_apply_self cs i v

/-- `M i j = 2` gives `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F25.Glue.geometricForm_simpleRoot_of_eq_two h

/-- `M i j = 3` gives `B(α_i, α_j) = -1/2`. -/
theorem geometricForm_simpleRoot_of_eq_three {i j : B} (h : M i j = 3) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) :=
  F25.Glue.geometricForm_simpleRoot_of_eq_three h

/-- Off the diagonal, `B(α_i, α_j) ≤ 0`. -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 :=
  F25.Glue.geometricForm_simpleRoot_nonpos hij

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2`. -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 :=
  F25.Glue.geometricForm_simpleRoot_le_neg_half hij h2

/-- Two distinct non-adjacent nodes have the label `2`. -/
theorem eq_two_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : M i j = 2 :=
  F25.Glue.eq_two_of_not_adj hij h

/-- Distinct non-adjacent nodes have orthogonal simple roots. -/
theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F25.Glue.geometricForm_simpleRoot_of_not_adj hij h

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F25.Glue.coxeterMatrix_eq_two_of_colour_eq (toF25 χ) hij h

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F25.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF25 χ) hij h

theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F25.Glue.colour_ne_of_adj (toF25 χ) h

theorem noncommProd_mul_self_of_forall {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i * f i = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 :=
  F25.Glue.noncommProd_mul_self_of_forall s f comm hf

/-- A colour-class product is an involution: -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F25.Glue.prod_mul_self (toF25 χ) b

/-- `(χ.prod b)⁻¹ = χ.prod b`. -/
theorem prod_inv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (χ.prod b)⁻¹ = χ.prod b :=
  F25.Glue.prod_inv (toF25 χ) b

/-- `c⁻¹ = c_w c_b` for `c = coxElt χ = c_b c_w`. -/
theorem coxElt_inv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    (coxElt χ)⁻¹ = χ.prod false * χ.prod true :=
  F25.Glue.coxElt_inv (toF25 χ)

/-- Auxiliary statement. -/
theorem noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = b)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F25.Glue.noncommProd_apply cs (toF25 χ) b v S hS comm

/-- The class product formula: -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F25.Glue.prod_apply cs (toF25 χ) b v

/-- The class product formula in coordinates: `(σ(χ.prod b) v)_j = v_j - 2 B(α_j, v)` if `j` has colour `b`, and
`v_j` otherwise. -/
theorem prod_apply_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (j : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v j =
      if χ.colour j = b then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j :=
  F25.Glue.prod_apply_apply cs (toF25 χ) b v j

/-- `σ(χ.prod b)` is an involution on vectors. -/
theorem prod_apply_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b)
        (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v :=
  F25.Glue.prod_apply_prod_apply cs (toF25 χ) b v

/-- `σ(c) v = σ(c_b) (σ(c_w) v)`: `c_w` is applied first. -/
theorem coxElt_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (coxElt χ) v =
      CoxeterSystem.geometricRepresentation cs (χ.prod true)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) :=
  F25.Glue.coxElt_apply cs (toF25 χ) v

/-- `⟨v, ω_t⟩ = v t` (copied by text from
FaithfulDefs `form_omega`). -/
theorem form_omega [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) (t : B) : CoxeterMatrix.geometricForm M v (ω t) = v t :=
  F25.Glue.form_omega M hω v t

end New

section F25Main

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and every `J ⊆ B`: every
`x ∈ V` is moved into `C̄_J` by some element of `W_J`. -/
theorem pfd_exists [Finite W] (cs : CoxeterSystem M W) (J : Set B) (x : B →₀ ℝ) :
    ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J :=
  F25.pfd_exists cs J x

/-- For finite `W`: if `x ∈ C̄_J`, `w ∈ W_J` and
`σ(w) x ∈ C̄_J`, then `σ(w) x = x`. -/
theorem pfd_unique [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F25.pfd_unique cs hx hw hwx

/-- For finite `W`, `x ∈ C̄_J` and `w ∈ W_J`:
`σ(w) x = x` iff `w ∈ W_{J ∩ J(x)}`, `J(x) = wallIndices M x`. -/
theorem pfd_stab [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (J ∩ wallIndices M x) :=
  F25.pfd_stab cs hx hw

/-- For finite `W` and a set
`Y ⊆ V` stable under `σ(W_J)`: `Y` has exactly one point in `C̄_J` iff `Y` is nonempty and `W_J` is transitive on
`Y`. -/
theorem domUniq [Finite W] (cs : CoxeterSystem M W) {J : Set B} {Y : Set (B →₀ ℝ)}
    (hY : ∀ w ∈ parabolic cs J, ∀ y ∈ Y, CoxeterSystem.geometricRepresentation cs w y ∈ Y) :
    (∃! y₀, y₀ ∈ Y ∩ closedChamberOn M J) ↔
      (Y.Nonempty ∧ ∀ y ∈ Y, ∀ y' ∈ Y, ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w y = y') :=
  F25.domUniq cs hY

/-- "y, y' in Y are W_J-conjugate <=> dom_J(y) = dom_J(y')".
For finite `W`: if `z = σ(u) y` and `z' = σ(u') y'` with `u, u' ∈ W_J` and `z, z' ∈ C̄_J` (a `J`-dominant point of
each `W_J`-orbit). -/
theorem domUniq_conj [Finite W] (cs : CoxeterSystem M W) {J : Set B} {y y' z z' : B →₀ ℝ} {u u' : W}
    (hu : u ∈ parabolic cs J) (hz : CoxeterSystem.geometricRepresentation cs u y = z)
    (hzJ : z ∈ closedChamberOn M J) (hu' : u' ∈ parabolic cs J)
    (hz' : CoxeterSystem.geometricRepresentation cs u' y' = z') (hz'J : z' ∈ closedChamberOn M J) :
    (∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w y = y') ↔ z = z' :=
  F25.domUniq_conj cs hu hz hzJ hu' hz' hz'J

/-- "p-bar := sigma(v) p in Cbar, q-bar := sigma(v) q in Cbar_{J(p-bar)}, L = J(p-bar) n J(q-bar)". For
finite `W` and `p, q ∈ V` there is `v ∈ W` with `p̄ = σ(v) p ∈ C̄`, `q̄ = σ(v) q ∈ C̄_{J(p̄)}`, and the pointwise
stabiliser of `{p, q}` is `v⁻¹ W_L v` with `L = J(p̄) ∩ J(q̄)`. (No containment of a given `W_κ` is asserted). -/
theorem stab2 [Finite W] (cs : CoxeterSystem M W) (p q : B →₀ ℝ) :
    ∃ v : W, CoxeterSystem.geometricRepresentation cs v p ∈ closedChamberOn M Set.univ ∧
      CoxeterSystem.geometricRepresentation cs v q ∈
        closedChamberOn M (wallIndices M (CoxeterSystem.geometricRepresentation cs v p)) ∧
      ∀ w : W, (CoxeterSystem.geometricRepresentation cs w p = p ∧ CoxeterSystem.geometricRepresentation cs w q = q ↔
        v * w * v⁻¹ ∈ parabolic cs (wallIndices M (CoxeterSystem.geometricRepresentation cs v p) ∩
          wallIndices M (CoxeterSystem.geometricRepresentation cs v q))) :=
  F25.stab2 cs p q

/-- For finite `W` and every finite set `s ⊆ V`: the pointwise stabiliser of `s` is `v⁻¹ W_L v` for some
`v ∈ W` and `L ⊆ B`. -/
theorem stabFin [Finite W] (cs : CoxeterSystem M W) (s : Finset (B →₀ ℝ)) :
    ∃ (v : W) (L : Set B), ∀ w : W,
      (∀ p ∈ s, CoxeterSystem.geometricRepresentation cs w p = p) ↔ v * w * v⁻¹ ∈ parabolic cs L :=
  F25.stabFin cs s

/-- For finite `W` and every subspace
`U ⊆ V`: `w` fixes `U` pointwise iff `w` lies in the subgroup generated by the reflections `s_β`, `β` a root
orthogonal to `U`. -/
theorem fixer_subspace [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (w : W) :
    (∀ u ∈ U, CoxeterSystem.geometricRepresentation cs w u = u) ↔
      w ∈ Subgroup.closure {t : W | ∃ β ∈ roots cs, IsRootReflection cs β t ∧
        ∀ u ∈ U, CoxeterMatrix.geometricForm M β u = 0} :=
  F25.fixer_subspace cs U w

/-- For finite `W` (irreducible or not) and a
node `j` with neighbour set `N` in the Coxeter graph: `ε_j = 1 - ∑_{b ∈ N} cos² (π / M j b) > 0`; hence (a)
`|N| ≤ 3`, (b) `|N| = 3` forces `M j b = 3` for every neighbour `b`, (c) `|N| = 2` forces
`cos² (π / M j b₁) + cos² (π / M j b₂) < 1`. -/
theorem tvStar [Finite W] (cs : CoxeterSystem M W) (j : B) {N : Finset B}
    (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) :
    0 < 1 - ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 ∧ N.card ≤ 3 ∧
      (N.card = 3 → ∀ b ∈ N, M j b = 3) ∧
      (N.card = 2 → ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 < 1) :=
  F25.tvStar cs j hN

/-- For finite `W` there are no 7 distinct nodes
`β = f 0`, `a_i = f 1, f 3, f 5`, `a_i' = f 2, f 4, f 6` with `β ~ a_i ~ a_i'` (`i = 1, 2, 3`) in the Coxeter graph
(test vector `(3; 2,1; 2,1; 2,1)`; other edges among the nodes are allowed). -/
theorem arm1 [Finite W] (cs : CoxeterSystem M W) (f : Fin 7 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧ (coxeterGraph M).Adj (f 1) (f 2) ∧
      (coxeterGraph M).Adj (f 0) (f 3) ∧ (coxeterGraph M).Adj (f 3) (f 4) ∧
      (coxeterGraph M).Adj (f 0) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6)) :=
  F25.arm1 cs f hf

/-- For finite `W` there are no 8 distinct nodes
`β = f 0`, `l = f 1`, `b₁, b₂, b₃ = f 2, f 3, f 4`, `c₁, c₂, c₃ = f 5, f 6, f 7` with `β ~ l`, `β ~ b₁ ~ b₂ ~ b₃` and
`β ~ c₁ ~ c₂ ~ c₃` in the Coxeter graph (test vector `(4; 2; 3,2,1; 3,2,1)`). -/
theorem arm2 [Finite W] (cs : CoxeterSystem M W) (f : Fin 8 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧
      (coxeterGraph M).Adj (f 0) (f 2) ∧ (coxeterGraph M).Adj (f 2) (f 3) ∧ (coxeterGraph M).Adj (f 3) (f 4) ∧
      (coxeterGraph M).Adj (f 0) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6) ∧ (coxeterGraph M).Adj (f 6) (f 7)) :=
  F25.arm2 cs f hf

/-- For finite `W` there are no 9 distinct nodes
`β = f 0`, `l = f 1`, `b₁, b₂ = f 2, f 3`, `c₁, .., c₅ = f 4, .., f 8` with `β ~ l`, `β ~ b₁ ~ b₂` and
`β ~ c₁ ~ c₂ ~ c₃ ~ c₄ ~ c₅` in the Coxeter graph (test vector `(6; 3; 4,2; 5,4,3,2,1)`). -/
theorem arm3 [Finite W] (cs : CoxeterSystem M W) (f : Fin 9 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧
      (coxeterGraph M).Adj (f 0) (f 2) ∧ (coxeterGraph M).Adj (f 2) (f 3) ∧
      (coxeterGraph M).Adj (f 0) (f 4) ∧ (coxeterGraph M).Adj (f 4) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6) ∧
      (coxeterGraph M).Adj (f 6) (f 7) ∧ (coxeterGraph M).Adj (f 7) (f 8)) :=
  F25.arm3 cs f hf

end F25Main

section F19Main

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/--
For every Coxeter system (no finiteness: `σ(s_j)` maps every positive root other than `α_j` to a positive root. -/
theorem supp_sp (cs : CoxeterSystem M W) (j : B) :
    ∀ β ∈ positiveRoots cs, β ≠ simpleRoot j →
      CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs :=
  F19.supp_sp cs j

/-- For finite `W`: every positive root `β` is
`σ(s_{j_1} ⋯ s_{j_m}) α_k` with every letter `j_l` and `k` in `supp β`. -/
theorem supp_desc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ positiveRoots cs, ∃ (l : List B) (k : B), (∀ j ∈ l, β j ≠ 0) ∧ β k ≠ 0 ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot k) = β :=
  F19.supp_desc cs

/-- {beta in roots cs : supp beta in J} = {sigma(u) alpha_j : For finite `W` and every `J ⊆ B`: the roots
supported in `J` are exactly the `σ(u) α_j`, `u ∈ W_J`, `j ∈ J` (`Φ ∩ V_J = Φ_J`). -/
theorem supp_a [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} =
      {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J,
        CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β} :=
  F19.supp_a cs J

/-- For finite `W`: the support of every root induces a connected subgraph of the Coxeter graph
(Mathlib's `Connected` includes `Nonempty`). -/
theorem supp_b [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((coxeterGraph M).induce (β.support : Set B)).Connected :=
  F19.supp_b cs

/-- For finite `W`: a root whose support is pairwise non-adjacent is `α_k` or `-α_k`. -/
theorem supp_c [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k :=
  F19.supp_c cs

theorem supp_a_parRoots [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} = parRoots cs J :=
  F19.supp_a cs J

end F19Main

section F8F13

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the inversion set
`N(w) = {β ∈ Φ⁺ : σ(w⁻¹) β ≤ 0}` is finite and has `ℓ(w)` elements (every Coxeter system). -/
theorem inversionRoots_finite_ncard (cs : CoxeterSystem M W) (w : W) :
    {β | β ∈ positiveRoots cs ∧ IsNonpos (CoxeterSystem.geometricRepresentation cs w⁻¹ β)}.Finite ∧
      {β | β ∈ positiveRoots cs ∧ IsNonpos (CoxeterSystem.geometricRepresentation cs w⁻¹ β)}.ncard =
        cs.length w :=
  F8.inversionRoots_finite_ncard cs w

theorem parabolicCoxeter_fact (cs : CoxeterSystem M W) (K : Set B) :
    ∃ cs' : CoxeterSystem (F13.restrictMatrix M K) (parabolic cs K),
      (∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B)) ∧
        ∀ w : parabolic cs K, cs'.length w = cs.length (w : W) :=
  F13.parabolicCoxeter_fact cs K

end F8F13

end F35.Glue
