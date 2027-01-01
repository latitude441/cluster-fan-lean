/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Basic
public import Library.Base008.Main
public import Library.Base008.Bridge
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base013.Main
public import Library.Base013.Glue
public import Library.Base019.Main
public import Library.Base019.Glue
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F9.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq_F19 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F19.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F9.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F9 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F9.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_F19 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F19.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F9 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F9.parabolic cs J := rfl

theorem parabolic_eq_F13 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F13.parabolic cs J := rfl

theorem longest_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F9.longest cs K := rfl

theorem longest_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F13.longest cs K := rfl

theorem opp_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F9.opp cs K := rfl

theorem opp_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F13.opp cs K := rfl

theorem altProd_eq_F9 {G : Type*} [Monoid G] (x y : G) (k : ℕ) : altProd x y k = F9.altProd x y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [altProd, F9.altProd, ih]

theorem coxeterGraph_eq_F9 (M : CoxeterMatrix B) : coxeterGraph M = F9.coxeterGraph M := rfl

theorem coxeterGraph_eq_F13 (M : CoxeterMatrix B) : coxeterGraph M = F13.coxeterGraph M := rfl

theorem simpleRoot_eq_F9 (i : B) : simpleRoot i = F9.simpleRoot i := rfl

theorem simpleRoot_eq_F19 (i : B) : simpleRoot i = F19.simpleRoot i := rfl

theorem roots_eq_F9 (cs : CoxeterSystem M W) : roots cs = F9.roots cs := rfl

theorem isNonneg_iff_F9 (v : B →₀ ℝ) : IsNonneg v ↔ F9.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F9 (cs : CoxeterSystem M W) : positiveRoots cs = F9.positiveRoots cs := rfl

theorem isRootReflection_iff_F9 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F9.IsRootReflection cs β t := Iff.rfl

theorem isIrreducible_iff_F9 (M : CoxeterMatrix B) : IsIrreducible M ↔ F9.IsIrreducible M := Iff.rfl

theorem closedChamber_eq_F8 (M : CoxeterMatrix B) : closedChamber M = F8.closedChamber M := rfl

theorem openChamber_eq_F8 (M : CoxeterMatrix B) : openChamber M = F8.openChamber M := rfl

theorem wallIndices_eq_F8 (M : CoxeterMatrix B) (x : B →₀ ℝ) : wallIndices M x = F8.wallIndices M x := rfl

theorem isFundamentalWeights_iff_F8 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F8.IsFundamentalWeights M ω := Iff.rfl

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF9 {cs : CoxeterSystem M W} (χ : F9.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF9_toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF9 (toF9 χ) = χ := rfl

theorem toF9_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF9 χ).colour = χ.colour := rfl

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

theorem awWord_iff_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.AWWord ↔ (toF9 χ).AWWord := by
  unfold Bicolouring.AWWord F9.Bicolouring.AWWord
  simp only [altProd_eq_F9]
  exact Iff.rfl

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

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F9.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonneg_of_length_lt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F9.Glue.geometricRepresentation_injective cs

/-- the root reflection `s_β` acts as `v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_conj_apply cs w i v

/-- Expansion of `B` in its first argument: -/
theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F8.CH.form_eq_sum (M := M) v x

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

/-- fundamental weights exist for finite `W`. -/
theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

/-- uniqueness of the fundamental weights. -/
theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') :
    ω = ω' :=
  F8.isFundamentalWeights_unique cs hω hω'

/-- the pointwise fixer of `{ω_t : t ∈ T}` is `W_{B \ T}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, the bipartite product `c = c_b c_w` fixes no nonzero vector. -/
theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) : v = 0 :=
  F9.lemma0_fix cs (toF9 χ) v hv

/-- for finite irreducible `W`, the alternating products of `h` factors are `w₀`. -/
theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : χ.AWWord :=
  (awWord_iff_F9 χ).2 (F9.lemmaAW_word cs hirr (toF9 χ))

/-- `σ(w₀) α_i = -α_{ι i}`. -/
theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) :=
  F9.longest_simpleRoot cs i

/-- `ι` is an involution preserving `M`. -/
theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j :=
  F9.opp_univ_involutive cs

/-- `w₀ s_i w₀ = s_{ι i}`. -/
theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) :=
  F9.Glue.opp_univ_spec cs

/-- `w₀² = 1`. -/
theorem longest_univ_mul_self [Finite W] (cs : CoxeterSystem M W) :
    longest cs Set.univ * longest cs Set.univ = 1 :=
  F9.Glue.longest_mul_self cs

/-- `w₀⁻¹ = w₀`. -/
theorem longest_univ_inv [Finite W] (cs : CoxeterSystem M W) :
    (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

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

end F9Lemmas

section F13Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` every standard parabolic subgroup is finite. -/
theorem finite_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) : Finite (parabolic cs K) :=
  inferInstance

theorem longest_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K ∈ parabolic cs K ∧
      (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
      cs.length (longest cs K) =
        Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
      longest cs K * longest cs K = 1 ∧
      (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K) :=
  F13.Glue.longest_spec cs K hK

theorem opp_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (∀ i ∈ K, opp cs K i ∈ K ∧
        longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
      (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
      (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j) :=
  F13.Glue.opp_spec cs K hK

/-- `w₀(K) ∈ W_K` (finite `W`). -/
theorem longest_mem_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K ∈ parabolic cs K :=
  (longest_spec cs K (finite_parabolic cs K)).1

/-- `w₀(K)² = 1` (finite `W`). -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K * longest cs K = 1 :=
  (longest_spec cs K (finite_parabolic cs K)).2.2.2.2.1

/-- `w₀(K)⁻¹ = w₀(K)` (finite `W`). -/
theorem longest_inv [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    (longest cs K)⁻¹ = longest cs K :=
  inv_eq_of_mul_eq_one_right (longest_mul_self cs K)

/-- `ι_K` maps `K` into `K` (finite `W`). -/
theorem opp_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) {k : B} (hk : k ∈ K) :
    opp cs K k ∈ K :=
  ((opp_spec cs K (finite_parabolic cs K)).1 k hk).1

/-- `ι_K` is an involution on `K` (finite `W`). -/
theorem opp_opp [Finite W] (cs : CoxeterSystem M W) (K : Set B) {k : B} (hk : k ∈ K) :
    opp cs K (opp cs K k) = k :=
  (opp_spec cs K (finite_parabolic cs K)).2.1 k hk

/-- `w₀(J) s_k w₀(J)⁻¹ = s_{ι_J k}` for `k ∈ J` (finite `W`). -/
theorem longest_conj_simple [Finite W] (cs : CoxeterSystem M W) (J : Set B) {k : B} (hk : k ∈ J) :
    longest cs J * cs.simple k * (longest cs J)⁻¹ = cs.simple (opp cs J k) := by
  rw [longest_inv cs J]
  exact ((opp_spec cs J (finite_parabolic cs J)).1 k hk).2

/-- `σ(w₀(K)) α_i = -α_{ι_K i}` for `i ∈ K`, `W_K` finite. -/
theorem longest_simpleRoot_parabolic (cs : CoxeterSystem M W) (K : Set B)
    (hK : Finite (parabolic cs K)) {i : B} (hi : i ∈ K) :
    opp cs K i ∈ K ∧
      CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) =
        -simpleRoot (opp cs K i) :=
  F13.longest_simpleRoot_parabolic cs K hK hi

/-- Adjacency in the Coxeter graph: `i ≠ j` and `M i j ≠ 2`. -/
theorem coxeterGraph_adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 :=
  F13.Glue.coxeterGraph_adj_iff M i j

/-- `M i j = 2` gives `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F13.Glue.geometricForm_simpleRoot_of_eq_two (M := M) h

/-- `M i j = 3` gives `B(α_i, α_j) = -1/2`. -/
theorem geometricForm_simpleRoot_of_eq_three {i j : B} (h : M i j = 3) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) :=
  F13.Glue.geometricForm_simpleRoot_of_eq_three (M := M) h

/-- Off the diagonal, `B(α_i, α_j) ≤ 0`. -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 :=
  F13.Glue.geometricForm_simpleRoot_nonpos (M := M) hij

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2`. -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -(1 / 2) :=
  F13.Glue.geometricForm_simpleRoot_le_neg_half (M := M) hij h2

/-- Every `v : B →₀ ℝ` is `∑_{i ∈ supp v} v i • α_i`. -/
theorem eq_sum_simpleRoot (v : B →₀ ℝ) : v = ∑ i ∈ v.support, v i • simpleRoot i :=
  F13.Glue.eq_sum_simpleRoot v

/-- Bilinear expansion of `B` on finite combinations of simple roots. -/
theorem geometricForm_sum_sum (s t : Finset B) (f g : B → ℝ) :
    CoxeterMatrix.geometricForm M (∑ i ∈ s, f i • simpleRoot i) (∑ j ∈ t, g j • simpleRoot j) =
      ∑ i ∈ s, ∑ j ∈ t, f i * g j * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) :=
  F13.Glue.geometricForm_sum_sum (M := M) s t f g

end F13Lemmas

section HalfStep

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A `noncommProd` over a finset is the product of the list `toList` of the finset. -/
theorem noncommProd_eq_prod_toList {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  classical
  have h := Finset.noncommProd_toFinset s.toList f (by rw [Finset.toList_toFinset]; exact comm)
    (Finset.nodup_toList s)
  refine Eq.trans ?_ h
  exact Finset.noncommProd_congr (Finset.toList_toFinset s).symm (fun _ _ => rfl) comm

theorem prod_eq_tElt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = F19.tElt cs χ.colour b := by
  unfold Bicolouring.prod F19.tElt CoxeterSystem.wordProd
  exact noncommProd_eq_prod_toList _ _ _

/-- `(σ(c_e) v)_j = v_j - 2 B(α_j, v)` for
`χ.colour j = e`, and `v_j` otherwise. For every Coxeter system. -/
theorem prod_apply [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ)
    (j : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j =
      if χ.colour j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  rw [prod_eq_tElt χ e]
  exact (F19.tprod cs χ.colour (fun i j hij h => coxeterMatrix_eq_two_of_colour_eq χ hij h)).2 e v j

/-- `B(α_j, v) = v_j - (N v)_j` (`N = chebN M`; `B(α_j, α_j) = 1`, `B(α_j, α_t) = -N_jt` for `t ≠ j`). -/
theorem geometricForm_simpleRoot_apply [Fintype B] [DecidableEq B] (j : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot j) v = v j - (chebN M).mulVec (⇑v) j := by
  have h1 : CoxeterMatrix.geometricForm M (simpleRoot j) v =
      ∑ i, v i * -Real.cos (Real.pi / M j i) := by
    rw [geometricForm_comm, form_eq_sum, Finset.sum_subset (Finset.subset_univ v.support)]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [geometricForm_simpleRoot_simpleRoot, M.symmetric]
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  have h2 : ∀ i, -Real.cos (Real.pi / M j i) = (if j = i then 1 else 0) - chebN M j i := by
    intro i
    by_cases h : j = i
    · subst h
      simp [chebN]
    · simp [chebN, h]
  rw [h1, Finset.sum_congr rfl (fun i _ => by rw [h2 i])]
  simp only [mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- `(σ(c_e) v)_j = 2 (N v)_j - v_j` for `χ.colour j = e`, and `v_j` otherwise. For every
Coxeter system with `B` finite. -/
theorem halfStep [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j =
      if χ.colour j = e then 2 * (chebN M).mulVec (⇑v) j - v j else v j := by
  rw [prod_apply χ e v j, geometricForm_simpleRoot_apply]
  split_ifs <;> ring

end HalfStep

/-! ## 6. Small lemmas on `chebN`, `chebV`, `colVec` -/

section ChebLemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem chebV_zero [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) : chebV N 0 = 0 := rfl

theorem chebV_one [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) : chebV N 1 = 1 := rfl

theorem chebV_add_two [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) (j : ℕ) :
    chebV N (j + 2) = (2 : ℝ) • N * chebV N (j + 1) - chebV N j := rfl

theorem colVec_apply [Finite B] (A : Matrix B B ℝ) (s t : B) : colVec A s t = A t s := by
  simp [colVec]

theorem chebN_self [DecidableEq B] (M : CoxeterMatrix B) (t : B) : chebN M t t = 0 := by
  simp [chebN]

theorem chebN_of_ne [DecidableEq B] (M : CoxeterMatrix B) {t s : B} (h : t ≠ s) :
    chebN M t s = Real.cos (Real.pi / M t s) := by
  simp [chebN, h]

theorem chebN_symm [DecidableEq B] (M : CoxeterMatrix B) (t s : B) : chebN M t s = chebN M s t := by
  by_cases h : t = s
  · rw [h]
  · rw [chebN_of_ne M h, chebN_of_ne M (Ne.symm h), M.symmetric]

/-- `B(α_t, α_s) = -N_ts` for `t ≠ s`. -/
theorem geometricForm_simpleRoot_of_ne [DecidableEq B] {t s : B} (h : t ≠ s) :
    CoxeterMatrix.geometricForm M (simpleRoot t) (simpleRoot s) = -chebN M t s := by
  rw [geometricForm_simpleRoot_simpleRoot, chebN_of_ne M h]

/-- `N_ts = 0` when `t`, `s` have the same colour. -/
theorem chebN_eq_zero_of_colour_eq [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {t s : B} (h : χ.colour t = χ.colour s) : chebN M t s = 0 := by
  by_cases hts : t = s
  · rw [hts, chebN_self]
  · rw [chebN_of_ne M hts, coxeterMatrix_eq_two_of_colour_eq χ hts h]
    simp [Real.cos_pi_div_two]

/-- `N_uv ≠ 0` only on edges of the Coxeter graph. -/
theorem adj_of_chebN_ne_zero [DecidableEq B] {u v : B} (h : chebN M u v ≠ 0) : (coxeterGraph M).Adj u v := by
  have huv : u ≠ v := fun e => h (by rw [e, chebN_self])
  rw [coxeterGraph_adj_iff]
  refine ⟨huv, fun h2 => h ?_⟩
  rw [chebN_of_ne M huv, h2]
  simp [Real.cos_pi_div_two]

end ChebLemmas

end Glue

end F27
