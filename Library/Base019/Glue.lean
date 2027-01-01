/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Basic
public import Library.Base008.Main
public import Library.Base013.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19.Glue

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

theorem roots_eq_F8 (cs : CoxeterSystem M W) : roots cs = F8.roots cs := rfl

theorem isNonneg_iff_F8 (v : B →₀ ℝ) : IsNonneg v ↔ F8.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F8 (cs : CoxeterSystem M W) : positiveRoots cs = F8.positiveRoots cs := rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

theorem isLabel3Path_iff_F13 {n : ℕ} (x : Fin n → B) : IsLabel3Path M x ↔ F13.IsLabel3Path M x := Iff.rfl

/-- Membership in `Φ⁺`, unfolded. -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F8.Bridge.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F8.Bridge.geometricRepresentation_simple cs i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_simpleRoot cs i

/-- (I) `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F8.Bridge.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F8.Bridge.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- `B(σ w α_i, σ w α_i) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F8.Bridge.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := F8.Inv.simpleRoot_apply_of_ne h

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F8.Bridge.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F8.Bridge.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

/-- `-σ(w) α_i` is a root (it is `σ(w s_i) α_i`). -/
theorem neg_mem_roots_of (cs : CoxeterSystem M W) (w : W) (i : B) :
    -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs :=
  F8.Roots.neg_mem_roots_of cs w i

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F8.Bridge.simple_injective cs

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F8.Bridge.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F8.Bridge.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F8.Bridge.simple_mem_parabolic_iff cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F8.Bridge.parabolic_le_iff cs

/-- `W_J` is the set of products of words in the letters of `J`. -/
theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F8.Bridge.mem_parabolic_iff_exists_wordProd_eq cs

/-- every Coxeter system. -/
theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F8.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.neg_mem_roots_iff cs β

/-- `σ(w s_i w⁻¹)` is the reflection along `β = σ(w) α_i`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.geometricRepresentation_conj_apply cs w i v

/-- for finite `W`, `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

/-- for finite `W` every entry of `M` is `≠ 0`. -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F8.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F8.coxeterGraph_isAcyclic cs

/-- a bipartition into two classes of pairwise commuting simple reflections. -/
theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F8.exists_bipartition cs

/-- every `x` has a `W`-translate in the closed chamber `{y : ∀ i, B(α_i, y) ≥ 0}`. -/
theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x) :=
  F8.exists_mem_closedChamber cs x

/-- `σ(w)` maps a point of the open chamber into the open chamber only for `w = 1`. -/
theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hwx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x)) : w = 1 :=
  F8.eq_one_of_mem_openChamber cs hx hwx

theorem titsFacts (cs : CoxeterSystem M W) : F8.TitsFacts cs :=
  ⟨F8.nonneg_of_length_lt cs, F8.nonpos_of_length_gt cs, F8.root_nonneg_or_nonpos cs⟩

theorem form_self_of_mem_roots (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterMatrix.geometricForm M β β = 1 :=
  F8.Roots.form_self_of_mem_roots cs hβ

theorem eq_one_or_eq_neg_one_of_eq_smul (cs : CoxeterSystem M W) {β γ : B →₀ ℝ}
    (hβ : β ∈ roots cs) (hγ : γ ∈ roots cs) {c : ℝ} (h : β = c • γ) : c = 1 ∨ c = -1 :=
  F8.Roots.eq_one_or_eq_neg_one_of_eq_smul cs hβ hγ h

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i :=
  F8.Inv.eq_simpleRoot_of_support cs hβ hnn i hsupp

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v :=
  F8.Inv.simple_apply_simple_apply cs i v

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F8.Inv.simple_apply_apply_of_ne cs i v h

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F8.Inv.simple_apply_mem_positiveRoots cs (titsFacts cs) i hβ hne

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := F8.Inv.isNonneg_simpleRoot i

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F8.Inv.simpleRoot_mem_positiveRoots cs i

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) :=
  F8.Inv.not_isNonneg_neg_simpleRoot i

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F8.CH.form_eq_sum (M := M) v x

theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l :=
  F8.Roots.apply_coord_eq_sum f v l

theorem geometricForm_sum_sum (S : Finset B) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) =
      ∑ k ∈ S, ∑ l ∈ S, -cos (π / M k l) :=
  F8.PD.geometricForm_sum_sum (M := M) S

theorem sum_simpleRoot_ne_zero {S : Finset B} {k : B} (hk : k ∈ S) :
    (∑ l ∈ S, simpleRoot l) ≠ 0 :=
  F8.PD.sum_simpleRoot_ne_zero hk

/-- if every vertex of `S` has two distinct neighbours in `S`,
then `B(Σ_S α, Σ_S α) ≤ 0`. -/
theorem geometricForm_sum_nonpos (S : Finset B)
    (hS : ∀ k ∈ S, ∃ x y : B, x ≠ y ∧ x ∈ S ∧ y ∈ S ∧
      (coxeterGraph M).Adj k x ∧ (coxeterGraph M).Adj k y) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) ≤ 0 :=
  F8.PD.geometricForm_sum_nonpos (M := M) S hS

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff

theorem gram_diag (k : B) : -cos (π / M k k) = 1 := F8.PD.gram_diag k

theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 := F8.PD.gram_nonpos hkl

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F8.PD.gram_le_neg_half hkl h2

end F8Lemmas

/-! ## 3. Small new lemmas (own proofs) -/

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The `i`-th coordinate of `σ(s_i) v` is `v_i - 2 B(α_i, v)`. -/
theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_self,
    smul_eq_mul, mul_one]

theorem mem_positiveRoots_of_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : 0 < β i) : β ∈ positiveRoots cs := by
  refine ⟨hβ, ?_⟩
  rcases (root_nonneg_or_nonpos cs β hβ).1 with h | h
  · exact h
  · exact absurd (h i) (not_le.mpr hi)

theorem neg_mem_positiveRoots_of_neg (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : β i < 0) : -β ∈ positiveRoots cs := by
  refine mem_positiveRoots_of_pos cs ((neg_mem_roots_iff cs β).mpr hβ) (i := i) ?_
  rw [Finsupp.neg_apply]
  linarith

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

/-- `M i j = 4` gives `B(α_i, α_j) = -√2/2`. -/
theorem geometricForm_simpleRoot_of_eq_four {i j : B} (h : M i j = 4) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(√2 / 2) := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  push_cast
  rw [Real.cos_pi_div_four]

/-- `4 cos² (π / 3) = 1` at a label `3`. -/
theorem four_cos_sq_of_eq_three {i j : B} (h : M i j = 3) : 4 * Real.cos (Real.pi / M i j) ^ 2 = 1 := by
  rw [h]
  push_cast
  rw [Real.cos_pi_div_three]
  norm_num

/-- `4 cos² (π / 4) = 2` at a label `4`. -/
theorem four_cos_sq_of_eq_four {i j : B} (h : M i j = 4) : 4 * Real.cos (Real.pi / M i j) ^ 2 = 2 := by
  rw [h]
  push_cast
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Off the diagonal, `B(α_i, α_j) ≤ 0`. -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_nonpos hij

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2`. -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_le_neg_half hij h2

/-- Two distinct non-adjacent nodes have the label `2`. -/
theorem eq_two_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : M i j = 2 := by
  by_contra h2
  exact h (coxeterGraph_adj_iff.mpr ⟨hij, h2⟩)

/-- Distinct non-adjacent nodes have orthogonal simple roots. -/
theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (eq_two_of_not_adj hij h)

/-- For a colouring with independent classes, adjacent nodes have different colours. -/
theorem colour_ne_of_adj {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {i j : B}
    (h : (coxeterGraph M).Adj i j) : c i ≠ c j := fun he =>
  (coxeterGraph_adj_iff.mp h).2 (hc i j (coxeterGraph_adj_iff.mp h).1 he)

/-- For a colouring with independent classes, distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_of_colour_eq {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    {i j : B} (hij : i ≠ j) (h : c i = c j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (hc i j hij h)

/-- Adjacency along a label-3 path: `x a ~ x b` iff `a` and `b` are consecutive. -/
theorem adj_iff_of_isLabel3Path {n : ℕ} {x : Fin n → B} (hx : IsLabel3Path M x) (a b : Fin n) :
    (coxeterGraph M).Adj (x a) (x b) ↔ ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) := by
  obtain ⟨hinj, h3, h2⟩ := hx
  rw [coxeterGraph_adj_iff]
  constructor
  · rintro ⟨hne, hm⟩
    by_contra hcon
    rw [not_or] at hcon
    have hab : a ≠ b := fun h => hne (congrArg x h)
    exact hm (h2 a b hab hcon.1 hcon.2)
  · rintro (h | h)
    · refine ⟨fun he => ?_, ?_⟩
      · have := congrArg Fin.val (hinj he)
        omega
      · rw [h3 a b h]
        omega
    · refine ⟨fun he => ?_, ?_⟩
      · have := congrArg Fin.val (hinj he)
        omega
      · rw [M.symmetric, h3 b a h]
        omega

/-- The Gram matrix on a label-3 path: `1` on the diagonal, `-1/2` on consecutive nodes, `0` otherwise. -/
theorem gram_of_isLabel3Path {n : ℕ} {x : Fin n → B} (hx : IsLabel3Path M x) (a b : Fin n) :
    CoxeterMatrix.geometricForm M (simpleRoot (x a)) (simpleRoot (x b)) =
      if (a : ℕ) = b then 1 else if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then -(1 / 2) else 0 := by
  split_ifs with h1 h2
  · rw [Fin.ext h1]
    exact geometricForm_simpleRoot_self _
  · rcases h2 with h2 | h2
    · exact geometricForm_simpleRoot_of_eq_three (hx.2.1 a b h2)
    · rw [geometricForm_comm]
      exact geometricForm_simpleRoot_of_eq_three (hx.2.1 b a h2)
  · rw [not_or] at h2
    exact geometricForm_simpleRoot_of_eq_two (hx.2.2 a b (fun h => h1 (congrArg Fin.val h)) h2.1 h2.2)

/-- On a label-3 path with a colouring whose classes are independent, the colours alternate. -/
theorem alternation {n : ℕ} (x : Fin n → B) (hx : IsLabel3Path M x) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ (k : ℕ) (hk : k < n) (h0 : 0 < n), (c (x ⟨k, hk⟩) = c (x ⟨0, h0⟩) ↔ Even k) := by
  intro k
  induction k with
  | zero => intro hk h0; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | succ k ih =>
    intro hk h0
    have hk' : k < n := by omega
    have h3 := hx.2.1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl
    have hne : x ⟨k, hk'⟩ ≠ x ⟨k + 1, hk⟩ := fun h => by
      have := hx.1 h
      simp [Fin.ext_iff] at this
    have hcne : c (x ⟨k + 1, hk⟩) ≠ c (x ⟨k, hk'⟩) := fun h => by
      have h2 := hc _ _ hne h.symm
      rw [h3] at h2
      exact absurd h2 (by decide)
    rw [Nat.even_add_one, ← ih hk' h0]
    revert hcne
    cases c (x ⟨k + 1, hk⟩) <;> cases c (x ⟨k, hk'⟩) <;> cases c (x ⟨0, h0⟩) <;> decide

end New

end F19.Glue
