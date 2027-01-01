/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Basic
public import Library.Base008.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base013.Main
public import Library.Base013.Glue
public import Library.Base019.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29.Glue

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

theorem parabolic_eq_F13 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F13.parabolic cs J := rfl

theorem longest_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F13.longest cs K := rfl

theorem opp_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F13.opp cs K := rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

theorem isFundamentalWeights_iff_F8 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F8.IsFundamentalWeights M ω := Iff.rfl

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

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

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_simpleRoot cs i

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

/-- `σ(w s_i w⁻¹)` is the reflection along `β = σ(w) α_i`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.geometricRepresentation_conj_apply cs w i v

/-- every root `σ(w) α_i` is `≥ 0` or `≤ 0` coordinatewise. -/
theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) (w : W) (i : B) :
    (∀ k, 0 ≤ CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k) ∨
      (∀ k, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k ≤ 0) :=
  (F8.root_nonneg_or_nonpos cs _ ⟨w, i, rfl⟩).1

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

/-- fundamental weights exist for finite `W`. -/
theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

/-- fundamental weights are unique. -/
theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') : ω = ω' :=
  F8.isFundamentalWeights_unique cs hω hω'

/-- the pointwise fixer of `{ω_t : t ∈ T}` is `W_{B \ T}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v :=
  F8.Inv.simple_apply_simple_apply cs i v

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F8.Inv.simple_apply_apply_of_ne cs i v h

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F8.CH.form_eq_sum (M := M) v x

theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l :=
  F8.Roots.apply_coord_eq_sum f v l

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff

theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 := F8.PD.gram_nonpos hkl

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F8.PD.gram_le_neg_half hkl h2

end F8Lemmas

section Layers

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `w₀(K) ∈ W_K` (finite `W`). -/
theorem longest_mem_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K ∈ parabolic cs K :=
  (F13.Glue.longest_spec cs K inferInstance).1

/-- `w₀(K)² = 1` (finite `W`). -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K * longest cs K = 1 :=
  F13.Glue.longest_mul_self cs K inferInstance

/-- `w₀(K)⁻¹ = w₀(K)` (finite `W`). -/
theorem longest_inv [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    (longest cs K)⁻¹ = longest cs K :=
  F13.Glue.longest_inv cs K inferInstance

/-- `ι_K i ∈ K` for `i ∈ K` (finite `W`). -/
theorem opp_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    opp cs K i ∈ K :=
  ((F13.Glue.opp_spec cs K inferInstance).1 i hi).1

/-- `w₀(K) s_i w₀(K) = s_{ι_K i}` for `i ∈ K` (finite `W`). -/
theorem longest_mul_simple_mul_longest [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) :=
  ((F13.Glue.opp_spec cs K inferInstance).1 i hi).2

/-- `ι_K` is an involution of `K` (finite `W`). -/
theorem opp_opp [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    opp cs K (opp cs K i) = i :=
  (F13.Glue.opp_spec cs K inferInstance).2.1 i hi

/-- `σ(w₀(K)) α_i = -α_{ι_K i}` for `i ∈ K` (finite `W`). -/
theorem longest_simpleRoot_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) = -simpleRoot (opp cs K i) :=
  (F13.longest_simpleRoot_parabolic cs K inferInstance hi).2

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F9.Glue.coxeterMatrix_eq_two_of_colour_eq (toF9 χ) hij h

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F9.Glue.colour_ne_of_adj (toF9 χ) h

/-- `σ(χ.prod b) v = v - Σ_{colour i = b} 2 B(α_i, v) α_i`. -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (toF9 χ) b v

theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' cs (toF9 χ) b

/-- for finite `W` the support of every root `σ(w) α_i` induces a
connected subgraph of the Coxeter graph (Mathlib's `Connected` includes `Nonempty`). -/
theorem supp_connected [Finite W] (cs : CoxeterSystem M W) (w : W) (i : B) :
    ((coxeterGraph M).induce
      ((CoxeterSystem.geometricRepresentation cs w (simpleRoot i)).support : Set B)).Connected :=
  F19.supp_b cs _ ⟨w, i, rfl⟩

end Layers

section Shared

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The `i`-th coordinate of `σ(s_i) v` is `v_i - 2 B(α_i, v)`. -/
theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_self,
    smul_eq_mul, mul_one]

/-- Expansion of a label along the simple roots: `B(α_j, v) = Σ_{k ∈ supp v} v_k B(α_j, α_k)`. -/
theorem form_simpleRoot_eq_sum (j : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot j) v =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) := by
  rw [geometricForm_comm, form_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [geometricForm_comm]

/-- off the diagonal, `B(α_i, α_j) ≤ 0` (no finiteness needed; `M i j = 0` gives `-1`). -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_nonpos hij

/-- on an edge of the Coxeter graph, `B(α_i, α_j) ≤ -1/2` (no finiteness needed). -/
theorem geometricForm_simpleRoot_le_neg_half_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_le_neg_half (coxeterGraph_adj_iff.mp h).1 (coxeterGraph_adj_iff.mp h).2

/-- on an edge of the Coxeter graph, `B(α_i, α_j) < 0`. -/
theorem geometricForm_simpleRoot_neg_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) < 0 := by
  have := geometricForm_simpleRoot_le_neg_half_of_adj (M := M) h
  linarith

/-- Distinct non-adjacent nodes have orthogonal simple roots (`M i j = 2`). -/
theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have h2 : M i j = 2 := by
    by_contra h2
    exact h (coxeterGraph_adj_iff.mpr ⟨hij, h2⟩)
  rw [geometricForm_simpleRoot_simpleRoot, h2]
  simp [Real.cos_pi_div_two]

/-- with fundamental weights `ω`, `B(y, ω_t) = y_t` for every `y`. -/
theorem form_fundamentalWeight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (y : B →₀ ℝ) (t : B) : CoxeterMatrix.geometricForm M y (ω t) = y t := by
  rw [form_eq_sum]
  simp only [hω t, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- with fundamental weights `ω`, `B(ω_t, y) = y_t` for every `y`. -/
theorem fundamentalWeight_form [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (t : B) (y : B →₀ ℝ) : CoxeterMatrix.geometricForm M (ω t) y = y t := by
  rw [geometricForm_comm]
  exact form_fundamentalWeight hω y t

/-- a word in the letters of `J` changes only the coordinates in `J`. -/
theorem wordProd_apply_apply_of_notMem (cs : CoxeterSystem M W) {J : Set B} {k : B} (hk : k ∉ J) :
    ∀ (l : List B), (∀ i ∈ l, i ∈ J) → ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v k = v k := by
  intro l
  induction l with
  | nil =>
    intro _ v
    rw [CoxeterSystem.wordProd_nil, geometricRepresentation_one_apply]
  | cons j l ih =>
    intro hl v
    have hj : j ∈ J := hl j (by simp)
    have hkj : k ≠ j := fun h => hk (by rw [h]; exact hj)
    rw [CoxeterSystem.wordProd_cons, geometricRepresentation_mul_apply,
      simple_apply_apply_of_ne cs j _ hkj]
    exact ih (fun i hi => hl i (by simp [hi])) v

/-- an element of `W_J` changes only the coordinates in `J`: `[α_k] σ(u) v = [α_k] v` for `k ∉ J`
(no finiteness needed). -/
theorem parabolic_apply_apply_of_notMem (cs : CoxeterSystem M W) {J : Set B} {u : W}
    (hu : u ∈ parabolic cs J) (v : B →₀ ℝ) {k : B} (hk : k ∉ J) :
    CoxeterSystem.geometricRepresentation cs u v k = v k := by
  obtain ⟨l, hl, rfl⟩ := (mem_parabolic_iff_exists_wordProd_eq cs).mp hu
  exact wordProd_apply_apply_of_notMem cs hk l hl v

/-- `σ(u) v - v` is supported in `J` for `u ∈ W_J`. -/
theorem parabolic_apply_sub_support (cs : CoxeterSystem M W) {J : Set B} {u : W}
    (hu : u ∈ parabolic cs J) (v : B →₀ ℝ) :
    ∀ k, (CoxeterSystem.geometricRepresentation cs u v - v) k ≠ 0 → k ∈ J := by
  intro k hk
  by_contra hkJ
  apply hk
  rw [Finsupp.sub_apply, parabolic_apply_apply_of_notMem cs hu v hkJ, sub_self]

/-- PD-J: for finite `W`, a vector supported in `J` whose labels `B(α_j, v)`, `j ∈ J`, all vanish is `0`. -/
theorem eq_zero_of_support_of_labels [Finite W] (cs : CoxeterSystem M W) {J : Set B} {v : B →₀ ℝ}
    (hv : ∀ k, v k ≠ 0 → k ∈ J) (hlab : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) :
    v = 0 := by
  by_contra hne
  have hpos := geometricForm_pos cs v hne
  rw [form_eq_sum] at hpos
  have hzero : ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) v = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hlab k (hv k (Finsupp.mem_support_iff.mp hk)), mul_zero]
  linarith

theorem label_nonpos_of_nonneg_of_eq_zero {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k) {j : B} (hj : y j = 0) :
    CoxeterMatrix.geometricForm M (simpleRoot j) y ≤ 0 := by
  rw [form_simpleRoot_eq_sum]
  refine Finset.sum_nonpos fun l hl => ?_
  have hlj : l ≠ j := by
    intro h
    rw [Finsupp.mem_support_iff, h] at hl
    exact hl hj
  exact mul_nonpos_of_nonneg_of_nonpos (hy l) (geometricForm_simpleRoot_nonpos (Ne.symm hlj))

/-- if `y ≥ 0`, `y_j = 0` and `B(α_j, y) ≥ 0`, then `y_k = 0` for every neighbour `k` of
`j` in the Coxeter graph (the label is a sum of terms `≤ 0`, so each vanishes, and `B(α_j, α_k) < 0` on edges). -/
theorem zero_of_adj_of_nonneg {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k) {j k : B} (hj : y j = 0)
    (hlab : 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y) (hjk : (coxeterGraph M).Adj j k) : y k = 0 := by
  rw [form_simpleRoot_eq_sum] at hlab
  have hterm : ∀ l ∈ y.support,
      y l * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot l) ≤ 0 := by
    intro l hl
    have hlj : l ≠ j := by
      intro h
      rw [Finsupp.mem_support_iff, h] at hl
      exact hl hj
    exact mul_nonpos_of_nonneg_of_nonpos (hy l) (geometricForm_simpleRoot_nonpos (Ne.symm hlj))
  have hsum : ∑ l ∈ y.support, y l * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot l) = 0 :=
    le_antisymm (Finset.sum_nonpos hterm) hlab
  by_contra hk
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hsum k (Finsupp.mem_support_iff.mpr hk)
  have hneg := geometricForm_simpleRoot_neg_of_adj (M := M) hjk
  have hpos : 0 < y k := lt_of_le_of_ne (hy k) (Ne.symm hk)
  have hlt : y k * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) < 0 := mul_neg_of_pos_of_neg hpos hneg
  linarith

/-- if `y ≥ 0` and the label `B(α_j, y)` is `≥ 0` at every
zero coordinate `j` of `y`, then a zero coordinate stays zero along every walk. -/
theorem zero_of_reachable {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k)
    (hlab : ∀ j, y j = 0 → 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y)
    {a b : B} (hab : (coxeterGraph M).Reachable a b) (ha : y a = 0) : y b = 0 := by
  obtain ⟨p⟩ := hab
  revert ha
  induction p with
  | nil => exact id
  | cons h _ ih =>
    intro ha
    exact ih (zero_of_adj_of_nonneg hy ha (hlab _ ha) h)

/-- if `y ≥ 0` and the label `B(α_j, y)` is
`≥ 0` at every zero coordinate `j ∈ K` of `y`, then a zero coordinate in `K` stays zero along every walk inside `K`. -/
theorem zero_of_reachable_induce {K : Set B} {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k)
    (hlab : ∀ j ∈ K, y j = 0 → 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y)
    {a b : K} (hab : ((coxeterGraph M).induce K).Reachable a b) (ha : y a = 0) : y b = 0 := by
  obtain ⟨p⟩ := hab
  revert ha
  induction p with
  | nil => exact id
  | cons h _ ih =>
    intro ha
    exact ih (zero_of_adj_of_nonneg hy ha (hlab _ (Subtype.prop _) ha) h)

/-- PD (all of `B`): for finite `W`, a vector with all labels `B(α_j, v) = 0` is `0`. -/
theorem eq_zero_of_labels [Finite W] (cs : CoxeterSystem M W) {v : B →₀ ℝ}
    (hlab : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) : v = 0 :=
  eq_zero_of_support_of_labels cs (J := Set.univ) (fun _ _ => Set.mem_univ _) (fun j _ => hlab j)

end Shared

end F29.Glue
