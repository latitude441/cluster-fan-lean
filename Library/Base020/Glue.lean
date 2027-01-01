/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Basic
public import Library.Base016.MainOpt
public import Library.Base016.Glue
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base009.Bic
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F20

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F16.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F16 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F16.parabolic cs J := rfl

theorem longest_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F16.longest cs K := rfl

theorem opp_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F16.opp cs K := rfl

theorem coxeterGraph_eq_F16 (M : CoxeterMatrix B) : coxeterGraph M = F16.coxeterGraph M := rfl

theorem simpleRoot_eq_F16 (i : B) : simpleRoot i = F16.simpleRoot i := rfl

theorem roots_eq_F16 (cs : CoxeterSystem M W) : roots cs = F16.roots cs := rfl

theorem isNonneg_iff_F16 (v : B →₀ ℝ) : IsNonneg v ↔ F16.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F16 (cs : CoxeterSystem M W) : positiveRoots cs = F16.positiveRoots cs := rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

theorem isFundamentalWeights_iff_F9 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F9.IsFundamentalWeights M ω := Iff.rfl

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF16 {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF16_toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF16 (toF16 χ) = χ := rfl

theorem toF16_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF16 χ).colour = χ.colour := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

theorem order_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF16 χ).order := rfl

end Bridges

section CPFBridges

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem aPos_eq_F16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) : aPos cs = F16.aPos cs := rfl

theorem Rphi_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Rphi χ = F16.Rphi (toF16 χ) := rfl

theorem Sphi_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Sphi χ = F16.Sphi (toF16 χ) := rfl

theorem compat_iff_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    Compat χ a b ↔ F16.Compat (toF16 χ) a b := Iff.rfl

theorem gammaC_eq_F16 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    gammaC χ = F16.gammaC (toF16 χ) := rfl

theorem xv_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : xv χ = F16.xv (toF16 χ) := rfl

end CPFBridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F16.Glue.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F16.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F16.Glue.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F16.Glue.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F16.Glue.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F16.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F16.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F16.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F16.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F16.Glue.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F16.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F16.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F16.Glue.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F16.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F16.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F16.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F16.Glue.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F16.Glue.simple_injective cs

/-- `orderOf (s_i s_j) = M i j`. -/
theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F16.Glue.orderOf_simple_mul_simple cs i j

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F16.Glue.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F16.Glue.simple_mem_parabolic cs hi

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F16.Glue.parabolic_univ cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F16.Glue.neg_mem_roots_iff cs β

/-- every root is nonnegative or nonpositive, and not both. -/
theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F9.Glue.root_nonneg_or_nonpos cs

/-- `ℓ(w) < ℓ(w s_i)` gives `σ(w) α_i ≥ 0`. -/
theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F16.Glue.nonneg_of_length_lt cs w i h

/-- `ℓ(w s_i) < ℓ(w)` gives `σ(w) α_i ≤ 0`. -/
theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ l, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) l ≤ 0 :=
  F9.Glue.nonpos_of_length_gt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F16.Glue.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F16.Glue.conj_eq_of_root_eq cs h

/-- for finite `W` the canonical form is positive definite. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F16.Glue.geometricForm_pos cs v hv

/-- for finite `W` no label is `∞` (`0`). -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F16.Glue.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F16.Glue.coxeterGraph_isAcyclic cs

/-- `ℓ(w₀ v) + ℓ(v) = ℓ(w₀)`, `ℓ(w₀) = #reflections`,
`w₀² = 1`, `w₀` is the unique element of maximal length. -/
theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) :=
  F9.Glue.longest_univ_spec cs

/-- `ι` is an involution, `w₀ s_i w₀ = s_{ι i}`, `M (ι i) (ι j) = M i j`. -/
theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ = cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) :=
  F9.Glue.opp_univ_spec cs

/-- `w₀` has every simple reflection as a right descent. -/
theorem longest_descent [Finite W] (cs : CoxeterSystem M W) (s : B) :
    cs.length (longest cs Set.univ * cs.simple s) < cs.length (longest cs Set.univ) :=
  (F9.Glue.isLongest_longest cs).2 s (Set.mem_univ s)

theorem longest_unique [Finite W] (cs : CoxeterSystem M W) (u : W)
    (hu : ∀ s : B, cs.length (u * cs.simple s) < cs.length u) : u = longest cs Set.univ := by
  refine (F9.Glue.existsUnique_isLongest cs Set.univ).unique ⟨?_, fun s _ => hu s⟩
    (F9.Glue.isLongest_longest cs)
  rw [F9.Glue.parabolic_univ cs]
  exact Subgroup.mem_top u

/-- `w₀² = 1`. -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) :
    longest cs Set.univ * longest cs Set.univ = 1 :=
  F9.Glue.longest_mul_self cs

/-- `w₀⁻¹ = w₀`. -/
theorem longest_inv [Finite W] (cs : CoxeterSystem M W) :
    (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

/-- `σ(w₀)` maps the positive roots onto the negative roots, and each `α_i` to some `-α_j`. -/
theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  F9.Glue.longest_roots_univ cs

/-- fundamental weights exist (finite `W`). -/
theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F9.Glue.exists_isFundamentalWeights cs

/-- fundamental weights are unique (finite `W`). -/
theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') :
    ω = ω' :=
  F9.Glue.isFundamentalWeights_unique cs hω hω'

/-- `w` fixes `ω_t` for every `t ∈ T` iff `w ∈ W_{Tᶜ}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F9.Glue.fixer_fundamentalWeights cs hω T w

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(w₀) α_i = -α_{ι i}`. -/
theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) :=
  F9.longest_simpleRoot cs i

/-- `ι` is an involutive diagram automorphism. -/
theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j :=
  F9.opp_univ_involutive cs

/-- for finite `W`, the bipartite product `c = c_b c_w` fixes no nonzero vector. -/
theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) : v = 0 :=
  F9.lemma0_fix cs (F16.Glue.toF9 (toF16 χ)) v hv

/-- `h` is even iff `ι` keeps the colours; `h` odd iff `ι` exchanges them; `h` odd ⇒ `ι` fixes no node
and `|B|` is even. -/
theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F9.lemmaCC cs hirr (F16.Glue.toF9 (toF16 χ))

theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    F9.altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
      F9.altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ :=
  F9.lemmaAW_word cs hirr (F16.Glue.toF9 (toF16 χ))

/-- Two distinct nodes of one colour have `M i j = 2`. -/
theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F16.Glue.coxeterMatrix_eq_two_of_colour_eq (toF16 χ) hij h

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF16 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F16.Glue.colour_ne_of_adj (toF16 χ) h

/-- `σ(c_b) v = v - Σ_{colour i = b} 2 B(α_i, v) α_i`. -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 (toF16 χ)) b v

/-- A class product is an involution: `c_b c_b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' cs (F16.Glue.toF9 (toF16 χ)) b

end F9Lemmas

section F16Lemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a ∈ Φ_{≥-1}` iff `a` is a positive root or a negative simple root. -/
theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i :=
  F16.mem_aPos cs a

/-- `1 - σ(c)` is bijective and `xv χ a` solves `x - σ(c) x = a`. -/
theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  F16.one_sub_cox_bijective cs (toF16 χ)

/-- `x_a - c x_a = a`. -/
theorem xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (one_sub_cox_bijective cs χ).2 a

/-- `x_a = y` iff `y - c y = a` (`1 - σ(c)` is injective). -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a := by
  constructor
  · rintro rfl
    exact xv_sub cs χ a
  · intro h
    apply (one_sub_cox_bijective cs χ).1.1
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [xv_sub cs χ a, h]

end F16Lemmas

section NewLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `θ α_i = α_{θ i}`. -/
theorem thetaV_simpleRoot (θ : Equiv.Perm B) (i : B) : thetaV θ (simpleRoot i) = simpleRoot (θ i) := by
  unfold thetaV simpleRoot
  exact Finsupp.domLCongr_single θ i 1

/-- `(θ v) (θ i) = v i`. -/
theorem thetaV_apply (θ : Equiv.Perm B) (v : B →₀ ℝ) (i : B) : thetaV θ v (θ i) = v i := by
  unfold thetaV
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]

/-- The word `classList χ e` is a word for the class product: `wordProd (classList χ e) = c_e`. -/
theorem wordProd_classList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    cs.wordProd (classList χ e) = χ.prod e := by
  have key : ∀ (X : Multiset W) (l : List W) (hX : X = (l : Multiset W))
      (comm : {x | x ∈ X}.Pairwise Commute), X.noncommProd comm = l.prod := by
    intro X l hX comm
    subst hX
    exact Multiset.noncommProd_coe l comm
  unfold classList Bicolouring.prod Finset.noncommProd
  exact (key _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _).symm

/-- The alternating colour-class word of `k` factors starting with the colour `e` is a word for the
alternating product `c_e c_{!e} c_e ⋯` (`k` factors). -/
theorem wordProd_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    cs.wordProd (awList χ e k) = F9.altProd (χ.prod e) (χ.prod (!e)) k := by
  induction k generalizing e with
  | zero =>
    simp only [awList, CoxeterSystem.wordProd_nil]
    rfl
  | succ k ih =>
    simp only [awList, CoxeterSystem.wordProd_append, wordProd_classList, ih, F9.Glue.altProd_succ,
      Bool.not_not]

/-- for irreducible finite `W`, each alternating colour-class word of `h` factors is a
word for `w₀`. -/
theorem wordProd_awList_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) : cs.wordProd (awList χ e χ.order) = longest cs Set.univ := by
  rw [wordProd_awList]
  cases e
  · exact (lemmaAW_word cs hirr χ).2
  · exact (lemmaAW_word cs hirr χ).1

end NewLemmas

end Glue

end F20
