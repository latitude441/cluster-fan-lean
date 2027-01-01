/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base037.Basic
public import Library.Base029.Main
public import Library.Base029.Glue
public import Library.Base025.Main
public import Library.Base027.Main
public import Library.Base019.Main
public import Library.Base013.Main
public import Library.Base013.Glue
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F37.Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F29 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F29.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F29 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F29.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F29 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F29.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F29 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F29.parabolic cs J := rfl

theorem longest_eq_F29 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F29.longest cs K := rfl

theorem opp_eq_F29 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F29.opp cs K := rfl

theorem coxeterGraph_eq_F29 (M : CoxeterMatrix B) : coxeterGraph M = F29.coxeterGraph M := rfl

theorem simpleRoot_eq_F29 (i : B) : simpleRoot i = F29.simpleRoot i := rfl

theorem isIrreducible_iff_F29 (M : CoxeterMatrix B) : IsIrreducible M ↔ F29.IsIrreducible M := Iff.rfl

theorem isFundamentalWeights_iff_F29 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F29.IsFundamentalWeights M ω := Iff.rfl

theorem chebN_eq_F29 [DecidableEq B] (M : CoxeterMatrix B) : chebN M = F29.chebN M := rfl

theorem pathSet_eq_F29 [Fintype B] (M : CoxeterMatrix B) (s t : B) : pathSet M s t = F29.pathSet M s t := rfl

theorem pathWeight_eq_F29 [Fintype B] (M : CoxeterMatrix B) (s t : B) :
    pathWeight M s t = F29.pathWeight M s t := rfl

theorem detPoly_eq_F29 [DecidableEq B] (M : CoxeterMatrix B) (X : Finset B) :
    detPoly M X = F29.detPoly M X := rfl

theorem holeRho_eq_F29 [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (s t : B) (l : ℤ) :
    holeRho M s t l = F29.holeRho M s t l := rfl

theorem closedChamberOn_eq_F29 (M : CoxeterMatrix B) (J : Set B) :
    closedChamberOn M J = F29.closedChamberOn M J := rfl

theorem isDualOn_iff_F29 [DecidableEq B] (M : CoxeterMatrix B) (J : Set B) (y : B → B →₀ ℝ) :
    IsDualOn M J y ↔ F29.IsDualOn M J y := Iff.rfl

theorem perpOrbit_eq_F29 (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (s i : B) :
    perpOrbit cs ω s i = F29.perpOrbit cs ω s i := rfl

theorem orbitCount_eq_F29 (cs : CoxeterSystem M W) (J : Set B) (X : Set (B →₀ ℝ)) :
    orbitCount cs J X = F29.orbitCount cs J X := rfl

theorem isConnectedOn_iff_F13 (M : CoxeterMatrix B) (K : Finset B) :
    IsConnectedOn M K ↔ F13.IsConnectedOn M K := Iff.rfl

theorem isComponent_iff_F13 (M : CoxeterMatrix B) (K C : Finset B) :
    IsComponent M K C ↔ F13.IsComponent M K C := Iff.rfl

theorem geometricRepresentation_eq_F13 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F13.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricForm_eq_F13 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F13.CoxeterMatrix.geometricForm M := rfl

theorem parabolic_eq_F13 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F13.parabolic cs J := rfl

theorem longest_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F13.longest cs K := rfl

theorem opp_eq_F13 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F13.opp cs K := rfl

theorem coxeterGraph_eq_F13 (M : CoxeterMatrix B) : coxeterGraph M = F13.coxeterGraph M := rfl

theorem simpleRoot_eq_F13 (i : B) : simpleRoot i = F13.simpleRoot i := rfl

theorem geometricRepresentation_eq_F25 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F25.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F25 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F25.parabolic cs J := rfl

theorem closedChamberOn_eq_F25 (M : CoxeterMatrix B) (J : Set B) :
    closedChamberOn M J = F25.closedChamberOn M J := rfl

theorem geometricRepresentation_eq_F27 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F27.CoxeterSystem.geometricRepresentation cs := rfl

theorem holeRho_eq_F27 [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (s t : B) (l : ℤ) :
    holeRho M s t l = F27.holeRho M s t l := rfl

theorem isIrreducible_iff_F27 (M : CoxeterMatrix B) : IsIrreducible M ↔ F27.IsIrreducible M := Iff.rfl

theorem geometricRepresentation_eq_F19 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F19.CoxeterSystem.geometricRepresentation cs := rfl

theorem simpleRoot_eq_F19 (i : B) : simpleRoot i = F19.simpleRoot i := rfl

theorem parabolic_eq_F19 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F19.parabolic cs J := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

def toF29 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F29.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF29 {cs : CoxeterSystem M W} (χ : F29.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF27 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F27.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF25 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F25.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF13 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF29_toF29 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF29 (toF29 χ) = χ := rfl

theorem toF29_ofF29 {cs : CoxeterSystem M W} (χ : F29.Bicolouring cs) : toF29 (ofF29 χ) = χ := rfl

theorem toF29_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF29 χ).colour = χ.colour := rfl

theorem toF27_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF27 χ).colour = χ.colour := rfl

theorem toF13_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF13 χ).colour = χ.colour := rfl

theorem prod_eq_F29 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF29 χ).prod b := rfl

theorem order_eq_F29 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF29 χ).order := rfl

theorem prod_eq_F27 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF27 χ).prod b := rfl

theorem prod_eq_F13 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF13 χ).prod b := rfl

theorem prodOn_eq_F13 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (b : Bool) :
    χ.prodOn K b = (toF13 χ).prodOn K b := rfl

/-- `c_b = c_b(univ)`: the class product is the restricted product over all nodes. -/
theorem prod_eq_prodOn_univ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = χ.prodOn Finset.univ b := rfl

theorem nu_def [DecidableEq B] (cs : CoxeterSystem M W) (t i : B) :
    nu cs t i = if opp cs {i}ᶜ t = t then i else opp cs ({t, i} : Set B)ᶜ (opp cs {i}ᶜ t) := rfl

theorem nu_of_opp_eq [DecidableEq B] (cs : CoxeterSystem M W) {t i : B} (h : opp cs {i}ᶜ t = t) :
    nu cs t i = i := by
  rw [nu_def, if_pos h]

theorem nu_of_opp_ne [DecidableEq B] (cs : CoxeterSystem M W) {t i : B} (h : opp cs {i}ᶜ t ≠ t) :
    nu cs t i = opp cs ({t, i} : Set B)ᶜ (opp cs {i}ᶜ t) := by
  rw [nu_def, if_neg h]

end Bridges

section F29Glue

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F29.Glue.geometricForm_single_single (M := M) (i := i) (j := j) (a := a) (b := b)

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F29.Glue.geometricForm_comm (M := M) (u := u) (v := v)

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F29.Glue.geometricForm_simpleRoot_simpleRoot (M := M) (i := i) (j := j)

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F29.Glue.geometricForm_simpleRoot_self (M := M) (i := i)

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F29.Glue.geometricReflection_apply (M := M) (i := i) (v := v)

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F29.Glue.geometricRepresentation_simple (M := M) (cs := cs) (i := i)

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F29.Glue.geometricRepresentation_simple_apply (M := M) (cs := cs) (i := i) (v := v)

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F29.Glue.geometricRepresentation_simple_simpleRoot (M := M) (cs := cs) (i := i)

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F29.Glue.geometricForm_geometricRepresentation (M := M) (cs := cs) (w := w) (u := u) (v := v)

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F29.Glue.geometricRepresentation_mul_apply (M := M) (cs := cs) (w := w) (w' := w') (v := v)

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F29.Glue.geometricRepresentation_one_apply (M := M) (cs := cs) (v := v)

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F29.Glue.geometricRepresentation_inv_apply_apply (M := M) (cs := cs) (w := w) (v := v)

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F29.Glue.geometricRepresentation_apply_inv_apply (M := M) (cs := cs) (w := w) (v := v)

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F29.Glue.geometricRepresentation_apply_injective (M := M) (cs := cs) (w := w)

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F29.Glue.geometricRepresentation_mul_simple_simpleRoot (M := M) (cs := cs) (w := w) (i := i)

/-- `B(σ w α_i, σ w α_i) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F29.Glue.geometricForm_root_self (M := M) (cs := cs) (w := w) (i := i)

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 :=
  F29.Glue.simpleRoot_apply_self (i := i)

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  F29.Glue.simpleRoot_apply_of_ne (i := i) (l := l) (h := h)

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 :=
  F29.Glue.simpleRoot_ne_zero (i := i)

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F29.Glue.simple_injective (M := M) (cs := cs)

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F29.Glue.finite_index (M := M) (cs := cs)

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F29.Glue.simple_mem_parabolic (M := M) (cs := cs) (J := J) (i := i) (hi := hi)

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F29.Glue.simple_mem_parabolic_iff (M := M) (cs := cs) (J := J) (i := i)

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F29.Glue.parabolic_le_iff (M := M) (cs := cs) (J := J) (H := H)

/-- `W_J` is the set of products of words in the letters of `J`. -/
theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F29.Glue.mem_parabolic_iff_exists_wordProd_eq (M := M) (cs := cs) (J := J) (w := w)

/-- `σ(w s_i w⁻¹)` is the reflection along `β = σ(w) α_i`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F29.Glue.geometricRepresentation_conj_apply (M := M) (cs := cs) (w := w) (i := i) (v := v)

/-- every root `σ(w) α_i` is `≥ 0` or `≤ 0` coordinatewise. -/
theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) (w : W) (i : B) :
    (∀ k, 0 ≤ CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k) ∨
      (∀ k, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k ≤ 0) :=
  F29.Glue.root_nonneg_or_nonpos (M := M) (cs := cs) (w := w) (i := i)

/-- for finite `W`, `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F29.Glue.geometricForm_pos (M := M) (cs := cs) (v := v) (hv := hv)

/-- for finite `W` every entry of `M` is `≠ 0`. -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F29.Glue.coxeterMatrix_ne_zero (M := M) (cs := cs) (i := i) (j := j)

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F29.Glue.coxeterGraph_isAcyclic (M := M) (cs := cs)

/-- fundamental weights exist for finite `W`. -/
theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F29.Glue.exists_isFundamentalWeights (M := M) (cs := cs)

/-- fundamental weights are unique. -/
theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') : ω = ω' :=
  F29.Glue.isFundamentalWeights_unique (M := M) (cs := cs) (ω := ω) (ω' := ω') (hω := hω) (hω' := hω')

/-- the pointwise fixer of `{ω_t : t ∈ T}` is `W_{B \ T}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F29.Glue.fixer_fundamentalWeights (M := M) (cs := cs) (ω := ω) (hω := hω) (T := T) (w := w)

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v :=
  F29.Glue.simple_apply_simple_apply (M := M) (cs := cs) (i := i) (v := v)

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F29.Glue.simple_apply_apply_of_ne (M := M) (cs := cs) (i := i) (v := v) (l := l) (h := h)

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F29.Glue.form_eq_sum (M := M) (v := v) (x := x)

theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l :=
  F29.Glue.apply_coord_eq_sum (f := f) (v := v) (l := l)

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F29.Glue.coxeterGraph_adj_iff (M := M) (k := k) (l := l)

theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 :=
  F29.Glue.gram_nonpos (M := M) (k := k) (l := l) (hkl := hkl)

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F29.Glue.gram_le_neg_half (M := M) (k := k) (l := l) (hkl := hkl) (h2 := h2)

/-- `w₀(K) ∈ W_K` (finite `W`). -/
theorem longest_mem_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K ∈ parabolic cs K :=
  F29.Glue.longest_mem_parabolic (M := M) (cs := cs) (K := K)

/-- `w₀(K)² = 1` (finite `W`). -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    longest cs K * longest cs K = 1 :=
  F29.Glue.longest_mul_self (M := M) (cs := cs) (K := K)

/-- `w₀(K)⁻¹ = w₀(K)` (finite `W`). -/
theorem longest_inv [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    (longest cs K)⁻¹ = longest cs K :=
  F29.Glue.longest_inv (M := M) (cs := cs) (K := K)

/-- `ι_K i ∈ K` for `i ∈ K` (finite `W`). -/
theorem opp_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    opp cs K i ∈ K :=
  F29.Glue.opp_mem (M := M) (cs := cs) (K := K) (i := i) (hi := hi)

/-- `w₀(K) s_i w₀(K) = s_{ι_K i}` for `i ∈ K` (finite `W`). -/
theorem longest_mul_simple_mul_longest [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) :=
  F29.Glue.longest_mul_simple_mul_longest (M := M) (cs := cs) (K := K) (i := i) (hi := hi)

/-- `ι_K` is an involution of `K` (finite `W`). -/
theorem opp_opp [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    opp cs K (opp cs K i) = i :=
  F29.Glue.opp_opp (M := M) (cs := cs) (K := K) (i := i) (hi := hi)

/-- `σ(w₀(K)) α_i = -α_{ι_K i}` for `i ∈ K` (finite `W`). -/
theorem longest_simpleRoot_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) = -simpleRoot (opp cs K i) :=
  F29.Glue.longest_simpleRoot_parabolic (M := M) (cs := cs) (K := K) (i := i) (hi := hi)

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F29.Glue.coxeterMatrix_eq_two_of_colour_eq (M := M) (cs := cs) (χ := toF29 χ) (i := i) (j := j) (hij := hij) (h := h)

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F29.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (M := M) (cs := cs) (χ := toF29 χ) (i := i) (j := j) (hij := hij) (h := h)

theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F29.Glue.colour_ne_of_adj (M := M) (cs := cs) (χ := toF29 χ) (i := i) (j := j) (h := h)

/-- `σ(χ.prod b) v = v - Σ_{colour i = b} 2 B(α_i, v) α_i`. -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F29.Glue.prod_apply (M := M) (cs := cs) (χ := toF29 χ) (b := b) (v := v)

theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F29.Glue.prod_mul_self (M := M) (cs := cs) (χ := toF29 χ) (b := b)

/-- for finite `W` the support of every root `σ(w) α_i` induces a
connected subgraph of the Coxeter graph (Mathlib's `Connected` includes `Nonempty`). -/
theorem supp_connected [Finite W] (cs : CoxeterSystem M W) (w : W) (i : B) :
    ((coxeterGraph M).induce
      ((CoxeterSystem.geometricRepresentation cs w (simpleRoot i)).support : Set B)).Connected :=
  F29.Glue.supp_connected (M := M) (cs := cs) (w := w) (i := i)

/-- The `i`-th coordinate of `σ(s_i) v` is `v_i - 2 B(α_i, v)`. -/
theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v :=
  F29.Glue.simple_apply_apply_self (M := M) (cs := cs) (i := i) (v := v)

/-- Expansion of a label along the simple roots: `B(α_j, v) = Σ_{k ∈ supp v} v_k B(α_j, α_k)`. -/
theorem form_simpleRoot_eq_sum (j : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot j) v =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) :=
  F29.Glue.form_simpleRoot_eq_sum (M := M) (j := j) (v := v)

/-- off the diagonal, `B(α_i, α_j) ≤ 0` (no finiteness needed; `M i j = 0` gives `-1`). -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 :=
  F29.Glue.geometricForm_simpleRoot_nonpos (M := M) (i := i) (j := j) (hij := hij)

/-- on an edge of the Coxeter graph, `B(α_i, α_j) ≤ -1/2` (no finiteness needed). -/
theorem geometricForm_simpleRoot_le_neg_half_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 :=
  F29.Glue.geometricForm_simpleRoot_le_neg_half_of_adj (M := M) (i := i) (j := j) (h := h)

/-- on an edge of the Coxeter graph, `B(α_i, α_j) < 0`. -/
theorem geometricForm_simpleRoot_neg_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) < 0 :=
  F29.Glue.geometricForm_simpleRoot_neg_of_adj (M := M) (i := i) (j := j) (h := h)

/-- Distinct non-adjacent nodes have orthogonal simple roots (`M i j = 2`). -/
theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F29.Glue.geometricForm_simpleRoot_of_not_adj (M := M) (i := i) (j := j) (hij := hij) (h := h)

/-- with fundamental weights `ω`, `B(y, ω_t) = y_t` for every `y`. -/
theorem form_fundamentalWeight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (y : B →₀ ℝ) (t : B) : CoxeterMatrix.geometricForm M y (ω t) = y t :=
  F29.Glue.form_fundamentalWeight (M := M) (ω := ω) (hω := hω) (y := y) (t := t)

/-- with fundamental weights `ω`, `B(ω_t, y) = y_t` for every `y`. -/
theorem fundamentalWeight_form [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (t : B) (y : B →₀ ℝ) : CoxeterMatrix.geometricForm M (ω t) y = y t :=
  F29.Glue.fundamentalWeight_form (M := M) (ω := ω) (hω := hω) (t := t) (y := y)

/-- a word in the letters of `J` changes only the coordinates in `J`. -/
theorem wordProd_apply_apply_of_notMem (cs : CoxeterSystem M W) {J : Set B} {k : B} (hk : k ∉ J) :
    ∀ (l : List B), (∀ i ∈ l, i ∈ J) → ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v k = v k :=
  F29.Glue.wordProd_apply_apply_of_notMem (M := M) (cs := cs) (J := J) (k := k) (hk := hk)

/-- an element of `W_J` changes only the coordinates in `J`: `[α_k] σ(u) v = [α_k] v` for `k ∉ J`
(no finiteness needed). -/
theorem parabolic_apply_apply_of_notMem (cs : CoxeterSystem M W) {J : Set B} {u : W}
    (hu : u ∈ parabolic cs J) (v : B →₀ ℝ) {k : B} (hk : k ∉ J) :
    CoxeterSystem.geometricRepresentation cs u v k = v k :=
  F29.Glue.parabolic_apply_apply_of_notMem (M := M) (cs := cs) (J := J) (u := u) (hu := hu) (v := v) (k := k) (hk := hk)

/-- `σ(u) v - v` is supported in `J` for `u ∈ W_J`. -/
theorem parabolic_apply_sub_support (cs : CoxeterSystem M W) {J : Set B} {u : W}
    (hu : u ∈ parabolic cs J) (v : B →₀ ℝ) :
    ∀ k, (CoxeterSystem.geometricRepresentation cs u v - v) k ≠ 0 → k ∈ J :=
  F29.Glue.parabolic_apply_sub_support (M := M) (cs := cs) (J := J) (u := u) (hu := hu) (v := v)

/-- PD-J: for finite `W`, a vector supported in `J` whose labels `B(α_j, v)`, `j ∈ J`, all vanish is `0`. -/
theorem eq_zero_of_support_of_labels [Finite W] (cs : CoxeterSystem M W) {J : Set B} {v : B →₀ ℝ}
    (hv : ∀ k, v k ≠ 0 → k ∈ J) (hlab : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) :
    v = 0 :=
  F29.Glue.eq_zero_of_support_of_labels (M := M) (cs := cs) (J := J) (v := v) (hv := hv) (hlab := hlab)

theorem label_nonpos_of_nonneg_of_eq_zero {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k) {j : B} (hj : y j = 0) :
    CoxeterMatrix.geometricForm M (simpleRoot j) y ≤ 0 :=
  F29.Glue.label_nonpos_of_nonneg_of_eq_zero (M := M) (y := y) (hy := hy) (j := j) (hj := hj)

/-- if `y ≥ 0`, `y_j = 0` and `B(α_j, y) ≥ 0`, then `y_k = 0` for every neighbour `k` of
`j` in the Coxeter graph (the label is a sum of terms `≤ 0`, so each vanishes, and `B(α_j, α_k) < 0` on edges). -/
theorem zero_of_adj_of_nonneg {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k) {j k : B} (hj : y j = 0)
    (hlab : 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y) (hjk : (coxeterGraph M).Adj j k) : y k = 0 :=
  F29.Glue.zero_of_adj_of_nonneg (M := M) (y := y) (hy := hy) (j := j) (k := k) (hj := hj) (hlab := hlab) (hjk := hjk)

/-- if `y ≥ 0` and the label `B(α_j, y)` is `≥ 0` at every
zero coordinate `j` of `y`, then a zero coordinate stays zero along every walk. -/
theorem zero_of_reachable {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k)
    (hlab : ∀ j, y j = 0 → 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y)
    {a b : B} (hab : (coxeterGraph M).Reachable a b) (ha : y a = 0) : y b = 0 :=
  F29.Glue.zero_of_reachable (M := M) (y := y) (hy := hy) (hlab := hlab) (a := a) (b := b) (hab := hab) (ha := ha)

/-- if `y ≥ 0` and the label `B(α_j, y)` is
`≥ 0` at every zero coordinate `j ∈ K` of `y`, then a zero coordinate in `K` stays zero along every walk inside `K`. -/
theorem zero_of_reachable_induce {K : Set B} {y : B →₀ ℝ} (hy : ∀ k, 0 ≤ y k)
    (hlab : ∀ j ∈ K, y j = 0 → 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y)
    {a b : K} (hab : ((coxeterGraph M).induce K).Reachable a b) (ha : y a = 0) : y b = 0 :=
  F29.Glue.zero_of_reachable_induce (M := M) (K := K) (y := y) (hy := hy) (hlab := hlab) (a := a) (b := b) (hab := hab) (ha := ha)

/-- PD (all of `B`): for finite `W`, a vector with all labels `B(α_j, v) = 0` is `0`. -/
theorem eq_zero_of_labels [Finite W] (cs : CoxeterSystem M W) {v : B →₀ ℝ}
    (hlab : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) : v = 0 :=
  F29.Glue.eq_zero_of_labels (M := M) (cs := cs) (v := v) (hlab := hlab)

end F29Glue

section Record

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Classical in

theorem posAlign [Finite W] (cs : CoxeterSystem M W) (K : Set B) (hK : ((coxeterGraph M).induce K).Connected)
    (x : B →₀ ℝ)
    (hsign : (∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (x.filter (· ∈ K))) ∨
      (∀ j ∈ K, CoxeterMatrix.geometricForm M (simpleRoot j) (x.filter (· ∈ K)) ≤ 0)) :
    (∀ k ∈ K, x k = 0) ∨ (∀ k ∈ K, x k ≠ 0) :=
  F29.posAlign (M := M) (cs := cs) (K := K) (hK := hK) (x := x) (hsign := hsign)

theorem weightPos [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (D : Set B)
    (hD : ((coxeterGraph M).induce D).Connected) (u : B) (hu : u ∈ D) (y : B →₀ ℝ)
    (hy : ∀ k, y k ≠ 0 → k ∈ D)
    (hdual : ∀ j ∈ D, CoxeterMatrix.geometricForm M (simpleRoot j) y = if j = u then 1 else 0) :
    ∀ k ∈ D, 0 < y k :=
  F29.weightPos (M := M) (cs := cs) (D := D) (hD := hD) (u := u) (hu := hu) (y := y) (hy := hy) (hdual := hdual)

theorem lComp [Finite W] (cs : CoxeterSystem M W) (J : Set B) (v : B →₀ ℝ) (hvJ : ∀ k, v k ≠ 0 → k ∈ J)
    (hdom : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) v) (j k : B) (hj : j ∈ J) (hk : k ∈ J)
    (hjk : (coxeterGraph M).Adj j k) :
    v j = 0 ↔ v k = 0 :=
  F29.lComp (M := M) (cs := cs) (J := J) (v := v) (hvJ := hvJ) (hdom := hdom) (j := j) (k := k) (hj := hj) (hk := hk) (hjk := hjk)

theorem sliceComp [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (t : B) (C : Set B) (hC : ((coxeterGraph M).induce C).Connected)
    (htC : t ∉ C) (a : ℝ) (v : B →₀ ℝ) (hv : ∀ k, v k ≠ 0 → k ∈ C)
    (hdom : ∀ j ∈ C, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (a • ω t + v)) :
    (∀ k ∈ C, v k = 0) ∨ (∀ k ∈ C, v k ≠ 0) :=
  F29.sliceComp (M := M) (cs := cs) (ω := ω) (hω := hω) (t := t) (C := C) (hC := hC) (htC := htC) (a := a) (v := v) (hv := hv) (hdom := hdom)

theorem transpose [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (w : W) (x : B →₀ ℝ) (t : B) :
    CoxeterSystem.geometricRepresentation cs w x t =
      CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs w⁻¹ (ω t)) :=
  F29.transpose (M := M) (cs := cs) (ω := ω) (hω := hω) (w := w) (x := x) (t := t)

theorem transpose_cox [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s t : B) (k : ℤ) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      CoxeterMatrix.geometricForm M (simpleRoot s)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (-k)) (ω t)) :=
  F29.transpose_cox (M := M) (cs := cs) (χ := toF29 χ) (ω := ω) (hω := hω) (s := s) (t := t) (k := k)

theorem w0Slice [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {ωJ : B → B →₀ ℝ} (i t : B) (hJ : IsDualOn M {i}ᶜ ωJ) (hti : t ≠ i) :
    CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t) = ω t - ωJ t - ωJ (opp cs {i}ᶜ t) :=
  F29.w0Slice (M := M) (cs := cs) (ω := ω) (hω := hω) (ωJ := ωJ) (i := i) (t := t) (hJ := hJ) (hti := hti)

theorem w0Slice_labels [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i t : B) (hti : t ≠ i) (j : B) (hj : j ≠ i) :
    CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) =
      if j = opp cs {i}ᶜ t then -1 else 0 :=
  F29.w0Slice_labels (M := M) (cs := cs) (ω := ω) (hω := hω) (i := i) (t := t) (hti := hti) (j := j) (hj := hj)

theorem w0Slice_pos [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i t : B) (hti : t ≠ i) (hit : (coxeterGraph M).Reachable i t) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) :=
  F29.w0Slice_pos (M := M) (cs := cs) (ω := ω) (hω := hω) (i := i) (t := t) (hti := hti) (hit := hit)

theorem exists_isDualOn [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (J : Set B) :
    ∃ y : B → B →₀ ℝ, IsDualOn M J y :=
  F29.exists_isDualOn (M := M) (cs := cs) (J := J)

theorem brSym [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (s i : B) :
    orbitCount cs {i}ᶜ (perpOrbit cs ω s i) = orbitCount cs {s}ᶜ (perpOrbit cs ω i s) :=
  F29.brSym (M := M) (cs := cs) (ω := ω) (hω := hω) (s := s) (i := i)

theorem noFix (cs : CoxeterSystem M W) (l : List B) (hl : l.Nodup) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v) :
    ∀ j ∈ l, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 :=
  F29.noFix (M := M) (cs := cs) (l := l) (hl := hl) (v := v) (hv := hv)

theorem noFix_eq_zero [Finite W] (cs : CoxeterSystem M W) (l : List B) (hl : l.Nodup) (v : B →₀ ℝ)
    (hvl : ∀ k, v k ≠ 0 → k ∈ l) (hv : CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v) :
    v = 0 :=
  F29.noFix_eq_zero (M := M) (cs := cs) (l := l) (hl := hl) (v := v) (hvl := hvl) (hv := hv)

theorem walkDrop [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (ω t) =
        ω t - (2 : ℝ) • (if χ.colour t = true then simpleRoot t
          else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) ∧
      ∀ m : ℤ, CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) -
          CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
        2 * CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)
          (if χ.colour t = true then simpleRoot t
            else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) t :=
  F29.walkDrop (M := M) (cs := cs) (χ := toF29 χ) (ω := ω) (hω := hω) (t := t)

theorem stepSlice [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ)
    (hstep : CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
      CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)))
    (x : B →₀ ℝ) (hx : x = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t))
    (ρ : B →₀ ℝ) (hρ : ρ = x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) :
    ρ ≠ 0 ∧ ρ t = 0 ∧ (∃ j, j ≠ t ∧ CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0) ∧
      ∀ (j k : B) (hj : j ≠ t) (hk : k ≠ t), CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0 → ρ k ≠ 0 →
        ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨k, hk⟩ :=
  F29.stepSlice (M := M) (cs := cs) (χ := toF29 χ) (ω := ω) (hω := hω) (t := t) (m := m) (hstep := hstep) (x := x) (hx := hx) (ρ := ρ) (hρ := hρ)

theorem pfd_exists [Finite W] (cs : CoxeterSystem M W) (J : Set B) (x : B →₀ ℝ) :
    ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J :=
  F25.pfd_exists (M := M) (cs := cs) (J := J) (x := x)

theorem pfd_unique [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F25.pfd_unique (M := M) (cs := cs) (J := J) (x := x) (w := w) (hx := hx) (hw := hw) (hwx := hwx)

/-- for finite `W`, `x ∈ C̄_J` and `w ∈ W_J`, `σ(w) x = x` iff
`w ∈ W_{J ∩ {j : B(α_j, x) = 0}}`. -/
theorem pfd_stab [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔
      w ∈ parabolic cs (J ∩ {j | CoxeterMatrix.geometricForm M (simpleRoot j) x = 0}) :=
  F25.pfd_stab cs hx hw

/-- for finite `W`, a root `σ(w) α_i` supported in `J` is `σ(u) α_j` for some `u ∈ W_J` and `j ∈ J`
(`Φ ∩ V_J = Φ_J`). -/
theorem root_mem_parabolic_of_support [Finite W] (cs : CoxeterSystem M W) (J : Set B) (w : W) (i : B)
    (hJ : ∀ k, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k ≠ 0 → k ∈ J) :
    ∃ u ∈ parabolic cs J, ∃ j ∈ J,
      CoxeterSystem.geometricRepresentation cs u (simpleRoot j) =
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  have hmem : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈
      {β | β ∈ F19.roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} := ⟨⟨w, i, rfl⟩, hJ⟩
  rw [F19.supp_a cs J] at hmem
  exact hmem

/-- `σ(u) α_j` with `u ∈ W_J`, `j ∈ J` is supported in `J`. -/
theorem support_of_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {J : Set B} {u : W}
    (hu : u ∈ parabolic cs J) {j : B} (hj : j ∈ J) :
    ∀ k, CoxeterSystem.geometricRepresentation cs u (simpleRoot j) k ≠ 0 → k ∈ J := by
  have hmem : CoxeterSystem.geometricRepresentation cs u (simpleRoot j) ∈
      {β | ∃ u ∈ F19.parabolic cs J, ∃ j ∈ J,
        F19.CoxeterSystem.geometricRepresentation cs u (F19.simpleRoot j) = β} := ⟨u, hu, j, hj, rfl⟩
  rw [← F19.supp_a cs J] at hmem
  exact hmem.2

end Record

section Shared37

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `J ⊆ K → W_J ≤ W_K`. -/
theorem parabolic_mono (cs : CoxeterSystem M W) {J K : Set B} (h : J ⊆ K) : parabolic cs J ≤ parabolic cs K :=
  Subgroup.closure_mono (Set.image_mono h)

/-- if every simple root `α_j`, `j ∈ J`, is orthogonal to `v`, then `W_J` fixes `v` (no finiteness). -/
theorem parabolic_apply_eq_of_forall_form (cs : CoxeterSystem M W) {J : Set B} {v : B →₀ ℝ}
    (hv : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) {w : W} (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w v = v := by
  obtain ⟨l, hl, rfl⟩ := (mem_parabolic_iff_exists_wordProd_eq cs).mp hw
  clear hw
  induction l with
  | nil => rw [CoxeterSystem.wordProd_nil, geometricRepresentation_one_apply]
  | cons j l ih =>
    have hj : j ∈ J := hl j (List.mem_cons_self ..)
    rw [CoxeterSystem.wordProd_cons, geometricRepresentation_mul_apply,
      ih (fun i hi => hl i (List.mem_cons_of_mem j hi)), geometricRepresentation_simple_apply, hv j hj,
      mul_zero, zero_smul, sub_zero]

/-- with fundamental weights `ω`, `W_J` fixes `ω_t` for `t ∉ J` (no finiteness). -/
theorem parabolic_apply_fundamentalWeight [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {J : Set B} {t : B} (ht : t ∉ J) {w : W} (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w (ω t) = ω t := by
  refine parabolic_apply_eq_of_forall_form cs (fun j hj => ?_) hw
  have hjt : j ≠ t := fun h => ht (h ▸ hj)
  rw [hω t j, if_neg hjt]

/-- a vector supported in `C` has label `0` at every node `j ∉ C` adjacent to no node of `C`. -/
theorem form_simpleRoot_eq_zero_of_support {C : Set B} {v : B →₀ ℝ} (hv : ∀ k, v k ≠ 0 → k ∈ C) {j : B}
    (hj : j ∉ C) (hadj : ∀ k ∈ C, ¬ (coxeterGraph M).Adj j k) :
    CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  rw [form_simpleRoot_eq_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkC : k ∈ C := hv k (Finsupp.mem_support_iff.mp hk)
  have hjk : j ≠ k := fun h => hj (h ▸ hkC)
  rw [geometricForm_simpleRoot_of_not_adj hjk (hadj k hkC), mul_zero]

/-- if no node of `J` outside `C` is adjacent to a node of `C`, then `W_J` maps vectors supported in `C`
to vectors supported in `C` (no finiteness). For `C` a component of `S - t` and `J ⊆ S - t` (e.g. `J = {t}ᶜ`,
`{t, i}ᶜ` or `C` itself) the hypothesis is `IsComponent`'s no-edge clause. -/
theorem parabolic_apply_support (cs : CoxeterSystem M W) {J C : Set B}
    (hJC : ∀ j ∈ J, j ∉ C → ∀ k ∈ C, ¬ (coxeterGraph M).Adj j k) {w : W} (hw : w ∈ parabolic cs J)
    {v : B →₀ ℝ} (hv : ∀ k, v k ≠ 0 → k ∈ C) :
    ∀ k, CoxeterSystem.geometricRepresentation cs w v k ≠ 0 → k ∈ C := by
  obtain ⟨l, hl, rfl⟩ := (mem_parabolic_iff_exists_wordProd_eq cs).mp hw
  clear hw
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, geometricRepresentation_one_apply]
    exact hv
  | cons j l ih =>
    have hj : j ∈ J := hl j (List.mem_cons_self ..)
    have hv' := ih (fun i hi => hl i (List.mem_cons_of_mem j hi))
    rw [CoxeterSystem.wordProd_cons, geometricRepresentation_mul_apply, geometricRepresentation_simple_apply]
    by_cases hjC : j ∈ C
    · intro k hk
      by_contra hkC
      apply hk
      have hkj : k ≠ j := fun h => hkC (h ▸ hjC)
      have h0 : CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v k = 0 := by
        by_contra h
        exact hkC (hv' k h)
      rw [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_of_ne hkj, h0, smul_zero, sub_zero]
    · rw [form_simpleRoot_eq_zero_of_support hv' hjC (hJC j hj hjC), mul_zero, zero_smul, sub_zero]
      exact hv'

/-- A component `C` of `S - t` does not contain `t`. -/
theorem isComponent_erase_notMem [Fintype B] [DecidableEq B] {t : B} {C : Finset B}
    (hC : IsComponent M (Finset.univ.erase t) C) : t ∉ C :=
  fun ht => (Finset.mem_erase.mp (hC.1 ht)).1 rfl

/-- A node `j ≠ t` outside a component `C` of `S - t` is adjacent to no node of `C`. -/
theorem isComponent_erase_not_adj [Fintype B] [DecidableEq B] {t : B} {C : Finset B}
    (hC : IsComponent M (Finset.univ.erase t) C) {j : B} (hjt : j ≠ t) (hjC : j ∉ C) :
    ∀ k ∈ (C : Set B), ¬ (coxeterGraph M).Adj j k :=
  fun k hk hadj => hC.2.2 k (Finset.mem_coe.mp hk) j (Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ j⟩) hjC hadj.symm

/-- `J = {t}ᶜ`, `{t, i}ᶜ`, `C`. -/
theorem isComponent_erase_noAdj [Fintype B] [DecidableEq B] {t : B} {C : Finset B}
    (hC : IsComponent M (Finset.univ.erase t) C) {J : Set B} (hJ : t ∉ J) :
    ∀ j ∈ J, j ∉ (C : Set B) → ∀ k ∈ (C : Set B), ¬ (coxeterGraph M).Adj j k :=
  fun j hj hjC => isComponent_erase_not_adj hC (fun h => hJ (h ▸ hj)) hjC

/-- A restricted class product lies in `W_K`. -/
theorem prodOn_mem_parabolic {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (b : Bool) :
    χ.prodOn K b ∈ parabolic cs (K : Set B) := by
  unfold Bicolouring.prodOn
  apply Subgroup.noncommProd_mem
  intro i hi
  exact simple_mem_parabolic cs (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)

/-- `c_K^k ∈ W_K` for the restricted bipartite product `c_K = c_b(K) c_w(K)` and every `k ∈ ℤ`. -/
theorem coxOn_zpow_mem_parabolic {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (k : ℤ) :
    (χ.prodOn K true * χ.prodOn K false) ^ k ∈ parabolic cs (K : Set B) :=
  Subgroup.zpow_mem _ (Subgroup.mul_mem _ (prodOn_mem_parabolic χ K true) (prodOn_mem_parabolic χ K false)) k

end Shared37

end F37.Glue
