/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base041.Basic
public import Library.Base020.Basic
public import Library.Base020.Glue
public import Library.Base020.TauApi
public import Library.Base020.VecApi
public import Library.Base020.Main
public import Library.Base020.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F41

namespace Bridge

/-! ## 1. The nominal `Bicolouring` -/

section Bic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF20 {cs : CoxeterSystem M W} (χ : F20.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF20_toF20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF20 (toF20 χ) = χ := rfl

theorem toF20_ofF20 {cs : CoxeterSystem M W} (χ : F20.Bicolouring cs) : toF20 (ofF20 χ) = χ := rfl

theorem toF20_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF20 χ).colour = χ.colour := rfl

theorem prod_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF20 χ).prod b := rfl

theorem order_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF20 χ).order := rfl

end Bic

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F20 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F20.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F20 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F20.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F20 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F20.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F20 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F20.parabolic cs J := rfl

theorem longest_eq_F20 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F20.longest cs K := rfl

theorem opp_eq_F20 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F20.opp cs K := rfl

theorem coxeterGraph_eq_F20 (M : CoxeterMatrix B) : coxeterGraph M = F20.coxeterGraph M := rfl

theorem simpleRoot_eq_F20 (i : B) : simpleRoot i = F20.simpleRoot i := rfl

theorem roots_eq_F20 (cs : CoxeterSystem M W) : roots cs = F20.roots cs := rfl

theorem isNonneg_iff_F20 (v : B →₀ ℝ) : IsNonneg v ↔ F20.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F20 (cs : CoxeterSystem M W) : positiveRoots cs = F20.positiveRoots cs := rfl

theorem isIrreducible_iff_F20 (M : CoxeterMatrix B) : IsIrreducible M ↔ F20.IsIrreducible M := Iff.rfl

theorem isFundamentalWeights_iff_F20 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F20.IsFundamentalWeights M ω := Iff.rfl

end Bridges

section CPFBridges

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem aPos_eq_F20 [Fintype B] [Finite W] (cs : CoxeterSystem M W) : aPos cs = F20.aPos cs := rfl

theorem Rphi_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Rphi χ = F20.Rphi (toF20 χ) := rfl

theorem Sphi_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Sphi χ = F20.Sphi (toF20 χ) := rfl

theorem compat_iff_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    Compat χ a b ↔ F20.Compat (toF20 χ) a b := Iff.rfl

theorem gammaC_eq_F20 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    gammaC χ = F20.gammaC (toF20 χ) := rfl

theorem xv_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : xv χ = F20.xv (toF20 χ) := rfl

end CPFBridges

section GlueLemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F20.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F20.Glue.geometricForm_simpleRoot_self (M := M) i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F20.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F20.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F20.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F20.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F20.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F20.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F20.Glue.geometricRepresentation_apply_injective cs w

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F20.Glue.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F20.Glue.simpleRoot_ne_zero i

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F20.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF20 χ) hij h

/-- `σ(c_b) v = v - Σ_{colour i = b} 2 B(α_i, v) α_i`. -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.prod_apply cs (toF20 χ) b v

/-- A class product is an involution: `c_b c_b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F20.Glue.prod_mul_self cs (toF20 χ) b

/-- fundamental weights exist (finite `W`). -/
theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F20.Glue.exists_isFundamentalWeights cs

/-- fundamental weights are unique (finite `W`). -/
theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') :
    ω = ω' :=
  F20.Glue.isFundamentalWeights_unique cs hω hω'

end GlueLemmas

section CPFLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a ∈ Φ_{≥-1}` iff `a` is a positive root or a negative simple root. -/
theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i :=
  F20.Glue.mem_aPos cs a

/-- `1 - σ(c)` is bijective and `xv χ a` solves `x - σ(c) x = a`. -/
theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  F20.Glue.one_sub_cox_bijective cs (toF20 χ)

/-- `x_a - c x_a = a`. -/
theorem xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  F20.Glue.xv_sub cs (toF20 χ) a

/-- `x_a = y` iff `y - c y = a` (`1 - σ(c)` is injective). -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a :=
  F20.Glue.xv_eq_iff cs (toF20 χ) a y

end CPFLemmas

section VecLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(c_e)` is an involution on `V`. -/
theorem prod_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = v :=
  F20.VecApi.prod_prod_apply cs (toF20 χ) e v

/-- `c⁻¹ = c_w c_b`. -/
theorem cox_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (χ.prod true * χ.prod false)⁻¹ = χ.prod false * χ.prod true :=
  F20.VecApi.cox_inv cs (toF20 χ)

/-- The class formula on a fundamental weight of the colour `e`: -/
theorem prod_omega_same [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i - (2 : ℝ) • simpleRoot i :=
  F20.VecApi.prod_omega_same cs (toF20 χ) ω hω i e hi

/-- The class formula on a fundamental weight of the other colour: `σ(c_e) ω_i = ω_i`. -/
theorem prod_omega_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i :=
  F20.VecApi.prod_omega_other cs (toF20 χ) ω hω i e hi

/-- `σ(c_e) α_t = -α_t` for `t` of colour `e`. -/
theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t :=
  F20.TauApi.TauInt.prod_simpleRoot_self cs (toF20 χ) ht

/-- `σ(c_e) (-α_t) = α_t` for `t` of colour `e`. -/
theorem prod_neg_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {t : B} (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (-simpleRoot t) = simpleRoot t :=
  F20.TauApi.TauInt.prod_neg_simpleRoot_self cs (toF20 χ) ht

theorem simpleRoot_apply_of_ne {i j : B} (h : j ≠ i) : simpleRoot i j = 0 :=
  F20.TauApi.TauInt.simpleRoot_apply_of_ne h

theorem neg_simpleRoot_apply_self (i : B) : (-simpleRoot i) i = -1 :=
  F20.TauApi.TauInt.neg_simpleRoot_apply_self i

theorem neg_simpleRoot_inj {i j : B} (h : -simpleRoot i = -simpleRoot j) : i = j :=
  F20.TauApi.TauInt.neg_simpleRoot_inj h

theorem simpleRoot_nonneg (i : B) : IsNonneg (simpleRoot i) :=
  F20.TauApi.TauInt.simpleRoot_nonneg i

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) :=
  F20.TauApi.TauInt.not_isNonneg_neg_simpleRoot i

/-- `x c_b = -c_w x` on all of `V` (every finite `W`). -/
theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cb cs (toF20 χ) v

/-- CF 2.1 (i): `x c_w = -c⁻¹ c_w x` on all of `V` (every finite `W`). -/
theorem xv_cw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cw cs (toF20 χ) v

/-- `x_{-α_i} = (1/2) c_w ω_i`. -/
theorem xv_negSimple_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B)
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) :=
  F20.VecApi.xv_negSimple_white cs (toF20 χ) ω hω i hi

/-- `x_{-α_k} = -(1/2) ω_k`. -/
theorem xv_negSimple_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (hk : χ.colour k = true) :
    xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) :=
  F20.VecApi.xv_negSimple_black cs (toF20 χ) ω hω k hk

end VecLemmas

section F20Record

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- white `i`: `x_{-α_i} = (1/2) c_w ω_i =
(1/2) c⁻¹ ω_i = (1/2) ω_i - α_i`; black `k`: `x_{-α_k} = -(1/2) ω_k = (1/2) w₀ ω_{ι k}`. -/
theorem baseVec [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = false →
      xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) ∧
        xv χ (-simpleRoot i) =
          (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (ω i) ∧
        xv χ (-simpleRoot i) = (1 / 2 : ℝ) • ω i - simpleRoot i) ∧
      ∀ k, χ.colour k = true →
        xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) ∧
          xv χ (-simpleRoot k) = (1 / 2 : ℝ) •
            CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω (opp cs Set.univ k)) :=
  F20.baseVec cs (toF20 χ) ω hω

/-- (i) `x c_b = -c_w x`; (ii) `c_b b = b ⇒ x b ∈
span {α_t : t white}`; (iii) for white `k` and `c_b b = b`: `B(ω_k, x b) = (1/2) B(ω_k, b)`; (iv) if moreover `b` is
nonnegative, `B(ω_k, x b) ≥ 0`, with equality iff `b k = 0`. -/
theorem fPos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ v, xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v)) ∧
      (∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        xv χ b ∈ Submodule.span ℝ (simpleRoot '' {t | χ.colour t = false})) ∧
      (∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        CoxeterMatrix.geometricForm M (ω k) (xv χ b) =
          (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (ω k) b) ∧
      ∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        IsNonneg b → 0 ≤ CoxeterMatrix.geometricForm M (ω k) (xv χ b) ∧
          (CoxeterMatrix.geometricForm M (ω k) (xv χ b) = 0 ↔ b k = 0) :=
  F20.fPos cs (toF20 χ) ω hω

/--
off `-Π_w`, `S` is the linear `c_b`. -/
theorem Sphi_of_not_negWhite [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B →₀ ℝ) (h : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
  have h' : ¬ ∃ i, (toF20 χ).colour i ≠ true ∧ a = -F20.simpleRoot i := by
    rintro ⟨i, hi, hai⟩
    exact h ⟨i, F20.TauApi.TauInt.b_eq_false hi, hai⟩
  exact ((F20.tau_eq cs (toF20 χ)).1 a).trans (F20.TauApi.TauInt.tauC_of_not (toF20 χ) h')

end F20Record

end Bridge

end F41
