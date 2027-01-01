/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rem3.Part1
public import Mathlib
public import Library.Steps.P3rl
public import Library.Steps.H4
public import Library.Steps.C2
public import Library.Steps.W4d
public import Library.Steps.R1
public import Library.Steps.Lyr
public import Library.Steps.E3a
public import Library.Steps.F2a
public import Library.Steps.V3
public import Library.Steps.W3
public import Library.Base051.Coweight
public import Library.Steps.Sg1
public import Library.Steps.Cc
public import Library.Steps.P3c83s
public import Library.Steps.Nfpos
public import Library.Steps.P3c12k
public import Library.Steps.C153
public import Library.Steps.P3r12c
public import Library.Steps.D12
public import Library.Steps.R7
public import Library.Steps.P3ht
public import Library.Steps.L85rowb
public import Library.Steps.P3tau
public import Library.Steps.D10
public import Library.Steps.W4a
public import Library.Steps.S2
public import Library.Steps.S3
public import Library.Steps.S4
public import Library.Steps.D1
public import Library.Steps.D9
public import Library.Steps.P4l31e
public import Library.Steps.R5
public import Library.Base027.Glue
public import Library.Steps.F2bc
public import Library.Steps.P3flat
public import Library.Steps.P3s93x
public import Library.Steps.P3s94
public import Library.Steps.P3l67
public import Library.Steps.P4e6ex
public import Library.Steps.P4shape
public import Library.Steps.P3p214n
public import Library.Steps.R6
public import Library.Base029.Glue
public import Library.Steps.T3c
public import Library.Steps.K2pMain
public import Library.Steps.K4p
public import Library.Steps.P6tab
public import Library.Base002.CoxParabolicPort
public import Library.Steps.Conj13
public import Library.Steps.Sg4br
public import Library.Steps.P3shdMain
public import Library.Steps.P3htop
public import Library.Steps.Rotcm
public import Library.Steps.Lfold3
public import Library.Steps.P6i3
public import Library.Steps.P3s91
public import Library.Steps.Ltj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The labels that occur in free faces: the positive roots of the list and the negative simple root of the central node `1`. -/
def lbA3 : Fin 7 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1], ![0, -1, 0]]
def lbB3 : Fin 10 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, r2], ![0, r2, 1], ![1, 1, r2], ![r2, r2, 1], ![1, 2, r2], ![0, -1, 0]]
def lbD4 : Fin 13 → Fin 4 → Z2 := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
  ![0, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![0, -1, 0, 0]]
def cA3t : Fin 7 → Fin 7 → Bool := ![![false, false, true, true, false, true, true], ![false, false, false, true, true, false, false], ![true, false, false, false, true, true, true], ![true, true, false, false, true, true, false], ![false, true, true, true, false, true, false], ![true, false, true, true, true, false, false], ![true, false, true, false, false, false, false]]
def fA3t : Fin 7 → Fin 7 := ![3, 6, 4, 0, 2, 5, 1]
def sA3t : Fin 6 → Finset (Fin 7) := ![∅, {5}, {0, 3}, {2, 4}, {0, 3, 5}, {2, 4, 5}]
def cB3t : Fin 10 → Fin 10 → Bool := ![![false, false, true, true, false, false, true, true, false, true], ![false, false, false, true, false, true, false, false, false, false], ![true, false, false, false, true, false, true, false, false, true], ![true, true, false, false, false, true, false, true, true, false], ![false, false, true, false, false, true, true, true, true, false], ![false, true, false, true, true, false, false, false, true, false], ![true, false, true, false, true, false, false, true, false, false], ![true, false, false, true, true, false, true, false, true, false], ![false, false, false, true, true, true, false, true, false, false], ![true, false, true, false, false, false, false, false, false, false]]
def fB3t : Fin 10 → Fin 10 := ![3, 9, 5, 0, 4, 2, 8, 7, 6, 1]
def sB3t : Fin 6 → Finset (Fin 10) := ![∅, {4}, {7}, {0, 3}, {4, 7}, {0, 3, 7}]
def cD4t : Fin 13 → Fin 13 → Bool := ![![false, false, true, true, true, false, false, true, true, false, true, false, true], ![false, false, false, false, true, true, true, false, false, false, false, false, false], ![true, false, false, true, false, true, false, true, false, true, true, false, true], ![true, false, true, false, false, false, true, false, true, true, true, false, true], ![true, true, false, false, false, true, true, true, true, false, false, true, false], ![false, true, true, false, true, false, true, true, false, true, false, true, false], ![false, true, false, true, true, true, false, false, true, true, false, true, false], ![true, false, true, false, true, true, false, false, true, true, true, true, false], ![true, false, false, true, true, false, true, true, false, true, true, true, false], ![false, false, true, true, false, true, true, true, true, false, true, true, false], ![true, false, true, true, false, false, false, true, true, true, false, false, false], ![false, false, false, false, true, true, true, true, true, true, false, false, false], ![true, false, true, true, false, false, false, false, false, false, false, false, false]]
def fD4t : Fin 13 → Fin 13 := ![4, 12, 5, 6, 0, 2, 3, 7, 8, 9, 11, 10, 1]
def sD4t : Fin 20 → Finset (Fin 13) := ![∅, {7}, {8}, {9}, {0, 4}, {2, 5}, {3, 6}, {7, 8}, {7, 9}, {8, 9}, {0, 4, 7}, {0, 4, 8}, {2, 5, 7}, {2, 5, 9}, {3, 6, 8}, {3, 6, 9}, {7, 8, 9}, {0, 4, 7, 8}, {2, 5, 7, 9}, {3, 6, 8, 9}]

theorem tA3 : Tab (fun k l => ct (mA3 k l)) 1 pA3 lbA3 cA3t fA3t sA3t := by unfold Tab IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem tB3 : Tab (fun k l => ct (mB3 k l)) 1 pB3 lbB3 cB3t fB3t sB3t := by unfold Tab IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The vector `x₁ α₁/√2 + x₃ α₃/√2` (nodes `0`, `1`, `2` for `1`, `2`, `3`). -/
noncomputable def ptL {B : Type} [Fintype B] (ν : B ≃ Fin 3) (x y : ℝ) : B →₀ ℝ := (x / √2) • simpleRoot (ν.symm 0) + (y / √2) • simpleRoot (ν.symm 2)

section PtL
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 3}
set_option linter.unusedSectionVars false

theorem sq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem sq2p : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
theorem dv2 (x : ℝ) : x / √2 = x * √2 / 2 := by
  rw [div_eq_div_iff sq2p.ne' (by norm_num)]; linear_combination -x * sq2

theorem evt : ev 2 = 2 := map_ofNat ev 2

theorem cAA {M : CoxeterMatrix B} (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mA3 k l) : IsCart M ν fun k l => ct (mA3 k l) := cart_of hm (by decide)
theorem cBB {M : CoxeterMatrix B} (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mB3 k l) : IsCart M ν fun k l => ct (mB3 k l) := cart_of hm (by decide)

theorem col3 {χ : Bicolouring cs} (hc : ∀ k, χ.colour (ν.symm k) = ![true, false, true] k) : IsCol χ ν fun k => decide (k ≠ 1) := fun k => (hc k).trans (by fin_cases k <;> decide)

theorem f_ptL (y : B →₀ ℝ) (a b : ℝ) : E1.formP M y (ptL ν a b) = a / √2 * E1.formP M y (simpleRoot (ν.symm 0)) + b / √2 * E1.formP M y (simpleRoot (ν.symm 2)) := by
  unfold ptL; rw [show (a / √2) • simpleRoot (ν.symm 0) + (b / √2) • simpleRoot (ν.symm 2) = (a / √2) • (simpleRoot (ν.symm 0) : B →₀ ℝ) - (-(b / √2)) • simpleRoot (ν.symm 2) by rw [neg_smul, sub_neg_eq_add], gsubr, fsmulr, fsmulr]; ring

theorem ptL_inj {a b a' b' : ℝ} (h : ptL ν a b = ptL ν a' b') : a = a' ∧ b = b' := by
  have h0 := DFunLike.congr_fun h (ν.symm 0); have h2 := DFunLike.congr_fun h (ν.symm 2)
  unfold ptL at h0 h2
  simp only [Finsupp.add_apply, Finsupp.smul_apply, sr_at, smul_eq_mul] at h0 h2
  have hp := sq2p
  constructor
  · have : a / √2 = a' / √2 := by simpa using h0
    exact (div_left_inj' hp.ne').1 this
  · have : b / √2 = b' / √2 := by simpa using h2
    exact (div_left_inj' hp.ne').1 this

theorem pairA (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mA3 k l) (a b : ℝ) : E1.formP M (simpleRoot (ν.symm 0)) (ptL ν a b) = √2 * a ∧ E1.formP M (simpleRoot (ν.symm 1)) (ptL ν a b) = -((a + b) / √2) ∧ E1.formP M (simpleRoot (ν.symm 2)) (ptL ν a b) = √2 * b := by
  have h := cAA hm
  have e : ∀ k l, E1.formP M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm l)) = ev (ct (mA3 k l)) := fun k l => h k l
  have hs := sq2
  refine ⟨?_, ?_, ?_⟩ <;> rw [f_ptL, e, e]
  · rw [show ct (mA3 0 0) = 2 by decide, show ct (mA3 0 2) = 0 by decide, evt, map_zero ev, dv2]; ring
  · rw [show ct (mA3 1 0) = -1 by decide, show ct (mA3 1 2) = -1 by decide, map_neg, map_one]; ring
  · rw [show ct (mA3 2 0) = 0 by decide, show ct (mA3 2 2) = 2 by decide, evt, map_zero ev, dv2 b]; ring

theorem pairB (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mB3 k l) (a b : ℝ) : E1.formP M (simpleRoot (ν.symm 0)) (ptL ν a b) = √2 * a ∧ E1.formP M (simpleRoot (ν.symm 1)) (ptL ν a b) = -(a / √2) - b ∧ E1.formP M (simpleRoot (ν.symm 2)) (ptL ν a b) = √2 * b := by
  have h := cBB hm
  have e : ∀ k l, E1.formP M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm l)) = ev (ct (mB3 k l)) := fun k l => h k l
  have hs := sq2
  refine ⟨?_, ?_, ?_⟩ <;> rw [f_ptL, e, e]
  · rw [show ct (mB3 0 0) = 2 by decide, show ct (mB3 0 2) = 0 by decide, evt, map_zero ev, dv2]; ring
  · rw [show ct (mB3 1 0) = -1 by decide, show ct (mB3 1 2) = ⟨0, -1⟩ by decide, map_neg, map_one, ev_val ⟨0, -1⟩, dv2 b]; push_cast; linear_combination -b / 2 * hs
  · rw [show ct (mB3 2 0) = 0 by decide, show ct (mB3 2 2) = 2 by decide, evt, map_zero ev, dv2 b]; ring

/-- `L` is the plane of the points `ptL`. -/
theorem planeL {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ 1 → l ≠ 1 → k ≠ l → C k l = 0) (y : B →₀ ℝ) :
    y ∈ R0B.Lfix cs (sA cs ν (Finset.univ.erase 1)) ↔ ∃ a b, y = ptL ν a b := by
  have hp := sq2p
  constructor
  · intro h
    have h1 : σ cs (sA cs ν (Finset.univ.erase 1)) y = -y := h
    rw [sa_act hC hJ (Finset.notMem_erase _ _), show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.sum_pair (by decide)] at h1
    refine ⟨E1.formP M (simpleRoot (ν.symm 0)) y * √2 / 2, E1.formP M (simpleRoot (ν.symm 2)) y * √2 / 2, ?_⟩
    unfold ptL
    have h2 : (2 : ℝ) • y = E1.formP M (simpleRoot (ν.symm 0)) y • (simpleRoot (ν.symm 0) : B →₀ ℝ) + E1.formP M (simpleRoot (ν.symm 2)) y • (simpleRoot (ν.symm 2) : B →₀ ℝ) := by
      rw [two_smul, ← sub_eq_zero, ← sub_eq_zero.2 h1]; abel
    have h3 : y = (1 / 2 : ℝ) • ((2 : ℝ) • y) := by rw [smul_smul]; norm_num
    have e : ∀ p : ℝ, 1 / 2 * p = p * √2 / 2 / √2 := fun p => by rw [dv2]; linear_combination (-p / 4) * sq2
    refine h3.trans ?_
    rw [h2, smul_add, smul_smul, smul_smul, e, e]
  · rintro ⟨a, b, rfl⟩
    change σ cs _ _ = -_
    have hs := fun k (hk : k ≠ 1) => sa_simple (cs := cs) hC hJ (A := Finset.univ.erase 1) (Finset.notMem_erase _ _) hk
    unfold ptL
    rw [map_add, map_smul, map_smul, hs 0 (by decide), hs 2 (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]; module

/-- The product of the two reflections is the product over the class. -/
theorem s02 {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ 1 → l ≠ 1 → k ≠ l → C k l = 0) :
    sA cs ν ∅ = 1 ∧ sA cs ν {0} = cs.simple (ν.symm 0) ∧ sA cs ν {2} = cs.simple (ν.symm 2) ∧ sA cs ν {0, 2} = cs.simple (ν.symm 0) * cs.simple (ν.symm 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine rep_inj (ν := ν) cs fun m => ?_ <;> rw [sa_act hC hJ (by decide)]
  · rw [Finset.sum_empty, sub_zero, rep1]
  · rw [Finset.sum_singleton, refl_s]
  · rw [Finset.sum_singleton, refl_s]
  · rw [Finset.sum_pair (by decide), repm, refl_s, refl_s, gsubr, fsmulr, hC 0 2, hJ 0 2 (by decide) (by decide) (by decide), map_zero ev, mul_zero, sub_zero]; abel

theorem sets3 (A : Finset (Fin 3)) (h : 1 ∉ A) : A = ∅ ∨ A = {0} ∨ A = {2} ∨ A = {0, 2} := by revert A; decide

end PtL

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The example with two blocks in type `A₃`: the data, the walls and the pieces of the block of `-ω₂` (nodes `0`, `1`, `2` for `1`, `2`, `3`). -/
def UNIT_A3D : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 3),
    (∀ k l, M (ν.symm k) (ν.symm l) = mA3 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true] k) →
      let a₁ : B →₀ ℝ := simpleRoot (ν.symm 0); let a₂ : B →₀ ℝ := simpleRoot (ν.symm 1); let a₃ : B →₀ ℝ := simpleRoot (ν.symm 2)
      let s₁ := cs.simple (ν.symm 0); let s₃ := cs.simple (ν.symm 2); let w := s₁ * s₃; let ω := TWM.fundW M (ν.symm 1)
      -- the orbit of `p = ω₂` and the two blocks
      ((2 : ℝ) • ω = a₁ + (2 : ℝ) • a₂ + a₃ ∧ (∀ v, σ cs w v = v ↔ ∃ t : ℝ, v = t • ω) ∧ {q | ∃ g, σ cs g ω = q}.ncard = 6 ∧
        (∀ q, (∃ g, σ cs g ω = q) → ((E1.formP M a₁ q = 0 ∧ E1.formP M a₃ q = 0) ↔ q = ω ∨ q = -ω)) ∧ (∃ g, σ cs g ω = -ω) ∧
        ∀ g, σ cs (R0B.conj w g) (TWM.fundW M (ν.symm 0)) ≠ TWM.fundW M (ν.symm 0) ∧ σ cs (R0B.conj w g) (TWM.fundW M (ν.symm 2)) ≠ TWM.fundW M (ν.symm 2)) ∧
      -- the data of the block of `-ω₂`
      ((∀ g, σ cs g ω = -ω → R0B.conj w g = w) ∧ R0B.Stab cs (-ω) = {1, s₁, s₃, w} ∧ R0B.Stab cs ω = {1, s₁, s₃, w} ∧ R0B.IsElliptic cs (-ω) w ∧
        R0B.Lfix cs w = {y | ∃ x₁ x₃, y = ptL ν x₁ x₃} ∧ (∀ x₁ x₃, E1.formP M (ptL ν x₁ x₃) (ptL ν x₁ x₃) = x₁ * x₁ + x₃ * x₃) ∧
        {γ | γ ∈ positiveRoots cs ∧ E1.formP M γ (-ω) = 0} = {a₁, a₃} ∧ R0.NQ cs (-ω) = {a₂, a₁ + a₂, a₂ + a₃, a₁ + a₂ + a₃} ∧ R0.NQ cs ω = ∅ ∧
        ∀ x₁ x₃, E1.formP M a₁ (ptL ν x₁ x₃) = √2 * x₁ ∧ E1.formP M a₃ (ptL ν x₁ x₃) = √2 * x₃ ∧ E1.formP M a₂ (ptL ν x₁ x₃) = -((x₁ + x₃) / √2) ∧
          E1.formP M (a₁ + a₂) (ptL ν x₁ x₃) = (x₁ - x₃) / √2 ∧ E1.formP M (a₂ + a₃) (ptL ν x₁ x₃) = (x₃ - x₁) / √2 ∧ E1.formP M (a₁ + a₂ + a₃) (ptL ν x₁ x₃) = (x₁ + x₃) / √2) ∧
      -- the walls and the pieces
      ((∀ x₁ x₃, ptL ν x₁ x₃ ∈ G2.Wall χ true (a₁ + a₂) ↔ x₁ = x₃ ∧ 0 ≤ x₁) ∧ (∀ x₁ x₃, ptL ν x₁ x₃ ∈ G2.Wall χ true (a₂ + a₃) ↔ x₁ = x₃ ∧ 0 ≤ x₁) ∧
        (∀ γ ∈ ({a₂, a₁ + a₂ + a₃} : Set (B →₀ ℝ)), ∀ x₁ x₃, 0 ≤ x₁ → 0 ≤ x₃ → E1.formP M γ (ptL ν x₁ x₃) = 0 → x₁ = 0 ∧ x₃ = 0) ∧
        ∀ x₁ x₃, 0 ≤ x₁ → 0 ≤ x₃ → ((∀ γ ∈ R0.NQ cs (-ω), ptL ν x₁ x₃ ∉ G2.Wall χ true γ) ↔ x₃ < x₁ ∨ x₁ < x₃))

/-- The six points of the orbit, times two. -/
def orA3 : Fin 6 → Fin 3 → Z2 := ![![1, 2, 1], ![1, 0, 1], ![-1, 0, 1], ![1, 0, -1], ![-1, 0, -1], ![-1, -2, -1]]

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 3}
set_option linter.unusedSectionVars false

theorem v3 (a b c : Z2) : vec ν ![a, b, c] = ev a • (simpleRoot (ν.symm 0) : B →₀ ℝ) + ev b • simpleRoot (ν.symm 1) + ev c • simpleRoot (ν.symm 2) := by
  rw [vec_eq, Fin.sum_univ_three]; rfl

theorem irr3 {m : Fin 3 → Fin 3 → ℕ} (hm : ∀ k l, M (ν.symm k) (ν.symm l) = m k l) (h1 : m 0 1 ≠ 2) (h2 : m 1 2 ≠ 2) : IsIrreducible M := by
  have a1 : (coxeterGraph M).Adj (ν.symm 0) (ν.symm 1) := (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => absurd (ν.symm.injective h) (by decide), Or.inl (by rw [hm]; exact h1)⟩
  have a2 : (coxeterGraph M).Adj (ν.symm 1) (ν.symm 2) := (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => absurd (ν.symm.injective h) (by decide), Or.inl (by rw [hm]; exact h2)⟩
  refine ⟨⟨ν.symm 0⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨ν.symm 1, fun v => ?_⟩⟩
  obtain ⟨k, rfl⟩ := ν.symm.surjective v
  fin_cases k
  · exact a1.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem orb3 {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C) {N : ℕ} (O : Fin N → Fin 3 → Z2) (hO : ∀ i k, ∃ j, rf C k (O i) = O j) (i₀ : Fin N)
    (hr : ∀ i, ∃ l : List (Fin 3), rfw C l (O i₀) = O i) (v : B →₀ ℝ) : (∃ g, σ cs g (vec ν (O i₀)) = v) ↔ ∃ i, v = vec ν (O i) := by
  constructor
  · rintro ⟨g, rfl⟩
    induction g using cs.simple_induction_left with
    | one => exact ⟨i₀, rep1 cs _⟩
    | mul_simple_left g b ih =>
      obtain ⟨i, h⟩ := ih
      obtain ⟨k, rfl⟩ := ν.symm.surjective b
      obtain ⟨j, hj⟩ := hO i k
      exact ⟨j, by rw [repm, h, rep_vec hC, hj]⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨l, h⟩ := hr i
    exact ⟨_, by rw [word_vec hC l, h]⟩
end

theorem hJA : ∀ k l : Fin 3, k ≠ 1 → l ≠ 1 → k ≠ l → ct (mA3 k l) = 0 := by decide
theorem hJB : ∀ k l : Fin 3, k ≠ 1 → l ≠ 1 → k ≠ l → ct (mB3 k l) = 0 := by decide
theorem cA : Ctr (1 : Fin 3) pA3 := by unfold Ctr; decide +kernel
theorem cA' : Ctr0 (1 : Fin 3) pA3 := by unfold Ctr0; decide +kernel
theorem cBt : Ctr (1 : Fin 3) pB3 := by unfold Ctr; decide +kernel
theorem cBt' : Ctr0 (1 : Fin 3) pB3 := by unfold Ctr0; decide +kernel

/-- A linear relation between two fundamental weights is impossible, by the coordinates. -/
theorem om_ne {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {n : ℕ} {ν : B ≃ Fin n} {c k : Fin n} (h : k ≠ c) (t : ℝ) : TWM.fundW M (ν.symm k) ≠ t • TWM.fundW M (ν.symm c) := fun h' => by
  have h1 := congrArg (E1.formP M (simpleRoot (ν.symm k))) h'
  rw [fsmulr, omq cs, omq cs, ite_eq_left rfl, ite_eq_right (Ne.symm h), mul_zero] at h1
  exact one_ne_zero h1

theorem stab3 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 3} {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ 1 → l ≠ 1 → k ≠ l → C k l = 0)
    {N : ℕ} {P : Fin N → Fin 3 → Z2} (hP : IsList C P) (h1 : Ctr 1 P) (h0 : Ctr0 1 P) {t : ℝ} (ht : t ≠ 0) :
    R0B.Stab cs (t • TWM.fundW M (ν.symm 1)) = {1, cs.simple (ν.symm 0), cs.simple (ν.symm 2), cs.simple (ν.symm 0) * cs.simple (ν.symm 2)} := by
  obtain ⟨e0, e1, e2, e3⟩ := s02 (cs := cs) hC hJ
  ext g
  rw [stab_star hC hJ hP h1 h0 ht, ← e0, ← e1, ← e2]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rcases sets3 A hA with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (by rw [Set.mem_singleton_iff, e3, e1, e2])))
  · rintro (rfl | rfl | rfl | h)
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨{0, 2}, by decide, by rw [Set.mem_singleton_iff.1 h, e3, e1, e2]⟩

theorem ell3 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 3} {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ 1 → l ≠ 1 → k ≠ l → C k l = 0) :
    R0B.IsElliptic cs (-TWM.fundW M (ν.symm 1)) (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) := by
  have e : cs.simple (ν.symm 0) * cs.simple (ν.symm 2) = sA cs ν (Finset.univ.erase 1) := by rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, (s02 (cs := cs) hC hJ).2.2.2]
  rw [e]
  refine ⟨by change σ cs _ (-_) = -_; rw [map_neg, sa_om hC hJ (Finset.notMem_erase _ _)], fun y => ?_⟩
  rw [fix_J hC hJ]
  constructor
  · rintro h γ ⟨-, h2⟩
    rw [fneg, neg_eq_zero] at h2
    rw [line_om cs h, fsmulr, h2, mul_zero]
  · intro h k hk
    exact h _ ⟨⟨1, _, rep1 cs _⟩, by rw [fneg, omq cs, ite_eq_right (Ne.symm hk), neg_zero]⟩

theorem unitProof_A3D : UNIT_A3D := by
  intro B W _ M _ _ cs χ ν hm hc a₁ a₂ a₃ s₁ s₃ w ω
  have hC := cAA hm
  have hcc := col3 hc
  have hp := sq2p
  have e : w = sA cs ν (Finset.univ.erase 1) := by rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, (s02 (cs := cs) hC hJA).2.2.2]
  have irr := irr3 hm (by decide) (by decide)
  have e1 : ev 1 = 1 := map_one ev
  have e0 : ev 0 = 0 := map_zero ev
  have hω2 : (2 : ℝ) • ω = vec ν ![1, 2, 1] := nondeg' (ν := ν) cs fun k => by
    rw [fsmulr, omq cs, f_sv hC]
    fin_cases k
    · rw [show (∑ l, ct (mA3 ⟨0, by decide⟩ l) * (![1, 2, 1] : Fin 3 → Z2) l) = 0 by decide, e0]; simp
    · rw [show (∑ l, ct (mA3 ⟨1, by decide⟩ l) * (![1, 2, 1] : Fin 3 → Z2) l) = 2 by decide, evt]; simp
    · rw [show (∑ l, ct (mA3 ⟨2, by decide⟩ l) * (![1, 2, 1] : Fin 3 → Z2) l) = 0 by decide, e0]; simp
  have orb := orb3 (cs := cs) hC orA3 (by decide +kernel) 0 (fun i => by
    fin_cases i
    exacts [⟨[], by decide +kernel⟩, ⟨[1], by decide +kernel⟩, ⟨[0, 1], by decide +kernel⟩, ⟨[2, 1], by decide +kernel⟩, ⟨[0, 2, 1], by decide +kernel⟩, ⟨[1, 0, 2, 1], by decide +kernel⟩])
  have orb' : ∀ q, (∃ g, σ cs g ω = q) ↔ ∃ i, (2 : ℝ) • q = vec ν (orA3 i) := fun q => by
    rw [← orb]
    refine exists_congr fun g => ?_
    rw [show vec ν (orA3 0) = (2 : ℝ) • ω from hω2.symm, map_smul]
    exact ⟨fun h => by rw [h], fun h => smul_right_injective _ (two_ne_zero) h⟩
  have hex : ∃ g, σ cs g ω = -ω := (orb' _).2 ⟨5, by rw [smul_neg, hω2, ← vec_neg]; exact congrArg _ (by decide +kernel)⟩
  obtain ⟨g₀, hg₀⟩ := hex
  obtain ⟨t1, t2, -, -⟩ := tot_star irr hC hJA lA3 cA cA' hcc (fun k hk t => om_ne cs hk t) g₀ hg₀
  have hpr := pairA hm
  have hadd : ∀ x y z : B →₀ ℝ, E1.formP M (x + y) z = E1.formP M x z + E1.formP M y z := fun x y z => by unfold E1.formP; rw [map_add, LinearMap.add_apply]; ring
  have r1 : vec ν (pA3 1) = a₂ := by change vec ν ![0, 1, 0] = _; rw [v3, e0, e1]; module
  have r0 : vec ν (pA3 0) = a₁ := by change vec ν ![1, 0, 0] = _; rw [v3, e0, e1]; module
  have r2 : vec ν (pA3 2) = a₃ := by change vec ν ![0, 0, 1] = _; rw [v3, e0, e1]; module
  have r3 : vec ν (pA3 3) = a₁ + a₂ := by change vec ν ![1, 1, 0] = _; rw [v3, e0, e1]; module
  have r4 : vec ν (pA3 4) = a₂ + a₃ := by change vec ν ![0, 1, 1] = _; rw [v3, e0, e1]; module
  have r5 : vec ν (pA3 5) = a₁ + a₂ + a₃ := by change vec ν ![1, 1, 1] = _; rw [v3, e1]; module
  have hN : R0.NQ cs (-ω) = {a₂, a₁ + a₂, a₂ + a₃, a₁ + a₂ + a₃} := by
    ext γ
    rw [nq_neg cs hC lA3 cA, ← r5, ← r4, ← r3, ← r1]
    constructor
    · rintro ⟨i, h, rfl⟩
      fin_cases i
      · exact absurd (by decide +kernel) h
      · exact Or.inl rfl
      · exact absurd (by decide +kernel) h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨1, by decide +kernel, rfl⟩, ⟨3, by decide +kernel, rfl⟩, ⟨4, by decide +kernel, rfl⟩, ⟨5, by decide +kernel, rfl⟩]
  have hpos : ∀ i, vec ν (pA3 i) ∈ positiveRoots cs := fun i => (pos_iff hC lA3 _).2 ⟨i, rfl⟩
  have vals : ∀ x₁ x₃, E1.formP M a₁ (ptL ν x₁ x₃) = √2 * x₁ ∧ E1.formP M a₃ (ptL ν x₁ x₃) = √2 * x₃ ∧ E1.formP M a₂ (ptL ν x₁ x₃) = -((x₁ + x₃) / √2) ∧
          E1.formP M (a₁ + a₂) (ptL ν x₁ x₃) = (x₁ - x₃) / √2 ∧ E1.formP M (a₂ + a₃) (ptL ν x₁ x₃) = (x₃ - x₁) / √2 ∧ E1.formP M (a₁ + a₂ + a₃) (ptL ν x₁ x₃) = (x₁ + x₃) / √2 := fun x₁ x₃ => by
    obtain ⟨h0, h1, h2⟩ := hpr x₁ x₃
    refine ⟨h0, h2, h1, ?_, ?_, ?_⟩
    · rw [hadd, h0, h1, dv2, dv2]; ring
    · rw [hadd, h1, h2, dv2, dv2]; ring
    · rw [hadd, hadd, h0, h1, h2, dv2]; ring
  have lam5 : E1.lamP (Glue.toF16 χ) true (vec ν (pA3 5)) = ptL ν (1 / √2) (1 / √2) := nondeg' (ν := ν) cs fun k => by
    rw [lamP_s cs χ hcc, vec_at]
    obtain ⟨h0, h1, h2⟩ := hpr (1 / √2) (1 / √2)
    fin_cases k
    · refine Eq.trans ?_ h0.symm; rw [mul_one_div_cancel hp.ne']; exact e1
    · refine Eq.trans ?_ h1.symm; rw [← add_div, div_div, sq2]; refine (congrArg Neg.neg e1).trans ?_; norm_num
    · refine Eq.trans ?_ h2.symm; rw [mul_one_div_cancel hp.ne']; exact e1
  have ptsm : ∀ t x y : ℝ, t • ptL ν x y = ptL ν (t * x) (t * y) := fun t x y => by unfold ptL; rw [smul_add, smul_smul, smul_smul, mul_div_assoc, mul_div_assoc]
  have hwall : ∀ γ : B →₀ ℝ, γ = a₁ + a₂ ∨ γ = a₂ + a₃ → ∀ x₁ x₃, ptL ν x₁ x₃ ∈ G2.Wall χ true γ ↔ x₁ = x₃ ∧ 0 ≤ x₁ := fun γ hγ x₁ x₃ => by
    obtain ⟨p0, p2, p1, p3, p4, p5⟩ := vals x₁ x₃
    have hγp : γ ∈ positiveRoots cs := by rcases hγ with rfl | rfl; exacts [r3 ▸ hpos 3, r4 ▸ hpos 4]
    constructor
    · intro h
      have h1 : E1.formP M γ (ptL ν x₁ x₃) = 0 := h.1
      have h2 : x₁ = x₃ := by
        rcases hγ with rfl | rfl
        · rw [p3, div_eq_zero_iff] at h1; linarith [h1.resolve_right hp.ne']
        · rw [p4, div_eq_zero_iff] at h1; linarith [h1.resolve_right hp.ne']
      have h3 : E1.formP M a₂ (ptL ν x₁ x₃) ≤ 0 := by
        rcases hγ with rfl | rfl
        · exact wall_le (a := ν.symm 0) (hc 0) (hc 1) (by rw [hC]; change ev (-1) < 0; rw [map_neg, e1]; norm_num) hγp one_pos one_pos (by rw [one_smul, one_smul]) h
        · exact wall_le (a := ν.symm 2) (hc 2) (hc 1) (by rw [hC]; change ev (-1) < 0; rw [map_neg, e1]; norm_num) hγp one_pos one_pos (by rw [one_smul, one_smul, add_comm]) h
      rw [p1, neg_nonpos] at h3
      have := nonneg_of_mul_nonneg_left (by rwa [← div_eq_mul_inv] : 0 ≤ (x₁ + x₃) * (√2)⁻¹) (inv_pos.2 hp)
      exact ⟨h2, by linarith⟩
    · rintro ⟨rfl, h0⟩
      refine ((G4.unitProof_G4 B W M cs χ true γ hγp).2.1 _).2 ⟨{vec ν (pA3 5)}, gam_mk (Glue.toF16 χ) (by rw [Finset.singleton_subset_iff]; exact (lb_iff hC lA3 _).2 ⟨_, Or.inl ⟨5, rfl⟩, rfl⟩) (fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab),
        ⟨hγp.1, fun b hb => ?_⟩, fun _ => √2 * x₁, fun _ _ => mul_nonneg hp.le h0, ?_⟩
      · rw [Finset.mem_singleton.1 hb, lam5]
        obtain ⟨-, -, -, q3, q4, -⟩ := vals (1 / √2) (1 / √2)
        rcases hγ with rfl | rfl
        · rw [q3, sub_self, zero_div]
        · rw [q4, sub_self, zero_div]
      · rw [Finset.sum_singleton, lam5, ptsm]
        have : √2 * x₁ * (1 / √2) = x₁ := by field_simp
        rw [this]
  have hzero : ∀ γ ∈ ({a₂, a₁ + a₂ + a₃} : Set (B →₀ ℝ)), ∀ x₁ x₃, 0 ≤ x₁ → 0 ≤ x₃ → E1.formP M γ (ptL ν x₁ x₃) = 0 → x₁ = 0 ∧ x₃ = 0 := fun γ hγ x₁ x₃ h1 h3 h => by
    obtain ⟨-, -, p1, -, -, p5⟩ := vals x₁ x₃
    have : x₁ + x₃ = 0 := by
      rcases hγ with rfl | hγ
      · rw [p1, neg_eq_zero, div_eq_zero_iff] at h; exact h.resolve_right hp.ne'
      · rw [Set.mem_singleton_iff.1 hγ, p5, div_eq_zero_iff] at h; exact h.resolve_right hp.ne'
    constructor <;> linarith
  refine ⟨⟨by rw [hω2, v3, e1, evt]; module, fun v => ?_, ?_, fun q hq => ?_, ⟨g₀, hg₀⟩, fun g => ⟨?_, ?_⟩⟩, ⟨fun g hg => ?_, ?_, ?_, ell3 hC hJA, ?_, fun x₁ x₃ => ?_, ?_, hN, nq_pos cs hC lA3 cA, vals⟩, hwall _ (Or.inl rfl), hwall _ (Or.inr rfl), hzero, fun x₁ x₃ h1 h3 => ?_⟩
  · rw [e, fix_J hC hJA]
    constructor
    · intro h; exact ⟨_, line_om cs h⟩
    · rintro ⟨t, rfl⟩ k hk; rw [fsmulr, omq cs, ite_eq_right (Ne.symm hk), mul_zero]
  · have h1 : {q | ∃ g, σ cs g ω = q} = Set.range fun i => (1 / 2 : ℝ) • vec ν (orA3 i) := by
      ext q
      rw [Set.mem_ofPred_eq, orb']
      constructor
      · rintro ⟨i, h⟩; exact ⟨i, by change (1 / 2 : ℝ) • vec ν (orA3 i) = q; rw [← h, smul_smul]; norm_num⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, by rw [smul_smul]; norm_num⟩
    rw [h1, ← Set.image_univ, Set.ncard_image_of_injective _ fun i j h => ?_, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (by decide +kernel : Function.Injective orA3) (vec_inj (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h))
  · obtain ⟨g, rfl⟩ := hq
    constructor
    · rintro ⟨h0, h2⟩
      exact t2 g fun k hk => by fin_cases k; exacts [h0, absurd rfl hk, h2]
    · rintro (h | h) <;> rw [h]
      · exact ⟨by rw [omq cs]; rfl, by rw [omq cs]; rfl⟩
      · exact ⟨by rw [fneg, omq cs]; simp, by rw [fneg, omq cs]; simp⟩
  · rw [e]; exact t1 g 0 (by decide)
  · rw [e]; exact t1 g 2 (by decide)
  · rw [e]; exact (tot_star irr hC hJA lA3 cA cA' hcc (fun k hk t => om_ne cs hk t) g hg).2.2.1
  · have := stab3 (cs := cs) hC hJA lA3 cA cA' (neg_ne_zero.2 one_ne_zero); rwa [neg_one_smul] at this
  · have := stab3 (cs := cs) hC hJA lA3 cA cA' one_ne_zero; rwa [one_smul] at this
  · ext y; rw [e]; exact planeL hC hJA y
  · rw [f_ptL, HXE1Aux.fsymm, (hpr _ _).1, HXE1Aux.fsymm, (hpr _ _).2.2]; field_simp
  · ext γ
    constructor
    · rintro ⟨h, h2⟩
      obtain ⟨i, rfl⟩ := (pos_iff hC lA3 γ).1 h
      rw [fneg, neg_eq_zero, w_at cs, vec_at, ev_zero] at h2
      fin_cases i
      · exact Or.inl r0
      · exact absurd h2 (by decide +kernel)
      · exact Or.inr r2
      · exact absurd h2 (by decide +kernel)
      · exact absurd h2 (by decide +kernel)
      · exact absurd h2 (by decide +kernel)
    · rintro (rfl | h)
      · exact ⟨r0 ▸ hpos 0, by rw [fneg, omq cs]; simp⟩
      · rw [Set.mem_singleton_iff.1 h]; exact ⟨r2 ▸ hpos 2, by rw [fneg, omq cs]; simp⟩
  · rw [hN]
    constructor
    · intro h
      by_contra h'; push_neg at h'
      exact h (a₁ + a₂) (Or.inr (Or.inl rfl)) ((hwall _ (Or.inl rfl) x₁ x₃).2 ⟨le_antisymm h'.1 h'.2, h1⟩)
    · rintro h γ (rfl | rfl | rfl | hγ) hw
      · obtain ⟨h4, h5⟩ := hzero _ (Or.inl rfl) x₁ x₃ h1 h3 hw.1; rcases h with h | h <;> linarith
      · have := ((hwall _ (Or.inl rfl) x₁ x₃).1 hw).1; rcases h with h | h <;> linarith
      · have := ((hwall _ (Or.inr rfl) x₁ x₃).1 hw).1; rcases h with h | h <;> linarith
      · obtain ⟨h4, h5⟩ := hzero _ (Or.inr hγ) x₁ x₃ h1 h3 hw.1; rcases h with h | h <;> linarith

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- Sums over the part of the faces with a given value of `dd`. -/
def fsm {n L m : ℕ} (c₀ : Fin n) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (nw : Finset (Fin m)) (dd : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ nw ∩ Finset.univ.filter fun i => dd i = k, 2 ^ (sp c₀ lab fs i).card

theorem ss_sub {B : Type} [Fintype B] {n L m : ℕ} {ν : B ≃ Fin n} {lab : Fin L → Fin n → Z2} {fs : Fin m → Finset (Fin L)} {i j : Fin m} (h : fs j ⊆ fs i) : SS ν lab fs j ⊆ SS ν lab fs i := Finset.image_subset_image h

section FV
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP

theorem fvec_star (Q : CoxFactor) {n : ℕ} {ν : Q.B ≃ Fin n} {C : Fin n → Fin n → Z2} {c₀ : Fin n} {N L m : ℕ} {P : Fin N → Fin n → Z2} {lab : Fin L → Fin n → Z2} {cmp : Fin L → Fin L → Bool} {fl : Fin L → Fin L}
    {fs : Fin m → Finset (Fin L)} (hC : IsCart Q.M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hP : IsList C P) (h1 : Ctr c₀ P) (h0 : Ctr0 c₀ P) (hT : Tab C c₀ P lab cmp fl fs)
    (hc : ∀ k, Q.chi.colour (ν.symm k) = decide (k ≠ c₀)) (g₀ : Q.G) (hg₀ : σ Q.cs g₀ (TWM.fundW Q.M (ν.symm c₀)) = -TWM.fundW Q.M (ν.symm c₀))
    (dd : Fin m → ℕ) (hdd : ∀ i, 2 ^ dd i = (Finset.univ.filter fun j => fs j ⊆ fs i).card) (top : ℕ) (htop : ∀ i, dd i ≤ top) (i₁ : Fin m) (hi₁ : dd i₁ = top) :
    let K := Kfw Q.cs Q.chi F16.Refl.SR (sA Q.cs ν (Finset.univ.erase c₀))
    (∀ k, (K.filter fun A => A.card = k).card = fsm c₀ lab fs Finset.univ dd k + fsm c₀ lab fs (Finset.univ.filter fun i => nwT c₀ P lab fs i) dd k) ∧ SG2.rJ Q F16.Refl.SR (sA Q.cs ν (Finset.univ.erase c₀)) = top := by
  intro K
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hc' : IsCol χ' ν fun k => decide (k ≠ c₀) := hc
  set w := sA Q.cs ν (Finset.univ.erase c₀)
  obtain ⟨-, -, -, hall, -, hgen⟩ := tot_star Q.irr hC hJ hP h1 h0 hc' (fun k hk t => om_ne Q.cs hk t) g₀ hg₀
  have np := newf_card (cs := Q.cs) hC hJ hP h1 h0 hT hc' one_ne_zero Finset.univ fun i => ⟨fun _ => Finset.mem_univ _, fun _ => by rw [one_smul]; exact new_pos hC hP h1 χ' _⟩
  have nn' := newf_card (cs := Q.cs) hC hJ hP h1 h0 hT hc' (neg_ne_zero.2 one_ne_zero) (Finset.univ.filter fun i => nwT c₀ P lab fs i) fun i => by
    rw [neg_one_smul, new_neg hC hP h1 hc', Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  obtain ⟨Θ, hΘ, hΘo⟩ := unitProof_BRIDGE Q.B Q.G Q.M Q.cs Q.irr Q.chi w
  have hfin : (KeptF Q.chi true w).Finite := Set.Finite.of_finite_image (hΘ.image_eq ▸ Finset.finite_toSet _) hΘ.injOn
  let Lf : Finset (Finset (CPFVtx Q.B)) := hfin.toFinset
  have hLf : ∀ X, X ∈ Lf ↔ X ∈ KeptF Q.chi true w := fun X => hfin.mem_toFinset
  have hΘL : Set.BijOn Θ (Lf : Set (Finset (CPFVtx Q.B))) (K : Set (Finset (AtomOf (CPFVtx Q.B)))) := by rw [show (Lf : Set (Finset (CPFVtx Q.B))) = KeptF Q.chi true w from hfin.coe_toFinset]; exact hΘ
  have hΘo' : ∀ X ∈ Lf, ∀ Y ∈ Lf, (X ⊆ Y ↔ Θ X ⊆ Θ Y) := fun X hX Y hY => hΘo X ((hLf X).1 hX) Y ((hLf Y).1 hY)
  have hSi : Function.Injective (SS ν lab fs) := fun i j h => hT.2.2.2.2.2.2.2 (by ext a; rw [← mem_SS (ν := ν) hT, ← mem_SS (ν := ν) hT, h])
  have hsub : ∀ i j, SS ν lab fs j ⊆ SS ν lab fs i ↔ fs j ⊆ fs i := fun i j =>
    ⟨fun h a ha => (mem_SS (ν := ν) hT i a).1 (h ((mem_SS hT j a).2 ha)), ss_sub⟩
  have hcard : ∀ X ∈ Lf, ∀ i, rts X = SS ν lab fs i → (Θ X).card = dd i := fun X hX i hi => by
    obtain ⟨S, g, hS, rfl, hst⟩ := hall X ((hLf X).1 hX)
    have hS' : S = SS ν lab fs i := Finset.coe_injective ((rts_pf χ' S g).symm.trans hi)
    have h2 := atcard hΘL hΘo' (kfw_down Q F16.Refl.SR _) hX
    refine Nat.pow_right_injective le_rfl (h2.trans (Eq.trans ?_ (hdd i).symm))
    symm
    refine Finset.card_bij (fun j _ => PFace Q.chi true (SS ν lab fs j) g) (fun j hj => ?_) (fun j _ j' _ h => ?_) fun Y hY => ?_
    · have hj := (Finset.mem_filter.1 hj).2
      have hsj : SS ν lab fs j ⊆ S := by rw [hS']; exact (hsub i j).2 hj
      have hFj := (free_tab hC hP hT hc' _).2 ⟨j, rfl⟩
      refine Finset.mem_filter.2 ⟨(hLf _).2 ⟨_, hFj.1, g, rfl, (kept_st χ' hFj.1 g w).2 ⟨hFj.2.1, fun b hb => hst.2.1 b (hsj hb), fun j' hj' h => absurd h (hFj.2.2 j' hj')⟩⟩, fun z hz => ?_⟩
      obtain ⟨b, hb, rfl⟩ := (mem_pf χ' _ _ _).1 hz
      exact (mem_pf χ' _ _ _).2 ⟨b, hsj hb, rfl⟩
    · have := congrArg rts h
      rw [show rts (PFace Q.chi true (SS ν lab fs j) g) = _ from rts_pf χ' _ g, show rts (PFace Q.chi true (SS ν lab fs j') g) = _ from rts_pf χ' _ g] at this
      exact hSi (Finset.coe_injective this)
    · obtain ⟨hY1, hY2⟩ := Finset.mem_filter.1 hY
      obtain ⟨S', g', hF', rfl, -⟩ := hall Y ((hLf Y).1 hY1)
      obtain ⟨j, rfl⟩ := (free_tab hC hP hT hc' S').1 hF'
      have h5 : ∀ b ∈ SS ν lab fs j, b ∈ S ∧ σ Q.cs g (E1.lamP (Glue.toF16 χ') true b) = σ Q.cs g' (E1.lamP (Glue.toF16 χ') true b) := fun b hb => by
        obtain ⟨b', hb', h6⟩ := (mem_pf χ' _ _ _).1 (hY2 ((mem_pf χ' _ _ _).2 ⟨b, hb, rfl⟩))
        have h7 : b' = b := congrArg CPFVtx.root h6
        have h8 := congrArg CPFVtx.pt h6
        rw [h7] at hb' h8; exact ⟨hb', h8⟩
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsub i j).1 fun b hb => hS' ▸ (h5 b hb).1⟩, ?_⟩
      exact (pf_eq χ').2 ⟨rfl, fun b hb => (h5 b hb).2.symm⟩
  have key : ∀ k, (K.filter fun A => A.card = k).card = fsm c₀ lab fs Finset.univ dd k + fsm c₀ lab fs (Finset.univ.filter fun i => nwT c₀ P lab fs i) dd k := fun k => by
    let R : Set (Q.B →₀ ℝ) → Prop := fun s => ∃ i, s = (SS ν lab fs i : Set (Q.B →₀ ℝ)) ∧ dd i = k
    have hR : ∀ i, R (SS ν lab fs i) ↔ i ∈ Finset.univ.filter fun i => dd i = k := fun i => by
      rw [Finset.mem_filter]
      exact ⟨fun ⟨j, h, h2⟩ => ⟨Finset.mem_univ _, by rw [hSi (Finset.coe_injective h)]; exact h2⟩, fun h => ⟨i, rfl, h.2⟩⟩
    have a1 := np.2.2 R _ hR; have a2 := nn'.2.2 R _ hR
    rw [one_smul] at a1; rw [neg_one_smul] at a2
    unfold fsm
    rw [← a1, ← a2, ← hgen R, ← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun X _ => Θ X) (fun X hX => ?_) (fun X Y hX hY h => ?_) fun A hA => ?_
    · obtain ⟨h2, i, hi, h3⟩ := hX
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hΘ.mapsTo h2, (hcard X ((hLf X).2 h2) i hi).trans h3⟩)
    · exact hΘ.injOn hX.1 hY.1 h
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
      obtain ⟨X, hX, rfl⟩ := hΘ.surjOn (Finset.mem_coe.2 h2)
      obtain ⟨S, g, hS, hXe, -⟩ := hall X hX
      obtain ⟨i, rfl⟩ := (free_tab hC hP hT hc' S).1 hS
      have h4 : rts X = SS ν lab fs i := by rw [hXe]; exact rts_pf χ' _ g
      exact ⟨X, ⟨hX, i, h4, (hcard X ((hLf X).2 hX) i h4).symm.trans h3⟩, rfl⟩
  refine ⟨key, ?_⟩
  have hsup : K.sup Finset.card = top := by
    refine le_antisymm (Finset.sup_le fun A hA => ?_) ?_
    · obtain ⟨X, hX, rfl⟩ := hΘ.surjOn (Finset.mem_coe.2 hA)
      obtain ⟨S, g, hS, hXe, -⟩ := hall X hX
      obtain ⟨i, rfl⟩ := (free_tab hC hP hT hc' S).1 hS
      rw [hcard X ((hLf X).2 hX) i (by rw [hXe]; exact rts_pf χ' _ g)]; exact htop i
    · have h2 := key top
      have h3 : 0 < fsm c₀ lab fs Finset.univ dd top := by
        unfold fsm
        exact Finset.sum_pos (fun i _ => Nat.pow_pos (by norm_num)) ⟨i₁, Finset.mem_inter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩⟩
      obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter fun A => A.card = top).card)
      obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
      have := Finset.le_sup (f := Finset.card) hA1; rwa [hA2] at this
  have h1 := (unitProof_CORR Q F16.Refl.SR w).2.2.2.2.1
  unfold dim at h1
  have h2 : (((Kfw Q.cs Q.chi F16.Refl.SR w).sup Finset.card : ℕ) : ℤ) = top := by exact_mod_cast hsup
  omega

end FV

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The list `F` of facets with the list `T` of faces: a face that is new and in the facet `F i` is in no earlier facet if and only if it contains `T i`; by the table. -/
def LOK {n L m r : ℕ} (c₀ : Fin n) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (nw : Finset (Fin m)) (F T : Fin r → Fin m × Finset (Fin n)) : Prop :=
  (∀ i, c₀ ∉ (F i).2 ∧ c₀ ∉ (T i).2) ∧ ∀ i, ∀ k ∈ nw, ∀ A : Finset (Fin n), c₀ ∉ A → (fs k ⊆ fs (F i).1 ∧ A ∩ sp c₀ lab fs k = (F i).2 ∩ sp c₀ lab fs k) →
    ((∀ j, j < i → ¬(fs k ⊆ fs (F j).1 ∧ A ∩ sp c₀ lab fs k = (F j).2 ∩ sp c₀ lab fs k)) ↔ (fs (T i).1 ⊆ fs k ∧ (T i).2 ∩ sp c₀ lab fs (T i).1 = A ∩ sp c₀ lab fs (T i).1))
instance {n L m r : ℕ} (c₀ : Fin n) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (nw : Finset (Fin m)) (F T : Fin r → Fin m × Finset (Fin n)) : Decidable (LOK c₀ lab fs nw F T) := by unfold LOK; infer_instance

theorem list_ok {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
    {C : Fin n → Fin n → Z2} {c₀ : Fin n} {N L m : ℕ} {P : Fin N → Fin n → Z2} {lab : Fin L → Fin n → Z2} {cmp : Fin L → Fin L → Bool} {fl : Fin L → Fin L} {fs : Fin m → Finset (Fin L)}
    (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hT : Tab C c₀ P lab cmp fl fs) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) {nw : Finset (Fin m)} {Nf : Set (Finset (F16.CPFVtx B))}
    (hN : ∀ X, X ∈ Nf ↔ ∃ i ∈ nw, ∃ A : Finset (Fin n), c₀ ∉ A ∧ X = PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A)) {r : ℕ} {F T : Fin r → Fin m × Finset (Fin n)} (h : LOK c₀ lab fs nw F T) :
    ∀ i, ∀ X ∈ Nf, X ⊆ PFace (Glue.toF16 χ) true (SS ν lab fs (F i).1) (sA cs ν (F i).2) →
      ((∀ j, j < i → ¬X ⊆ PFace (Glue.toF16 χ) true (SS ν lab fs (F j).1) (sA cs ν (F j).2)) ↔ PFace (Glue.toF16 χ) true (SS ν lab fs (T i).1) (sA cs ν (T i).2) ⊆ X) := fun i X hX hXF => by
  obtain ⟨k, hk, A, hA, rfl⟩ := (hN X).1 hX
  rw [pf_sub hC hJ hT hc hA (h.1 i).1] at hXF
  rw [pf_sub hC hJ hT hc (h.1 i).2 hA, ← h.2 i k hk A hA hXF]
  exact forall₂_congr fun j _ => not_congr (pf_sub hC hJ hT hc hA (h.1 j).1 _ _)

/-- The example with two blocks in type `A₃`: the free faces, the new faces of both blocks, and the list with the faces `τ`. -/
def UNIT_A3F : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 3),
    (∀ k l, M (ν.symm k) (ν.symm l) = mA3 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true] k) →
      let a₁ : B →₀ ℝ := simpleRoot (ν.symm 0); let a₂ : B →₀ ℝ := simpleRoot (ν.symm 1); let a₃ : B →₀ ℝ := simpleRoot (ν.symm 2)
      let s₁ := cs.simple (ν.symm 0); let s₃ := cs.simple (ν.symm 2); let w := s₁ * s₃; let ω := TWM.fundW M (ν.symm 1)
      let o₁ : Finset (B →₀ ℝ) := {a₁, a₁ + a₂}; let o₃ : Finset (B →₀ ℝ) := {a₃, a₂ + a₃}; let o₀ : Finset (B →₀ ℝ) := {a₁ + a₂ + a₃}
      let Ω₁ : Finset (B →₀ ℝ) := {a₁, a₁ + a₂, a₁ + a₂ + a₃}; let Ω₂ : Finset (B →₀ ℝ) := {a₃, a₂ + a₃, a₁ + a₂ + a₃}
      let Fc := fun (S : Finset (B →₀ ℝ)) (g : W) => PFace (Glue.toF16 χ) true S g
      let Mo := R1.Mo χ true
      -- the free faces, the midpoints and the cells
      (χ.order = 4 ∧ (∀ b ∈ positiveRoots cs, E3A.Flab (Glue.toF16 χ) true b = σ cs (cs.simple (ν.symm 1)) b) ∧
        (∀ S, R0.IsFree χ true S ↔ S = ∅ ∨ S = o₀ ∨ S = o₁ ∨ S = o₃ ∨ S = Ω₁ ∨ S = Ω₂) ∧
        (∀ b ∈ o₁, Mo b = ptL ν (1 / √2) 0) ∧ (∀ b ∈ o₃, Mo b = ptL ν 0 (1 / √2)) ∧ (∀ b ∈ o₀, Mo b = ptL ν (1 / √2) (1 / √2)) ∧
        (∀ x₁ x₃, (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ptL ν x₁ x₃ = s • Mo a₁ + t • Mo (a₁ + a₂ + a₃)) ↔ x₃ ≤ x₁ ∧ 0 ≤ x₃) ∧
        (∀ x₁ x₃, (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ptL ν x₁ x₃ = s • Mo a₃ + t • Mo (a₁ + a₂ + a₃)) ↔ x₁ ≤ x₃ ∧ 0 ≤ x₁)) ∧
      -- the new faces of the two blocks
      ((∀ q, q = ω ∨ q = -ω → ∀ ζ ∈ R0B.Stab cs q, ∀ S, R0.IsFree χ true S → R0B.IsRealised χ true w ζ S) ∧
        (∀ S, R0.IsFree χ true S → R7.IsNew χ true ω S ∧ (R7.IsNew χ true (-ω) S ↔ S = o₁ ∨ S = o₃ ∨ S = Ω₁ ∨ S = Ω₂)) ∧
        (NewF χ true (-ω) w).ncard = 12 ∧ {X ∈ NewF χ true (-ω) w | rts X = o₁ ∨ rts X = o₃}.ncard = 4 ∧ {X ∈ NewF χ true (-ω) w | rts X = Ω₁ ∨ rts X = Ω₂}.ncard = 8 ∧
        (NewF χ true ω w).ncard = 17 ∧ (KeptF (Glue.toF16 χ) true w).ncard = 29) ∧
      -- the points in the coordinates of the midpoints
      ((2 * √2) • Mo a₁ - √2 • Mo (a₁ + a₂ + a₃) = ptL ν 1 (-1) ∧ (2 * √2) • Mo a₃ - √2 • Mo (a₁ + a₂ + a₃) = ptL ν (-1) 1 ∧
        σ cs s₁ (√2 • Mo a₃ + √2 • Mo (a₁ + a₂ + a₃)) = ptL ν (-1) 2 ∧ σ cs s₁ ((3 * √2) • Mo a₁ - √2 • Mo (a₁ + a₂ + a₃)) = ptL ν (-2) (-1) ∧
        -(√2 • Mo a₁) - √2 • Mo (a₁ + a₂ + a₃) = ptL ν (-2) (-1) ∧ √2 • Mo a₃ - (2 * √2) • Mo (a₁ + a₂ + a₃) = ptL ν (-2) (-1)) ∧
      -- the list of the block of `-ω₂`, and the start of the list of the block of `ω₂`
      (let F : Fin 8 → Finset (F16.CPFVtx B) := ![Fc Ω₁ 1, Fc Ω₂ 1, Fc Ω₂ s₁, Fc Ω₁ s₁, Fc Ω₁ s₃, Fc Ω₂ s₃, Fc Ω₁ w, Fc Ω₂ w]
        let T : Fin 8 → Finset (F16.CPFVtx B) := ![Fc o₁ 1, Fc o₃ 1, Fc Ω₂ s₁, Fc o₁ s₁, Fc Ω₁ s₃, Fc o₃ s₃, Fc Ω₁ w, Fc Ω₂ w]
        (∀ X, X ∈ {X ∈ NewF χ true (-ω) w | rts X = Ω₁ ∨ rts X = Ω₂} ↔ ∃ i, X = F i) ∧
        (∀ i, ∀ X ∈ NewF χ true (-ω) w, X ⊆ F i → ((∀ j, j < i → ¬X ⊆ F j) ↔ T i ⊆ X)) ∧ Fc o₃ s₁ = Fc o₃ 1 ∧ Fc o₀ s₁ ∈ NewF χ true ω w ∧ Fc o₀ s₁ ∉ NewF χ true (-ω) w) ∧
      (let F : Fin 2 → Finset (F16.CPFVtx B) := ![Fc Ω₁ 1, Fc Ω₂ 1]
        let T : Fin 2 → Finset (F16.CPFVtx B) := ![Fc ∅ 1, Fc o₃ 1]
        ∀ i, ∀ X ∈ NewF χ true ω w, X ⊆ F i → ((∀ j, j < i → ¬X ⊆ F j) ↔ T i ⊆ X))

theorem lA8 : LOK (1 : Fin 3) lbA3 sA3t {2, 3, 4, 5} ![(4, ∅), (5, ∅), (5, {0}), (4, {0}), (4, {2}), (5, {2}), (4, {0, 2}), (5, {0, 2})] ![(2, ∅), (3, ∅), (5, {0}), (2, {0}), (4, {2}), (3, {2}), (4, {0, 2}), (5, {0, 2})] := by decide +kernel
theorem lA2 : LOK (1 : Fin 3) lbA3 sA3t Finset.univ ![(4, ∅), (5, ∅)] ![(0, ∅), (3, ∅)] := by decide +kernel

theorem mo_vec {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n} {C : Fin n → Fin n → Z2} {c₀ : Fin n} (hC : IsCart M ν C)
    {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) (x : Fin n → Z2) (v : B →₀ ℝ)
    (h : ∀ k, 2 * E1.formP M (simpleRoot (ν.symm k)) v = ev (if k = c₀ then -(x k + fR C (fun k => decide (k ≠ c₀)) true x k) else x k + fR C (fun k => decide (k ≠ c₀)) true x k)) : R1.Mo χ true (vec ν x) = v :=
  nondeg' (ν := ν) cs fun k => by
    have h1 := h k
    unfold R1.Mo
    rw [fsmulr, show ∀ a b : B →₀ ℝ, a + b = a - -b by intro a b; abel, gsubr, fneg, flab_vec hC hc, lamP_s cs χ hc, lamP_s cs χ hc, vec_at, vec_at]
    by_cases hk : k = c₀
    · rw [ite_eq_left hk, map_neg, map_add] at h1
      rw [ite_eq_right (by simpa using hk), ite_eq_right (by simpa using hk)]; linarith
    · rw [ite_eq_right hk, map_add] at h1
      rw [ite_eq_left (by simpa using hk), ite_eq_left (by simpa using hk)]; linarith

theorem ptsm {B : Type} [Fintype B] {ν : B ≃ Fin 3} (t x y : ℝ) : t • ptL ν x y = ptL ν (t * x) (t * y) := by unfold ptL; rw [smul_add, smul_smul, smul_smul, mul_div_assoc, mul_div_assoc]
theorem ptad {B : Type} [Fintype B] {ν : B ≃ Fin 3} (x y x' y' : ℝ) : ptL ν x y + ptL ν x' y' = ptL ν (x + x') (y + y') := by unfold ptL; rw [add_div, add_div]; module
theorem ptng {B : Type} [Fintype B] {ν : B ≃ Fin 3} (x y : ℝ) : -ptL ν x y = ptL ν (-x) (-y) := by unfold ptL; rw [neg_div, neg_div]; module

theorem pts1 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 3} {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ 1 → l ≠ 1 → k ≠ l → C k l = 0) (x y : ℝ) :
    σ cs (cs.simple (ν.symm 0)) (ptL ν x y) = ptL ν (-x) y := by
  rw [← (s02 (cs := cs) hC hJ).2.1]; unfold ptL
  have hs := fun k (hk : k ≠ 1) => sa_simple (cs := cs) hC hJ (A := {0}) (by decide) hk
  rw [map_add, map_smul, map_smul, hs 0 (by decide), hs 2 (by decide), ite_eq_left (by decide), ite_eq_right (by decide), neg_div]; module

theorem ev01 : ev 0 = 0 ∧ ev 1 = 1 := ⟨map_zero ev, map_one ev⟩

/-- The map `F` on the positive roots is the reflection of the central node. -/
theorem flab_s {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 3} {C : Fin 3 → Fin 3 → Z2} (hC : IsCart M ν C)
    {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ 1)) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) : E3A.Flab (Glue.toF16 χ) true b = σ cs (cs.simple (ν.symm 1)) b := by
  rw [HXW4DAux.flab_move cs χ true b fun j _ h => ?_]
  · refine congrArg (fun g => σ cs g b) (rep_inj (ν := ν) cs fun k => ?_)
    rw [← vec_sr, prod_vec hC hc, rep_vec hC]
    refine congrArg _ (funext fun m => ?_)
    unfold pf rf; fin_cases m <;> rfl
  · have := hb.2 j; rw [h] at this
    have h1 : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
    rw [Finsupp.neg_apply, h1] at this; norm_num at this

set_option maxHeartbeats 3200000 in
theorem unitProof_A3F : UNIT_A3F := by
  intro B W _ M _ _ cs χ ν hm hc a₁ a₂ a₃ s₁ s₃ w ω o₁ o₃ o₀ Ω₁ Ω₂ Fc Mo
  have hC := cAA hm
  have hcc := col3 hc
  have hp := sq2p
  have irr := irr3 hm (by decide) (by decide)
  obtain ⟨e0, e1⟩ := ev01
  obtain ⟨z0, z1, z2, z3⟩ := s02 (cs := cs) hC hJA
  have hE : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e : w = sA cs ν (Finset.univ.erase 1) := by rw [hE, z3]
  obtain ⟨-, -, -, -, ⟨g₀, hg₀⟩, -⟩ := (unitProof_A3D B W M cs χ ν hm hc).1
  have r0 : vec ν (lbA3 0) = a₁ := by change vec ν ![1, 0, 0] = _; rw [v3, e0, e1]; module
  have r2 : vec ν (lbA3 2) = a₃ := by change vec ν ![0, 0, 1] = _; rw [v3, e0, e1]; module
  have r3 : vec ν (lbA3 3) = a₁ + a₂ := by change vec ν ![1, 1, 0] = _; rw [v3, e0, e1]; module
  have r4 : vec ν (lbA3 4) = a₂ + a₃ := by change vec ν ![0, 1, 1] = _; rw [v3, e0, e1]; module
  have r5 : vec ν (lbA3 5) = a₁ + a₂ + a₃ := by change vec ν ![1, 1, 1] = _; rw [v3, e1]; module
  have q0 : SS ν lbA3 sA3t 0 = ∅ := Finset.image_empty _
  have q1 : SS ν lbA3 sA3t 1 = o₀ := by change Finset.image _ {5} = _; rw [Finset.image_singleton, r5]
  have q2 : SS ν lbA3 sA3t 2 = o₁ := by change Finset.image _ {0, 3} = _; rw [Finset.image_insert, Finset.image_singleton, r0, r3]
  have q3 : SS ν lbA3 sA3t 3 = o₃ := by change Finset.image _ {2, 4} = _; rw [Finset.image_insert, Finset.image_singleton, r2, r4]
  have q4 : SS ν lbA3 sA3t 4 = Ω₁ := by change Finset.image _ {0, 3, 5} = _; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, r0, r3, r5]
  have q5 : SS ν lbA3 sA3t 5 = Ω₂ := by change Finset.image _ {2, 4, 5} = _; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, r2, r4, r5]
  have hfr := free_tab (cs := cs) hC lA3 tA3 hcc
  have hSi : ∀ {i j}, SS ν lbA3 sA3t i = SS ν lbA3 sA3t j → i = j := fun {i j} h => tA3.2.2.2.2.2.2.2 (by ext a; rw [← mem_SS (ν := ν) tA3, ← mem_SS (ν := ν) tA3, h])
  have hnew : ∀ i, R7.IsNew χ true (-ω) (SS ν lbA3 sA3t i) ↔ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := fun i => by
    rw [new_neg hC lA3 cA hcc]; exact (by decide +kernel : ∀ i, nwT (1 : Fin 3) pA3 lbA3 sA3t i ↔ i ∈ ({2, 3, 4, 5} : Finset (Fin 6))) i
  have np := newf_card (cs := cs) hC hJA lA3 cA cA' tA3 hcc one_ne_zero Finset.univ fun i => ⟨fun _ => Finset.mem_univ _, fun _ => by rw [one_smul]; exact new_pos hC lA3 cA χ _⟩
  have nn' := newf_card (cs := cs) hC hJA lA3 cA cA' tA3 hcc (neg_ne_zero.2 one_ne_zero) {2, 3, 4, 5} fun i => by rw [neg_one_smul]; exact hnew i
  rw [one_smul, ← e] at np; rw [neg_one_smul, ← e] at nn'
  have tot := (tot_star irr hC hJA lA3 cA cA' hcc (fun k hk t => om_ne cs hk t) g₀ hg₀).2.2.2.2.1
  rw [← e] at tot
  have hpr := pairA hm
  have m1 : ∀ x v, _ → R1.Mo χ true (vec ν x) = v := fun x v => mo_vec (cs := cs) hC hcc x v
  have hs1 : √2 * (1 / √2) = 1 := mul_one_div_cancel hp.ne'
  have hs2 : 1 / √2 / √2 = 1 / 2 := by rw [div_div, sq2]
  have n0 : R1.Mo χ true a₁ = ptL ν (1 / √2) 0 := by
    rw [← r0]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr (1 / √2) 0
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
    · refine (congrArg _ h1).trans ?_; rw [add_zero, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
  have n3 : R1.Mo χ true (a₁ + a₂) = ptL ν (1 / √2) 0 := by
    rw [← r3]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr (1 / √2) 0
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
    · refine (congrArg _ h1).trans ?_; rw [add_zero, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
  have n2 : R1.Mo χ true a₃ = ptL ν 0 (1 / √2) := by
    rw [← r2]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr 0 (1 / √2)
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
    · refine (congrArg _ h1).trans ?_; rw [zero_add, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
  have n4 : R1.Mo χ true (a₂ + a₃) = ptL ν 0 (1 / √2) := by
    rw [← r4]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr 0 (1 / √2)
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
    · refine (congrArg _ h1).trans ?_; rw [zero_add, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
  have n5 : R1.Mo χ true (a₁ + a₂ + a₃) = ptL ν (1 / √2) (1 / √2) := by
    rw [← r5]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr (1 / √2) (1 / √2)
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
    · refine (congrArg _ h1).trans ?_; rw [add_div, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-2 : Z2) = _)); rw [map_neg, evt]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
  have N0 : Mo a₁ = ptL ν (1 / √2) 0 := n0
  have N2 : Mo a₃ = ptL ν 0 (1 / √2) := n2
  have N5 : Mo (a₁ + a₂ + a₃) = ptL ν (1 / √2) (1 / √2) := n5
  have hreal : ∀ q, q = ω ∨ q = -ω → ∀ ζ ∈ R0B.Stab cs q, ∀ S, R0.IsFree χ true S → R0B.IsRealised χ true w ζ S := fun q hq ζ hζ S hS => by
    obtain ⟨t, ht, hqt⟩ : ∃ t : ℝ, t ≠ 0 ∧ q = t • ω := by
      rcases hq with rfl | rfl
      · exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      · exact ⟨-1, by norm_num, (neg_one_smul _ _).symm⟩
    rw [hqt] at hζ
    obtain ⟨A, hA, rfl⟩ := (stab_star hC hJA lA3 cA cA' ht ζ).1 hζ
    rw [e]; exact real_star hC hJA lA3 cA cA' hcc hA hS
  have hset : ∀ {α : Type} (a b : α) (s : Set α), s = {a, b} ↔ s = {a, b} := fun _ _ _ => Iff.rfl
  have hR1 : ∀ i, ((SS ν lbA3 sA3t i : Set (B →₀ ℝ)) = o₁ ∨ (SS ν lbA3 sA3t i : Set (B →₀ ℝ)) = o₃) ↔ i ∈ ({2, 3} : Finset (Fin 6)) := fun i => by
    rw [← q2, ← q3, Finset.coe_inj, Finset.coe_inj, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr ⟨hSi, fun h => by rw [h]⟩ ⟨hSi, fun h => by rw [h]⟩
  have hR2 : ∀ i, ((SS ν lbA3 sA3t i : Set (B →₀ ℝ)) = Ω₁ ∨ (SS ν lbA3 sA3t i : Set (B →₀ ℝ)) = Ω₂) ↔ i ∈ ({4, 5} : Finset (Fin 6)) := fun i => by
    rw [← q4, ← q5, Finset.coe_inj, Finset.coe_inj, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr ⟨hSi, fun h => by rw [h]⟩ ⟨hSi, fun h => by rw [h]⟩
  have c12 : (NewF χ true (-ω) w).ncard = 12 := nn'.2.1.trans (by decide +kernel)
  have c17 : (NewF χ true ω w).ncard = 17 := np.2.1.trans (by decide +kernel)
  have hfc : ∀ i A, PFace (Glue.toF16 χ) true (SS ν lbA3 sA3t i) (sA cs ν A) = Fc (SS ν lbA3 sA3t i) (sA cs ν A) := fun _ _ => rfl
  have cone : ∀ x₁ x₃ u v : ℝ, ptL ν x₁ x₃ = ptL ν u v ↔ x₁ = u ∧ x₃ = v := fun x₁ x₃ u v => ⟨ptL_inj, fun h => by rw [h.1, h.2]⟩
  refine ⟨⟨ord_of hC hcc (by norm_num) (by decide +kernel) (by decide +kernel), fun b hb => flab_s hC hcc hb, fun S => ?_, ?_, ?_, ?_, fun x₁ x₃ => ?_, fun x₁ x₃ => ?_⟩,
    ⟨hreal, fun S hS => ⟨new_pos hC lA3 cA χ S, ?_⟩, c12, ?_, ?_, c17, by rw [tot, c12, c17]⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hfr, ← q0, ← q1, ← q2, ← q3, ← q4, ← q5]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> tauto
    · rintro (h | h | h | h | h | h) <;> exact ⟨_, h⟩
  · intro b hb; rcases Finset.mem_insert.1 hb with rfl | h
    · exact n0
    · rw [Finset.mem_singleton.1 h]; exact n3
  · intro b hb; rcases Finset.mem_insert.1 hb with rfl | h
    · exact n2
    · rw [Finset.mem_singleton.1 h]; exact n4
  · intro b hb; rw [Finset.mem_singleton.1 hb]; exact n5
  · constructor
    · rintro ⟨s, t, hs, ht, h⟩
      rw [N0, N5, ptsm, ptsm, ptad, cone] at h
      have h1 : 0 ≤ s * (1 / √2) := by positivity
      have h2 : 0 ≤ t * (1 / √2) := by positivity
      constructor <;> linarith [h.1, h.2]
    · rintro ⟨h, h0⟩
      refine ⟨(x₁ - x₃) * √2, x₃ * √2, mul_nonneg (by linarith) hp.le, mul_nonneg h0 hp.le, ?_⟩
      rw [N0, N5, ptsm, ptsm, ptad, cone]; simp only [mul_assoc, hs1]; constructor <;> ring
  · constructor
    · rintro ⟨s, t, hs, ht, h⟩
      rw [N2, N5, ptsm, ptsm, ptad, cone] at h
      have h1 : 0 ≤ s * (1 / √2) := by positivity
      have h2 : 0 ≤ t * (1 / √2) := by positivity
      constructor <;> linarith [h.1, h.2]
    · rintro ⟨h, h0⟩
      refine ⟨(x₃ - x₁) * √2, x₁ * √2, mul_nonneg (by linarith) hp.le, mul_nonneg h0 hp.le, ?_⟩
      rw [N2, N5, ptsm, ptsm, ptad, cone]; simp only [mul_assoc, hs1]; constructor <;> ring
  · obtain ⟨i, rfl⟩ := (hfr S).1 hS
    rw [hnew, ← q2, ← q3, ← q4, ← q5]
    constructor
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
    · rintro (h | h | h | h) <;> rw [hSi h] <;> decide
  · exact (nn'.2.2 (fun s => s = o₁ ∨ s = o₃) _ hR1).trans (by decide +kernel)
  · exact (nn'.2.2 (fun s => s = Ω₁ ∨ s = Ω₂) _ hR2).trans (by decide +kernel)
  · change (2 * √2) • R1.Mo χ true a₁ - √2 • R1.Mo χ true (a₁ + a₂ + a₃) = _
    rw [n0, n5, ptsm, ptsm, sub_eq_add_neg, ptng, ptad, cone]; simp only [mul_assoc, hs1]; constructor <;> ring
  · change (2 * √2) • R1.Mo χ true a₃ - √2 • R1.Mo χ true (a₁ + a₂ + a₃) = _
    rw [n2, n5, ptsm, ptsm, sub_eq_add_neg, ptng, ptad, cone]; simp only [mul_assoc, hs1]; constructor <;> ring
  · change σ cs s₁ (√2 • R1.Mo χ true a₃ + √2 • R1.Mo χ true (a₁ + a₂ + a₃)) = _
    rw [n2, n5, ptsm, ptsm, ptad, pts1 hC hJA, cone, hs1]; constructor <;> ring
  · change σ cs s₁ ((3 * √2) • R1.Mo χ true a₁ - √2 • R1.Mo χ true (a₁ + a₂ + a₃)) = _
    rw [n0, n5, ptsm, ptsm, sub_eq_add_neg, ptng, ptad, pts1 hC hJA, cone]; simp only [mul_assoc, hs1]; constructor <;> ring
  · change -(√2 • R1.Mo χ true a₁) - √2 • R1.Mo χ true (a₁ + a₂ + a₃) = _
    rw [n0, n5, ptsm, ptsm, sub_eq_add_neg, ptng, ptng, ptad, cone, hs1]; constructor <;> ring
  · change √2 • R1.Mo χ true a₃ - (2 * √2) • R1.Mo χ true (a₁ + a₂ + a₃) = _
    rw [n2, n5, ptsm, ptsm, sub_eq_add_neg, ptng, ptad, cone]; simp only [mul_assoc, hs1]; constructor <;> ring
  · have key := list_ok (cs := cs) hC hJA tA3 hcc nn'.1 lA8
    have hF : ∀ i, (![Fc Ω₁ 1, Fc Ω₂ 1, Fc Ω₂ s₁, Fc Ω₁ s₁, Fc Ω₁ s₃, Fc Ω₂ s₃, Fc Ω₁ w, Fc Ω₂ w] : Fin 8 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbA3 sA3t ((![(4, ∅), (5, ∅), (5, {0}), (4, {0}), (4, {2}), (5, {2}), (4, {0, 2}), (5, {0, 2})] : Fin 8 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(4, ∅), (5, ∅), (5, {0}), (4, {0}), (4, {2}), (5, {2}), (4, {0, 2}), (5, {0, 2})] : Fin 8 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q4, ← q5, ← z0, show s₁ = _ from z1.symm, show s₃ = _ from z2.symm, show w = _ from z3.symm]; fin_cases i <;> rfl
    have hT : ∀ i, (![Fc o₁ 1, Fc o₃ 1, Fc Ω₂ s₁, Fc o₁ s₁, Fc Ω₁ s₃, Fc o₃ s₃, Fc Ω₁ w, Fc Ω₂ w] : Fin 8 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbA3 sA3t ((![(2, ∅), (3, ∅), (5, {0}), (2, {0}), (4, {2}), (3, {2}), (4, {0, 2}), (5, {0, 2})] : Fin 8 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(2, ∅), (3, ∅), (5, {0}), (2, {0}), (4, {2}), (3, {2}), (4, {0, 2}), (5, {0, 2})] : Fin 8 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q2, ← q3, ← q4, ← q5, ← z0, show s₁ = _ from z1.symm, show s₃ = _ from z2.symm, show w = _ from z3.symm]; fin_cases i <;> rfl
    refine ⟨fun X => ?_, fun i X hX hXF => ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨hX, h⟩
        obtain ⟨i, hi, A, hA, rfl⟩ := (nn'.1 X).1 hX
        rw [rts_pf, hR2] at h
        have hh : ∀ i ∈ ({4, 5} : Finset (Fin 6)), ∀ A : Finset (Fin 3), 1 ∉ A → ∃ j, (![(4, ∅), (5, ∅), (5, {0}), (4, {0}), (4, {2}), (5, {2}), (4, {0, 2}), (5, {0, 2})] : Fin 8 → Fin 6 × Finset (Fin 3)) j = (i, A) := by decide
        obtain ⟨j, hj⟩ := hh i h A hA
        exact ⟨j, by rw [hF, hj]⟩
      · rintro ⟨i, rfl⟩
        have hh : ∀ i, ((![(4, ∅), (5, ∅), (5, {0}), (4, {0}), (4, {2}), (5, {2}), (4, {0, 2}), (5, {0, 2})] : Fin 8 → Fin 6 × Finset (Fin 3)) i).1 ∈ ({4, 5} : Finset (Fin 6)) := by decide
        have hh2 : ∀ i ∈ ({4, 5} : Finset (Fin 6)), i ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by decide
        rw [hF]
        exact ⟨(nn'.1 _).2 ⟨_, hh2 _ (hh i), _, (lA8.1 i).1, rfl⟩, by rw [rts_pf]; exact (hR2 _).2 (hh i)⟩
    · rw [hF] at hXF
      rw [hT, ← key i X hX hXF]
      exact forall₂_congr fun j _ => not_congr (by rw [hF])
    · change PFace (Glue.toF16 χ) true o₃ s₁ = PFace (Glue.toF16 χ) true o₃ 1
      rw [← q3, show s₁ = _ from z1.symm, ← z0, pface_star hC hJA tA3 hcc (by decide) (by decide)]; exact ⟨rfl, by decide +kernel⟩
    · exact (np.1 _).2 ⟨1, Finset.mem_univ _, {0}, by decide, by rw [q1, z1]⟩
    · intro h
      obtain ⟨i, hi, A, hA, h2⟩ := (nn'.1 _).1 h
      have h3 := congrArg rts h2
      rw [show rts (Fc o₀ s₁) = _ from rts_pf χ o₀ s₁, rts_pf, ← q1, Finset.coe_inj] at h3
      rw [← hSi h3] at hi; exact absurd hi (by decide)
  · have key := list_ok (cs := cs) hC hJA tA3 hcc np.1 lA2
    have hF : ∀ i, (![Fc Ω₁ 1, Fc Ω₂ 1] : Fin 2 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbA3 sA3t ((![(4, ∅), (5, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(4, ∅), (5, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q4, ← q5, ← z0]; fin_cases i <;> rfl
    have hT : ∀ i, (![Fc ∅ 1, Fc o₃ 1] : Fin 2 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbA3 sA3t ((![(0, ∅), (3, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(0, ∅), (3, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q0, ← q3, ← z0]; fin_cases i <;> rfl
    intro F T i X hX hXF
    rw [show F i = _ from hF i] at hXF
    rw [show T i = _ from hT i, ← key i X hX hXF]
    exact forall₂_congr fun j _ => not_congr (by rw [show F j = _ from hF j])

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The example with two blocks in type `B₃`: the data, the walls and the piece of the block of `-ω₂` (nodes `0`, `1`, `2` for `1`, `2`, `3`). -/
def UNIT_B3D : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 3),
    (∀ k l, M (ν.symm k) (ν.symm l) = mB3 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true] k) →
      let a₁ : B →₀ ℝ := simpleRoot (ν.symm 0); let a₂ : B →₀ ℝ := simpleRoot (ν.symm 1); let a₃ : B →₀ ℝ := simpleRoot (ν.symm 2)
      let s₁ := cs.simple (ν.symm 0); let s₃ := cs.simple (ν.symm 2); let w := s₁ * s₃; let ω := TWM.fundW M (ν.symm 1)
      -- the orbit of `p = ω₂` and the two blocks
      (ω = a₁ + (2 : ℝ) • a₂ + √2 • a₃ ∧ ω ∈ positiveRoots cs ∧ (∀ v, σ cs w v = v ↔ ∃ t : ℝ, v = t • ω) ∧
        (∀ q, (∃ g, σ cs g ω = q) → ((E1.formP M a₁ q = 0 ∧ E1.formP M a₃ q = 0) ↔ q = ω ∨ q = -ω)) ∧ (∃ z, (∀ v, σ cs z v = -v) ∧ R0B.conj w z = w) ∧
        ∀ g, σ cs (R0B.conj w g) (TWM.fundW M (ν.symm 0)) ≠ TWM.fundW M (ν.symm 0) ∧ σ cs (R0B.conj w g) (TWM.fundW M (ν.symm 2)) ≠ TWM.fundW M (ν.symm 2)) ∧
      -- the data of the block of `-ω₂`
      (R0B.Stab cs (-ω) = {1, s₁, s₃, w} ∧ R0B.Stab cs ω = {1, s₁, s₃, w} ∧ R0B.IsElliptic cs (-ω) w ∧
        R0B.Lfix cs w = {y | ∃ x₁ x₃, y = ptL ν x₁ x₃} ∧ (∀ x₁ x₃, E1.formP M (ptL ν x₁ x₃) (ptL ν x₁ x₃) = x₁ * x₁ + x₃ * x₃) ∧
        {γ | γ ∈ positiveRoots cs ∧ E1.formP M γ (-ω) = 0} = {a₁, a₃} ∧ R0.NQ cs (-ω) = {γ | γ ∈ positiveRoots cs ∧ 0 < E1.formP M γ ω} ∧ (R0.NQ cs (-ω)).ncard = 7 ∧ R0.NQ cs ω = ∅ ∧
        ∀ x₁ x₃, E1.formP M a₁ (ptL ν x₁ x₃) = √2 * x₁ ∧ E1.formP M a₃ (ptL ν x₁ x₃) = √2 * x₃ ∧ E1.formP M ω (ptL ν x₁ x₃) = 0) ∧
      -- the walls and the piece
      (∀ x₁ x₃, 0 ≤ x₁ → 0 ≤ x₃ → (ptL ν x₁ x₃ ∈ G2.Wall χ true ω ↔ x₁ / √2 ≤ x₃) ∧ ((∀ γ ∈ R0.NQ cs (-ω), ptL ν x₁ x₃ ∉ G2.Wall χ true γ) ↔ x₃ < x₁ / √2) ∧ (x₃ < x₁ / √2 → x₁ ≠ 0))

theorem unitProof_B3D : UNIT_B3D := by
  intro B W _ M _ _ cs χ ν hm hc a₁ a₂ a₃ s₁ s₃ w ω
  have hC := cBB hm
  have hcc := col3 hc
  have hp := sq2p
  have e : w = sA cs ν (Finset.univ.erase 1) := by rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, (s02 (cs := cs) hC hJB).2.2.2]
  have irr := irr3 hm (by decide) (by decide)
  obtain ⟨e0, e1⟩ := ev01
  have er : ev r2 = √2 := by rw [ev_val]; unfold r2; simp
  have hω : ω = vec ν ![1, 2, r2] := nondeg' (ν := ν) cs fun k => by
    rw [omq cs, f_sv hC]
    fin_cases k
    · rw [show (∑ l, ct (mB3 ⟨0, by decide⟩ l) * (![1, 2, r2] : Fin 3 → Z2) l) = 0 by decide, e0]; simp
    · rw [show (∑ l, ct (mB3 ⟨1, by decide⟩ l) * (![1, 2, r2] : Fin 3 → Z2) l) = 1 by decide, e1]; simp
    · rw [show (∑ l, ct (mB3 ⟨2, by decide⟩ l) * (![1, 2, r2] : Fin 3 → Z2) l) = 0 by decide, e0]; simp
  have hpos : ∀ i, vec ν (pB3 i) ∈ positiveRoots cs := fun i => (pos_iff hC lB3 _).2 ⟨i, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, σ cs z v = -v := by
    refine ⟨cs.wordProd ([0, 1, 2, 0, 1, 2, 0, 1, 2].map ν.symm), fun v => ?_⟩
    have h1 : ∀ k, σ cs (cs.wordProd ([0, 1, 2, 0, 1, 2, 0, 1, 2].map ν.symm)) (simpleRoot (ν.symm k)) = -simpleRoot (ν.symm k) := fun k => by
      rw [← vec_sr, word_vec hC, ← vec_neg]; exact congrArg _ ((by decide +kernel : ∀ k : Fin 3, rfw (fun k l => ct (mB3 k l)) [0, 1, 2, 0, 1, 2, 0, 1, 2] (sr k) = -sr k) k)
    have h2 : σ cs (cs.wordProd ([0, 1, 2, 0, 1, 2, 0, 1, 2].map ν.symm)) = -LinearMap.id := by
      refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
      have := h1 (ν b); rw [ν.symm_apply_apply] at this; exact this
    rw [h2]; rfl
  obtain ⟨t1, t2, t3, -⟩ := tot_star irr hC hJB lB3 cBt cBt' hcc (fun k hk t => om_ne cs hk t) z (hz _)
  have hpr := pairB hm
  have r0 : vec ν (pB3 0) = a₁ := by change vec ν ![1, 0, 0] = _; rw [v3, e0, e1]; module
  have r2' : vec ν (pB3 2) = a₃ := by change vec ν ![0, 0, 1] = _; rw [v3, e0, e1]; module
  have hωL : ∀ x₁ x₃, E1.formP M ω (ptL ν x₁ x₃) = 0 := fun x₁ x₃ => by
    rw [f_ptL, HXE1Aux.fsymm, omq cs, HXE1Aux.fsymm, omq cs]; simp
  have hωp : ω ∈ positiveRoots cs := by rw [hω]; exact hpos 8
  -- `λ_b` in the coordinates of `L`
  have hs1 : √2 * (1 / √2) = 1 := mul_one_div_cancel hp.ne'
  have hs2 : 1 / √2 / √2 = 1 / 2 := by rw [div_div, sq2]
  have lb : ∀ (y : Fin 3 → Z2) (v : B →₀ ℝ), (∀ k, E1.formP M (simpleRoot (ν.symm k)) v = ev (if k = 1 then -y k else y k)) → E1.lamP (Glue.toF16 χ) true (vec ν y) = v := fun y v h =>
    nondeg' (ν := ν) cs fun k => by
      rw [h, lamP_s cs χ hcc, vec_at]
      by_cases hk : k = 1 <;> simp [hk]
  have l4 : E1.lamP (Glue.toF16 χ) true (vec ν (lbB3 4)) = ptL ν 0 1 := lb _ _ fun k => by
    obtain ⟨h0, h1, h2⟩ := hpr 0 1
    fin_cases k
    · refine h0.trans ?_; rw [mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
    · refine h1.trans ?_; rw [zero_div, neg_zero, zero_sub]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]
    · refine h2.trans ?_; rw [mul_one]; exact er.symm.trans (congrArg ev (by decide +kernel))
  have l7 : E1.lamP (Glue.toF16 χ) true (vec ν (lbB3 7)) = ptL ν 1 (1 / √2) := lb _ _ fun k => by
    obtain ⟨h0, h1, h2⟩ := hpr 1 (1 / √2)
    fin_cases k
    · refine h0.trans ?_; rw [mul_one]; exact er.symm.trans (congrArg ev (by decide +kernel))
    · refine h1.trans ?_; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-r2 : Z2) = _)); rw [map_neg, er]
      have : 1 / √2 = √2 / 2 := by rw [dv2, one_mul]
      rw [this]; ring
    · refine h2.trans ?_; rw [hs1]; exact e1.symm.trans (congrArg ev (by decide +kernel))
  have l03 : E1.lamP (Glue.toF16 χ) true (vec ν (lbB3 0)) + E1.lamP (Glue.toF16 χ) true (vec ν (lbB3 3)) = ptL ν √2 0 := nondeg' (ν := ν) cs fun k => by
    obtain ⟨h0, h1, h2⟩ := hpr √2 0
    rw [show ∀ a b : B →₀ ℝ, a + b = a - -b by intro a b; abel, gsubr, fneg, lamP_s cs χ hcc, lamP_s cs χ hcc, vec_at, vec_at]
    fin_cases k
    · refine Eq.trans ?_ h0.symm; rw [sq2]; change ev 1 - -ev 1 = 2; rw [e1]; norm_num
    · refine Eq.trans ?_ h1.symm; rw [div_self hp.ne']; change -ev 0 - - -ev 1 = _; rw [e0, e1]; norm_num
    · refine Eq.trans ?_ h2.symm; rw [mul_zero]; change ev 0 - -ev 0 = 0; rw [e0]; norm_num
  have ptsm : ∀ t x y : ℝ, t • ptL ν x y = ptL ν (t * x) (t * y) := ptsm
  have hinj : Function.Injective lbB3 := tB3.2.2.2.1
  have hne : ∀ {i j}, i ≠ j → vec ν (lbB3 i) ≠ vec ν (lbB3 j) := fun h h' => h (hinj (vec_inj h'))
  have hnewi : ∀ i, R7.IsNew χ true (-ω) (SS ν lbB3 sB3t i) ↔ i ∈ ({3, 5} : Finset (Fin 6)) := fun i => by
    rw [new_neg hC lB3 cBt hcc]; exact (by decide +kernel : ∀ i, nwT (1 : Fin 3) pB3 lbB3 sB3t i ↔ i ∈ ({3, 5} : Finset (Fin 6))) i
  have hNQ : ∀ {γ}, γ ∈ R0.NQ cs (-ω) → γ ∈ positiveRoots cs := fun h => h.1
  have hdv : ∀ x : ℝ, x / √2 = x * √2 / 2 := dv2
  have hpiece : ∀ x₁ x₃, 0 ≤ x₁ → 0 ≤ x₃ → x₃ < x₁ / √2 → ∀ γ ∈ R0.NQ cs (-ω), ptL ν x₁ x₃ ∉ G2.Wall χ true γ := fun x₁ x₃ h1 h3 h γ hγ hw => by
    have hs : 0 < x₁ / √2 - x₃ := by linarith
    obtain ⟨i, hi, hcar⟩ : ∃ i ∈ ({3, 5} : Finset (Fin 6)), G4.IsCarrier χ true (ptL ν x₁ x₃) (SS ν lbB3 sB3t i) := by
      rcases h3.eq_or_lt with h4 | h4
      · refine ⟨3, by decide, ((free_tab hC lB3 tB3 hcc _).2 ⟨3, rfl⟩).1, fun _ => x₁ / √2, fun _ _ => by linarith, ?_⟩
        change _ = ∑ b ∈ Finset.image _ {0, 3}, _
        rw [Finset.image_insert, Finset.image_singleton, Finset.sum_pair (hne (by decide)), ← smul_add, l03, ptsm, div_mul_cancel₀ _ hp.ne', mul_zero, ← h4]
      · refine ⟨5, by decide, ((free_tab hC lB3 tB3 hcc _).2 ⟨5, rfl⟩).1, fun b => if b = vec ν (lbB3 7) then √2 * x₃ else x₁ / √2 - x₃, fun b _ => ?_, ?_⟩
        · dsimp only; split_ifs
          · positivity
          · exact hs
        · change _ = ∑ b ∈ Finset.image _ {0, 3, 7}, _
          rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, Finset.sum_insert (by
            rw [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h); exacts [hne (by decide) h, hne (by decide) h]), Finset.sum_pair (hne (by decide))]
          beta_reduce
          rw [ite_eq_right (show vec ν (lbB3 0) ≠ vec ν (lbB3 7) from hne (by decide)), ite_eq_right (show vec ν (lbB3 3) ≠ vec ν (lbB3 7) from hne (by decide)), ite_eq_left rfl,
            ← add_assoc, ← smul_add, l03, l7, ptsm, ptsm, ptad]
          have a1 : (x₁ / √2 - x₃) * √2 + √2 * x₃ * 1 = x₁ := by rw [sub_mul, div_mul_cancel₀ _ hp.ne']; ring
          have a2 : (x₁ / √2 - x₃) * 0 + √2 * x₃ * (1 / √2) = x₃ := by rw [mul_assoc, mul_comm x₃, ← mul_assoc, hs1]; ring
          rw [a1, a2]
    exact (hnewi i).2 hi γ hγ (((G4.unitProof_G4 B W M cs χ true γ (hNQ hγ)).1 _ _ hcar).2 hw)
  have hωN : ω ∈ R0.NQ cs (-ω) := (nq_neg cs hC lB3 cBt _).2 ⟨8, by decide +kernel, hω⟩
  have hsec : ∀ x₁ x₃, 0 ≤ x₁ → x₁ / √2 ≤ x₃ → ptL ν x₁ x₃ ∈ G2.Wall χ true ω := fun x₁ x₃ h1 h => by
    refine ((G4.unitProof_G4 B W M cs χ true ω hωp).2.1 _).2 ⟨SS ν lbB3 sB3t 4, ((free_tab hC lB3 tB3 hcc _).2 ⟨4, rfl⟩).1, ⟨hωp.1, fun b hb => ?_⟩, fun b => if b = vec ν (lbB3 7) then x₁ else x₃ - x₁ / √2, fun b _ => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [hω, f_lam cs hcc, (by decide +kernel : ∀ a ∈ sB3t 4, dl (1 : Fin 3) ![1, 2, r2] (lbB3 a) = 0) a ha, e0]
    · dsimp only; split_ifs
      · exact h1
      · linarith
    · change _ = ∑ b ∈ Finset.image _ {4, 7}, _
      rw [Finset.image_insert, Finset.image_singleton, Finset.sum_pair (hne (by decide))]
      beta_reduce
      rw [ite_eq_right (show vec ν (lbB3 4) ≠ vec ν (lbB3 7) from hne (by decide)), ite_eq_left rfl, l4, l7, ptsm, ptsm, ptad]
      have a1 : (x₃ - x₁ / √2) * 0 + x₁ * 1 = x₁ := by ring
      have a2 : (x₃ - x₁ / √2) * 1 + x₁ * (1 / √2) = x₃ := by ring
      rw [a1, a2]
  refine ⟨⟨by rw [hω, v3, e1, evt, er]; module, hωp, fun v => ?_, fun q hq => ?_, ⟨z, hz, by rw [e]; exact t3⟩, fun g => ⟨?_, ?_⟩⟩, ⟨?_, ?_, ell3 hC hJB, ?_, fun x₁ x₃ => ?_, ?_, ?_, ?_, nq_pos cs hC lB3 cBt, fun x₁ x₃ => ⟨(hpr _ _).1, (hpr _ _).2.2, hωL _ _⟩⟩,
    fun x₁ x₃ h1 h3 => ⟨⟨fun hw => ?_, hsec x₁ x₃ h1⟩, ⟨fun h => ?_, hpiece x₁ x₃ h1 h3⟩, fun h h' => ?_⟩⟩
  · rw [e, fix_J hC hJB]
    constructor
    · intro h; exact ⟨_, line_om cs h⟩
    · rintro ⟨t, rfl⟩ k hk; rw [fsmulr, omq cs, ite_eq_right (Ne.symm hk), mul_zero]
  · obtain ⟨g, rfl⟩ := hq
    constructor
    · rintro ⟨h0, h2⟩
      exact t2 g fun k hk => by fin_cases k; exacts [h0, absurd rfl hk, h2]
    · rintro (h | h) <;> rw [h]
      · exact ⟨by rw [omq cs]; rfl, by rw [omq cs]; rfl⟩
      · exact ⟨by rw [fneg, omq cs]; simp, by rw [fneg, omq cs]; simp⟩
  · rw [e]; exact t1 g 0 (by decide)
  · rw [e]; exact t1 g 2 (by decide)
  · have := stab3 (cs := cs) hC hJB lB3 cBt cBt' (neg_ne_zero.2 one_ne_zero); rwa [neg_one_smul] at this
  · have := stab3 (cs := cs) hC hJB lB3 cBt cBt' one_ne_zero; rwa [one_smul] at this
  · ext y; rw [e]; exact planeL hC hJB y
  · rw [f_ptL, HXE1Aux.fsymm, (hpr _ _).1, HXE1Aux.fsymm, (hpr _ _).2.2]; field_simp
  · ext γ
    constructor
    · rintro ⟨h, h2⟩
      obtain ⟨i, rfl⟩ := (pos_iff hC lB3 γ).1 h
      rw [fneg, neg_eq_zero, w_at cs, vec_at, ev_zero] at h2
      have h3 : i = 0 ∨ i = 2 := (by decide +kernel : ∀ i, pB3 i 1 = 0 → i = 0 ∨ i = 2) i h2
      rcases h3 with rfl | rfl
      · exact Or.inl r0
      · exact Or.inr r2'
    · rintro (rfl | h)
      · exact ⟨r0 ▸ hpos 0, by rw [fneg, omq cs]; simp⟩
      · rw [Set.mem_singleton_iff.1 h]; exact ⟨r2' ▸ hpos 2, by rw [fneg, omq cs]; simp⟩
  · ext γ
    change _ ∧ _ ↔ _ ∧ _
    rw [fneg, neg_lt_zero]
  · have h1 : R0.NQ cs (-ω) = (fun i => vec ν (pB3 i)) '' ((Finset.univ.filter fun i => pB3 i 1 ≠ 0 : Finset (Fin 9)) : Set (Fin 9)) := by
      ext γ
      rw [nq_neg cs hC lB3 cBt]
      constructor
      · rintro ⟨i, h, rfl⟩; exact ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨i, (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2, rfl⟩
    rw [h1, Set.ncard_image_of_injective _ fun i j h => (by decide +kernel : Function.Injective pB3) (vec_inj h), Set.ncard_coe_finset]
    have h2 : ∀ i, pB3 i 1 ≠ 0 ↔ i ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)) := by decide +kernel
    rw [Finset.filter_congr fun i _ => h2 i]; decide
  · by_contra h
    exact hpiece x₁ x₃ h1 h3 (not_le.1 h) ω hωN hw
  · by_contra h'
    exact h ω hωN (hsec x₁ x₃ h1 (not_lt.1 h'))
  · rw [h', zero_div] at h; linarith

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The example with two blocks in type `B₃`: the free faces, the new faces of both blocks, and the list with the faces `τ`. -/
def UNIT_B3F : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 3),
    (∀ k l, M (ν.symm k) (ν.symm l) = mB3 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true] k) →
      let a₁ : B →₀ ℝ := simpleRoot (ν.symm 0); let a₂ : B →₀ ℝ := simpleRoot (ν.symm 1); let a₃ : B →₀ ℝ := simpleRoot (ν.symm 2)
      let s₁ := cs.simple (ν.symm 0); let s₃ := cs.simple (ν.symm 2); let w := s₁ * s₃; let ω := TWM.fundW M (ν.symm 1)
      let ba : B →₀ ℝ := √2 • a₁ + √2 • a₂ + a₃; let bc : B →₀ ℝ := a₂ + √2 • a₃
      let o₁ : Finset (B →₀ ℝ) := {a₁, a₁ + a₂}; let oa : Finset (B →₀ ℝ) := {ba}; let oc : Finset (B →₀ ℝ) := {bc}
      let Ω₁ : Finset (B →₀ ℝ) := {a₁, a₁ + a₂, ba}; let Ω₂ : Finset (B →₀ ℝ) := {bc, ba}
      let Fc := fun (S : Finset (B →₀ ℝ)) (g : W) => PFace (Glue.toF16 χ) true S g
      let Mo := R1.Mo χ true
      -- the free faces, the midpoints and the cells
      (χ.order = 6 ∧ (∀ b ∈ positiveRoots cs, E3A.Flab (Glue.toF16 χ) true b = σ cs (cs.simple (ν.symm 1)) b) ∧
        (∀ S, R0.IsFree χ true S ↔ S = ∅ ∨ S = oc ∨ S = oa ∨ S = o₁ ∨ S = Ω₂ ∨ S = Ω₁) ∧
        (∀ b ∈ o₁, Mo b = ptL ν (1 / √2) 0) ∧ Mo ba = ptL ν 1 (1 / √2) ∧ Mo bc = ptL ν 0 1 ∧
        (∀ x₁ x₃, (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ptL ν x₁ x₃ = s • Mo a₁ + t • Mo ba) ↔ x₃ ≤ x₁ / √2 ∧ 0 ≤ x₃) ∧
        (∀ x₁ x₃, (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ptL ν x₁ x₃ = s • Mo bc + t • Mo ba) ↔ x₁ / √2 ≤ x₃ ∧ 0 ≤ x₁)) ∧
      -- the new faces of the two blocks
      ((∀ q, q = ω ∨ q = -ω → ∀ ζ ∈ R0B.Stab cs q, ∀ S, R0.IsFree χ true S → R0B.IsRealised χ true w ζ S) ∧
        (∀ S, R0.IsFree χ true S → R7.IsNew χ true ω S ∧ (R7.IsNew χ true (-ω) S ↔ S = o₁ ∨ S = Ω₁)) ∧
        (NewF χ true (-ω) w).ncard = 6 ∧ {X ∈ NewF χ true (-ω) w | rts X = o₁}.ncard = 2 ∧ {X ∈ NewF χ true (-ω) w | rts X = Ω₁}.ncard = 4 ∧
        (NewF χ true ω w).ncard = 17 ∧ (KeptF (Glue.toF16 χ) true w).ncard = 23) ∧
      -- the list of the block of `-ω₂`, and the start of the list of the block of `ω₂`
      (let F : Fin 4 → Finset (F16.CPFVtx B) := ![Fc Ω₁ 1, Fc Ω₁ s₁, Fc Ω₁ s₃, Fc Ω₁ w]
        let T : Fin 4 → Finset (F16.CPFVtx B) := ![Fc o₁ 1, Fc o₁ s₁, Fc Ω₁ s₃, Fc Ω₁ w]
        (∀ X, X ∈ {X ∈ NewF χ true (-ω) w | rts X = Ω₁} ↔ ∃ i, X = F i) ∧
        (∀ i, ∀ X ∈ NewF χ true (-ω) w, X ⊆ F i → ((∀ j, j < i → ¬X ⊆ F j) ↔ T i ⊆ X))) ∧
      (let F : Fin 2 → Finset (F16.CPFVtx B) := ![Fc Ω₁ 1, Fc Ω₂ 1]
        let T : Fin 2 → Finset (F16.CPFVtx B) := ![Fc ∅ 1, Fc oc 1]
        ∀ i, ∀ X ∈ NewF χ true ω w, X ⊆ F i → ((∀ j, j < i → ¬X ⊆ F j) ↔ T i ⊆ X))

theorem lB4 : LOK (1 : Fin 3) lbB3 sB3t {3, 5} ![(5, ∅), (5, {0}), (5, {2}), (5, {0, 2})] ![(3, ∅), (3, {0}), (5, {2}), (5, {0, 2})] := by decide +kernel
theorem lB2' : LOK (1 : Fin 3) lbB3 sB3t Finset.univ ![(5, ∅), (4, ∅)] ![(0, ∅), (1, ∅)] := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem unitProof_B3F : UNIT_B3F := by
  intro B W _ M _ _ cs χ ν hm hc a₁ a₂ a₃ s₁ s₃ w ω ba bc o₁ oa oc Ω₁ Ω₂ Fc Mo
  have hC := cBB hm
  have hcc := col3 hc
  have hp := sq2p
  have irr := irr3 hm (by decide) (by decide)
  obtain ⟨e0, e1⟩ := ev01
  have er : ev r2 = √2 := by rw [ev_val]; unfold r2; simp
  obtain ⟨z0, z1, z2, z3⟩ := s02 (cs := cs) hC hJB
  have hE : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e : w = sA cs ν (Finset.univ.erase 1) := by rw [hE, z3]
  obtain ⟨-, -, -, -, ⟨g₀, hg₀, -⟩, -⟩ := (unitProof_B3D B W M cs χ ν hm hc).1
  have r0 : vec ν (lbB3 0) = a₁ := by change vec ν ![1, 0, 0] = _; rw [v3, e0, e1]; module
  have r3 : vec ν (lbB3 3) = a₁ + a₂ := by change vec ν ![1, 1, 0] = _; rw [v3, e0, e1]; module
  have r4 : vec ν (lbB3 4) = bc := by change vec ν ![0, 1, r2] = _; rw [v3, e0, e1, er, zero_smul, zero_add, one_smul]
  have r7 : vec ν (lbB3 7) = ba := by change vec ν ![r2, r2, 1] = _; rw [v3, e1, er, one_smul]
  have q0 : SS ν lbB3 sB3t 0 = ∅ := Finset.image_empty _
  have q1 : SS ν lbB3 sB3t 1 = oc := by change Finset.image _ {4} = _; rw [Finset.image_singleton, r4]
  have q2 : SS ν lbB3 sB3t 2 = oa := by change Finset.image _ {7} = _; rw [Finset.image_singleton, r7]
  have q3 : SS ν lbB3 sB3t 3 = o₁ := by change Finset.image _ {0, 3} = _; rw [Finset.image_insert, Finset.image_singleton, r0, r3]
  have q4 : SS ν lbB3 sB3t 4 = Ω₂ := by change Finset.image _ {4, 7} = _; rw [Finset.image_insert, Finset.image_singleton, r4, r7]
  have q5 : SS ν lbB3 sB3t 5 = Ω₁ := by change Finset.image _ {0, 3, 7} = _; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, r0, r3, r7]
  have hfr := free_tab (cs := cs) hC lB3 tB3 hcc
  have hSi : ∀ {i j}, SS ν lbB3 sB3t i = SS ν lbB3 sB3t j → i = j := fun {i j} h => tB3.2.2.2.2.2.2.2 (by ext a; rw [← mem_SS (ν := ν) tB3, ← mem_SS (ν := ν) tB3, h])
  have hnew : ∀ i, R7.IsNew χ true (-ω) (SS ν lbB3 sB3t i) ↔ i ∈ ({3, 5} : Finset (Fin 6)) := fun i => by
    rw [new_neg hC lB3 cBt hcc]; exact (by decide +kernel : ∀ i, nwT (1 : Fin 3) pB3 lbB3 sB3t i ↔ i ∈ ({3, 5} : Finset (Fin 6))) i
  have np := newf_card (cs := cs) hC hJB lB3 cBt cBt' tB3 hcc one_ne_zero Finset.univ fun i => ⟨fun _ => Finset.mem_univ _, fun _ => by rw [one_smul]; exact new_pos hC lB3 cBt χ _⟩
  have nn' := newf_card (cs := cs) hC hJB lB3 cBt cBt' tB3 hcc (neg_ne_zero.2 one_ne_zero) {3, 5} fun i => by rw [neg_one_smul]; exact hnew i
  rw [one_smul, ← e] at np; rw [neg_one_smul, ← e] at nn'
  have tot := (tot_star irr hC hJB lB3 cBt cBt' hcc (fun k hk t => om_ne cs hk t) g₀ (hg₀ _)).2.2.2.2.1
  rw [← e] at tot
  have hpr := pairB hm
  have m1 : ∀ x v, _ → R1.Mo χ true (vec ν x) = v := fun x v => mo_vec (cs := cs) hC hcc x v
  have hs1 : √2 * (1 / √2) = 1 := mul_one_div_cancel hp.ne'
  have hs2 : 1 / √2 / √2 = 1 / 2 := by rw [div_div, sq2]
  have hs3 : 1 / √2 = √2 / 2 := by rw [dv2, one_mul]
  have e2r : ev (2 * r2) = 2 * √2 := by rw [map_mul, evt, er]
  have N0 : Mo a₁ = ptL ν (1 / √2) 0 := by
    rw [← r0]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr (1 / √2) 0
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
    · refine (congrArg _ h1).trans ?_; rw [sub_zero, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
  have N3 : Mo (a₁ + a₂) = ptL ν (1 / √2) 0 := by
    rw [← r3]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr (1 / √2) 0
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
    · refine (congrArg _ h1).trans ?_; rw [sub_zero, hs2]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-1 : Z2) = _)); rw [map_neg, e1]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
  have N4 : Mo bc = ptL ν 0 1 := by
    rw [← r4]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr 0 1
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [mul_zero, mul_zero]; exact e0.symm.trans (congrArg ev (by decide +kernel))
    · refine (congrArg _ h1).trans ?_; rw [zero_div, neg_zero, zero_sub]; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-2 : Z2) = _)); rw [map_neg, evt]; norm_num
    · refine (congrArg _ h2).trans ?_; rw [mul_one]; exact e2r.symm.trans (congrArg ev (by decide +kernel))
  have N7 : Mo ba = ptL ν 1 (1 / √2) := by
    rw [← r7]; refine m1 _ _ fun k => ?_
    obtain ⟨h0, h1, h2⟩ := hpr 1 (1 / √2)
    fin_cases k
    · refine (congrArg _ h0).trans ?_; rw [mul_one]; exact e2r.symm.trans (congrArg ev (by decide +kernel))
    · refine (congrArg _ h1).trans ?_; refine Eq.trans ?_ (congrArg ev (by decide +kernel : (-(2 * r2) : Z2) = _)); rw [map_neg, e2r, hs3]; ring
    · refine (congrArg _ h2).trans ?_; rw [hs1]; exact (mul_one _).trans (evt.symm.trans (congrArg ev (by decide +kernel)))
  have hreal : ∀ q, q = ω ∨ q = -ω → ∀ ζ ∈ R0B.Stab cs q, ∀ S, R0.IsFree χ true S → R0B.IsRealised χ true w ζ S := fun q hq ζ hζ S hS => by
    obtain ⟨t, ht, hqt⟩ : ∃ t : ℝ, t ≠ 0 ∧ q = t • ω := by
      rcases hq with rfl | rfl
      · exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      · exact ⟨-1, by norm_num, (neg_one_smul _ _).symm⟩
    rw [hqt] at hζ
    obtain ⟨A, hA, rfl⟩ := (stab_star hC hJB lB3 cBt cBt' ht ζ).1 hζ
    rw [e]; exact real_star hC hJB lB3 cBt cBt' hcc hA hS
  have hR1 : ∀ i, (SS ν lbB3 sB3t i : Set (B →₀ ℝ)) = o₁ ↔ i ∈ ({3} : Finset (Fin 6)) := fun i => by
    rw [← q3, Finset.coe_inj, Finset.mem_singleton]; exact ⟨hSi, fun h => by rw [h]⟩
  have hR2 : ∀ i, (SS ν lbB3 sB3t i : Set (B →₀ ℝ)) = Ω₁ ↔ i ∈ ({5} : Finset (Fin 6)) := fun i => by
    rw [← q5, Finset.coe_inj, Finset.mem_singleton]; exact ⟨hSi, fun h => by rw [h]⟩
  have c12 : (NewF χ true (-ω) w).ncard = 6 := nn'.2.1.trans (by decide +kernel)
  have c17 : (NewF χ true ω w).ncard = 17 := np.2.1.trans (by decide +kernel)
  have cone : ∀ x₁ x₃ u v : ℝ, ptL ν x₁ x₃ = ptL ν u v ↔ x₁ = u ∧ x₃ = v := fun x₁ x₃ u v => ⟨ptL_inj, fun h => by rw [h.1, h.2]⟩
  have hs4 : ∀ x : ℝ, x / √2 * √2 = x := fun x => div_mul_cancel₀ _ hp.ne'
  refine ⟨⟨ord_of hC hcc (by norm_num) (by decide +kernel) (by decide +kernel), fun b hb => flab_s hC hcc hb, fun S => ?_, ?_, N7, N4, fun x₁ x₃ => ?_, fun x₁ x₃ => ?_⟩,
    ⟨hreal, fun S hS => ⟨new_pos hC lB3 cBt χ S, ?_⟩, c12, ?_, ?_, c17, by rw [tot, c12, c17]⟩, ?_, ?_⟩
  · rw [hfr, ← q0, ← q1, ← q2, ← q3, ← q4, ← q5]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> tauto
    · rintro (h | h | h | h | h | h) <;> exact ⟨_, h⟩
  · intro b hb; rcases Finset.mem_insert.1 hb with rfl | h
    · exact N0
    · rw [Finset.mem_singleton.1 h]; exact N3
  · rw [dv2]
    constructor
    · rintro ⟨s, t, hs, ht, h⟩
      rw [N0, N7, ptsm, ptsm, ptad, cone] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1, h2, hs3]
      have hq := sq2
      constructor
      · have : (s * (√2 / 2) + t * 1) * √2 / 2 - (s * 0 + t * (√2 / 2)) = s / 2 := by linear_combination s / 4 * hq
        linarith
      · positivity
    · rintro ⟨h, h0⟩
      refine ⟨x₁ * √2 - 2 * x₃, x₃ * √2, by linarith, mul_nonneg h0 hp.le, ?_⟩
      rw [N0, N7, ptsm, ptsm, ptad, cone, hs3]
      have hq := sq2
      constructor
      · linear_combination -x₁ / 2 * hq
      · linear_combination -x₃ / 2 * hq
  · rw [dv2]
    constructor
    · rintro ⟨s, t, hs, ht, h⟩
      rw [N4, N7, ptsm, ptsm, ptad, cone] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1, h2, hs3]
      constructor <;> linarith
    · rintro ⟨h, h0⟩
      refine ⟨x₃ - x₁ * √2 / 2, x₁, by linarith, h0, ?_⟩
      rw [N4, N7, ptsm, ptsm, ptad, cone, hs3]; constructor <;> ring
  · obtain ⟨i, rfl⟩ := (hfr S).1 hS
    rw [hnew, ← q3, ← q5]
    constructor
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (h | h) <;> rw [hSi h] <;> decide
  · exact (nn'.2.2 (fun s => s = o₁) _ hR1).trans (by decide +kernel)
  · exact (nn'.2.2 (fun s => s = Ω₁) _ hR2).trans (by decide +kernel)
  · have key := list_ok (cs := cs) hC hJB tB3 hcc nn'.1 lB4
    have hF : ∀ i, (![Fc Ω₁ 1, Fc Ω₁ s₁, Fc Ω₁ s₃, Fc Ω₁ w] : Fin 4 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbB3 sB3t ((![(5, ∅), (5, {0}), (5, {2}), (5, {0, 2})] : Fin 4 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(5, ∅), (5, {0}), (5, {2}), (5, {0, 2})] : Fin 4 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q5, ← z0, show s₁ = _ from z1.symm, show s₃ = _ from z2.symm, show w = _ from z3.symm]; fin_cases i <;> rfl
    have hT : ∀ i, (![Fc o₁ 1, Fc o₁ s₁, Fc Ω₁ s₃, Fc Ω₁ w] : Fin 4 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbB3 sB3t ((![(3, ∅), (3, {0}), (5, {2}), (5, {0, 2})] : Fin 4 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(3, ∅), (3, {0}), (5, {2}), (5, {0, 2})] : Fin 4 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q3, ← q5, ← z0, show s₁ = _ from z1.symm, show s₃ = _ from z2.symm, show w = _ from z3.symm]; fin_cases i <;> rfl
    refine ⟨fun X => ?_, fun i X hX hXF => ?_⟩
    · constructor
      · rintro ⟨hX, h⟩
        obtain ⟨i, hi, A, hA, rfl⟩ := (nn'.1 X).1 hX
        rw [rts_pf, hR2] at h
        have hh : ∀ i ∈ ({5} : Finset (Fin 6)), ∀ A : Finset (Fin 3), 1 ∉ A → ∃ j, (![(5, ∅), (5, {0}), (5, {2}), (5, {0, 2})] : Fin 4 → Fin 6 × Finset (Fin 3)) j = (i, A) := by decide
        obtain ⟨j, hj⟩ := hh i h A hA
        exact ⟨j, by rw [hF, hj]⟩
      · rintro ⟨i, rfl⟩
        have hh : ∀ i, ((![(5, ∅), (5, {0}), (5, {2}), (5, {0, 2})] : Fin 4 → Fin 6 × Finset (Fin 3)) i).1 ∈ ({5} : Finset (Fin 6)) := by decide
        have hh2 : ∀ i ∈ ({5} : Finset (Fin 6)), i ∈ ({3, 5} : Finset (Fin 6)) := by decide
        rw [hF]
        exact ⟨(nn'.1 _).2 ⟨_, hh2 _ (hh i), _, (lB4.1 i).1, rfl⟩, by rw [rts_pf]; exact (hR2 _).2 (hh i)⟩
    · rw [hF] at hXF
      rw [hT, ← key i X hX hXF]
      exact forall₂_congr fun j _ => not_congr (by rw [hF])
  · have key := list_ok (cs := cs) hC hJB tB3 hcc np.1 lB2'
    have hF : ∀ i, (![Fc Ω₁ 1, Fc Ω₂ 1] : Fin 2 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbB3 sB3t ((![(5, ∅), (4, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(5, ∅), (4, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q4, ← q5, ← z0]; fin_cases i <;> rfl
    have hT : ∀ i, (![Fc ∅ 1, Fc oc 1] : Fin 2 → Finset (F16.CPFVtx B)) i =
        PFace (Glue.toF16 χ) true (SS ν lbB3 sB3t ((![(0, ∅), (1, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).1) (sA cs ν ((![(0, ∅), (1, ∅)] : Fin 2 → Fin 6 × Finset (Fin 3)) i).2) := fun i => by
      rw [← q0, ← q1, ← z0]; fin_cases i <;> rfl
    intro F T i X hX hXF
    rw [show F i = _ from hF i] at hXF
    rw [show T i = _ from hT i, ← key i X hX hXF]
    exact forall₂_congr fun j _ => not_congr (by rw [show F j = _ from hF j])

section Cnt
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP

/-- The face numbers of `K(F, s₁s₃)` in `A₃` and `B₃`, `J = {1, 3}`. -/
def UNIT_AB3N : Prop :=
  ∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 3), (∀ k, Q.chi.colour (ν.symm k) = ![true, false, true] k) →
    let w := Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2); let K := Kfw Q.cs Q.chi F16.Refl.SR w
    ((∀ k l, Q.M (ν.symm k) (ν.symm l) = mA3 k l) → (∀ k, (K.filter fun A => A.card = k).card = if k = 0 then 1 else if k = 1 then 12 else if k = 2 then 16 else 0) ∧ SG2.rJ Q F16.Refl.SR w = 2) ∧
    ((∀ k l, Q.M (ν.symm k) (ν.symm l) = mB3 k l) → (∀ k, (K.filter fun A => A.card = k).card = if k = 0 then 1 else if k = 1 then 10 else if k = 2 then 12 else 0) ∧ SG2.rJ Q F16.Refl.SR w = 2)

theorem fsm_big {n L m : ℕ} (c₀ : Fin n) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (nw : Finset (Fin m)) (dd : Fin m → ℕ) (top : ℕ) (h : ∀ i, dd i ≤ top) (k : ℕ) (hk : top < k) : fsm c₀ lab fs nw dd k = 0 := by
  unfold fsm
  refine Finset.sum_eq_zero_iff.2 fun i hi => absurd (Finset.mem_filter.1 (Finset.mem_inter.1 hi).2).2 ?_
  have := h i; omega

theorem unitProof_AB3N : UNIT_AB3N := by
  intro Q ν hc w K
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hc' : ∀ k, Q.chi.colour (ν.symm k) = decide (k ≠ 1) := fun k => (hc k).trans (by fin_cases k <;> decide)
  have hE : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  constructor
  · intro hm
    have hC := cAA (M := Q.M) hm
    have e : w = sA Q.cs ν (Finset.univ.erase 1) := by rw [hE, (s02 (cs := Q.cs) hC hJA).2.2.2]
    obtain ⟨-, -, -, -, ⟨g₀, hg₀⟩, -⟩ := (unitProof_A3D Q.B Q.G Q.M Q.cs χ' ν hm hc).1
    obtain ⟨h1, h2⟩ := fvec_star Q hC hJA lA3 cA cA' tA3 hc' g₀ hg₀ ![0, 1, 1, 1, 2, 2] (by decide +kernel) 2 (by decide) 4 rfl
    rw [← e] at h1 h2
    refine ⟨fun k => (h1 k).trans ?_, h2⟩
    rcases Nat.lt_or_ge 2 k with hk | hk
    · rw [fsm_big _ _ _ _ _ 2 (by decide) k hk, fsm_big _ _ _ _ _ 2 (by decide) k hk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · interval_cases k <;> decide +kernel
  · intro hm
    have hC := cBB (M := Q.M) hm
    have e : w = sA Q.cs ν (Finset.univ.erase 1) := by rw [hE, (s02 (cs := Q.cs) hC hJB).2.2.2]
    obtain ⟨-, -, -, -, ⟨g₀, hg₀, -⟩, -⟩ := (unitProof_B3D Q.B Q.G Q.M Q.cs χ' ν hm hc).1
    obtain ⟨h1, h2⟩ := fvec_star Q hC hJB lB3 cBt cBt' tB3 hc' g₀ (hg₀ _) ![0, 1, 1, 1, 2, 2] (by decide +kernel) 2 (by decide) 4 rfl
    rw [← e] at h1 h2
    refine ⟨fun k => (h1 k).trans ?_, h2⟩
    rcases Nat.lt_or_ge 2 k with hk | hk
    · rw [fsm_big _ _ _ _ _ 2 (by decide) k hk, fsm_big _ _ _ _ _ 2 (by decide) k hk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · interval_cases k <;> decide +kernel

end Cnt

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The linear map with the images `g k` of the simple roots, in coordinates. -/
def mv {n : ℕ} (g : Fin n → Fin n → Z2) (x : Fin n → Z2) : Fin n → Z2 := fun m => ∑ k, x k * g k m

/-- A list of the group elements: `gm i` holds the images of the simple roots, `wd i` is a word, `tl` is the multiplication by the simple reflections. -/
def GT {n G : ℕ} (C : Fin n → Fin n → Z2) (gm : Fin G → Fin n → Fin n → Z2) (wd : Fin G → List (Fin n)) (tl : Fin n → Fin G → Fin G) : Prop :=
  (∃ i, wd i = []) ∧ (∀ i k, rfw C (wd i) (sr k) = gm i k) ∧ (∀ k i m, rf C k (gm i m) = gm (tl k i) m) ∧ Function.Injective gm

/-- A list of all labels, with the map `F` (as `fl`), the vectors `D λ_b` (as `lm`), and the fixed negative simple labels (as `ng`). -/
def LT {n N L : ℕ} (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (P : Fin N → Fin n → Z2) (lab lm : Fin L → Fin n → Z2) (fl : Fin L → Fin L) (ng : Fin L → Bool) (D : Z2) : Prop :=
  (∀ a, IsLb P (lab a)) ∧ (∀ i, ∃ a, P i = lab a) ∧ (∀ k, ∃ a, -sr k = lab a) ∧ Function.Injective lab ∧ D ≠ 0 ∧
    (∀ a k, ∑ l, C k l * lm a l = D * if c k = true then lab a k else -lab a k) ∧ (∀ a, fR C c true (lab a) = lab (fl a) ∧ fl (fl a) = a) ∧ ∀ a, ng a = true ↔ ∃ k, c k = true ∧ lab a = -sr k

/-- The orbits of `F` on the labels that are faces, their compatibility `oc`, and the list `fs` of the sets of pairwise compatible orbits. -/
def OT {n L R m : ℕ} (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (lab : Fin L → Fin n → Z2) (fl : Fin L → Fin L) (cm : Fin L → Fin L → Bool) (ob : Fin R → Finset (Fin L)) (oc : Fin R → Fin R → Bool) (fs : Fin m → Finset (Fin R)) : Prop :=
  (∀ a b, a ≠ b → cp C c 10 true (lab a) (lab b) = some (cm a b)) ∧ (∀ r, (ob r).Nonempty ∧ ∀ a ∈ ob r, ob r = {a, fl a}) ∧ (∀ a, fl a = a ∨ cm a (fl a) = true → ∃ r, a ∈ ob r) ∧
    (∀ r, ∀ a ∈ ob r, ∀ b ∈ ob r, a ≠ b → cm a b = true) ∧ (∀ r s, r ≠ s → Disjoint (ob r) (ob s) ∧ (oc r s = true ↔ ∀ a ∈ ob r, ∀ b ∈ ob s, cm a b = true)) ∧
    (∀ U : Finset (Fin R), (∀ r ∈ U, ∀ s ∈ U, r ≠ s → oc r s = true) ↔ ∃ j, U = fs j) ∧ Function.Injective fs

/-- The set of the labels of the orbits in `U`. -/
noncomputable def SU {B : Type} [Fintype B] {n L R : ℕ} (ν : B ≃ Fin n) (lab : Fin L → Fin n → Z2) (ob : Fin R → Finset (Fin L)) (U : Finset (Fin R)) : Finset (B →₀ ℝ) := (U.biUnion ob).image fun a => vec ν (lab a)

/-- The face over the orbit `r` at the group element `g` is kept by `F ∘ w`. -/
def okc {n L R : ℕ} (lm : Fin L → Fin n → Z2) (fl : Fin L → Fin L) (ng : Fin L → Bool) (ob : Fin R → Finset (Fin L)) (w g : Fin n → Fin n → Z2) (r : Fin R) : Prop :=
  ∀ a ∈ ob r, mv w (mv g (lm a)) = if ng a = true then mv g (lm a) else -mv g (lm (fl a))
instance {n L R : ℕ} (lm : Fin L → Fin n → Z2) (fl : Fin L → Fin L) (ng : Fin L → Bool) (ob : Fin R → Finset (Fin L)) (w g : Fin n → Fin n → Z2) (r : Fin R) : Decidable (okc lm fl ng ob w g r) := by unfold okc; infer_instance
/-- The group element `g` fixes the vectors of the orbit `r`. -/
def fxc {n L R : ℕ} (lm : Fin L → Fin n → Z2) (ob : Fin R → Finset (Fin L)) (g : Fin n → Fin n → Z2) (r : Fin R) : Prop := ∀ a ∈ ob r, mv g (lm a) = lm a
instance {n L R : ℕ} (lm : Fin L → Fin n → Z2) (ob : Fin R → Finset (Fin L)) (g : Fin n → Fin n → Z2) (r : Fin R) : Decidable (fxc lm ob g r) := by unfold fxc; infer_instance

/-- The numbers of the group elements in the masks `T`. -/
def pcn {R : ℕ} (G : ℕ) (T : Fin R → ℕ) (U : Finset (Fin R)) : ℕ := (Finset.univ.filter fun i : Fin G => ∀ r ∈ U, (T r).testBit i = true).card
/-- The number of the faces with `k` atoms from the masks. -/
def fT {R m : ℕ} (G : ℕ) (fs : Fin m → Finset (Fin R)) (T X : Fin R → ℕ) (k : ℕ) : ℕ := ∑ j, if (fs j).card = k then pcn G T (fs j) / pcn G X (fs j) else 0

section Gen
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
  {C : Fin n → Fin n → Z2} {c : Fin n → Bool} {N L R m G : ℕ} {P : Fin N → Fin n → Z2} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
  {lab lm : Fin L → Fin n → Z2} {fl : Fin L → Fin L} {ng : Fin L → Bool} {D : Z2} {cm : Fin L → Fin L → Bool} {ob : Fin R → Finset (Fin L)} {oc : Fin R → Fin R → Bool} {fs : Fin m → Finset (Fin R)}
set_option linter.unusedSectionVars false

/-- The group element number `i`. -/
noncomputable def el (cs : CoxeterSystem M W) (ν : B ≃ Fin n) (wd : Fin G → List (Fin n)) (i : Fin G) : W := cs.wordProd ((wd i).map ν.symm)

theorem el_sr (hC : IsCart M ν C) (hG : GT C gm wd tl) (i : Fin G) (k : Fin n) : σ cs (el cs ν wd i) (simpleRoot (ν.symm k)) = vec ν (gm i k) := by
  unfold el; rw [← vec_sr, word_vec hC, hG.2.1]

theorem el_vec (hC : IsCart M ν C) (hG : GT C gm wd tl) (i : Fin G) (x : Fin n → Z2) : σ cs (el cs ν wd i) (vec ν x) = vec ν (mv (gm i) x) := by
  rw [vec_eq x, map_sum]
  refine vext (ν := ν) fun m => ?_
  rw [vec_at, Finsupp.finsetSum_apply]
  unfold mv
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, el_sr hC hG, Finsupp.smul_apply, vec_at, map_mul]; rfl

theorem el_inj (hC : IsCart M ν C) (hG : GT C gm wd tl) : Function.Injective (el cs ν wd) := fun i j h =>
  hG.2.2.2 (funext fun k => vec_inj (ν := ν) (by rw [← el_sr (cs := cs) hC hG, ← el_sr (cs := cs) hC hG, h]))

theorem el_mul (hC : IsCart M ν C) (hG : GT C gm wd tl) (k : Fin n) (i : Fin G) : cs.simple (ν.symm k) * el cs ν wd i = el cs ν wd (tl k i) :=
  rep_inj (ν := ν) cs fun m => by rw [repm, el_sr hC hG, rep_vec hC, el_sr hC hG, hG.2.2.1]

theorem el_surj (hC : IsCart M ν C) (hG : GT C gm wd tl) : Function.Surjective (el cs ν wd) := fun g => by
  induction g using cs.simple_induction_left with
  | one => obtain ⟨i, h⟩ := hG.1; exact ⟨i, by unfold el; rw [h, List.map_nil, cs.wordProd_nil]⟩
  | mul_simple_left g b ih =>
    obtain ⟨i, rfl⟩ := ih
    obtain ⟨k, rfl⟩ := ν.symm.surjective b
    exact ⟨tl k i, (el_mul hC hG k i).symm⟩

theorem lm_lam (cs : CoxeterSystem M W) (hC : IsCart M ν C) {χ : Bicolouring cs} (hc : IsCol χ ν c) (hL : LT C c P lab lm fl ng D) (a : Fin L) : vec ν (lm a) = ev D • E1.lamP (Glue.toF16 χ) true (vec ν (lab a)) :=
  nondeg' (ν := ν) cs fun k => by
    rw [f_sv hC, hL.2.2.2.2.2.1, fsmulr, lamP_s cs χ hc, map_mul, vec_at]
    split_ifs
    · rfl
    · rw [map_neg]

theorem lamN (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B} (hj : χ.colour j = true) : E1.lamP (Glue.toF16 χ) true (-simpleRoot j) = -TWM.fundW M j := by
  let ν' : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (Fintype.card B) → Bool, IsCol χ ν' c' := ⟨fun k => χ.colour (ν'.symm k), fun _ => rfl⟩
  obtain ⟨m, rfl⟩ := ν'.symm.surjective j
  refine nondeg' (ν := ν') cs fun k => ?_
  rw [lamP_s cs χ hc', fneg, omq cs, Finsupp.neg_apply, sr_at]
  by_cases hk : m = k
  · subst hk; rw [ite_eq_left ((hc' m).symm.trans hj)]
  · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk)]; simp

theorem mem_SU (hL : LT C c P lab lm fl ng D) (U : Finset (Fin R)) (a : Fin L) : vec ν (lab a) ∈ SU ν lab ob U ↔ ∃ r ∈ U, a ∈ ob r := by
  unfold SU; rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, h⟩; rw [← hL.2.2.2.1 (vec_inj h)]; exact Finset.mem_biUnion.1 hb
  · intro h; exact ⟨a, Finset.mem_biUnion.2 h, rfl⟩

theorem lab_all (hC : IsCart M ν C) (hP : IsList C P) (hL : LT C c P lab lm fl ng D) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) : ∃ a, b = vec ν (lab a) := by
  obtain ⟨x, ⟨i, rfl⟩ | ⟨k, rfl⟩, rfl⟩ := (lb_iff hC hP b).1 hb
  · obtain ⟨a, h⟩ := hL.2.1 i; exact ⟨a, by rw [h]⟩
  · obtain ⟨a, h⟩ := hL.2.2.1 k; exact ⟨a, by rw [h]⟩

theorem stab_tab (hC : IsCart M ν C) (hP : IsList C P) (hL : LT C c P lab lm fl ng D) (hO : OT C c lab fl cm ob oc fs) {χ : Bicolouring cs} (hc : IsCol χ ν c) (S : Finset (B →₀ ℝ)) :
    (S ∈ F16.gammaC (Glue.toF16 χ) ∧ E3A.Flab (Glue.toF16 χ) true '' (S : Set (B →₀ ℝ)) = S) ↔ ∃ j, S = SU ν lab ob (fs j) := by
  have hlab : ∀ a, vec ν (lab a) ∈ F16.aPos cs := fun a => (lb_iff hC hP _).2 ⟨_, hL.1 a, rfl⟩
  have hF : ∀ a, E3A.Flab (Glue.toF16 χ) true (vec ν (lab a)) = vec ν (lab (fl a)) := fun a => by rw [flab_vec hC hc, (hL.2.2.2.2.2.2.1 a).1]
  have hcm : ∀ a b, a ≠ b → (F16.Compat (Glue.toF16 χ) (vec ν (lab a)) (vec ν (lab b)) ↔ cm a b = true) := fun a b hab =>
    cp_spec hC hc 10 true _ _ (hlab a) (hlab b) (fun h => hab (hL.2.2.2.1 h)) _ (hO.1 a b hab)
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hsub, hcom⟩ : S ⊆ F16.aPos cs ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat (Glue.toF16 χ) a b := by
      unfold F16.gammaC at h1; have h := (@Finset.mem_filter _ _ (_) _ _).1 h1; exact ⟨Finset.mem_powerset.1 h.1, h.2⟩
    have hFS : ∀ a, vec ν (lab a) ∈ S → vec ν (lab (fl a)) ∈ S := fun a ha => by
      rw [← hF]
      have : E3A.Flab (Glue.toF16 χ) true (vec ν (lab a)) ∈ (S : Set (B →₀ ℝ)) := h2 ▸ Set.mem_image_of_mem _ ha
      exact this
    have hor : ∀ a, vec ν (lab a) ∈ S → ∃ r, a ∈ ob r := fun a ha => hO.2.2.1 a (by
      by_cases h : fl a = a
      · exact Or.inl h
      · exact Or.inr ((hcm a (fl a) (Ne.symm h)).1 (hcom _ ha _ (hFS a ha) fun h' => h (hL.2.2.2.1 (vec_inj h')).symm)))
    let U : Finset (Fin R) := Finset.univ.filter fun r => ∀ a ∈ ob r, vec ν (lab a) ∈ S
    have hU : ∀ r, r ∈ U ↔ ∀ a ∈ ob r, vec ν (lab a) ∈ S := fun r => by simp [U]
    have hUa : ∀ r a, a ∈ ob r → vec ν (lab a) ∈ S → r ∈ U := fun r a har ha => (hU r).2 fun b hb => by
      rw [(hO.2.1 r).2 a har, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact ha
      · exact hFS a ha
    obtain ⟨j, hj⟩ := (hO.2.2.2.2.2.1 U).1 fun r hr s hs hrs => ((hO.2.2.2.2.1 r s hrs).2).2 fun a ha b hb => by
      have hab : a ≠ b := fun h => Finset.disjoint_left.1 (hO.2.2.2.2.1 r s hrs).1 ha (h ▸ hb)
      exact (hcm a b hab).1 (hcom _ ((hU r).1 hr a ha) _ ((hU s).1 hs b hb) fun h => hab (hL.2.2.2.1 (vec_inj h)))
    refine ⟨j, ?_⟩
    rw [← hj]
    ext b
    constructor
    · intro hb
      obtain ⟨a, rfl⟩ := lab_all hC hP hL (hsub hb)
      obtain ⟨r, hr⟩ := hor a hb
      exact (mem_SU hL U a).2 ⟨r, hUa r a hr hb, hr⟩
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.1 ha
      exact (hU r).1 hr a har
  · rintro ⟨j, rfl⟩
    have h1 := (hO.2.2.2.2.2.1 (fs j)).2 ⟨j, rfl⟩
    refine ⟨gam_mk (Glue.toF16 χ) (fun b hb => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb; exact hlab a) fun b hb b' hb' hbb => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb; obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
      have hne : a ≠ a' := fun h => hbb (by rw [h])
      obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.1 ha; obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.1 ha'
      refine (hcm a a' hne).2 ?_
      by_cases hrs : r = s
      · subst hrs; exact hO.2.2.2.1 r a har a' has hne
      · exact ((hO.2.2.2.2.1 r s hrs).2).1 (h1 r hr s hs hrs) a har a' has
    · have hfl : ∀ a, vec ν (lab a) ∈ SU ν lab ob (fs j) → vec ν (lab (fl a)) ∈ SU ν lab ob (fs j) := fun a ha => by
        obtain ⟨r, hr, har⟩ := (mem_SU hL _ a).1 ha
        refine (mem_SU hL _ _).2 ⟨r, hr, ?_⟩
        rw [(hO.2.1 r).2 a har]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      ext b
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
        rw [hF]; exact Finset.mem_coe.2 (hfl a hb')
      · intro hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        exact ⟨_, Finset.mem_coe.2 (hfl a hb), by rw [hF, (hL.2.2.2.2.2.2.1 a).2]⟩

/-- The condition for a kept face, by the vectors `λ_b` alone. -/
theorem kept_lam (hC : IsCart M ν C) (hL : LT C c P lab lm fl ng D) {χ : Bicolouring cs} (hc : IsCol χ ν c) {U : Finset (Fin R)} (hF : E3A.Flab (Glue.toF16 χ) true '' (SU ν lab ob U : Set (B →₀ ℝ)) = SU ν lab ob U) (w g : W) :
    K2.IsStable χ true w g (SU ν lab ob U) ↔ ∀ r ∈ U, ∀ a ∈ ob r, σ cs w (σ cs g (vec ν (lm a))) = if ng a = true then σ cs g (vec ν (lm a)) else -σ cs g (vec ν (lm (fl a))) := by
  have hD : ev D ≠ 0 := fun h => hL.2.2.2.2.1 (ev_zero.1 h)
  have hFl : ∀ a, E3A.Flab (Glue.toF16 χ) true (vec ν (lab a)) = vec ν (lab (fl a)) := fun a => by rw [flab_vec hC hc, (hL.2.2.2.2.2.2.1 a).1]
  have hng : ∀ a, (∃ j, χ.colour j = true ∧ vec ν (lab a) = -simpleRoot j) ↔ ng a = true := fun a => by
    rw [hL.2.2.2.2.2.2.2]
    constructor
    · rintro ⟨j, hj, h⟩; obtain ⟨k, rfl⟩ := ν.symm.surjective j
      exact ⟨k, (hc k).symm.trans hj, (vneg_iff _ _).1 h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨ν.symm k, (hc k).trans hk, (vneg_iff _ _).2 h⟩
  have hs : ∀ {x y : B →₀ ℝ}, ev D • x = ev D • y ↔ x = y := fun {x y} => ⟨fun h => smul_right_injective _ hD h, fun h => by rw [h]⟩
  constructor
  · rintro ⟨-, h2, h3⟩ r hr a ha
    have hm := (mem_SU (ν := ν) (ob := ob) hL U a).2 ⟨r, hr, ha⟩
    split_ifs with h
    · obtain ⟨j, hj, h4⟩ := (hng a).2 h
      rw [lm_lam cs hC hc hL, h4, lamN cs χ hj]
      have := h3 j hj (h4 ▸ hm)
      simp only [map_smul, map_neg, this]
    · have := h2 _ hm fun j hj h4 => h ((hng a).1 ⟨j, hj, h4⟩)
      rw [hFl] at this
      rw [lm_lam cs hC hc hL, lm_lam cs hC hc hL]
      simp only [map_smul, this, smul_neg]
  · intro h
    refine ⟨hF, fun b hb hn => ?_, fun j hj hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.1 ha
      have h1 := h r hr a har
      rw [ite_eq_right fun h' => by obtain ⟨j, hj, h4⟩ := (hng a).2 h'; exact hn j hj h4, lm_lam cs hC hc hL, lm_lam cs hC hc hL] at h1
      simp only [map_smul] at h1
      rw [← smul_neg, hs] at h1
      rw [hFl]; exact h1
    · obtain ⟨a, ha, h4⟩ := Finset.mem_image.1 hb
      obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.1 ha
      have h1 := h r hr a har
      rw [ite_eq_left ((hng a).1 ⟨j, hj, h4⟩), lm_lam cs hC hc hL, h4, lamN cs χ hj] at h1
      simp only [map_smul, hs, map_neg, neg_inj] at h1
      exact h1

end Gen

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The masks: bit `i` of `T r` tells whether the face over the orbit `r` at the element `i` is kept by `F ∘ w`. -/
def MOK {n L R G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (lm : Fin L → Fin n → Z2) (fl : Fin L → Fin L) (ng : Fin L → Bool) (ob : Fin R → Finset (Fin L)) (iw : Fin G) (T : Fin R → ℕ) : Prop :=
  ∀ r, ∀ i : Fin G, (T r).testBit i = decide (okc lm fl ng ob (gm iw) (gm i) r)
instance {n L R G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (lm : Fin L → Fin n → Z2) (fl : Fin L → Fin L) (ng : Fin L → Bool) (ob : Fin R → Finset (Fin L)) (iw : Fin G) (T : Fin R → ℕ) : Decidable (MOK gm lm fl ng ob iw T) := by unfold MOK; infer_instance
/-- The masks of the elements that fix the vectors of an orbit. -/
def MFX {n L R G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (lm : Fin L → Fin n → Z2) (ob : Fin R → Finset (Fin L)) (X : Fin R → ℕ) : Prop := ∀ r, ∀ i : Fin G, (X r).testBit i = decide (fxc lm ob (gm i) r)
instance {n L R G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (lm : Fin L → Fin n → Z2) (ob : Fin R → Finset (Fin L)) (X : Fin R → ℕ) : Decidable (MFX gm lm ob X) := by unfold MFX; infer_instance

section Gen2
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
  {C : Fin n → Fin n → Z2} {c : Fin n → Bool} {N L R m G : ℕ} {P : Fin N → Fin n → Z2} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
  {lab lm : Fin L → Fin n → Z2} {fl : Fin L → Fin L} {ng : Fin L → Bool} {D : Z2} {cm : Fin L → Fin L → Bool} {ob : Fin R → Finset (Fin L)} {oc : Fin R → Fin R → Bool} {fs : Fin m → Finset (Fin R)}
set_option linter.unusedSectionVars false

/-- The number of the faces over a fixed set of labels that are kept by `F ∘ g`, `g` conjugate to the element number `iw`. -/
theorem cnt_lab (hC : IsCart M ν C) (hG : GT C gm wd tl) (hL : LT C c P lab lm fl ng D) {χ : Bicolouring cs} (hc : IsCol χ ν c) {U : Finset (Fin R)}
    (hF : E3A.Flab (Glue.toF16 χ) true '' (SU ν lab ob U : Set (B →₀ ℝ)) = SU ν lab ob U) {iw : Fin G} {T X : Fin R → ℕ} (hT : MOK gm lm fl ng ob iw T) (hX : MFX gm lm ob X) {w : W} (hw : IsConj (el cs ν wd iw) w) :
    {Y | ∃ g, Y = PFace (Glue.toF16 χ) true (SU ν lab ob U) g ∧ K2.IsStable χ true w g (SU ν lab ob U)}.ncard = pcn G T U / pcn G X U := by
  have hD : ev D ≠ 0 := fun h => hL.2.2.2.2.1 (ev_zero.1 h)
  letI : Fintype W := Fintype.ofFinite W
  let S := SU ν lab ob U
  let A : W → Finset W := fun w => Finset.univ.filter fun g => K2.IsStable χ true w g S
  let Fx : Finset W := Finset.univ.filter fun g => ∀ b ∈ S, σ cs g (E1.lamP (Glue.toF16 χ) true b) = E1.lamP (Glue.toF16 χ) true b
  have ii : ∀ (g : W) v, σ cs g⁻¹ (σ cs g v) = v := fun g v => by rw [← repm, inv_mul_cancel, rep1]
  -- the elements for `w` and for the representative
  obtain ⟨t, ht⟩ := isConj_iff.1 hw
  have a1 : (A w).card = (A (el cs ν wd iw)).card := by
    symm
    refine Finset.card_bij (fun g _ => t * g) (fun g hg => ?_) (fun g _ g' _ h => mul_left_cancel h) fun g hg => ⟨t⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    · have hg := (Finset.mem_filter.1 hg).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (kept_lam hC hL hc hF _ _).2 fun r hr a ha => ?_⟩
      have h1 := (kept_lam hC hL hc hF _ _).1 hg r hr a ha
      rw [← ht, ← repm, show t * el cs ν wd iw * t⁻¹ * (t * g) = t * (el cs ν wd iw * g) by group, repm, repm, h1, repm, repm]
      split_ifs
      · rfl
      · rw [map_neg]
    · have hg := (Finset.mem_filter.1 hg).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (kept_lam hC hL hc hF _ _).2 fun r hr a ha => ?_⟩
      have h1 := (kept_lam hC hL hc hF _ _).1 hg r hr a ha
      have h2 : el cs ν wd iw = t⁻¹ * w * t := by rw [← ht]; group
      rw [h2, ← repm, show t⁻¹ * w * t * (t⁻¹ * g) = t⁻¹ * (w * g) by group, repm, repm, h1, repm, repm]
      split_ifs
      · rfl
      · rw [map_neg]
  have a2 : (A (el cs ν wd iw)).card = pcn G T U := by
    unfold pcn
    symm
    refine Finset.card_bij (fun i _ => el cs ν wd i) (fun i hi => ?_) (fun i _ j _ h => el_inj hC hG h) fun g hg => ?_
    · have hi := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (kept_lam hC hL hc hF _ _).2 fun r hr a ha => ?_⟩
      have h1 := of_decide_eq_true ((hT r i).symm.trans (hi r hr)) a ha
      rw [el_vec hC hG, el_vec hC hG, h1, el_vec hC hG]
      split_ifs
      · rfl
      · rw [vec_neg]
    · obtain ⟨i, rfl⟩ := el_surj (cs := cs) hC hG g
      have hg := (kept_lam hC hL hc hF _ _).1 (Finset.mem_filter.1 hg).2
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r hr => (hT r i).trans (decide_eq_true fun a ha => ?_)⟩, rfl⟩
      have h1 := hg r hr a ha
      rw [el_vec hC hG, el_vec hC hG, el_vec hC hG] at h1
      refine vec_inj (ν := ν) (h1.trans ?_)
      split_ifs
      · rfl
      · rw [vec_neg]
  have hfx : ∀ g, g ∈ Fx ↔ ∀ r ∈ U, ∀ a ∈ ob r, σ cs g (vec ν (lm a)) = vec ν (lm a) := fun g => by
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩ r hr a ha
      rw [lm_lam cs hC hc hL, map_smul, h _ ((mem_SU hL U a).2 ⟨r, hr, ha⟩)]
    · refine fun h => ⟨Finset.mem_univ _, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.1 ha
      have h1 := h r hr a har
      rw [lm_lam cs hC hc hL, map_smul] at h1
      exact smul_right_injective _ hD h1
  have a3 : Fx.card = pcn G X U := by
    unfold pcn
    symm
    refine Finset.card_bij (fun i _ => el cs ν wd i) (fun i hi => ?_) (fun i _ j _ h => el_inj hC hG h) fun g hg => ?_
    · have hi := (Finset.mem_filter.1 hi).2
      refine (hfx _).2 fun r hr a ha => ?_
      rw [el_vec hC hG, of_decide_eq_true ((hX r i).symm.trans (hi r hr)) a ha]
    · obtain ⟨i, rfl⟩ := el_surj (cs := cs) hC hG g
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r hr => (hX r i).trans (decide_eq_true fun a ha => ?_)⟩, rfl⟩
      exact vec_inj (ν := ν) ((el_vec hC hG i _).symm.trans ((hfx _).1 hg r hr a ha))
  have hFx1 : (1 : W) ∈ Fx := (hfx 1).2 fun r _ a _ => rep1 cs _
  -- the faces are the classes under the elements that fix all vectors
  have hst : ∀ g x, x ∈ Fx → (K2.IsStable χ true w (g * x) S ↔ K2.IsStable χ true w g S) := fun g x hx => by
    have h1 := (hfx x).1 hx
    have hfla : ∀ r ∈ U, ∀ a ∈ ob r, ∃ r' ∈ U, fl a ∈ ob r' := fun r hr a ha => by
      refine (mem_SU (ν := ν) hL U _).1 ?_
      have h2 : E3A.Flab (Glue.toF16 χ) true (vec ν (lab a)) ∈ (SU ν lab ob U : Set (B →₀ ℝ)) := by
        rw [← hF]; exact Set.mem_image_of_mem _ (Finset.mem_coe.2 ((mem_SU hL U a).2 ⟨r, hr, ha⟩))
      rw [flab_vec hC hc, (hL.2.2.2.2.2.2.1 a).1] at h2; exact h2
    rw [kept_lam hC hL hc hF, kept_lam hC hL hc hF]
    refine forall₂_congr fun r hr => forall₂_congr fun a ha => ?_
    obtain ⟨r', hr', ha'⟩ := hfla r hr a ha
    rw [repm, repm, h1 r hr a ha, h1 r' hr' _ ha']
  have key : (A w).card = {Y | ∃ g, Y = PFace (Glue.toF16 χ) true S g ∧ K2.IsStable χ true w g S}.ncard * Fx.card := by
    have h1 : {Y | ∃ g, Y = PFace (Glue.toF16 χ) true S g ∧ K2.IsStable χ true w g S} = (((A w).image fun g => PFace (Glue.toF16 χ) true S g : Finset _) : Set _) := by
      ext Y
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨fun ⟨g, h, h2⟩ => ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h.symm⟩, fun ⟨g, h, h2⟩ => ⟨g, h2.symm, (Finset.mem_filter.1 h).2⟩⟩
    rw [h1, Set.ncard_coe_finset, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.card_eq_sum_card_image (fun g => PFace (Glue.toF16 χ) true S g) (A w)).trans (Finset.sum_congr rfl fun Y hY => ?_)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hY
    symm
    refine Finset.card_bij (fun x _ => g * x) (fun x hx => ?_) (fun x _ y _ h => mul_left_cancel h) fun g' hg' => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hst g x hx).2 (Finset.mem_filter.1 hg).2⟩, ?_⟩
      exact (pf_eq χ).2 ⟨rfl, fun b hb => by rw [repm, (Finset.mem_filter.1 hx).2 b hb]⟩
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hg'
      have h4 := ((pf_eq χ).1 h3).2
      refine ⟨g⁻¹ * g', Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b hb => ?_⟩, mul_inv_cancel_left _ _⟩
      rw [repm, ← h4 b hb, ii]
  have hpos : 0 < Fx.card := Finset.card_pos.2 ⟨1, hFx1⟩
  rw [a1, a2, a3] at key
  rw [a3] at hpos
  exact (Nat.div_eq_of_eq_mul_left hpos key).symm

end Gen2

section FV
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP

theorem su_inj {B : Type} [Fintype B] {n L R : ℕ} {ν : B ≃ Fin n} {C : Fin n → Fin n → Z2} {c : Fin n → Bool} {N : ℕ} {P : Fin N → Fin n → Z2} {lab lm : Fin L → Fin n → Z2} {fl : Fin L → Fin L} {ng : Fin L → Bool} {D : Z2}
    {ob : Fin R → Finset (Fin L)} (hL : LT C c P lab lm fl ng D) (hne : ∀ r, (ob r).Nonempty) (hd : ∀ r s, r ≠ s → Disjoint (ob r) (ob s)) {U V : Finset (Fin R)} : SU ν lab ob U ⊆ SU ν lab ob V ↔ U ⊆ V := by
  constructor
  · intro h r hr
    obtain ⟨a, ha⟩ := hne r
    obtain ⟨s, hs, has⟩ := (mem_SU hL V a).1 (h ((mem_SU hL U a).2 ⟨r, hr, ha⟩))
    by_cases hrs : r = s
    · exact hrs ▸ hs
    · exact absurd has (Finset.disjoint_left.1 (hd r s hrs) ha)
  · intro h b hb
    unfold SU at hb ⊢
    exact Finset.image_subset_image (Finset.biUnion_subset_biUnion_of_subset_left _ h) hb

/-- **The face numbers of `K(F, w)` from the tables**, with `r_J(w)` and `N_F(w)`. -/
theorem fv_tab (Q : CoxFactor) {n : ℕ} {ν : Q.B ≃ Fin n} {C : Fin n → Fin n → Z2} {c : Fin n → Bool} {N L R m G : ℕ} {P : Fin N → Fin n → Z2} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
    {lab lm : Fin L → Fin n → Z2} {fl : Fin L → Fin L} {ng : Fin L → Bool} {D : Z2} {cm : Fin L → Fin L → Bool} {ob : Fin R → Finset (Fin L)} {oc : Fin R → Fin R → Bool} {fs : Fin m → Finset (Fin R)}
    (hC : IsCart Q.M ν C) (hP : IsList C P) (hG : GT C gm wd tl) (hL : LT C c P lab lm fl ng D) (hO : OT C c lab fl cm ob oc fs) (hc : ∀ k, Q.chi.colour (ν.symm k) = c k) {iw : Fin G} {T X : Fin R → ℕ}
    (hT : MOK gm lm fl ng ob iw T) (hX : MFX gm lm ob X) {w : Q.G} (hw : IsConj (el Q.cs ν wd iw) w) (top : ℕ) (htop : ∀ j, top < (fs j).card → pcn G T (fs j) / pcn G X (fs j) = 0) (htop' : 0 < fT G fs T X top) :
    let K := Kfw Q.cs Q.chi F16.Refl.SR w
    (∀ k, (K.filter fun A => A.card = k).card = fT G fs T X k) ∧ SG2.rJ Q F16.Refl.SR w = top ∧ SG2.NF Q F16.Refl.SR w = LTJ.sg ((top : ℤ) - 1) * ((∑ k ∈ Finset.range (top + 1), -((-1 : ℤ) ^ k) * (fT G fs T X k : ℤ) : ℤ) : ℚ) := by
  intro K
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hc' : IsCol χ' ν c := hc
  have hst := stab_tab (cs := Q.cs) hC hP hL hO (χ := χ') hc'
  have hne : ∀ r, (ob r).Nonempty := fun r => (hO.2.1 r).1
  have hd : ∀ r s, r ≠ s → Disjoint (ob r) (ob s) := fun r s h => (hO.2.2.2.2.1 r s h).1
  have hsub : ∀ {U V : Finset (Fin R)}, SU ν lab ob U ⊆ SU ν lab ob V ↔ U ⊆ V := su_inj hL hne hd
  have hSi : ∀ {U V : Finset (Fin R)}, SU ν lab ob U = SU ν lab ob V → U = V := fun h => Finset.Subset.antisymm (hsub.1 h.subset) (hsub.1 h.symm.subset)
  have hall : ∀ Y ∈ KeptF Q.chi true w, ∃ j g, Y = PFace Q.chi true (SU ν lab ob (fs j)) g ∧ K2.IsStable χ' true w g (SU ν lab ob (fs j)) := fun Y ⟨S, hS, g, hY, hk⟩ => by
    have h1 := (kept_st χ' hS g w).1 (hY ▸ hk)
    obtain ⟨j, rfl⟩ := (hst S).1 ⟨hS, h1.1⟩
    exact ⟨j, g, hY, h1⟩
  have hall' : ∀ j g, K2.IsStable χ' true w g (SU ν lab ob (fs j)) → PFace Q.chi true (SU ν lab ob (fs j)) g ∈ KeptF Q.chi true w := fun j g h => by
    have h1 := ((hst _).2 ⟨j, rfl⟩).1
    exact ⟨_, h1, g, rfl, (kept_st χ' h1 g w).2 h⟩
  obtain ⟨Θ, hΘ, hΘo⟩ := unitProof_BRIDGE Q.B Q.G Q.M Q.cs Q.irr Q.chi w
  have hfin : (KeptF Q.chi true w).Finite := Set.Finite.of_finite_image (hΘ.image_eq ▸ Finset.finite_toSet _) hΘ.injOn
  let Lf : Finset (Finset (CPFVtx Q.B)) := hfin.toFinset
  have hLf : ∀ X, X ∈ Lf ↔ X ∈ KeptF Q.chi true w := fun X => hfin.mem_toFinset
  have hΘL : Set.BijOn Θ (Lf : Set (Finset (CPFVtx Q.B))) (K : Set (Finset (AtomOf (CPFVtx Q.B)))) := by rw [show (Lf : Set (Finset (CPFVtx Q.B))) = KeptF Q.chi true w from hfin.coe_toFinset]; exact hΘ
  have hΘo' : ∀ X ∈ Lf, ∀ Y ∈ Lf, (X ⊆ Y ↔ Θ X ⊆ Θ Y) := fun X hX Y hY => hΘo X ((hLf X).1 hX) Y ((hLf Y).1 hY)
  have hrts : ∀ U g, rts (PFace Q.chi true (SU ν lab ob U) g) = SU ν lab ob U := fun U g => rts_pf χ' _ g
  have hcard : ∀ j g, K2.IsStable χ' true w g (SU ν lab ob (fs j)) → (Θ (PFace Q.chi true (SU ν lab ob (fs j)) g)).card = (fs j).card := fun j g h => by
    have h2 := atcard hΘL hΘo' (kfw_down Q F16.Refl.SR _) ((hLf _).2 (hall' j g h))
    refine Nat.pow_right_injective le_rfl (h2.trans (Eq.trans ?_ (Finset.card_powerset (fs j))))
    symm
    have hclq := (hO.2.2.2.2.2.1 (fs j)).2 ⟨j, rfl⟩
    refine Finset.card_bij (fun U _ => PFace Q.chi true (SU ν lab ob U) g) (fun U hU => ?_) (fun U _ V _ h => ?_) fun Y hY => ?_
    · have hU := Finset.mem_powerset.1 hU
      obtain ⟨j', hj'⟩ := (hO.2.2.2.2.2.1 U).1 fun r hr s hs hrs => hclq r (hU hr) s (hU hs) hrs
      have h3 := ((hst _).2 ⟨j', rfl⟩).2
      have h4 : K2.IsStable χ' true w g (SU ν lab ob U) := by
        rw [hj'] at hU ⊢
        exact (kept_lam hC hL hc' h3 _ _).2 fun r hr a ha => (kept_lam hC hL hc' h.1 _ _).1 h r (hU hr) a ha
      refine Finset.mem_filter.2 ⟨(hLf _).2 (by rw [hj'] at h4 ⊢; exact hall' j' g h4), fun z hz => ?_⟩
      obtain ⟨b, hb, rfl⟩ := (mem_pf χ' _ _ _).1 hz
      exact (mem_pf χ' _ _ _).2 ⟨b, hsub.2 hU hb, rfl⟩
    · have := congrArg rts h
      rw [hrts, hrts] at this
      exact hSi (Finset.coe_injective this)
    · obtain ⟨hY1, hY2⟩ := Finset.mem_filter.1 hY
      obtain ⟨j', g', rfl, -⟩ := hall Y ((hLf Y).1 hY1)
      have h5 : ∀ b ∈ SU ν lab ob (fs j'), b ∈ SU ν lab ob (fs j) ∧ σ Q.cs g (E1.lamP (Glue.toF16 χ') true b) = σ Q.cs g' (E1.lamP (Glue.toF16 χ') true b) := fun b hb => by
        obtain ⟨b', hb', h6⟩ := (mem_pf χ' _ _ _).1 (hY2 ((mem_pf χ' _ _ _).2 ⟨b, hb, rfl⟩))
        have h7 : b' = b := congrArg CPFVtx.root h6
        have h8 := congrArg CPFVtx.pt h6
        rw [h7] at hb' h8; exact ⟨hb', h8⟩
      refine ⟨fs j', Finset.mem_powerset.2 (hsub.1 fun b hb => (h5 b hb).1), ?_⟩
      exact (pf_eq χ').2 ⟨rfl, fun b hb => (h5 b hb).2.symm⟩
  have cnt : ∀ j, {Y | ∃ g, Y = PFace Q.chi true (SU ν lab ob (fs j)) g ∧ K2.IsStable χ' true w g (SU ν lab ob (fs j))}.ncard = pcn G T (fs j) / pcn G X (fs j) := fun j =>
    cnt_lab hC hG hL hc' ((hst _).2 ⟨j, rfl⟩).2 hT hX hw
  let Kj : Fin m → Finset (Finset (AtomOf (CPFVtx Q.B))) := fun j => K.filter fun A => ∃ g, K2.IsStable χ' true w g (SU ν lab ob (fs j)) ∧ A = Θ (PFace Q.chi true (SU ν lab ob (fs j)) g)
  have hKj : ∀ j, (Kj j).card = pcn G T (fs j) / pcn G X (fs j) := fun j => by
    rw [← cnt j, ← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun Y _ => Θ Y) (fun Y hY => ?_) (fun Y Z hY hZ h => ?_) fun A hA => ?_
    · obtain ⟨g, rfl, h⟩ := hY
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hΘ.mapsTo (hall' j g h), g, h, rfl⟩)
    · obtain ⟨g, rfl, h1⟩ := hY; obtain ⟨g', rfl, h2⟩ := hZ
      exact hΘ.injOn (hall' j g h1) (hall' j g' h2) h
    · obtain ⟨-, g, h, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
      exact ⟨_, ⟨g, rfl, h⟩, rfl⟩
  have key : ∀ k, (K.filter fun A => A.card = k).card = fT G fs T X k := fun k => by
    have h1 : (K.filter fun A => A.card = k) = (Finset.univ.filter fun j => (fs j).card = k).biUnion Kj := by
      ext A
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨Y, hY, rfl⟩ := hΘ.surjOn (Finset.mem_coe.2 h1)
        obtain ⟨j, g, rfl, h3⟩ := hall Y hY
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcard j g h3).symm.trans h2⟩, Finset.mem_filter.2 ⟨h1, g, h3, rfl⟩⟩
      · rintro ⟨j, hj, hA⟩
        obtain ⟨h1, g, h3, rfl⟩ := Finset.mem_filter.1 hA
        exact ⟨h1, (hcard j g h3).trans (Finset.mem_filter.1 hj).2⟩
    rw [h1, Finset.card_biUnion]
    · unfold fT
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by rw [hKj]
    · intro j _ j' _ hjj
      refine Finset.disjoint_left.2 ?_
      intro A hA hA'
      obtain ⟨-, g, h1, rfl⟩ := Finset.mem_filter.1 hA
      obtain ⟨-, g', h2, h3⟩ := Finset.mem_filter.1 hA'
      have h4 := hΘ.injOn (hall' j g h1) (hall' j' g' h2) h3
      have h5 := congrArg rts h4
      rw [hrts, hrts] at h5
      exact hjj (hO.2.2.2.2.2.2 (hSi (Finset.coe_injective h5)))
  have hbig : ∀ k, top < k → fT G fs T X k = 0 := fun k hk => by
    unfold fT
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exact htop j (by omega)
    · rfl
  have hle : ∀ A ∈ K, A.card ≤ top := fun A hA => by
    by_contra h
    have h1 := key A.card
    rw [hbig _ (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    exact h1 hA rfl
  have hsup : K.sup Finset.card = top := by
    refine le_antisymm (Finset.sup_le hle) ?_
    rw [← key top] at htop'
    obtain ⟨A, hA⟩ := Finset.card_pos.1 htop'
    obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
    have := Finset.le_sup (f := Finset.card) hA1; rwa [hA2] at this
  have hrJ : SG2.rJ Q F16.Refl.SR w = top := by
    have h1 := (unitProof_CORR Q F16.Refl.SR w).2.2.2.2.1
    unfold dim at h1
    have h2 : (((Kfw Q.cs Q.chi F16.Refl.SR w).sup Finset.card : ℕ) : ℤ) = top := by exact_mod_cast hsup
    omega
  refine ⟨key, hrJ, ?_⟩
  unfold SG2.NF
  rw [hrJ]
  congr 2
  unfold LCTRE.rchi
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (top + 1)) fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (hle A hA))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2], Finset.sum_const, ← key k, nsmul_eq_mul, mul_comm]

end FV

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The table of the conjugacy classes: `cj` is the conjugation by the simple reflections, `cl` the class, `rp` the representatives, `dp` the distance from the representative. -/
def CT {n G s : ℕ} (C : Fin n → Fin n → Z2) (gm : Fin G → Fin n → Fin n → Z2) (cj : Fin n → Fin G → Fin G) (cl : Fin G → Fin s) (dp : Fin G → ℕ) (rp : Fin s → Fin G) : Prop :=
  (∀ k i m, rf C k (mv (gm i) (rf C k (sr m))) = gm (cj k i) m) ∧ (∀ k i, cl (cj k i) = cl i) ∧ (∀ c, cl (rp c) = c) ∧ ∀ i, i = rp (cl i) ∨ ∃ k, dp (cj k i) < dp i

/-- The `h`-vector of a complex with the face numbers `f` (the list starts with the empty face). -/
def hv (f : List ℕ) : List ℤ := (List.range f.length).map fun k => ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * ((f.length - 1 - i).choose (k - i) : ℤ) * (f.getD i 0 : ℤ)

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
  {C : Fin n → Fin n → Z2} {G s : ℕ} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
  {cj : Fin n → Fin G → Fin G} {cl : Fin G → Fin s} {dp : Fin G → ℕ} {rp : Fin s → Fin G}
set_option linter.unusedSectionVars false

theorem cj_el (hC : IsCart M ν C) (hG : GT C gm wd tl) (hc : CT C gm cj cl dp rp) (k : Fin n) (i : Fin G) : cs.simple (ν.symm k) * el cs ν wd i * (cs.simple (ν.symm k))⁻¹ = el cs ν wd (cj k i) :=
  rep_inj (ν := ν) cs fun m => by rw [cs.inv_simple, repm, repm, ← vec_sr m, rep_vec hC, el_vec hC hG, rep_vec hC, hc.1, vec_sr, el_sr hC hG]

theorem conj_iff (hC : IsCart M ν C) (hG : GT C gm wd tl) (hc : CT C gm cj cl dp rp) (i j : Fin G) : IsConj (el cs ν wd i) (el cs ν wd j) ↔ cl i = cl j := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    have key : ∀ g : W, ∀ i j, g * el cs ν wd i * g⁻¹ = el cs ν wd j → cl i = cl j := fun g => by
      induction g using cs.simple_induction_left with
      | one => intro i j h; rw [one_mul, inv_one, mul_one] at h; rw [el_inj hC hG h]
      | mul_simple_left g b ih =>
        intro i j h
        obtain ⟨k, rfl⟩ := ν.symm.surjective b
        obtain ⟨i', hi'⟩ := el_surj (cs := cs) hC hG (g * el cs ν wd i * g⁻¹)
        rw [ih i i' hi'.symm, ← hc.2.1 k i']
        refine congrArg cl (el_inj (cs := cs) hC hG ?_)
        rw [← cj_el hC hG hc, hi', ← h]; group
    exact key g i j hg
  · have key : ∀ d i, dp i ≤ d → IsConj (el cs ν wd (rp (cl i))) (el cs ν wd i) := fun d => by
      induction d with
      | zero =>
        intro i hi
        rcases hc.2.2.2 i with h | ⟨k, h⟩
        · rw [← h]
        · omega
      | succ d ih =>
        intro i hi
        rcases hc.2.2.2 i with h | ⟨k, h⟩
        · rw [← h]
        · have h1 := ih (cj k i) (by omega)
          rw [hc.2.1] at h1
          exact h1.trans (isConj_iff.2 ⟨cs.simple (ν.symm k), cj_el hC hG hc k i⟩).symm
    intro h
    have h1 := key _ i le_rfl
    rw [h] at h1
    exact h1.symm.trans (key _ j le_rfl)

/-- The conjugacy classes by the table. -/
theorem cls (cs : CoxeterSystem M W) (hC : IsCart M ν C) (hG : GT C gm wd tl) (hc : CT C gm cj cl dp rp) :
    ∃ κ : W → Fin s, (∀ g h, IsConj g h ↔ κ g = κ h) ∧ (∀ i, κ (el cs ν wd i) = cl i) ∧ (∀ g, IsConj (el cs ν wd (rp (κ g))) g) ∧ ∀ c, {g | κ g = c}.ncard = (Finset.univ.filter fun i => cl i = c).card := by
  let e : Fin G ≃ W := Equiv.ofBijective (el cs ν wd) ⟨el_inj hC hG, el_surj hC hG⟩
  have he : ∀ i, el cs ν wd i = e i := fun i => rfl
  refine ⟨fun g => cl (e.symm g), fun g h => ?_, fun i => by beta_reduce; rw [he, e.symm_apply_apply], fun g => ?_, fun c => ?_⟩
  · have h1 := conj_iff (cs := cs) hC hG hc (e.symm g) (e.symm h)
    rwa [he, he, e.apply_symm_apply, e.apply_symm_apply] at h1
  · have h1 := (conj_iff (cs := cs) hC hG hc (rp (cl (e.symm g))) (e.symm g)).2 (hc.2.2.1 _)
    rwa [he (e.symm g), e.apply_symm_apply] at h1
  · rw [← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun i _ => e i) (fun i hi => ?_) (fun i j _ _ h => e.injective h) fun g hg => ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    · change cl (e.symm (e i)) = c; rw [e.symm_apply_apply]; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)

/-- The product of `-1` with an element of the list. -/
theorem neg_el (hC : IsCart M ν C) (hG : GT C gm wd tl) {z : W} (hz : ∀ v, σ cs z v = -v) {i j : Fin G} (h : ∀ k, -gm i k = gm j k) : z * el cs ν wd i = el cs ν wd j :=
  rep_inj (ν := ν) cs fun k => by rw [repm, hz, el_sr hC hG, el_sr hC hG, ← vec_neg, h]
end

/-- One row of the table: the face numbers for the class with the masks `T`. -/
def RW {R m : ℕ} (G : ℕ) (fs : Fin m → Finset (Fin R)) (T X : Fin R → ℕ) (f : List ℕ) (N : ℕ) : Prop :=
  0 < f.length ∧ (∀ j, f.length - 1 < (fs j).card → pcn G T (fs j) / pcn G X (fs j) = 0) ∧ 0 < fT G fs T X (f.length - 1) ∧ (∀ k : Fin f.length, fT G fs T X k = f.getD k 0) ∧
    ∑ k ∈ Finset.range f.length, -((-1 : ℤ) ^ k) * (fT G fs T X k : ℤ) = (-1) ^ (f.length) * N
instance {R m : ℕ} (G : ℕ) (fs : Fin m → Finset (Fin R)) (T X : Fin R → ℕ) (f : List ℕ) (N : ℕ) : Decidable (RW G fs T X f N) := by unfold RW; infer_instance

section FV
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP

theorem row (Q : CoxFactor) {n : ℕ} {ν : Q.B ≃ Fin n} {C : Fin n → Fin n → Z2} {c : Fin n → Bool} {N L R m G : ℕ} {P : Fin N → Fin n → Z2} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
    {lab lm : Fin L → Fin n → Z2} {fl : Fin L → Fin L} {ng : Fin L → Bool} {D : Z2} {cm : Fin L → Fin L → Bool} {ob : Fin R → Finset (Fin L)} {oc : Fin R → Fin R → Bool} {fs : Fin m → Finset (Fin R)}
    (hC : IsCart Q.M ν C) (hP : IsList C P) (hG : GT C gm wd tl) (hL : LT C c P lab lm fl ng D) (hO : OT C c lab fl cm ob oc fs) (hc : ∀ k, Q.chi.colour (ν.symm k) = c k) {iw : Fin G} {T X : Fin R → ℕ}
    (hT : MOK gm lm fl ng ob iw T) (hX : MFX gm lm ob X) {w : Q.G} (hw : IsConj (el Q.cs ν wd iw) w) {f : List ℕ} {Nn : ℕ} (h : RW G fs T X f Nn) :
    (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR w).filter fun A => A.card = k).card = f.getD k 0) ∧ SG2.rJ Q F16.Refl.SR w = f.length - 1 ∧ SG2.NF Q F16.Refl.SR w = Nn := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨a, b, d⟩ := fv_tab Q hC hP hG hL hO hc hT hX hw (f.length - 1) h1 h2
  refine ⟨fun k => (a k).trans ?_, by rw [b]; omega, ?_⟩
  · by_cases hk : k < f.length
    · exact h3 ⟨k, hk⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      unfold fT
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · exact h1 j (by omega)
      · rfl
  · rw [d, show f.length - 1 + 1 = f.length by omega, h4]
    unfold LTJ.sg
    obtain ⟨m, hm⟩ : ∃ m, f.length = m + 1 := ⟨f.length - 1, by omega⟩
    rw [hm, show ((m + 1 - 1 : ℕ) : ℤ) - 1 = (m : ℤ) + -1 by push_cast; ring, zpow_add, zpow_natCast]
    push_cast
    have h5 : ((-1 : ℚ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    simp only [zpow_neg, zpow_one, inv_neg, inv_one, Units.val_neg, Units.val_one]
    push_cast
    linear_combination (Nn : ℚ) * h5

end FV

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

def gA3 : Fin 24 → Fin 3 → Fin 3 → Z2 := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 0], ![1, 1, 0], ![0, 0, 1]], ![![1, 1, 0], ![0, -1, 0], ![0, 1, 1]], ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]], ![![-1, -1, 0], ![1, 0, 0], ![0, 1, 1]], ![![-1, 0, 0], ![1, 1, 1], ![0, 0, -1]], ![![0, 1, 0], ![-1, -1, 0], ![1, 1, 1]], ![![1, 1, 1], ![0, -1, -1], ![0, 1, 0]], ![![1, 1, 0], ![0, 0, 1], ![0, -1, -1]], ![![0, -1, 0], ![-1, 0, 0], ![1, 1, 1]], ![![-1, -1, -1], ![1, 0, 0], ![0, 1, 0]], ![![-1, -1, 0], ![1, 1, 1], ![0, -1, -1]], ![![0, 1, 1], ![-1, -1, -1], ![1, 1, 0]], ![![1, 1, 1], ![0, 0, -1], ![0, -1, 0]], ![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]], ![![0, -1, -1], ![-1, 0, 0], ![1, 1, 0]], ![![-1, -1, -1], ![1, 1, 0], ![0, -1, 0]], ![![0, -1, 0], ![0, 1, 1], ![-1, -1, -1]], ![![0, 0, 1], ![-1, -1, -1], ![1, 0, 0]], ![![0, 1, 1], ![0, 0, -1], ![-1, -1, 0]], ![![0, 0, -1], ![-1, -1, 0], ![1, 0, 0]], ![![0, -1, -1], ![0, 1, 0], ![-1, -1, 0]], ![![0, 0, 1], ![0, -1, -1], ![-1, 0, 0]], ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]]
def wA3 : Fin 24 → List (Fin 3) := ![[], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [1, 2], [0, 1, 0], [2, 1, 0], [1, 2, 0], [2, 0, 1], [1, 2, 1], [0, 1, 2], [2, 0, 1, 0], [1, 2, 1, 0], [0, 1, 2, 0], [1, 2, 0, 1], [0, 1, 2, 1], [1, 2, 0, 1, 0], [0, 1, 2, 1, 0], [0, 1, 2, 0, 1], [0, 1, 2, 0, 1, 0]]
def tmA3 : Fin 3 → Fin 24 → Fin 24 := ![![1, 0, 6, 5, 9, 3, 2, 12, 14, 4, 15, 17, 7, 19, 8, 10, 21, 11, 22, 13, 23, 16, 18, 20], ![2, 4, 0, 8, 1, 11, 9, 13, 3, 6, 16, 5, 18, 7, 17, 20, 10, 14, 12, 22, 15, 23, 19, 21], ![3, 5, 7, 0, 10, 1, 12, 2, 13, 15, 4, 16, 6, 8, 19, 9, 11, 21, 20, 14, 18, 17, 23, 22]]
def jA3 : Fin 3 → Fin 24 → Fin 24 := ![![0, 1, 9, 3, 6, 5, 4, 15, 17, 2, 12, 14, 10, 21, 11, 7, 19, 8, 23, 16, 22, 13, 20, 18], ![0, 9, 2, 13, 6, 18, 4, 8, 7, 1, 20, 12, 11, 3, 22, 16, 15, 19, 5, 17, 10, 21, 14, 23], ![0, 1, 13, 3, 16, 5, 19, 8, 7, 21, 11, 10, 14, 2, 12, 17, 4, 15, 23, 6, 22, 9, 20, 18]]
def clA3 : Fin 24 → Fin 5 := ![0, 2, 2, 2, 3, 1, 3, 3, 3, 2, 4, 4, 4, 2, 4, 3, 3, 3, 1, 3, 4, 2, 4, 1]
def dpA3 : Fin 24 → ℕ := ![0, 0, 2, 4, 1, 0, 0, 4, 3, 1, 2, 1, 1, 3, 0, 3, 2, 2, 1, 1, 2, 2, 1, 2]
def rpA3 : Fin 5 → Fin 24 := ![0, 5, 1, 6, 14]
def lbA3p : Fin 9 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
def lmA3p : Fin 9 → Fin 3 → Z2 := ![![3, 2, 1], ![-2, -4, -2], ![1, 2, 3], ![1, -2, -1], ![-1, -2, 1], ![2, 0, 2], ![-3, -2, -1], ![2, 4, 2], ![-1, -2, -3]]
def flA3p : Fin 9 → Fin 9 := ![3, 7, 4, 0, 2, 5, 6, 1, 8]
def ngA3p : Fin 9 → Bool := ![false, false, false, false, false, false, true, false, true]
def cmA3p : Fin 9 → Fin 9 → Bool := ![![false, false, true, true, false, true, false, true, true], ![false, false, false, true, true, false, true, false, true], ![true, false, false, false, true, true, true, true, false], ![true, true, false, false, true, true, false, false, true], ![false, true, true, true, false, true, true, false, false], ![true, false, true, true, true, false, false, false, false], ![false, true, true, false, true, false, false, true, true], ![true, false, true, false, false, false, true, false, true], ![true, true, false, true, false, false, true, true, false]]
def obA3p : Fin 5 → Finset (Fin 9) := ![{0, 3}, {2, 4}, {5}, {6}, {8}]
def ocA3p : Fin 5 → Fin 5 → Bool := ![![false, false, true, false, true], ![false, false, true, true, false], ![true, true, false, false, false], ![false, true, false, false, true], ![true, false, false, true, false]]
def fsA3p : Fin 11 → Finset (Fin 5) := ![∅, {0}, {1}, {2}, {3}, {4}, {0, 2}, {0, 4}, {1, 2}, {1, 3}, {3, 4}]
def okA3p : Fin 5 → Fin 5 → ℕ := ![![0, 0, 0, 16777215, 16777215], ![13893675, 13893675, 14477115, 0, 0], ![43, 13893632, 0, 16223760, 38655], ![0, 0, 0, 11633664, 599], ![0, 0, 8676897, 0, 0]]
def fxA3p : Fin 5 → ℕ := ![9, 3, 270849, 8589, 599]
def lbA3q : Fin 9 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
def lmA3q : Fin 9 → Fin 3 → Z2 := ![![-3, -2, -1], ![2, 4, 2], ![-1, -2, -3], ![-1, 2, 1], ![1, 2, -1], ![-2, 0, -2], ![3, 2, 1], ![-2, -4, -2], ![1, 2, 3]]
def flA3q : Fin 9 → Fin 9 := ![6, 5, 8, 4, 3, 1, 0, 7, 2]
def ngA3q : Fin 9 → Bool := ![false, false, false, false, false, false, false, true, false]
def cmA3q : Fin 9 → Fin 9 → Bool := ![![false, false, true, true, false, true, false, true, true], ![false, false, false, true, true, false, true, false, true], ![true, false, false, false, true, true, true, true, false], ![true, true, false, false, true, true, false, false, true], ![false, true, true, true, false, true, true, false, false], ![true, false, true, true, true, false, false, false, false], ![false, true, true, false, true, false, false, true, true], ![true, false, true, false, false, false, true, false, true], ![true, true, false, true, false, false, true, true, false]]
def obA3q : Fin 2 → Finset (Fin 9) := ![{3, 4}, {7}]
def ocA3q : Fin 2 → Fin 2 → Bool := ![![false, false], ![false, false]]
def fsA3q : Fin 3 → Finset (Fin 2) := ![∅, {0}, {1}]
def okA3q : Fin 5 → Fin 2 → ℕ := ![![0, 16777215], ![583440, 13893675], ![34320, 13893675], ![0, 0], ![0, 0]]
def fxA3q : Fin 2 → ℕ := ![2097153, 43]

def gB3 : Fin 48 → Fin 3 → Fin 3 → Z2 := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 0], ![1, 1, 0], ![0, 0, 1]], ![![1, 1, 0], ![0, -1, 0], ![0, r2, 1]], ![![1, 0, 0], ![0, 1, r2], ![0, 0, -1]], ![![-1, -1, 0], ![1, 0, 0], ![0, r2, 1]], ![![-1, 0, 0], ![1, 1, r2], ![0, 0, -1]], ![![0, 1, 0], ![-1, -1, 0], ![r2, r2, 1]], ![![1, 1, r2], ![0, -1, -r2], ![0, r2, 1]], ![![1, 1, 0], ![0, 1, r2], ![0, -r2, -1]], ![![0, -1, 0], ![-1, 0, 0], ![r2, r2, 1]], ![![-1, -1, -r2], ![1, 0, 0], ![0, r2, 1]], ![![-1, -1, 0], ![1, 2, r2], ![0, -r2, -1]], ![![0, 1, r2], ![-1, -1, -r2], ![r2, r2, 1]], ![![1, 2, r2], ![0, -1, -r2], ![0, 0, 1]], ![![0, 1, 0], ![1, 1, r2], ![-r2, -r2, -1]], ![![1, 1, r2], ![0, 1, 0], ![0, -r2, -1]], ![![0, -1, -r2], ![-1, 0, 0], ![r2, r2, 1]], ![![-1, -2, -r2], ![1, 1, 0], ![0, 0, 1]], ![![0, -1, 0], ![1, 2, r2], ![-r2, -r2, -1]], ![![-1, -1, -r2], ![1, 2, r2], ![0, -r2, -1]], ![![0, 1, r2], ![-1, -2, -r2], ![r2, r2, 1]], ![![1, 2, r2], ![-1, -1, -r2], ![0, 0, 1]], ![![1, 2, r2], ![0, -1, 0], ![0, 0, -1]], ![![0, 1, r2], ![1, 1, 0], ![-r2, -r2, -1]], ![![0, -1, -r2], ![-1, -1, 0], ![r2, r2, 1]], ![![-1, -2, -r2], ![0, 1, 0], ![0, 0, 1]], ![![-1, -2, -r2], ![1, 1, r2], ![0, 0, -1]], ![![0, -1, -r2], ![1, 2, r2], ![-r2, -r2, -1]], ![![1, 1, r2], ![-1, -2, -r2], ![0, r2, 1]], ![![0, 1, 0], ![-1, -2, -r2], ![r2, r2, 1]], ![![1, 2, r2], ![-1, -1, 0], ![0, 0, -1]], ![![0, 1, r2], ![1, 0, 0], ![-r2, -r2, -1]], ![![-1, -1, -r2], ![0, -1, 0], ![0, r2, 1]], ![![0, -1, 0], ![-1, -1, -r2], ![r2, r2, 1]], ![![-1, -2, -r2], ![0, 1, r2], ![0, 0, -1]], ![![0, -1, -r2], ![1, 1, r2], ![-r2, -r2, -1]], ![![1, 1, 0], ![-1, -2, -r2], ![0, r2, 1]], ![![1, 1, r2], ![-1, 0, 0], ![0, -r2, -1]], ![![0, 1, 0], ![1, 0, 0], ![-r2, -r2, -1]], ![![-1, -1, 0], ![0, -1, -r2], ![0, r2, 1]], ![![-1, -1, -r2], ![0, 1, r2], ![0, -r2, -1]], ![![0, -1, 0], ![1, 1, 0], ![-r2, -r2, -1]], ![![1, 0, 0], ![-1, -1, -r2], ![0, 0, 1]], ![![1, 1, 0], ![-1, 0, 0], ![0, -r2, -1]], ![![-1, 0, 0], ![0, -1, -r2], ![0, 0, 1]], ![![-1, -1, 0], ![0, 1, 0], ![0, -r2, -1]], ![![1, 0, 0], ![-1, -1, 0], ![0, 0, -1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]]
def wB3 : Fin 48 → List (Fin 3) := ![[], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [1, 2], [0, 1, 0], [2, 1, 0], [1, 2, 0], [2, 0, 1], [1, 2, 1], [0, 1, 2], [2, 1, 2], [2, 0, 1, 0], [1, 2, 1, 0], [0, 1, 2, 0], [2, 1, 2, 0], [1, 2, 0, 1], [0, 1, 2, 1], [2, 1, 2, 1], [2, 0, 1, 2], [1, 2, 0, 1, 0], [0, 1, 2, 1, 0], [2, 1, 2, 1, 0], [2, 0, 1, 2, 0], [0, 1, 2, 0, 1], [2, 1, 2, 0, 1], [2, 0, 1, 2, 1], [1, 2, 0, 1, 2], [0, 1, 2, 0, 1, 0], [2, 1, 2, 0, 1, 0], [2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 2, 0], [2, 0, 1, 2, 0, 1], [1, 2, 0, 1, 2, 1], [2, 1, 2, 0, 1, 2], [2, 0, 1, 2, 0, 1, 0], [1, 2, 0, 1, 2, 1, 0], [2, 1, 2, 0, 1, 2, 0], [1, 2, 0, 1, 2, 0, 1], [2, 1, 2, 0, 1, 2, 1], [1, 2, 0, 1, 2, 0, 1, 0], [2, 1, 2, 0, 1, 2, 1, 0], [2, 1, 2, 0, 1, 2, 0, 1], [2, 1, 2, 0, 1, 2, 0, 1, 0]]
def tmB3 : Fin 3 → Fin 48 → Fin 48 := ![![1, 0, 6, 5, 9, 3, 2, 12, 14, 4, 16, 18, 7, 21, 8, 23, 10, 25, 11, 27, 28, 13, 30, 15, 32, 17, 34, 19, 20, 36, 22, 37, 24, 39, 26, 40, 29, 31, 43, 33, 35, 45, 44, 38, 42, 41, 47, 46], ![2, 4, 0, 8, 1, 11, 9, 13, 3, 6, 17, 5, 20, 7, 18, 22, 24, 10, 14, 26, 12, 28, 15, 31, 16, 32, 19, 35, 21, 33, 37, 23, 25, 29, 40, 27, 42, 30, 41, 44, 34, 38, 36, 46, 39, 47, 43, 45], ![3, 5, 7, 0, 10, 1, 12, 2, 15, 16, 4, 19, 6, 22, 23, 8, 9, 26, 27, 11, 29, 30, 13, 14, 33, 34, 17, 18, 36, 20, 21, 38, 39, 24, 25, 41, 28, 43, 31, 32, 45, 35, 46, 37, 47, 40, 42, 44]]
def jB3 : Fin 3 → Fin 48 → Fin 48 := ![![0, 1, 9, 3, 6, 5, 4, 16, 18, 2, 12, 14, 10, 25, 11, 27, 7, 21, 8, 23, 32, 17, 34, 19, 28, 13, 30, 15, 24, 39, 26, 40, 20, 36, 22, 37, 33, 35, 45, 29, 31, 43, 42, 41, 44, 38, 46, 47], ![0, 9, 2, 13, 6, 20, 4, 8, 7, 1, 24, 12, 11, 3, 28, 15, 17, 16, 21, 33, 5, 18, 22, 37, 10, 25, 29, 42, 14, 26, 31, 30, 32, 19, 44, 36, 35, 23, 46, 40, 39, 43, 27, 41, 34, 45, 38, 47], ![0, 1, 15, 3, 19, 5, 23, 8, 7, 27, 11, 10, 14, 13, 12, 2, 18, 17, 16, 4, 38, 21, 22, 6, 41, 25, 26, 9, 43, 31, 30, 29, 45, 35, 34, 33, 37, 36, 20, 40, 39, 24, 42, 28, 44, 32, 46, 47]]
def clB3 : Fin 48 → Fin 10 := ![0, 4, 4, 2, 6, 5, 6, 7, 7, 4, 9, 9, 9, 2, 9, 4, 7, 7, 7, 6, 5, 7, 3, 6, 9, 2, 8, 4, 9, 8, 8, 8, 5, 6, 3, 6, 6, 6, 5, 8, 8, 9, 4, 9, 3, 5, 5, 1]
def dpB3 : Fin 48 → ℕ := ![0, 0, 2, 0, 1, 0, 0, 1, 0, 1, 2, 3, 3, 1, 3, 3, 2, 3, 1, 2, 1, 2, 0, 1, 1, 2, 2, 2, 2, 1, 3, 2, 2, 3, 1, 3, 3, 2, 2, 0, 1, 0, 3, 1, 2, 3, 3, 0]
def rpB3 : Fin 10 → Fin 48 := ![0, 47, 3, 22, 1, 5, 6, 8, 39, 41]
def lbB3p : Fin 12 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, r2], ![0, r2, 1], ![1, 1, r2], ![r2, r2, 1], ![1, 2, r2], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
def lmB3p : Fin 12 → Fin 3 → Z2 := ![![2, 2, r2], ![-2, -4, ⟨0, -2⟩], ![r2, ⟨0, 2⟩, 3], ![0, -2, -r2], ![0, 0, r2], ![-r2, ⟨0, -2⟩, -1], ![2, 2, ⟨0, 2⟩], ![r2, 0, 1], ![0, -2, 0], ![-2, -2, -r2], ![2, 4, ⟨0, 2⟩], ![-r2, ⟨0, -2⟩, -3]]
def flB3p : Fin 12 → Fin 12 := ![3, 10, 5, 0, 4, 2, 8, 7, 6, 9, 1, 11]
def ngB3p : Fin 12 → Bool := ![false, false, false, false, false, false, false, false, false, true, false, true]
def cmB3p : Fin 12 → Fin 12 → Bool := ![![false, false, true, true, false, false, true, true, false, false, true, true], ![false, false, false, true, false, true, false, false, false, true, false, true], ![true, false, false, false, true, false, true, false, false, true, true, false], ![true, true, false, false, false, true, false, true, true, false, false, true], ![false, false, true, false, false, true, true, true, true, true, false, false], ![false, true, false, true, true, false, false, false, true, true, false, false], ![true, false, true, false, true, false, false, true, false, false, false, false], ![true, false, false, true, true, false, true, false, true, false, false, false], ![false, false, false, true, true, true, false, true, false, false, false, false], ![false, true, true, false, true, true, false, false, false, false, true, true], ![true, false, true, false, false, false, false, false, false, true, false, true], ![true, true, false, true, false, false, false, false, false, true, true, false]]
def obB3p : Fin 5 → Finset (Fin 12) := ![{0, 3}, {4}, {7}, {9}, {11}]
def ocB3p : Fin 5 → Fin 5 → Bool := ![![false, false, true, false, true], ![false, false, true, true, false], ![true, true, false, false, false], ![false, true, false, false, true], ![true, false, false, true, false]]
def fsB3p : Fin 11 → Finset (Fin 5) := ![∅, {0}, {1}, {2}, {3}, {4}, {0, 2}, {0, 4}, {1, 2}, {1, 3}, {3, 4}]
def okB3p : Fin 10 → Fin 5 → ℕ := ![![0, 0, 0, 281474976710655, 281474976710655], ![0, 281474976710655, 281474976710655, 0, 0], ![0, 233114825793579, 0, 272194758439407, 0], ![0, 278955280739775, 0, 195184826556813, 0], ![233096465088555, 0, 0, 9280218271248, 280824289236735], ![233096465088555, 233114825793579, 242869688452923, 0, 0], ![0, 0, 0, 0, 257560598807127], ![0, 0, 0, 195184826556813, 0], ![0, 2519695970880, 0, 0, 0], ![0, 0, 1151524679808, 0, 0]]
def fxB3p : Fin 5 → ℕ := ![9, 21990268346371, 4544075432449, 4235661, 599]
def lbB3q : Fin 12 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, r2], ![0, r2, 1], ![1, 1, r2], ![r2, r2, 1], ![1, 2, r2], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
def lmB3q : Fin 12 → Fin 3 → Z2 := ![![-2, -2, -r2], ![2, 4, ⟨0, 2⟩], ![-r2, ⟨0, -2⟩, -3], ![0, 2, r2], ![0, 0, -r2], ![r2, ⟨0, 2⟩, 1], ![-2, -2, ⟨0, -2⟩], ![-r2, 0, -1], ![0, 2, 0], ![2, 2, r2], ![-2, -4, ⟨0, -2⟩], ![r2, ⟨0, 2⟩, 3]]
def flB3q : Fin 12 → Fin 12 := ![9, 6, 11, 4, 3, 7, 1, 5, 8, 0, 10, 2]
def ngB3q : Fin 12 → Bool := ![false, false, false, false, false, false, false, false, false, false, true, false]
def cmB3q : Fin 12 → Fin 12 → Bool := ![![false, false, true, true, false, false, true, true, false, false, true, true], ![false, false, false, true, false, true, false, false, false, true, false, true], ![true, false, false, false, true, false, true, false, false, true, true, false], ![true, true, false, false, false, true, false, true, true, false, false, true], ![false, false, true, false, false, true, true, true, true, true, false, false], ![false, true, false, true, true, false, false, false, true, true, false, false], ![true, false, true, false, true, false, false, true, false, false, false, false], ![true, false, false, true, true, false, true, false, true, false, false, false], ![false, false, false, true, true, true, false, true, false, false, false, false], ![false, true, true, false, true, true, false, false, false, false, true, true], ![true, false, true, false, false, false, false, false, false, true, false, true], ![true, true, false, true, false, false, false, false, false, true, true, false]]
def obB3q : Fin 2 → Finset (Fin 12) := ![{8}, {10}]
def ocB3q : Fin 2 → Fin 2 → Bool := ![![false, false], ![false, false]]
def fsB3q : Fin 3 → Finset (Fin 2) := ![∅, {0}, {1}]
def okB3q : Fin 10 → Fin 2 → ℕ := ![![0, 281474976710655], ![281474976710655, 0], ![0, 233114825793579], ![195184826556813, 0], ![9210557433360, 233096465088555], ![9210557433360, 233096465088555], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]
def fxB3q : Fin 2 → ℕ := ![35184405676033, 43]

/-- face numbers for `J = {1, 3}`, for `J = {2}`, and the numbers `N_F`. -/
def fA3p : Fin 5 → List ℕ := ![[1, 8, 12], [1, 12, 16], [1, 8, 10], [1, 2], [1, 2]]
def fA3q : Fin 5 → List ℕ := ![[1, 6], [1, 6], [1, 4], [1], [1]]
def nA3 : Fin 5 → ℕ := ![5, 5, 3, 1, 1]
theorem hGA3 : GT (fun k l => ct (mA3 k l)) gA3 wA3 tmA3 := by unfold GT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hKA3 : CT (fun k l => ct (mA3 k l)) gA3 jA3 clA3 dpA3 rpA3 := by unfold CT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hLA3p : LT (fun k l => ct (mA3 k l)) ![true, false, true] pA3 lbA3p lmA3p flA3p ngA3p 4 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hOA3p : OT (fun k l => ct (mA3 k l)) ![true, false, true] lbA3p flA3p cmA3p obA3p ocA3p fsA3p := by unfold OT; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hXA3p : MFX gA3 lmA3p obA3p fxA3p := by decide +kernel
theorem hMA3p : ∀ c, MOK gA3 lmA3p flA3p ngA3p obA3p (rpA3 c) (okA3p c) := by decide +kernel
theorem hRA3p : ∀ c, RW 24 fsA3p (okA3p c) fxA3p (fA3p c) (nA3 c) := by decide +kernel
theorem hLA3q : LT (fun k l => ct (mA3 k l)) ![false, true, false] pA3 lbA3q lmA3q flA3q ngA3q 4 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hOA3q : OT (fun k l => ct (mA3 k l)) ![false, true, false] lbA3q flA3q cmA3q obA3q ocA3q fsA3q := by unfold OT; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hXA3q : MFX gA3 lmA3q obA3q fxA3q := by decide +kernel
theorem hMA3q : ∀ c, MOK gA3 lmA3q flA3q ngA3q obA3q (rpA3 c) (okA3q c) := by decide +kernel
theorem hRA3q : ∀ c, RW 24 fsA3q (okA3q c) fxA3q (fA3q c) (nA3 c) := by decide +kernel

/-- face numbers for `J = {1, 3}`, for `J = {2}`, and the numbers `N_F`. -/
def fB3p : Fin 10 → List ℕ := ![[1, 14, 24], [1, 14, 24], [1, 6, 8], [1, 6, 8], [1, 10, 12], [1, 10, 12], [1, 2], [1, 2], [1, 2], [1, 2]]
def fB3q : Fin 10 → List ℕ := ![[1, 12], [1, 12], [1, 4], [1, 4], [1, 4], [1, 4], [1], [1], [1], [1]]
def nB3 : Fin 10 → ℕ := ![11, 11, 3, 3, 3, 3, 1, 1, 1, 1]
theorem hGB3 : GT (fun k l => ct (mB3 k l)) gB3 wB3 tmB3 := by unfold GT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hKB3 : CT (fun k l => ct (mB3 k l)) gB3 jB3 clB3 dpB3 rpB3 := by unfold CT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hLB3p : LT (fun k l => ct (mB3 k l)) ![true, false, true] pB3 lbB3p lmB3p flB3p ngB3p 2 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hOB3p : OT (fun k l => ct (mB3 k l)) ![true, false, true] lbB3p flB3p cmB3p obB3p ocB3p fsB3p := by unfold OT; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hXB3p : MFX gB3 lmB3p obB3p fxB3p := by decide +kernel
theorem hMB3p : ∀ c, MOK gB3 lmB3p flB3p ngB3p obB3p (rpB3 c) (okB3p c) := by decide +kernel
theorem hRB3p : ∀ c, RW 48 fsB3p (okB3p c) fxB3p (fB3p c) (nB3 c) := by decide +kernel
theorem hLB3q : LT (fun k l => ct (mB3 k l)) ![false, true, false] pB3 lbB3q lmB3q flB3q ngB3q 2 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hOB3q : OT (fun k l => ct (mB3 k l)) ![false, true, false] lbB3q flB3q cmB3q obB3q ocB3q fsB3q := by unfold OT; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hXB3q : MFX gB3 lmB3q obB3q fxB3q := by decide +kernel
theorem hMB3q : ∀ c, MOK gB3 lmB3q flB3q ngB3q obB3q (rpB3 c) (okB3q c) := by decide +kernel
theorem hRB3q : ∀ c, RW 48 fsB3q (okB3q c) fxB3q (fB3q c) (nB3 c) := by decide +kernel

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

theorem wd_el {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n} {C : Fin n → Fin n → Z2} {G : ℕ} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
    (hC : IsCart M ν C) (hG : GT C gm wd tl) {i₀ : Fin G} (h0 : wd i₀ = []) (l : List (Fin n)) : cs.wordProd (l.map ν.symm) = el cs ν wd (l.foldr tl i₀) := by
  induction l with
  | nil => unfold el; rw [List.foldr_nil, h0]
  | cons k l ih => rw [List.map_cons, cs.wordProd_cons, ih, el_mul hC hG, List.foldr_cons]

section FV
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP

/-- All conjugacy classes of `A₃` and `B₃`, both colourings (`J` the class of the colour `true`). -/
def UNIT_TAB3 : Prop :=
  (∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 3), (∀ k l, Q.M (ν.symm k) (ν.symm l) = mA3 k l) →
    let s₁ := Q.cs.simple (ν.symm 0); let s₂ := Q.cs.simple (ν.symm 1); let s₃ := Q.cs.simple (ν.symm 2)
    ∃ κ : Q.G → Fin 5, (∀ g h, IsConj g h ↔ κ g = κ h) ∧ (∀ c, {g | κ g = c}.ncard = ![1, 3, 6, 8, 6] c) ∧
      (κ 1 = 0 ∧ κ (s₁ * s₃) = 1 ∧ κ s₁ = 2 ∧ κ (s₁ * s₂) = 3 ∧ κ (s₁ * s₂ * s₃) = 4) ∧
      ((∀ k, Q.chi.colour (ν.symm k) = ![true, false, true] k) → ∀ g,
        (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR g).filter fun A => A.card = k).card = ((![[1, 8, 12], [1, 12, 16], [1, 8, 10], [1, 2], [1, 2]] : Fin 5 → List ℕ) (κ g)).getD k 0) ∧
        SG2.rJ Q F16.Refl.SR g = (![2, 2, 2, 1, 1] : Fin 5 → ℤ) (κ g) ∧ SG2.NF Q F16.Refl.SR g = (![5, 5, 3, 1, 1] : Fin 5 → ℚ) (κ g)) ∧
      ((∀ k, Q.chi.colour (ν.symm k) = ![false, true, false] k) → ∀ g,
        (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR g).filter fun A => A.card = k).card = ((![[1, 6], [1, 6], [1, 4], [1], [1]] : Fin 5 → List ℕ) (κ g)).getD k 0) ∧
        SG2.rJ Q F16.Refl.SR g = (![1, 1, 1, 0, 0] : Fin 5 → ℤ) (κ g) ∧ SG2.NF Q F16.Refl.SR g = (![5, 5, 3, 1, 1] : Fin 5 → ℚ) (κ g))) ∧
  (∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 3), (∀ k l, Q.M (ν.symm k) (ν.symm l) = mB3 k l) →
    let s₁ := Q.cs.simple (ν.symm 0); let s₂ := Q.cs.simple (ν.symm 1); let s₃ := Q.cs.simple (ν.symm 2)
    ∃ κ : Q.G → Fin 10, (∀ g h, IsConj g h ↔ κ g = κ h) ∧ (∀ c, {g | κ g = c}.ncard = ![1, 1, 3, 3, 6, 6, 8, 6, 6, 8] c) ∧
      (κ 1 = 0 ∧ (∃ z, (∀ v, σ Q.cs z v = -v) ∧ κ z = 1 ∧ κ (z * (s₂ * s₃)) = 8 ∧ κ (z * (s₁ * s₂)) = 9) ∧ κ s₃ = 2 ∧ κ (s₃ * (s₂ * s₃ * s₂)) = 3 ∧ κ s₁ = 4 ∧ κ (s₁ * s₃) = 5 ∧ κ (s₁ * s₂) = 6 ∧ κ (s₂ * s₃) = 7) ∧
      ((∀ k, Q.chi.colour (ν.symm k) = ![true, false, true] k) → ∀ g,
        (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR g).filter fun A => A.card = k).card =
          ((![[1, 14, 24], [1, 14, 24], [1, 6, 8], [1, 6, 8], [1, 10, 12], [1, 10, 12], [1, 2], [1, 2], [1, 2], [1, 2]] : Fin 10 → List ℕ) (κ g)).getD k 0) ∧
        SG2.rJ Q F16.Refl.SR g = (![2, 2, 2, 2, 2, 2, 1, 1, 1, 1] : Fin 10 → ℤ) (κ g) ∧ SG2.NF Q F16.Refl.SR g = (![11, 11, 3, 3, 3, 3, 1, 1, 1, 1] : Fin 10 → ℚ) (κ g)) ∧
      ((∀ k, Q.chi.colour (ν.symm k) = ![false, true, false] k) → ∀ g,
        (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR g).filter fun A => A.card = k).card = ((![[1, 12], [1, 12], [1, 4], [1, 4], [1, 4], [1, 4], [1], [1], [1], [1]] : Fin 10 → List ℕ) (κ g)).getD k 0) ∧
        SG2.rJ Q F16.Refl.SR g = (![1, 1, 1, 1, 1, 1, 0, 0, 0, 0] : Fin 10 → ℤ) (κ g) ∧ SG2.NF Q F16.Refl.SR g = (![11, 11, 3, 3, 3, 3, 1, 1, 1, 1] : Fin 10 → ℚ) (κ g))) ∧
  -- the `h`-vectors of the table
  (hv [1, 8, 12] = [1, 6, 5] ∧ hv [1, 12, 16] = [1, 10, 5] ∧ hv [1, 8, 10] = [1, 6, 3] ∧ hv [1, 2] = [1, 1] ∧ hv [1, 6] = [1, 5] ∧ hv [1, 4] = [1, 3] ∧ hv [1] = [1] ∧
    hv [1, 14, 24] = [1, 12, 11] ∧ hv [1, 6, 8] = [1, 4, 3] ∧ hv [1, 10, 12] = [1, 8, 3] ∧ hv [1, 12] = [1, 11])

theorem unitProof_TAB3 : UNIT_TAB3 := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · intro Q ν hm s₁ s₂ s₃
    have hC := cAA (M := Q.M) hm
    obtain ⟨κ, h1, h2, h3, h4⟩ := cls Q.cs hC hGA3 hKA3
    have hw : ∀ l : List (Fin 3), κ (Q.cs.wordProd (l.map ν.symm)) = clA3 (l.foldr tmA3 0) := fun l => by rw [wd_el hC hGA3 (i₀ := 0) rfl, h2]
    have w1 : ∀ a, Q.cs.wordProd [a] = Q.cs.simple a := fun a => Q.cs.wordProd_singleton a
    have hfn : ∀ {α : Type} (f g : Fin 5 → α), (∀ c, f c = g c) → ∀ c, f c = g c := fun _ _ h => h
    refine ⟨κ, h1, fun c => (h4 c).trans ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun hc g => ?_, fun hc g => ?_⟩
    · revert c; decide +kernel
    · have := hw []; rw [List.map_nil, Q.cs.wordProd_nil] at this; rw [this]; decide +kernel
    · have := hw [0, 2]; rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [0]; rw [List.map_cons, List.map_nil, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [0, 1]; rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [0, 1, 2]; rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, Q.cs.wordProd_cons, w1, ← mul_assoc] at this; exact this.trans (by decide +kernel)
    · obtain ⟨a, b, d⟩ := row Q hC lA3 hGA3 hLA3p hOA3p hc (hMA3p (κ g)) hXA3p (h3 g) (hRA3p (κ g))
      exact ⟨a, b.trans ((by decide : ∀ c, (((fA3p c).length : ℕ) : ℤ) - 1 = (![2, 2, 2, 1, 1] : Fin 5 → ℤ) c) _), d.trans (by generalize κ g = c; fin_cases c <;> norm_num [nA3])⟩
    · obtain ⟨a, b, d⟩ := row Q hC lA3 hGA3 hLA3q hOA3q hc (hMA3q (κ g)) hXA3q (h3 g) (hRA3q (κ g))
      exact ⟨a, b.trans ((by decide : ∀ c, (((fA3q c).length : ℕ) : ℤ) - 1 = (![1, 1, 1, 0, 0] : Fin 5 → ℤ) c) _), d.trans (by generalize κ g = c; fin_cases c <;> norm_num [nA3])⟩
  · intro Q ν hm s₁ s₂ s₃
    have hC := cBB (M := Q.M) hm
    obtain ⟨κ, h1, h2, h3, h4⟩ := cls Q.cs hC hGB3 hKB3
    have hw : ∀ l : List (Fin 3), κ (Q.cs.wordProd (l.map ν.symm)) = clB3 (l.foldr tmB3 0) := fun l => by rw [wd_el hC hGB3 (i₀ := 0) rfl, h2]
    have w1 : ∀ a, Q.cs.wordProd [a] = Q.cs.simple a := fun a => Q.cs.wordProd_singleton a
    have hz : ∀ v, σ Q.cs (el Q.cs ν wB3 47) v = -v := fun v => by
      have h5 : σ Q.cs (el Q.cs ν wB3 47) = -LinearMap.id := by
        refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
        have h6 := el_sr (cs := Q.cs) hC hGB3 47 (ν b)
        rw [ν.symm_apply_apply, (by decide +kernel : ∀ k, gB3 47 k = -sr k) (ν b), vec_neg, vec_sr, ν.symm_apply_apply] at h6; exact h6
      rw [h5]; rfl
    have hzl : ∀ (l : List (Fin 3)) (j : Fin 48), (∀ k, -gB3 (l.foldr tmB3 0) k = gB3 j k) → κ (el Q.cs ν wB3 47 * Q.cs.wordProd (l.map ν.symm)) = clB3 j := fun l j h => by
      rw [wd_el hC hGB3 (i₀ := 0) rfl, neg_el hC hGB3 hz h, h2]
    refine ⟨κ, h1, fun c => (h4 c).trans ?_, ⟨?_, ⟨el Q.cs ν wB3 47, hz, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hc g => ?_, fun hc g => ?_⟩
    · revert c; decide +kernel
    · have := hw []; rw [List.map_nil, Q.cs.wordProd_nil] at this; rw [this]; decide +kernel
    · rw [h2]; decide +kernel
    · have := hzl [1, 2] (rpB3 8) (by decide +kernel); rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · have := hzl [0, 1] (rpB3 9) (by decide +kernel); rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [2]; rw [List.map_cons, List.map_nil, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [2, 1, 2, 1]; rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, Q.cs.wordProd_cons, Q.cs.wordProd_cons, w1, ← mul_assoc (Q.cs.simple (ν.symm 1))] at this; exact this.trans (by decide +kernel)
    · have := hw [0]; rw [List.map_cons, List.map_nil, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [0, 2]; rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [0, 1]; rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · have := hw [1, 2]; rw [List.map_cons, List.map_cons, List.map_nil, Q.cs.wordProd_cons, w1] at this; exact this.trans (by decide +kernel)
    · obtain ⟨a, b, d⟩ := row Q hC lB3 hGB3 hLB3p hOB3p hc (hMB3p (κ g)) hXB3p (h3 g) (hRB3p (κ g))
      exact ⟨a, b.trans ((by decide : ∀ c, (((fB3p c).length : ℕ) : ℤ) - 1 = (![2, 2, 2, 2, 2, 2, 1, 1, 1, 1] : Fin 10 → ℤ) c) _), d.trans (by generalize κ g = c; fin_cases c <;> norm_num [nB3])⟩
    · obtain ⟨a, b, d⟩ := row Q hC lB3 hGB3 hLB3q hOB3q hc (hMB3q (κ g)) hXB3q (h3 g) (hRB3q (κ g))
      exact ⟨a, b.trans ((by decide : ∀ c, (((fB3q c).length : ℕ) : ℤ) - 1 = (![1, 1, 1, 1, 1, 1, 0, 0, 0, 0] : Fin 10 → ℤ) c) _), d.trans (by generalize κ g = c; fin_cases c <;> norm_num [nB3])⟩

end FV

end REM3

namespace REM3

set_option maxRecDepth 20000

open F26
open scoped Classical

def gD4 : Fin 192 → Fin 4 → Fin 4 → Z2 := ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![-1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![1, 1, 0, 0], ![0, -1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]], ![![-1, -1, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]], ![![-1, 0, 0, 0], ![1, 1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]], ![![-1, 0, 0, 0], ![1, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]], ![![0, 1, 0, 0], ![-1, -1, 0, 0], ![1, 1, 1, 0], ![1, 1, 0, 1]], ![![1, 1, 1, 0], ![0, -1, -1, 0], ![0, 1, 0, 0], ![0, 1, 1, 1]], ![![1, 1, 0, 1], ![0, -1, 0, -1], ![0, 1, 1, 1], ![0, 1, 0, 0]], ![![1, 1, 0, 0], ![0, 0, 1, 0], ![0, -1, -1, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]], ![![1, 1, 0, 0], ![0, 0, 0, 1], ![0, 1, 1, 0], ![0, -1, 0, -1]], ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![1, 1, 1, 0], ![1, 1, 0, 1]], ![![-1, -1, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 1]], ![![-1, -1, 0, -1], ![1, 0, 0, 0], ![0, 1, 1, 1], ![0, 1, 0, 0]], ![![-1, -1, 0, 0], ![1, 1, 1, 0], ![0, -1, -1, 0], ![0, 1, 0, 1]], ![![-1, 0, 0, 0], ![1, 1, 1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]], ![![-1, -1, 0, 0], ![1, 1, 0, 1], ![0, 1, 1, 0], ![0, -1, 0, -1]], ![![0, 1, 1, 0], ![-1, -1, -1, 0], ![1, 1, 0, 0], ![1, 1, 1, 1]], ![![0, 1, 0, 1], ![-1, -1, 0, -1], ![1, 1, 1, 1], ![1, 1, 0, 0]], ![![1, 1, 1, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 1, 1, 1]], ![![1, 1, 1, 1], ![0, -1, -1, -1], ![0, 1, 0, 1], ![0, 1, 1, 0]], ![![1, 1, 0, 1], ![0, 0, 0, -1], ![0, 1, 1, 1], ![0, -1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 0], ![1, 1, 0, 1]], ![![1, 1, 0, 1], ![0, 0, 1, 0], ![0, -1, -1, -1], ![0, 1, 0, 0]], ![![1, 1, 0, 0], ![0, 1, 1, 1], ![0, -1, -1, 0], ![0, -1, 0, -1]], ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 1, 0], ![-1, -1, 0, -1]], ![![1, 1, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, -1, -1, -1]], ![![0, -1, -1, 0], ![-1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 1]], ![![0, -1, 0, -1], ![-1, 0, 0, 0], ![1, 1, 1, 1], ![1, 1, 0, 0]], ![![-1, -1, -1, 0], ![1, 1, 0, 0], ![0, -1, 0, 0], ![0, 1, 1, 1]], ![![-1, -1, -1, -1], ![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0]], ![![-1, -1, 0, -1], ![1, 1, 0, 0], ![0, 1, 1, 1], ![0, -1, 0, 0]], ![![0, -1, 0, 0], ![0, 1, 1, 0], ![-1, -1, -1, 0], ![1, 1, 0, 1]], ![![-1, -1, 0, -1], ![1, 1, 1, 1], ![0, -1, -1, -1], ![0, 1, 0, 0]], ![![-1, -1, 0, 0], ![1, 2, 1, 1], ![0, -1, -1, 0], ![0, -1, 0, -1]], ![![0, -1, 0, 0], ![0, 1, 0, 1], ![1, 1, 1, 0], ![-1, -1, 0, -1]], ![![-1, -1, -1, 0], ![1, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, -1, -1]], ![![0, 0, 1, 0], ![-1, -1, -1, 0], ![1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, 1, 1, 1], ![-1, -1, -1, -1], ![1, 1, 0, 1], ![1, 1, 1, 0]], ![![0, 0, 0, 1], ![-1, -1, 0, -1], ![1, 2, 1, 1], ![1, 0, 0, 0]], ![![0, 1, 1, 0], ![0, 0, -1, 0], ![-1, -1, 0, 0], ![1, 1, 1, 1]], ![![1, 1, 1, 1], ![0, 0, -1, 0], ![0, -1, 0, -1], ![0, 1, 1, 0]], ![![1, 2, 1, 1], ![0, -1, -1, -1], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 1, 0, 1], ![0, 0, 0, -1], ![1, 1, 1, 1], ![-1, -1, 0, 0]], ![![1, 1, 1, 1], ![0, 0, 0, -1], ![0, 1, 0, 1], ![0, -1, -1, 0]], ![![0, 1, 0, 1], ![0, 0, 1, 0], ![-1, -1, -1, -1], ![1, 1, 0, 0]], ![![1, 1, 0, 1], ![0, 1, 1, 0], ![0, -1, -1, -1], ![0, -1, 0, 0]], ![![0, 1, 0, 0], ![1, 1, 1, 1], ![-1, -1, -1, 0], ![-1, -1, 0, -1]], ![![1, 1, 1, 0], ![0, 1, 0, 1], ![0, -1, 0, 0], ![0, -1, -1, -1]], ![![0, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![-1, -1, -1, -1]], ![![0, 0, -1, 0], ![-1, -1, 0, 0], ![1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, -1, -1, -1], ![-1, 0, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0]], ![![0, 0, 0, -1], ![-1, -1, 0, 0], ![1, 2, 1, 1], ![1, 0, 0, 0]], ![![0, -1, -1, 0], ![0, 1, 0, 0], ![-1, -1, 0, 0], ![1, 1, 1, 1]], ![![-1, -1, -1, -1], ![1, 1, 0, 1], ![0, -1, 0, -1], ![0, 1, 1, 0]], ![![-1, -2, -1, -1], ![1, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, -1, 0, -1], ![0, 1, 0, 0], ![1, 1, 1, 1], ![-1, -1, 0, 0]], ![![-1, -1, -1, -1], ![1, 1, 1, 0], ![0, 1, 0, 1], ![0, -1, -1, 0]], ![![0, -1, 0, -1], ![0, 1, 1, 1], ![-1, -1, -1, -1], ![1, 1, 0, 0]], ![![-1, -1, 0, -1], ![1, 2, 1, 1], ![0, -1, -1, -1], ![0, -1, 0, 0]], ![![0, -1, 0, 0], ![1, 2, 1, 1], ![-1, -1, -1, 0], ![-1, -1, 0, -1]], ![![-1, -1, -1, 0], ![1, 2, 1, 1], ![0, -1, 0, 0], ![0, -1, -1, -1]], ![![0, -1, -1, 0], ![0, 1, 1, 1], ![1, 1, 0, 0], ![-1, -1, -1, -1]], ![![0, 0, 1, 0], ![0, -1, -1, 0], ![-1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, 0, 1, 0], ![-1, -1, -1, -1], ![1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, 1, 1, 1], ![-1, -2, -1, -1], ![1, 1, 0, 1], ![1, 1, 1, 0]], ![![0, 0, 0, 1], ![0, -1, 0, -1], ![1, 2, 1, 1], ![-1, 0, 0, 0]], ![![0, 0, 0, 1], ![-1, -1, -1, -1], ![1, 2, 1, 1], ![1, 0, 0, 0]], ![![0, 1, 1, 1], ![0, 0, -1, 0], ![-1, -1, 0, -1], ![1, 1, 1, 0]], ![![1, 2, 1, 1], ![0, -1, -1, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![1, 2, 1, 1], ![-1, -1, -1, -1], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![1, 2, 1, 1], ![0, -1, 0, -1], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 1, 1, 1], ![0, 0, 0, -1], ![1, 1, 0, 1], ![-1, -1, -1, 0]], ![![0, 0, 0, 1], ![0, 1, 1, 0], ![-1, -2, -1, -1], ![1, 0, 0, 0]], ![![0, 1, 0, 1], ![1, 1, 1, 0], ![-1, -1, -1, -1], ![-1, -1, 0, 0]], ![![1, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]], ![![0, 1, 1, 0], ![1, 1, 0, 1], ![-1, -1, 0, 0], ![-1, -1, -1, -1]], ![![0, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, 0, -1, 0], ![-1, -1, 0, -1], ![1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, -1, -1, -1], ![-1, -1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0]], ![![0, 0, 0, -1], ![0, -1, 0, 0], ![1, 2, 1, 1], ![-1, 0, 0, 0]], ![![0, 0, 0, -1], ![-1, -1, -1, 0], ![1, 2, 1, 1], ![1, 0, 0, 0]], ![![0, -1, -1, -1], ![0, 1, 0, 1], ![-1, -1, 0, -1], ![1, 1, 1, 0]], ![![-1, -2, -1, -1], ![1, 1, 0, 1], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![-1, -2, -1, -1], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![-1, -2, -1, -1], ![1, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, -1, -1, -1], ![0, 1, 1, 0], ![1, 1, 0, 1], ![-1, -1, -1, 0]], ![![0, 0, 0, -1], ![0, 1, 1, 1], ![-1, -2, -1, -1], ![1, 0, 0, 0]], ![![0, -1, 0, -1], ![1, 2, 1, 1], ![-1, -1, -1, -1], ![-1, -1, 0, 0]], ![![-1, -1, -1, -1], ![1, 2, 1, 1], ![0, -1, 0, -1], ![0, -1, -1, 0]], ![![0, -1, -1, 0], ![1, 2, 1, 1], ![-1, -1, 0, 0], ![-1, -1, -1, -1]], ![![0, 0, -1, 0], ![0, 1, 1, 1], ![1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, 0, 1, 0], ![0, -1, -1, -1], ![-1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, 1, 1, 0], ![-1, -2, -1, -1], ![1, 1, 0, 0], ![1, 1, 1, 1]], ![![1, 1, 1, 1], ![-1, -2, -1, -1], ![0, 1, 0, 1], ![0, 1, 1, 0]], ![![0, 1, 0, 1], ![-1, -2, -1, -1], ![1, 1, 1, 1], ![1, 1, 0, 0]], ![![0, 0, 0, 1], ![0, -1, -1, -1], ![1, 2, 1, 1], ![-1, 0, 0, 0]], ![![0, 1, 1, 1], ![0, -1, -1, 0], ![-1, -1, 0, -1], ![1, 1, 1, 0]], ![![1, 2, 1, 1], ![-1, -1, -1, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![1, 2, 1, 1], ![0, -1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]], ![![1, 2, 1, 1], ![-1, -1, 0, -1], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 1, 1, 1], ![0, -1, 0, -1], ![1, 1, 0, 1], ![-1, -1, -1, 0]], ![![0, 0, 0, 1], ![1, 1, 1, 0], ![-1, -2, -1, -1], ![-1, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 1, 0, 0], ![-1, -2, -1, -1], ![1, 0, 0, 0]], ![![0, 1, 1, 1], ![1, 1, 0, 0], ![-1, -1, 0, -1], ![-1, -1, -1, 0]], ![![0, 0, 1, 0], ![1, 1, 0, 1], ![-1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, 0, -1, 0], ![0, -1, 0, -1], ![-1, 0, 0, 0], ![1, 2, 1, 1]], ![![0, -1, -1, 0], ![-1, -1, 0, -1], ![1, 1, 0, 0], ![1, 1, 1, 1]], ![![-1, -1, -1, -1], ![0, -1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0]], ![![0, -1, 0, -1], ![-1, -1, -1, 0], ![1, 1, 1, 1], ![1, 1, 0, 0]], ![![0, 0, 0, -1], ![0, -1, -1, 0], ![1, 2, 1, 1], ![-1, 0, 0, 0]], ![![0, -1, -1, -1], ![0, 0, 0, 1], ![-1, -1, 0, -1], ![1, 1, 1, 0]], ![![-1, -2, -1, -1], ![0, 1, 0, 1], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![-1, -2, -1, -1], ![1, 1, 1, 1], ![0, 0, 0, -1], ![0, 0, -1, 0]], ![![-1, -2, -1, -1], ![0, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, -1, -1, -1], ![0, 0, 1, 0], ![1, 1, 0, 1], ![-1, -1, -1, 0]], ![![0, 0, 0, -1], ![1, 1, 1, 1], ![-1, -2, -1, -1], ![-1, 0, 0, 0]], ![![0, 0, 0, -1], ![0, 1, 0, 1], ![-1, -2, -1, -1], ![1, 0, 0, 0]], ![![0, -1, -1, -1], ![1, 2, 1, 1], ![-1, -1, 0, -1], ![-1, -1, -1, 0]], ![![0, 0, -1, 0], ![1, 1, 1, 1], ![-1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, 0, -1, 0], ![0, 1, 1, 0], ![1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, 1, 1, 0], ![0, -1, -1, -1], ![-1, -1, 0, 0], ![1, 1, 1, 1]], ![![1, 1, 1, 0], ![-1, -2, -1, -1], ![0, 1, 0, 0], ![0, 1, 1, 1]], ![![0, 1, 0, 0], ![-1, -2, -1, -1], ![1, 1, 1, 0], ![1, 1, 0, 1]], ![![1, 1, 0, 1], ![-1, -2, -1, -1], ![0, 1, 1, 1], ![0, 1, 0, 0]], ![![0, 1, 0, 1], ![0, -1, -1, -1], ![1, 1, 1, 1], ![-1, -1, 0, 0]], ![![1, 1, 1, 1], ![-1, -1, -1, 0], ![0, -1, 0, -1], ![0, 1, 1, 0]], ![![0, 1, 0, 1], ![0, -1, 0, 0], ![-1, -1, -1, -1], ![1, 1, 0, 0]], ![![1, 2, 1, 1], ![-1, -1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]], ![![1, 1, 1, 1], ![-1, -1, 0, -1], ![0, 1, 0, 1], ![0, -1, -1, 0]], ![![0, 1, 1, 0], ![0, -1, 0, 0], ![1, 1, 0, 0], ![-1, -1, -1, -1]], ![![0, 0, 0, 1], ![1, 1, 0, 0], ![-1, -2, -1, -1], ![-1, 0, 0, 0]], ![![0, 1, 1, 1], ![1, 0, 0, 0], ![-1, -1, 0, -1], ![-1, -1, -1, 0]], ![![0, 0, 1, 0], ![1, 1, 0, 0], ![-1, 0, 0, 0], ![-1, -2, -1, -1]], ![![0, -1, -1, 0], ![0, 0, 0, -1], ![-1, -1, 0, 0], ![1, 1, 1, 1]], ![![-1, -1, -1, 0], ![0, -1, 0, -1], ![0, 1, 0, 0], ![0, 1, 1, 1]], ![![0, -1, 0, 0], ![-1, -1, -1, -1], ![1, 1, 1, 0], ![1, 1, 0, 1]], ![![-1, -1, 0, -1], ![0, -1, -1, 0], ![0, 1, 1, 1], ![0, 1, 0, 0]], ![![0, -1, 0, -1], ![0, 0, -1, 0], ![1, 1, 1, 1], ![-1, -1, 0, 0]], ![![-1, -1, -1, -1], ![0, 0, 0, 1], ![0, -1, 0, -1], ![0, 1, 1, 0]], ![![0, -1, 0, -1], ![0, 0, 0, 1], ![-1, -1, -1, -1], ![1, 1, 0, 0]], ![![-1, -2, -1, -1], ![0, 1, 1, 1], ![0, 0, 0, -1], ![0, 0, -1, 0]], ![![-1, -1, -1, -1], ![0, 0, 1, 0], ![0, 1, 0, 1], ![0, -1, -1, 0]], ![![0, -1, -1, 0], ![0, 0, 1, 0], ![1, 1, 0, 0], ![-1, -1, -1, -1]], ![![0, 0, 0, -1], ![1, 1, 0, 1], ![-1, -2, -1, -1], ![-1, 0, 0, 0]], ![![0, -1, -1, -1], ![1, 1, 1, 1], ![-1, -1, 0, -1], ![-1, -1, -1, 0]], ![![0, 0, -1, 0], ![1, 1, 1, 0], ![-1, 0, 0, 0], ![-1, -2, -1, -1]], ![![1, 1, 1, 0], ![-1, -1, -1, -1], ![0, -1, 0, 0], ![0, 1, 1, 1]], ![![0, 1, 0, 0], ![0, -1, 0, -1], ![-1, -1, -1, 0], ![1, 1, 0, 1]], ![![1, 1, 0, 0], ![-1, -2, -1, -1], ![0, 1, 1, 0], ![0, 1, 0, 1]], ![![1, 1, 0, 1], ![-1, -1, -1, -1], ![0, 1, 1, 1], ![0, -1, 0, 0]], ![![0, 1, 0, 0], ![0, -1, -1, 0], ![1, 1, 1, 0], ![-1, -1, 0, -1]], ![![1, 1, 0, 1], ![-1, -1, 0, 0], ![0, -1, -1, -1], ![0, 1, 0, 0]], ![![1, 1, 1, 1], ![-1, 0, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]], ![![1, 1, 1, 0], ![-1, -1, 0, 0], ![0, 1, 0, 0], ![0, -1, -1, -1]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![-1, -1, -1, -1], ![-1, -1, 0, 0]], ![![0, 1, 1, 0], ![1, 0, 0, 0], ![-1, -1, 0, 0], ![-1, -1, -1, -1]], ![![-1, -1, -1, 0], ![0, 0, 0, -1], ![0, -1, 0, 0], ![0, 1, 1, 1]], ![![0, -1, 0, 0], ![0, 0, 0, -1], ![-1, -1, -1, 0], ![1, 1, 0, 1]], ![![-1, -1, 0, 0], ![0, -1, -1, -1], ![0, 1, 1, 0], ![0, 1, 0, 1]], ![![-1, -1, 0, -1], ![0, 0, -1, 0], ![0, 1, 1, 1], ![0, -1, 0, 0]], ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 1, 1, 0], ![-1, -1, 0, -1]], ![![-1, -1, 0, -1], ![0, 0, 0, 1], ![0, -1, -1, -1], ![0, 1, 0, 0]], ![![-1, -1, -1, -1], ![0, 1, 1, 1], ![0, -1, 0, -1], ![0, -1, -1, 0]], ![![-1, -1, -1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, -1, -1, -1]], ![![0, -1, 0, -1], ![1, 1, 0, 1], ![-1, -1, -1, -1], ![-1, -1, 0, 0]], ![![0, -1, -1, 0], ![1, 1, 1, 0], ![-1, -1, 0, 0], ![-1, -1, -1, -1]], ![![1, 1, 0, 0], ![-1, -1, 0, -1], ![0, -1, -1, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![-1, -1, -1, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![1, 1, 0, 0], ![-1, -1, -1, 0], ![0, 1, 1, 0], ![0, -1, 0, -1]], ![![1, 1, 0, 1], ![-1, 0, 0, 0], ![0, -1, -1, -1], ![0, -1, 0, 0]], ![![1, 1, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, -1, -1, -1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![-1, -1, -1, 0], ![-1, -1, 0, -1]], ![![-1, -1, 0, 0], ![0, 0, 0, -1], ![0, -1, -1, 0], ![0, 1, 0, 1]], ![![-1, 0, 0, 0], ![0, -1, -1, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![-1, -1, 0, 0], ![0, 0, -1, 0], ![0, 1, 1, 0], ![0, -1, 0, -1]], ![![-1, -1, 0, -1], ![0, 1, 0, 1], ![0, -1, -1, -1], ![0, -1, 0, 0]], ![![-1, -1, -1, 0], ![0, 1, 1, 0], ![0, -1, 0, 0], ![0, -1, -1, -1]], ![![0, -1, 0, 0], ![1, 1, 0, 0], ![-1, -1, -1, 0], ![-1, -1, 0, -1]], ![![1, 0, 0, 0], ![-1, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, 1]], ![![1, 0, 0, 0], ![-1, -1, -1, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]], ![![1, 1, 0, 0], ![-1, 0, 0, 0], ![0, -1, -1, 0], ![0, -1, 0, -1]], ![![-1, 0, 0, 0], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, 1]], ![![-1, 0, 0, 0], ![0, -1, -1, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]], ![![-1, -1, 0, 0], ![0, 1, 0, 0], ![0, -1, -1, 0], ![0, -1, 0, -1]], ![![1, 0, 0, 0], ![-1, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]], ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]]
def wD4 : Fin 192 → List (Fin 4) := ![[], [0], [1], [2], [3], [1, 0], [2, 0], [3, 0], [0, 1], [2, 1], [3, 1], [1, 2], [3, 2], [1, 3], [0, 1, 0], [2, 1, 0], [3, 1, 0], [1, 2, 0], [3, 2, 0], [1, 3, 0], [2, 0, 1], [3, 0, 1], [1, 2, 1], [3, 2, 1], [1, 3, 1], [0, 1, 2], [3, 1, 2], [1, 3, 2], [0, 1, 3], [2, 1, 3], [2, 0, 1, 0], [3, 0, 1, 0], [1, 2, 1, 0], [3, 2, 1, 0], [1, 3, 1, 0], [0, 1, 2, 0], [3, 1, 2, 0], [1, 3, 2, 0], [0, 1, 3, 0], [2, 1, 3, 0], [1, 2, 0, 1], [3, 2, 0, 1], [1, 3, 0, 1], [0, 1, 2, 1], [3, 1, 2, 1], [1, 3, 2, 1], [0, 1, 3, 1], [2, 1, 3, 1], [3, 0, 1, 2], [1, 3, 1, 2], [0, 1, 3, 2], [2, 1, 3, 2], [2, 0, 1, 3], [1, 2, 0, 1, 0], [3, 2, 0, 1, 0], [1, 3, 0, 1, 0], [0, 1, 2, 1, 0], [3, 1, 2, 1, 0], [1, 3, 2, 1, 0], [0, 1, 3, 1, 0], [2, 1, 3, 1, 0], [3, 0, 1, 2, 0], [1, 3, 1, 2, 0], [0, 1, 3, 2, 0], [2, 1, 3, 2, 0], [2, 0, 1, 3, 0], [0, 1, 2, 0, 1], [3, 1, 2, 0, 1], [1, 3, 2, 0, 1], [0, 1, 3, 0, 1], [2, 1, 3, 0, 1], [3, 0, 1, 2, 1], [1, 3, 1, 2, 1], [0, 1, 3, 2, 1], [2, 1, 3, 2, 1], [2, 0, 1, 3, 1], [1, 3, 0, 1, 2], [0, 1, 3, 1, 2], [2, 1, 3, 1, 2], [2, 0, 1, 3, 2], [1, 2, 0, 1, 3], [0, 1, 2, 0, 1, 0], [3, 1, 2, 0, 1, 0], [1, 3, 2, 0, 1, 0], [0, 1, 3, 0, 1, 0], [2, 1, 3, 0, 1, 0], [3, 0, 1, 2, 1, 0], [1, 3, 1, 2, 1, 0], [0, 1, 3, 2, 1, 0], [2, 1, 3, 2, 1, 0], [2, 0, 1, 3, 1, 0], [1, 3, 0, 1, 2, 0], [0, 1, 3, 1, 2, 0], [2, 1, 3, 1, 2, 0], [2, 0, 1, 3, 2, 0], [1, 2, 0, 1, 3, 0], [3, 0, 1, 2, 0, 1], [1, 3, 1, 2, 0, 1], [0, 1, 3, 2, 0, 1], [2, 1, 3, 2, 0, 1], [2, 0, 1, 3, 0, 1], [1, 3, 0, 1, 2, 1], [0, 1, 3, 1, 2, 1], [2, 1, 3, 1, 2, 1], [2, 0, 1, 3, 2, 1], [1, 2, 0, 1, 3, 1], [0, 1, 3, 0, 1, 2], [2, 1, 3, 0, 1, 2], [2, 0, 1, 3, 1, 2], [1, 2, 0, 1, 3, 2], [3, 1, 2, 0, 1, 3], [3, 0, 1, 2, 0, 1, 0], [1, 3, 1, 2, 0, 1, 0], [0, 1, 3, 2, 0, 1, 0], [2, 1, 3, 2, 0, 1, 0], [2, 0, 1, 3, 0, 1, 0], [1, 3, 0, 1, 2, 1, 0], [0, 1, 3, 1, 2, 1, 0], [2, 1, 3, 1, 2, 1, 0], [2, 0, 1, 3, 2, 1, 0], [1, 2, 0, 1, 3, 1, 0], [0, 1, 3, 0, 1, 2, 0], [2, 1, 3, 0, 1, 2, 0], [2, 0, 1, 3, 1, 2, 0], [1, 2, 0, 1, 3, 2, 0], [3, 1, 2, 0, 1, 3, 0], [1, 3, 0, 1, 2, 0, 1], [0, 1, 3, 1, 2, 0, 1], [2, 1, 3, 1, 2, 0, 1], [2, 0, 1, 3, 2, 0, 1], [1, 2, 0, 1, 3, 0, 1], [0, 1, 3, 0, 1, 2, 1], [2, 1, 3, 0, 1, 2, 1], [2, 0, 1, 3, 1, 2, 1], [1, 2, 0, 1, 3, 2, 1], [3, 1, 2, 0, 1, 3, 1], [2, 0, 1, 3, 0, 1, 2], [1, 2, 0, 1, 3, 1, 2], [3, 1, 2, 0, 1, 3, 2], [1, 3, 0, 1, 2, 0, 1, 0], [0, 1, 3, 1, 2, 0, 1, 0], [2, 1, 3, 1, 2, 0, 1, 0], [2, 0, 1, 3, 2, 0, 1, 0], [1, 2, 0, 1, 3, 0, 1, 0], [0, 1, 3, 0, 1, 2, 1, 0], [2, 1, 3, 0, 1, 2, 1, 0], [2, 0, 1, 3, 1, 2, 1, 0], [1, 2, 0, 1, 3, 2, 1, 0], [3, 1, 2, 0, 1, 3, 1, 0], [2, 0, 1, 3, 0, 1, 2, 0], [1, 2, 0, 1, 3, 1, 2, 0], [3, 1, 2, 0, 1, 3, 2, 0], [0, 1, 3, 0, 1, 2, 0, 1], [2, 1, 3, 0, 1, 2, 0, 1], [2, 0, 1, 3, 1, 2, 0, 1], [1, 2, 0, 1, 3, 2, 0, 1], [3, 1, 2, 0, 1, 3, 0, 1], [2, 0, 1, 3, 0, 1, 2, 1], [1, 2, 0, 1, 3, 1, 2, 1], [3, 1, 2, 0, 1, 3, 2, 1], [1, 2, 0, 1, 3, 0, 1, 2], [3, 1, 2, 0, 1, 3, 1, 2], [0, 1, 3, 0, 1, 2, 0, 1, 0], [2, 1, 3, 0, 1, 2, 0, 1, 0], [2, 0, 1, 3, 1, 2, 0, 1, 0], [1, 2, 0, 1, 3, 2, 0, 1, 0], [3, 1, 2, 0, 1, 3, 0, 1, 0], [2, 0, 1, 3, 0, 1, 2, 1, 0], [1, 2, 0, 1, 3, 1, 2, 1, 0], [3, 1, 2, 0, 1, 3, 2, 1, 0], [1, 2, 0, 1, 3, 0, 1, 2, 0], [3, 1, 2, 0, 1, 3, 1, 2, 0], [2, 0, 1, 3, 0, 1, 2, 0, 1], [1, 2, 0, 1, 3, 1, 2, 0, 1], [3, 1, 2, 0, 1, 3, 2, 0, 1], [1, 2, 0, 1, 3, 0, 1, 2, 1], [3, 1, 2, 0, 1, 3, 1, 2, 1], [3, 1, 2, 0, 1, 3, 0, 1, 2], [2, 0, 1, 3, 0, 1, 2, 0, 1, 0], [1, 2, 0, 1, 3, 1, 2, 0, 1, 0], [3, 1, 2, 0, 1, 3, 2, 0, 1, 0], [1, 2, 0, 1, 3, 0, 1, 2, 1, 0], [3, 1, 2, 0, 1, 3, 1, 2, 1, 0], [3, 1, 2, 0, 1, 3, 0, 1, 2, 0], [1, 2, 0, 1, 3, 0, 1, 2, 0, 1], [3, 1, 2, 0, 1, 3, 1, 2, 0, 1], [3, 1, 2, 0, 1, 3, 0, 1, 2, 1], [1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 0], [3, 1, 2, 0, 1, 3, 1, 2, 0, 1, 0], [3, 1, 2, 0, 1, 3, 0, 1, 2, 1, 0], [3, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1], [3, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 0]]
def tmD4 : Fin 4 → Fin 192 → Fin 192 := ![![1, 0, 8, 6, 7, 14, 3, 4, 2, 20, 21, 25, 18, 28, 5, 30, 31, 35, 12, 38, 9, 10, 43, 41, 46, 11, 48, 50, 13, 52, 15, 16, 56, 54, 59, 17, 61, 63, 19, 65, 66, 23, 69, 22, 71, 73, 24, 75, 26, 77, 27, 79, 29, 81, 33, 84, 32, 86, 88, 34, 90, 36, 92, 37, 94, 39, 40, 96, 98, 42, 100, 44, 102, 45, 104, 47, 106, 49, 108, 51, 109, 53, 111, 113, 55, 115, 57, 117, 58, 119, 60, 121, 62, 123, 64, 124, 67, 127, 68, 129, 70, 131, 72, 133, 74, 134, 76, 136, 78, 80, 138, 82, 140, 83, 142, 85, 144, 87, 146, 89, 147, 91, 149, 93, 95, 151, 152, 97, 154, 99, 155, 101, 157, 103, 105, 159, 107, 158, 110, 162, 112, 164, 114, 165, 116, 167, 118, 120, 169, 122, 168, 125, 126, 172, 128, 130, 174, 132, 137, 135, 175, 176, 139, 178, 141, 143, 180, 145, 150, 148, 181, 182, 153, 179, 156, 160, 161, 186, 163, 173, 166, 170, 171, 189, 187, 188, 177, 184, 185, 183, 191, 190], ![2, 5, 0, 11, 13, 1, 17, 19, 14, 22, 24, 3, 27, 4, 8, 32, 34, 6, 37, 7, 40, 42, 9, 45, 10, 35, 49, 12, 38, 51, 53, 55, 15, 58, 16, 25, 62, 18, 28, 64, 20, 68, 21, 66, 72, 23, 69, 74, 76, 26, 63, 29, 80, 30, 83, 31, 81, 87, 33, 84, 89, 91, 36, 50, 39, 95, 43, 97, 41, 46, 99, 101, 44, 98, 47, 105, 48, 106, 103, 109, 52, 56, 112, 54, 59, 114, 116, 57, 113, 60, 120, 61, 121, 118, 124, 65, 126, 67, 73, 70, 130, 71, 131, 78, 134, 75, 77, 132, 137, 79, 135, 139, 82, 88, 85, 143, 86, 144, 93, 147, 90, 92, 145, 150, 94, 148, 96, 152, 141, 155, 100, 102, 107, 158, 104, 110, 160, 108, 161, 111, 162, 128, 165, 115, 117, 122, 168, 119, 125, 170, 123, 171, 127, 163, 173, 129, 166, 175, 133, 176, 136, 138, 140, 153, 179, 142, 156, 181, 146, 182, 149, 151, 184, 154, 185, 157, 159, 183, 187, 164, 188, 167, 169, 177, 172, 174, 190, 178, 180, 191, 186, 189], ![3, 6, 9, 0, 12, 15, 1, 18, 20, 2, 23, 22, 4, 29, 30, 5, 33, 32, 7, 39, 8, 41, 11, 10, 47, 43, 44, 51, 52, 13, 14, 54, 17, 16, 60, 56, 57, 64, 65, 19, 53, 21, 70, 25, 26, 74, 75, 24, 71, 78, 79, 27, 28, 40, 31, 85, 35, 36, 89, 90, 34, 86, 93, 94, 37, 38, 81, 82, 99, 100, 42, 48, 103, 104, 45, 46, 107, 108, 49, 50, 95, 66, 67, 114, 115, 55, 61, 118, 119, 58, 59, 122, 123, 62, 63, 80, 111, 128, 129, 68, 69, 132, 133, 72, 73, 130, 136, 76, 77, 124, 125, 96, 141, 142, 83, 84, 145, 146, 87, 88, 143, 149, 91, 92, 109, 110, 153, 154, 97, 98, 105, 157, 101, 102, 155, 156, 106, 160, 151, 163, 164, 112, 113, 120, 167, 116, 117, 165, 166, 121, 170, 138, 172, 126, 127, 134, 135, 131, 175, 174, 137, 177, 178, 139, 140, 147, 148, 144, 181, 180, 150, 183, 152, 184, 159, 158, 186, 161, 162, 187, 169, 168, 189, 171, 173, 190, 176, 179, 191, 182, 185, 188], ![4, 7, 10, 12, 0, 16, 18, 1, 21, 23, 2, 26, 3, 24, 31, 33, 5, 36, 6, 34, 41, 8, 44, 9, 13, 48, 11, 49, 46, 47, 54, 14, 57, 15, 19, 61, 17, 62, 59, 60, 67, 20, 55, 71, 22, 72, 28, 29, 25, 27, 77, 78, 75, 82, 30, 42, 86, 32, 87, 38, 39, 35, 37, 92, 93, 90, 96, 40, 97, 84, 85, 43, 45, 102, 103, 52, 91, 50, 51, 108, 110, 111, 53, 112, 69, 70, 56, 58, 117, 118, 65, 76, 63, 64, 123, 125, 66, 68, 127, 128, 115, 126, 73, 74, 133, 135, 121, 122, 79, 138, 80, 81, 83, 140, 141, 100, 139, 88, 89, 146, 148, 106, 107, 94, 151, 95, 101, 98, 99, 154, 156, 152, 153, 104, 159, 105, 149, 161, 109, 116, 113, 114, 164, 166, 162, 163, 119, 169, 120, 136, 171, 124, 131, 132, 129, 174, 130, 172, 176, 134, 177, 137, 144, 145, 142, 180, 143, 178, 182, 147, 183, 150, 157, 185, 155, 186, 158, 160, 167, 188, 165, 189, 168, 170, 190, 173, 175, 191, 179, 181, 184, 187]]
def jD4 : Fin 4 → Fin 192 → Fin 192 := ![![0, 1, 14, 3, 4, 8, 6, 7, 5, 30, 31, 35, 12, 38, 2, 20, 21, 25, 18, 28, 15, 16, 56, 54, 59, 17, 61, 63, 19, 65, 9, 10, 43, 41, 46, 11, 48, 50, 13, 52, 81, 33, 84, 32, 86, 88, 34, 90, 36, 92, 37, 94, 39, 66, 23, 69, 22, 71, 73, 24, 75, 26, 77, 27, 79, 29, 53, 111, 113, 55, 115, 57, 117, 58, 119, 60, 121, 62, 123, 64, 124, 40, 96, 98, 42, 100, 44, 102, 45, 104, 47, 106, 49, 108, 51, 109, 82, 140, 83, 142, 85, 144, 87, 146, 89, 147, 91, 149, 93, 95, 151, 67, 127, 68, 129, 70, 131, 72, 133, 74, 134, 76, 136, 78, 80, 138, 162, 112, 164, 114, 165, 116, 167, 118, 120, 169, 122, 168, 125, 152, 97, 154, 99, 155, 101, 157, 103, 105, 159, 107, 158, 110, 139, 178, 141, 143, 180, 145, 150, 148, 181, 182, 126, 172, 128, 130, 174, 132, 137, 135, 175, 176, 163, 173, 166, 170, 171, 189, 153, 179, 156, 160, 161, 186, 184, 185, 183, 187, 188, 177, 190, 191], ![0, 14, 2, 22, 24, 8, 40, 42, 5, 11, 13, 9, 45, 10, 1, 53, 55, 20, 68, 21, 17, 19, 3, 27, 4, 66, 72, 23, 69, 74, 32, 34, 30, 83, 31, 43, 97, 41, 46, 99, 6, 37, 7, 35, 49, 12, 38, 51, 101, 44, 98, 47, 105, 15, 58, 16, 56, 112, 54, 59, 114, 126, 67, 73, 70, 130, 25, 62, 18, 28, 64, 76, 26, 63, 29, 80, 71, 131, 78, 134, 75, 81, 87, 33, 84, 89, 139, 82, 88, 85, 143, 96, 152, 141, 155, 100, 91, 36, 50, 39, 95, 48, 106, 103, 109, 52, 102, 107, 158, 104, 110, 116, 57, 113, 60, 120, 111, 162, 128, 165, 115, 127, 163, 173, 129, 166, 61, 121, 118, 124, 65, 77, 132, 137, 79, 135, 175, 133, 176, 86, 144, 93, 147, 90, 140, 153, 179, 142, 156, 184, 154, 185, 92, 145, 150, 94, 148, 160, 108, 161, 157, 159, 117, 122, 168, 119, 125, 187, 164, 188, 172, 174, 170, 123, 171, 136, 138, 190, 181, 146, 182, 178, 180, 186, 149, 151, 183, 167, 169, 189, 177, 191], ![0, 1, 22, 3, 4, 32, 6, 7, 43, 11, 44, 9, 12, 51, 56, 17, 57, 15, 18, 64, 25, 71, 2, 26, 78, 20, 23, 29, 79, 27, 35, 86, 5, 36, 93, 30, 33, 39, 94, 37, 81, 48, 107, 8, 10, 103, 108, 49, 41, 47, 52, 13, 50, 66, 61, 122, 14, 16, 118, 123, 62, 54, 60, 65, 19, 63, 53, 111, 132, 136, 76, 21, 74, 133, 72, 77, 70, 75, 24, 28, 124, 40, 96, 145, 149, 91, 31, 89, 146, 87, 92, 85, 90, 34, 38, 109, 82, 153, 157, 101, 106, 99, 104, 45, 102, 160, 100, 42, 46, 95, 151, 67, 163, 167, 116, 121, 114, 119, 58, 117, 170, 115, 55, 59, 80, 138, 128, 172, 126, 131, 137, 129, 68, 73, 175, 177, 69, 130, 125, 141, 178, 139, 144, 150, 142, 83, 88, 181, 183, 84, 143, 110, 154, 97, 152, 158, 161, 98, 155, 186, 105, 156, 164, 112, 162, 168, 171, 113, 165, 189, 120, 166, 127, 173, 176, 134, 174, 135, 140, 179, 182, 147, 180, 148, 184, 185, 159, 187, 188, 169, 190, 191], ![0, 1, 24, 3, 4, 34, 6, 7, 46, 47, 13, 49, 12, 10, 59, 60, 19, 62, 18, 16, 75, 28, 78, 29, 2, 77, 27, 26, 21, 23, 90, 38, 93, 39, 5, 92, 37, 36, 31, 33, 110, 52, 84, 108, 51, 103, 8, 9, 50, 11, 48, 44, 41, 125, 65, 69, 123, 64, 118, 14, 15, 63, 17, 61, 57, 54, 138, 80, 135, 55, 115, 79, 74, 133, 72, 20, 121, 25, 22, 71, 67, 151, 95, 148, 42, 100, 94, 89, 146, 87, 30, 106, 35, 32, 86, 82, 109, 105, 159, 156, 85, 161, 104, 45, 102, 97, 91, 149, 43, 96, 40, 124, 120, 169, 166, 70, 171, 119, 58, 117, 112, 76, 136, 56, 111, 53, 137, 134, 130, 174, 128, 176, 177, 73, 127, 68, 122, 126, 66, 150, 147, 143, 180, 141, 182, 183, 88, 140, 83, 107, 139, 81, 158, 160, 155, 154, 99, 186, 152, 98, 153, 101, 168, 170, 165, 164, 114, 189, 162, 113, 163, 116, 175, 173, 129, 172, 131, 132, 181, 179, 142, 178, 144, 145, 184, 185, 157, 187, 188, 167, 190, 191]]
def clD4 : Fin 192 → Fin 13 := ![0, 5, 5, 5, 5, 7, 3, 4, 7, 7, 7, 7, 2, 7, 5, 10, 11, 10, 6, 11, 10, 11, 5, 9, 5, 10, 9, 9, 11, 9, 7, 7, 7, 12, 7, 7, 12, 12, 7, 12, 3, 12, 4, 7, 7, 2, 7, 7, 12, 7, 12, 7, 12, 10, 9, 11, 5, 11, 9, 5, 10, 9, 10, 9, 11, 9, 10, 10, 6, 11, 11, 11, 9, 9, 9, 10, 11, 10, 5, 11, 10, 3, 8, 12, 4, 8, 7, 8, 2, 8, 7, 8, 7, 7, 7, 8, 8, 12, 12, 12, 8, 12, 8, 2, 8, 12, 8, 4, 7, 8, 3, 10, 11, 6, 10, 11, 10, 9, 9, 9, 11, 11, 11, 5, 10, 10, 9, 11, 9, 10, 9, 10, 6, 9, 11, 6, 11, 9, 10, 7, 12, 7, 12, 7, 12, 12, 2, 12, 12, 4, 7, 3, 7, 12, 7, 7, 12, 12, 7, 12, 12, 12, 9, 11, 9, 9, 10, 6, 9, 6, 11, 10, 11, 5, 10, 11, 10, 6, 12, 2, 12, 12, 12, 12, 4, 3, 12, 6, 6, 6, 6, 1]
def dpD4 : Fin 192 → ℕ := ![0, 0, 2, 4, 4, 1, 0, 0, 0, 4, 4, 3, 0, 3, 1, 2, 2, 1, 0, 1, 1, 1, 3, 0, 3, 0, 1, 1, 0, 1, 3, 3, 2, 3, 2, 2, 4, 5, 2, 4, 1, 4, 1, 1, 5, 1, 1, 5, 5, 4, 4, 4, 5, 2, 1, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 3, 2, 2, 3, 1, 4, 1, 3, 2, 3, 2, 2, 2, 4, 2, 2, 1, 4, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 4, 1, 2, 0, 4, 2, 2, 2, 1, 2, 4, 4, 2, 4, 4, 3, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 4, 3, 3, 2, 2, 4, 2, 2, 2, 4, 2, 5, 4, 4, 4, 5, 5, 1, 3, 5, 1, 3, 4, 3, 4, 2, 5, 4, 2, 2, 3, 2, 3, 3, 4, 4, 5, 4, 4, 3, 5, 3, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 3, 4, 4, 0, 4, 4, 1, 4, 4, 4, 4, 0]
def rpD4 : Fin 13 → Fin 192 := ![0, 191, 12, 6, 7, 1, 18, 8, 104, 23, 25, 28, 183]
def lbD4p : Fin 16 → Fin 4 → Z2 := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1], ![0, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
def lmD4p : Fin 16 → Fin 4 → Z2 := ![![2, 2, 1, 1], ![-2, -4, -2, -2], ![1, 2, 2, 1], ![1, 2, 1, 2], ![0, -2, -1, -1], ![-1, -2, 0, -1], ![-1, -2, -1, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 0, 1, 1], ![2, 2, 2, 2], ![0, -2, 0, 0], ![-2, -2, -1, -1], ![2, 4, 2, 2], ![-1, -2, -2, -1], ![-1, -2, -1, -2]]
def flD4p : Fin 16 → Fin 16 := ![4, 13, 5, 6, 0, 2, 3, 7, 8, 9, 11, 10, 12, 1, 14, 15]
def ngD4p : Fin 16 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true]
def cmD4p : Fin 16 → Fin 16 → Bool := ![![false, false, true, true, true, false, false, true, true, false, true, false, false, true, true, true], ![false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, true], ![true, false, false, true, false, true, false, true, false, true, true, false, true, true, false, true], ![true, false, true, false, false, false, true, false, true, true, true, false, true, true, true, false], ![true, true, false, false, false, true, true, true, true, false, false, true, false, false, true, true], ![false, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true], ![false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false], ![true, false, true, false, true, true, false, false, true, true, true, true, false, false, false, true], ![true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, false], ![false, false, true, true, false, true, true, true, true, false, true, true, true, false, false, false], ![true, false, true, true, false, false, false, true, true, true, false, false, false, false, false, false], ![false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false], ![false, true, true, true, false, true, true, false, false, true, false, false, false, true, true, true], ![true, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true], ![true, true, false, true, true, false, true, false, true, false, false, false, true, true, false, true], ![true, true, true, false, true, true, false, true, false, false, false, false, true, true, true, false]]
def obD4p : Fin 9 → Finset (Fin 16) := ![{0, 4}, {2, 5}, {3, 6}, {7}, {8}, {9}, {12}, {14}, {15}]
def ocD4p : Fin 9 → Fin 9 → Bool := ![![false, false, false, true, true, false, false, true, true], ![false, false, false, true, false, true, true, false, true], ![false, false, false, false, true, true, true, true, false], ![true, true, false, false, true, true, false, false, true], ![true, false, true, true, false, true, false, true, false], ![false, true, true, true, true, false, true, false, false], ![false, true, true, false, false, true, false, true, true], ![true, false, true, false, true, false, true, false, true], ![true, true, false, true, false, false, true, true, false]]
def fsD4p : Fin 45 → Finset (Fin 9) := ![∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {0, 3}, {0, 4}, {0, 7}, {0, 8}, {1, 3}, {1, 5}, {1, 6}, {1, 8}, {2, 4}, {2, 5}, {2, 6}, {2, 7}, {3, 4}, {3, 5}, {3, 8}, {4, 5}, {4, 7}, {5, 6}, {6, 7}, {6, 8}, {7, 8}, {0, 3, 4}, {0, 3, 8}, {0, 4, 7}, {0, 7, 8}, {1, 3, 5}, {1, 3, 8}, {1, 5, 6}, {1, 6, 8}, {2, 4, 5}, {2, 4, 7}, {2, 5, 6}, {2, 6, 7}, {3, 4, 5}, {6, 7, 8}]
def okD4p : Fin 13 → Fin 9 → ℕ := ![![0, 0, 0, 0, 0, 0, 6277101735386680763835789423207666416102355444464034512895, 6277101735386680763835789423207666416102355444464034512895, 6277101735386680763835789423207666416102355444464034512895], ![0, 0, 0, 6277101735386680763835789423207666416102355444464034512895, 6277101735386680763835789423207666416102355444464034512895, 6277101735386680763835789423207666416102355444464034512895, 0, 0, 0], ![0, 5370642595586009732744526055188616957853888732828444922075, 5370642595586009732744526055188616957853888732828444922075, 0, 0, 5372589240837044670708530316227800866137292588469560686811, 6178656849974300563030132153321096707728732937349636571103, 0, 0], ![5370642595588775362771896215213789190563926724550804639963, 5370642595588775362771896215213789190563926724550804639963, 0, 5470596942382602059230170969190035849954072621850735532283, 0, 0, 0, 0, 6276712396972971430558716196126164958769465425009432846335], ![5370642595586634229840189143943861539144417553324404117723, 0, 5370642595586634229840189143943861539144417553324404117723, 0, 5469464846341637970432346980677666376508285214920173678843, 0, 0, 6275544381731864340231002871785713906830379562322190268415, 0], ![5370642595585920518873533081234408145782368275091826151643, 2854843898363133979381044781558449458978488320, 713710966656062709453393362049278232577966080, 0, 0, 0, 98444885412380200805657269886569708373622507114397941792, 6275544381731864340231002871785713906830379562322190268415, 6276712396972971430558716196126164958769465425009432846335], ![5370642595585920518873533081234408145782368275091826151643, 5370642595585920518873533081234408145782368275091826151643, 5370642595585920518873533081234408145782368275091826151643, 5470596942382602059230170969190035849954072621850735532283, 5469464846341637970432346980677666376508285214920173678843, 5372589240837044670708530316227800866137292588469560686811, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 143676806281016225332767836608615900848264981774434304, 5827178305994557659490665934224857923137421019683270256055, 6052140017764739486637574240415229716829587529211304921967], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 663983729964759337684718217693701764908679562094287923416, 4523545098254736506026513895637315496787189292759831821853, 0, 0], ![0, 0, 0, 3384050313439203331046463058840931720239653462802197430353, 0, 0, 0, 0, 6052140017764739486637574240415229716829587529211304921967], ![0, 0, 0, 0, 3555641282048897650385508705504700512554902742913431978121, 0, 0, 5827178305994557659490665934224857923137421019683270256055, 0], ![0, 0, 0, 3067048924006066389021371958006282097469064767080498176, 6134097762689437024785261846933922979382481626827063808, 663983729964759337684718217693701764908679562094287923416, 0, 0, 0]]
def fxD4p : Fin 9 → ℕ := ![4121, 147, 75, 49147704807628706247186844523761497743020559630075969553, 24579803863983235933317074645481296445033604495584542729, 778273057297668752891487958318944093842523412112605187, 10141205127669125538243726556701, 19343404022209036107212215, 2417925507280281852365679]
def lbD4q : Fin 16 → Fin 4 → Z2 := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1], ![0, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
def lmD4q : Fin 16 → Fin 4 → Z2 := ![![-2, -2, -1, -1], ![2, 4, 2, 2], ![-1, -2, -2, -1], ![-1, -2, -1, -2], ![0, 2, 1, 1], ![1, 2, 0, 1], ![1, 2, 1, 0], ![-1, 0, -1, 0], ![-1, 0, 0, -1], ![0, 0, -1, -1], ![-2, -2, -2, -2], ![0, 2, 0, 0], ![2, 2, 1, 1], ![-2, -4, -2, -2], ![1, 2, 2, 1], ![1, 2, 1, 2]]
def flD4q : Fin 16 → Fin 16 := ![12, 10, 14, 15, 9, 8, 7, 6, 5, 4, 1, 11, 0, 13, 2, 3]
def ngD4q : Fin 16 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false]
def cmD4q : Fin 16 → Fin 16 → Bool := ![![false, false, true, true, true, false, false, true, true, false, true, false, false, true, true, true], ![false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, true], ![true, false, false, true, false, true, false, true, false, true, true, false, true, true, false, true], ![true, false, true, false, false, false, true, false, true, true, true, false, true, true, true, false], ![true, true, false, false, false, true, true, true, true, false, false, true, false, false, true, true], ![false, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true], ![false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false], ![true, false, true, false, true, true, false, false, true, true, true, true, false, false, false, true], ![true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, false], ![false, false, true, true, false, true, true, true, true, false, true, true, true, false, false, false], ![true, false, true, true, false, false, false, true, true, true, false, false, false, false, false, false], ![false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false], ![false, true, true, true, false, true, true, false, false, true, false, false, false, true, true, true], ![true, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true], ![true, true, false, true, true, false, true, false, true, false, false, false, true, true, false, true], ![true, true, true, false, true, true, false, true, false, false, false, false, true, true, true, false]]
def obD4q : Fin 2 → Finset (Fin 16) := ![{11}, {13}]
def ocD4q : Fin 2 → Fin 2 → Bool := ![![false, false], ![false, false]]
def fsD4q : Fin 3 → Finset (Fin 2) := ![∅, {0}, {1}]
def okD4q : Fin 13 → Fin 2 → ℕ := ![![0, 6277101735386680763835789423207666416102355444464034512895], ![6277101735386680763835789423207666416102355444464034512895, 0], ![1916712629921051980990101104079676757996398706557986816, 5370642595586009732744526055188616957853888732828444922075], ![99948336899269549978732288962559061476714667504683829280, 5370642595588775362771896215213789190563926724550804639963], ![98798281260375093347670703806076450203787203922182135840, 5370642595586634229840189143943861539144417553324404117723], ![98414952764861795672706445832277917461252736360153989152, 5370642595589489073738552277923242583925976002783382606043], ![100331665394782847653696546936357594219249135066711975968, 5370642595585920518873533081234408145782368275091826151643], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]
def fxD4q : Fin 2 → ℕ := ![784637716923335095479475138234759552174989721832456716289, 266459]

/-- The rows of the table of `D₄`: face numbers for `J = {1, 3, 4}`, for `J = {2}`, and the numbers `N_F`. -/
def fD4p : Fin 13 → List ℕ := ![[1, 24, 96, 96], [1, 24, 96, 96], [1, 24, 80, 64], [1, 24, 80, 64], [1, 24, 80, 64], [1, 24, 72, 56], [1, 24, 72, 56], [1, 6, 6], [1], [1, 4, 4], [1, 4, 4], [1, 4, 4], [1, 6, 6]]
def fD4q : Fin 13 → List ℕ := ![[1, 24], [1, 24], [1, 8], [1, 8], [1, 8], [1, 8], [1, 8], [1], [1], [1], [1], [1], [1]]
def nD4 : Fin 13 → ℕ := ![23, 23, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1]

end REM3

namespace REM3

set_option maxRecDepth 20000

open F26
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem hG0 : (∃ i, wD4 i = []) := ⟨0, rfl⟩
set_option maxHeartbeats 4000000 in
theorem hG1 : ∀ i k, rfw (fun k l => ct (mD4 k l)) (wD4 i) (sr k) = gD4 i k := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hG2 : ∀ k i m, rf (fun k l => ct (mD4 k l)) k (gD4 i m) = gD4 (tmD4 k i) m := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hG3 : Function.Injective gD4 := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hGD4 : GT (fun k l => ct (mD4 k l)) gD4 wD4 tmD4 := ⟨hG0, hG1, hG2, hG3⟩
set_option maxHeartbeats 4000000 in
theorem hKD4 : CT (fun k l => ct (mD4 k l)) gD4 jD4 clD4 dpD4 rpD4 := by unfold CT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end REM3

namespace REM3

set_option maxRecDepth 20000

open F26
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem hLD4p : LT (fun k l => ct (mD4 k l)) ![true, false, true, true] pD4 lbD4p lmD4p flD4p ngD4p 2 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 4000000 in
theorem hOD4p : OT (fun k l => ct (mD4 k l)) ![true, false, true, true] lbD4p flD4p cmD4p obD4p ocD4p fsD4p := by unfold OT; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 4000000 in
theorem hXD4p : MFX gD4 lmD4p obD4p fxD4p := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hMD4p : ∀ c, MOK gD4 lmD4p flD4p ngD4p obD4p (rpD4 c) (okD4p c) := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hRD4p : ∀ c, RW 192 fsD4p (okD4p c) fxD4p (fD4p c) (nD4 c) := by decide +kernel

end REM3

namespace REM3

set_option maxRecDepth 20000

open F26
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem hLD4q : LT (fun k l => ct (mD4 k l)) ![false, true, false, false] pD4 lbD4q lmD4q flD4q ngD4q 2 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 4000000 in
theorem hOD4q : OT (fun k l => ct (mD4 k l)) ![false, true, false, false] lbD4q flD4q cmD4q obD4q ocD4q fsD4q := by unfold OT; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 4000000 in
theorem hXD4q : MFX gD4 lmD4q obD4q fxD4q := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hMD4q : ∀ c, MOK gD4 lmD4q flD4q ngD4q obD4q (rpD4 c) (okD4q c) := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem hRD4q : ∀ c, RW 192 fsD4q (okD4q c) fxD4q (fD4q c) (nD4 c) := by decide +kernel

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

section FV
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP

/-- The table of `D₄`, all conjugacy classes, both colourings (`J` the class of the colour `true`). -/
def UNIT_TABD4 : Prop :=
  (∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 4), (∀ k l, Q.M (ν.symm k) (ν.symm l) = mD4 k l) →
    let ω : List (Fin 4) → Q.G := fun l => Q.cs.wordProd (l.map ν.symm)
    ∃ κ : Q.G → Fin 13, (∀ g h, IsConj g h ↔ κ g = κ h) ∧ (∀ c, {g | κ g = c}.ncard = ![1, 1, 6, 6, 6, 12, 12, 32, 12, 24, 24, 24, 32] c) ∧
      (κ 1 = 0 ∧ (∃ z, (∀ v, σ Q.cs z v = -v) ∧ κ z = 1 ∧ κ (z * ω [0, 1]) = 12) ∧ κ (ω [2, 3]) = 2 ∧ κ (ω [0, 2]) = 3 ∧ κ (ω [0, 3]) = 4 ∧ κ (ω [0]) = 5 ∧ κ (ω [0, 2, 3]) = 6 ∧ κ (ω [0, 1]) = 7 ∧
        κ (ω [0, 2, 1, 2, 3, 1]) = 8 ∧ κ (ω [2, 3, 1]) = 9 ∧ κ (ω [0, 1, 2]) = 10 ∧ κ (ω [0, 1, 3]) = 11) ∧
      ((∀ k, Q.chi.colour (ν.symm k) = ![true, false, true, true] k) → ∀ g,
        (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR g).filter fun A => A.card = k).card =
          ((![[1, 24, 96, 96], [1, 24, 96, 96], [1, 24, 80, 64], [1, 24, 80, 64], [1, 24, 80, 64], [1, 24, 72, 56], [1, 24, 72, 56], [1, 6, 6], [1], [1, 4, 4], [1, 4, 4], [1, 4, 4], [1, 6, 6]] : Fin 13 → List ℕ) (κ g)).getD k 0) ∧
        SG2.rJ Q F16.Refl.SR g = (![3, 3, 3, 3, 3, 3, 3, 2, 0, 2, 2, 2, 2] : Fin 13 → ℤ) (κ g) ∧ SG2.NF Q F16.Refl.SR g = (![23, 23, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1] : Fin 13 → ℚ) (κ g)) ∧
      ((∀ k, Q.chi.colour (ν.symm k) = ![false, true, false, false] k) → ∀ g,
        (∀ k, ((Kfw Q.cs Q.chi F16.Refl.SR g).filter fun A => A.card = k).card =
          ((![[1, 24], [1, 24], [1, 8], [1, 8], [1, 8], [1, 8], [1, 8], [1], [1], [1], [1], [1], [1]] : Fin 13 → List ℕ) (κ g)).getD k 0) ∧
        SG2.rJ Q F16.Refl.SR g = (![1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 13 → ℤ) (κ g) ∧ SG2.NF Q F16.Refl.SR g = (![23, 23, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1] : Fin 13 → ℚ) (κ g))) ∧
  -- the `h`-vectors of the table
  (hv [1, 24, 96, 96] = [1, 21, 51, 23] ∧ hv [1, 24, 80, 64] = [1, 21, 35, 7] ∧ hv [1, 24, 72, 56] = [1, 21, 27, 7] ∧ hv [1, 6, 6] = [1, 4, 1] ∧ hv [1] = [1] ∧ hv [1, 4, 4] = [1, 2, 1] ∧
    hv [1, 24] = [1, 23] ∧ hv [1, 8] = [1, 7])

theorem unitProof_TABD4 : UNIT_TABD4 := by
  refine ⟨?_, by decide +kernel⟩
  intro Q ν hm ω
  have hC : IsCart Q.M ν (fun k l => ct (mD4 k l)) := cart_of hm (by decide)
  obtain ⟨κ, h1, h2, h3, h4⟩ := cls Q.cs hC hGD4 hKD4
  have hw : ∀ l : List (Fin 4), κ (ω l) = clD4 (l.foldr tmD4 0) := fun l => by change κ (Q.cs.wordProd (l.map ν.symm)) = _; rw [wd_el hC hGD4 (i₀ := 0) rfl, h2]
  obtain ⟨i, hi⟩ : ∃ i, ∀ k, gD4 i k = -sr k := ⟨rpD4 1, by decide +kernel⟩
  have hz : ∀ v, σ Q.cs (el Q.cs ν wD4 (rpD4 1)) v = -v := fun v => by
    have h5 : σ Q.cs (el Q.cs ν wD4 (rpD4 1)) = -LinearMap.id := by
      refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
      have h6 := el_sr (cs := Q.cs) hC hGD4 (rpD4 1) (ν b)
      rw [ν.symm_apply_apply, (by decide +kernel : ∀ k, gD4 (rpD4 1) k = -sr k) (ν b), vec_neg, vec_sr, ν.symm_apply_apply] at h6; exact h6
    rw [h5]; rfl
  refine ⟨κ, h1, fun c => (h4 c).trans ?_, ⟨?_, ⟨el Q.cs ν wD4 (rpD4 1), hz, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hc g => ?_, fun hc g => ?_⟩
  · revert c; decide +kernel
  · have := hw []; change κ (Q.cs.wordProd []) = _ at this; rw [Q.cs.wordProd_nil] at this; rw [this]; decide +kernel
  · rw [h2]; decide +kernel
  · change κ (_ * Q.cs.wordProd (([0, 1] : List (Fin 4)).map ν.symm)) = _
    rw [wd_el hC hGD4 (i₀ := 0) rfl, neg_el hC hGD4 hz (j := rpD4 12) (by decide +kernel), h2]; decide +kernel
  all_goals first | (rw [hw]; decide +kernel) | skip
  · obtain ⟨a, b, d⟩ := row Q hC lD4 hGD4 hLD4p hOD4p hc (hMD4p (κ g)) hXD4p (h3 g) (hRD4p (κ g))
    exact ⟨a, b.trans ((by decide : ∀ c, (((fD4p c).length : ℕ) : ℤ) - 1 = (![3, 3, 3, 3, 3, 3, 3, 2, 0, 2, 2, 2, 2] : Fin 13 → ℤ) c) _), d.trans (by generalize κ g = c; fin_cases c <;> norm_num [nD4])⟩
  · obtain ⟨a, b, d⟩ := row Q hC lD4 hGD4 hLD4q hOD4q hc (hMD4q (κ g)) hXD4q (h3 g) (hRD4q (κ g))
    exact ⟨a, b.trans ((by decide : ∀ c, (((fD4q c).length : ℕ) : ℤ) - 1 = (![1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 13 → ℤ) c) _), d.trans (by generalize κ g = c; fin_cases c <;> norm_num [nD4])⟩

end FV

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The Coxeter matrix of `A₂` and its positive roots. -/
def mA2 : Fin 2 → Fin 2 → ℕ := ![![1, 3], ![3, 1]]
def pA2 : Fin 3 → Fin 2 → Z2 := ![![1, 0], ![0, 1], ![1, 1]]
theorem lA2' : IsList (fun k l => ct (mA2 k l)) pA2 := by decide +kernel
def gA2 : Fin 6 → Fin 2 → Fin 2 → Z2 := ![![![1, 0], ![0, 1]], ![![-1, 0], ![1, 1]], ![![1, 1], ![0, -1]], ![![-1, -1], ![1, 0]], ![![0, 1], ![-1, -1]], ![![0, -1], ![-1, 0]]]
def wA2 : Fin 6 → List (Fin 2) := ![[], [0], [1], [1, 0], [0, 1], [0, 1, 0]]
def tmA2 : Fin 2 → Fin 6 → Fin 6 := ![![1, 0, 4, 5, 2, 3], ![2, 3, 0, 1, 5, 4]]
theorem hGA2 : GT (fun k l => ct (mA2 k l)) gA2 wA2 tmA2 := by unfold GT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
def gB2 : Fin 8 → Fin 2 → Fin 2 → Z2 := ![![![1, 0], ![0, 1]], ![![-1, 0], ![r2, 1]], ![![1, r2], ![0, -1]], ![![-1, -r2], ![r2, 1]], ![![1, r2], ![-r2, -1]], ![![-1, -r2], ![0, 1]], ![![1, 0], ![-r2, -1]], ![![-1, 0], ![0, -1]]]
def wB2 : Fin 8 → List (Fin 2) := ![[], [0], [1], [1, 0], [0, 1], [0, 1, 0], [1, 0, 1], [1, 0, 1, 0]]
def tmB2 : Fin 2 → Fin 8 → Fin 8 := ![![1, 0, 4, 5, 2, 3, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5]]
theorem hGB2 : GT (fun k l => ct (mB2 k l)) gB2 wB2 tmB2 := by unfold GT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The column `k` of the element number `i` is a negative root. -/
def dsc {n G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (i : Fin G) (k : Fin n) : Prop := ∀ m, nn (-(gm i k m))
instance {n G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (i : Fin G) (k : Fin n) : Decidable (dsc gm i k) := by unfold dsc; infer_instance

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
  {C : Fin n → Fin n → Z2} {N G : ℕ} {P : Fin N → Fin n → Z2} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
set_option linter.unusedSectionVars false

theorem dsc_iff (hC : IsCart M ν C) (hP : IsList C P) (hG : GT C gm wd tl) (i : Fin G) (k : Fin n) : cs.IsRightDescent (el cs ν wd i) (ν.symm k) ↔ dsc gm i k := by
  have h0 := el_sr (cs := cs) hC hG i k
  constructor
  · intro h
    have h1 : ∀ b, σ cs (el cs ν wd i) (simpleRoot (ν.symm k)) b ≤ 0 := Glue.nonpos_of_length_gt cs _ _ h
    rw [h0] at h1
    obtain ⟨j, hj | hj⟩ := (root_iff (cs := cs) hC hP (vec ν (gm i k))).1 ⟨el cs ν wd i, _, h0⟩
    · exfalso
      have h2 : vec ν (P j) ∈ positiveRoots cs := (pos_iff hC hP _).2 ⟨j, rfl⟩
      refine not_pos_neg h2 ⟨(Glue.neg_mem_roots_iff cs _).2 h2.1, fun b => ?_⟩
      have := h1 b; rw [hj] at this; rw [Finsupp.neg_apply]; linarith
    · have h3 : gm i k = -P j := vec_inj (ν := ν) (by rw [hj, vec_neg])
      intro m; rw [h3, Pi.neg_apply, neg_neg]; exact hP.2.2.2 j m
  · intro h
    by_contra hn
    have h1 : ∀ b, 0 ≤ σ cs (el cs ν wd i) (simpleRoot (ν.symm k)) b := Glue.nonneg_of_length_lt cs _ _ (by have := cs.not_isRightDescent_iff.1 hn; omega)
    rw [h0] at h1
    refine (show (simpleRoot (ν.symm k) : B →₀ ℝ) ≠ 0 from fun h => by have := congrArg (fun v => v (ν.symm k)) h; simp [simpleRoot] at this) ?_
    have h2 : σ cs (el cs ν wd i) (simpleRoot (ν.symm k)) = 0 := by
      rw [h0]; refine vext (ν := ν) fun m => ?_
      have h3 := h1 (ν.symm m); have h4 := ev_nn (h m)
      rw [vec_at] at h3; rw [map_neg] at h4; rw [vec_at]; exact le_antisymm (neg_nonneg.1 h4) h3
    have h5 := congrArg (σ cs (el cs ν wd i)⁻¹) h2
    rwa [← repm, inv_mul_cancel, rep1, map_zero] at h5

/-- The numbers of the elements with exactly one right descent, and of the positive roots. -/
theorem ji_tab (cs : CoxeterSystem M W) (hC : IsCart M ν C) (hP : IsList C P) (hG : GT C gm wd tl) (hi : Function.Injective P) {a : ℕ} (ha : (Finset.univ.filter fun i => (Finset.univ.filter fun k => dsc gm i k).card = 1).card = a) :
    {g : W | ∃! b, cs.IsRightDescent g b}.ncard = a ∧ (positiveRoots cs).ncard = N := by
  constructor
  · rw [← ha, ← Set.ncard_coe_finset]
    symm
    have key : ∀ i, (∃! b, cs.IsRightDescent (el cs ν wd i) b) ↔ (Finset.univ.filter fun k => dsc gm i k).card = 1 := fun i => by
      rw [Finset.card_eq_one]
      constructor
      · rintro ⟨b, h1, h2⟩
        obtain ⟨k, rfl⟩ := ν.symm.surjective b
        refine ⟨k, Finset.ext fun l => ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => ν.symm.injective (h2 _ ((dsc_iff hC hP hG i l).2 h.2)), fun h => ⟨Finset.mem_univ _, h ▸ (dsc_iff hC hP hG i k).1 h1⟩⟩
      · rintro ⟨k, h⟩
        have h1 : ∀ l, dsc gm i l ↔ l = k := fun l => by rw [← Finset.mem_singleton, ← h, Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
        refine ⟨ν.symm k, (dsc_iff hC hP hG i k).2 ((h1 k).2 rfl), fun b hb => ?_⟩
        obtain ⟨l, rfl⟩ := ν.symm.surjective b
        rw [(h1 l).1 ((dsc_iff hC hP hG i l).1 hb)]
    refine Set.ncard_congr (fun i _ => el cs ν wd i) (fun i hi => (key i).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2) (fun i j _ _ h => el_inj hC hG h) fun g hg => ?_
    obtain ⟨i, rfl⟩ := el_surj (cs := cs) hC hG g
    exact ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (key i).1 hg⟩), rfl⟩
  · have h1 : positiveRoots cs = Set.range fun i => vec ν (P i) := by
      ext γ; rw [pos_iff hC hP]; exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
    rw [h1, ← Set.image_univ, Set.ncard_image_of_injective _ fun i j h => hi (vec_inj h), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
end

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

theorem card_clo2 {G : Type} [Group G] {f r : G} (hf : f * f = 1) (h : f * r * f = r⁻¹) (hr : 0 < orderOf r) (hn : ∀ i : ℕ, f ≠ r ^ i) :
    Nat.card (Subgroup.closure {f, r}) = 2 * orderOf r := by
  have hnd : ∀ i j : ℕ, r ^ i ≠ f * r ^ j := fun i j h' => by
    have h1 : f = r ^ (i + (orderOf r - 1) * j) := by
      have h2 : r ^ j * r ^ ((orderOf r - 1) * j) = 1 := by
        rw [← pow_add, show j + (orderOf r - 1) * j = orderOf r * j by obtain ⟨m, hm⟩ : ∃ m, orderOf r = m + 1 := ⟨orderOf r - 1, by omega⟩; rw [hm]; simp; ring, pow_mul, pow_orderOf_eq_one, one_pow]
      rw [pow_add, h', mul_assoc, h2, mul_one]
    exact hn _ h1
  have hfm : f ∈ Subgroup.closure {f, r} := Subgroup.subset_closure (Or.inl rfl)
  have hrm : r ∈ Subgroup.closure {f, r} := Subgroup.subset_closure (Or.inr rfl)
  have e : (Subgroup.closure {f, r} : Set G) = ((Finset.range (orderOf r)).image (fun i => r ^ i) ∪ (Finset.range (orderOf r)).image (fun i => f * r ^ i) : Finset G) := by
    ext g
    simp only [SetLike.mem_coe, Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hg
      rcases clo hf h hr hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i % orderOf r, Nat.mod_lt _ hr, pow_mod_orderOf r i⟩
      · exact Or.inr ⟨i % orderOf r, Nat.mod_lt _ hr, by rw [pow_mod_orderOf]⟩
    · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
      · exact Subgroup.pow_mem _ hrm i
      · exact Subgroup.mul_mem _ hfm (Subgroup.pow_mem _ hrm i)
  have hinj : Set.InjOn (fun i => r ^ i) (Finset.range (orderOf r) : Set ℕ) := fun i hi j hj hij => pow_injOn_Iio_orderOf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  have hc : Nat.card (Subgroup.closure {f, r}) = (Subgroup.closure {f, r} : Set G).ncard := (Nat.card_coe_set_eq _)
  rw [hc, e, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn, Finset.card_range, two_mul]
  · exact fun i hi j hj hij => hinj hi hj (mul_left_cancel hij)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
    exact hnd i j hj.symm

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
set_option linter.unusedSectionVars false

/-- A parabolic subgroup of rank two has `2 m` elements. -/
theorem card_par2 {i j : B} (hij : i ≠ j) : Nat.card (F2.CoxParabolic.parabolic cs {i, j}) = 2 * M i j := by
  let s := cs.simple i; let t := cs.simple j
  have hs : s * s = 1 := cs.simple_mul_simple_self i
  have ht : t * t = 1 := cs.simple_mul_simple_self j
  have hor : orderOf (s * t) = M i j := F16.Glue.orderOf_simple_mul_simple cs i j
  have hpos : 0 < orderOf (s * t) := orderOf_pos _
  have e : F2.CoxParabolic.parabolic cs {i, j} = Subgroup.closure {s, s * t} := by
    unfold F2.CoxParabolic.parabolic
    rw [Set.image_pair]
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
    · have h1 : s ∈ Subgroup.closure ({s, s * t} : Set W) := Subgroup.subset_closure (Or.inl rfl)
      have h2 : s * t ∈ Subgroup.closure ({s, s * t} : Set W) := Subgroup.subset_closure (Or.inr rfl)
      rintro x (rfl | rfl)
      · exact h1
      · have := Subgroup.mul_mem _ h1 h2; rwa [← mul_assoc, hs, one_mul] at this
    · have h1 : s ∈ Subgroup.closure ({s, t} : Set W) := Subgroup.subset_closure (Or.inl rfl)
      have h2 : t ∈ Subgroup.closure ({s, t} : Set W) := Subgroup.subset_closure (Or.inr rfl)
      rintro x (rfl | rfl)
      · exact h1
      · exact Subgroup.mul_mem _ h1 h2
  rw [e, card_clo2 hs ?_ hpos ?_, hor]
  · rw [← mul_assoc, hs, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_left hs, inv_eq_of_mul_eq_one_left ht]
  · intro k hk
    have h1 := congrArg cs.lengthParity hk
    rw [map_pow, map_mul, cs.lengthParity_simple, cs.lengthParity_simple] at h1
    rw [show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by decide, one_pow] at h1
    exact absurd h1 (by decide)

/-- The elements without a right descent in `J`. -/
theorem card_min (J : Set B) : {g : W | ∀ i ∈ J, ¬ cs.IsRightDescent g i}.ncard * Nat.card (F2.CoxParabolic.parabolic cs J) = Nat.card W := by
  let A : Set W := {g : W | ∀ i ∈ J, ¬ cs.IsRightDescent g i}
  have e : (A ×ˢ (F2.CoxParabolic.parabolic cs J : Set W)).ncard = Nat.card W := by
    rw [← Set.ncard_univ]
    refine Set.ncard_congr (fun p _ => p.1 * p.2) (fun _ _ => Set.mem_univ _) (fun p q hp hq h => ?_) fun g _ => ?_
    · obtain ⟨z, -, h2⟩ := F2.CoxParabolic.existsUnique_isMinimalCosetRep_mul cs J (p.1 * p.2)
      exact (h2 p ⟨(F2.CoxParabolic.isMinimalCosetRep_iff cs).2 hp.1, hp.2, rfl⟩).trans (h2 q ⟨(F2.CoxParabolic.isMinimalCosetRep_iff cs).2 hq.1, hq.2, h⟩).symm
    · obtain ⟨z, ⟨h1, h2, h3⟩, -⟩ := F2.CoxParabolic.existsUnique_isMinimalCosetRep_mul cs J g
      exact ⟨z, ⟨(F2.CoxParabolic.isMinimalCosetRep_iff cs).1 h1, h2⟩, h3.symm⟩
  rw [Set.ncard_prod] at e
  exact e

/-- **The elements with exactly one right descent, for every finite `W`**: the sum over the nodes `k` of `|W| / |W_{I ∖ k}| - 1`. -/
theorem card_one : ({g : W | ∃! b, cs.IsRightDescent g b}.ncard : ℤ) = ∑ k : B, ((Nat.card W / Nat.card (F2.CoxParabolic.parabolic cs {i | i ≠ k}) : ℕ) - 1 : ℤ) := by
  letI : Fintype W := Fintype.ofFinite W
  let A : B → Finset W := fun k => Finset.univ.filter fun g => (∀ i, i ≠ k → ¬ cs.IsRightDescent g i) ∧ g ≠ 1
  have hd : ∀ {g : W}, g ≠ 1 → ∃ i, cs.IsRightDescent g i := fun {g} hg => cs.exists_rightDescent_of_ne_one hg
  have h1 : {g : W | ∃! b, cs.IsRightDescent g b} = (Finset.univ.biUnion A : Finset W) := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_filter]
    constructor
    · rintro ⟨b, hb, hu⟩
      exact ⟨b, fun i hi h => hi (hu i h), fun h => by rw [h] at hb; exact cs.not_isRightDescent_one b hb⟩
    · rintro ⟨k, h, hg⟩
      obtain ⟨i, hi⟩ := hd hg
      have hik : i = k := by by_contra h'; exact h i h' hi
      exact ⟨k, hik ▸ hi, fun j hj => by by_contra h'; exact h j h' hj⟩
  rw [h1, Set.ncard_coe_finset, Finset.card_biUnion, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := card_min cs {i | i ≠ k}
    have h3 : 0 < Nat.card (F2.CoxParabolic.parabolic cs {i | i ≠ k}) := Nat.card_pos
    have h4 : {g : W | ∀ i ∈ {i | i ≠ k}, ¬ cs.IsRightDescent g i} = ((insert 1 (A k) : Finset W) : Set W) := by
      ext g
      simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_cases hg : g = 1
        · exact Or.inl hg
        · exact Or.inr ⟨h, hg⟩
      · rintro (rfl | h)
        · exact fun i _ => cs.not_isRightDescent_one i
        · exact h.1
    rw [h4, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [A])] at h2
    rw [← h2, Nat.mul_div_cancel _ h3]; push_cast; ring
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun g hg hg' => ?_
    obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hg).2; obtain ⟨h4, -⟩ := (Finset.mem_filter.1 hg').2
    obtain ⟨i, hi⟩ := hd h3
    by_cases hik : i = k
    · exact h4 i (hik ▸ hkl) hi
    · exact h2 i hik hi

/-- Rank three. -/
theorem card_one3 (ν : B ≃ Fin 3) : ({g : W | ∃! b, cs.IsRightDescent g b}.ncard : ℤ) =
    ((Nat.card W / (2 * M (ν.symm 1) (ν.symm 2)) : ℕ) - 1 : ℤ) + ((Nat.card W / (2 * M (ν.symm 0) (ν.symm 2)) : ℕ) - 1) + ((Nat.card W / (2 * M (ν.symm 0) (ν.symm 1)) : ℕ) - 1) := by
  rw [card_one cs, ← Equiv.sum_comp ν.symm, Fin.sum_univ_three]
  have h : ∀ k i j : Fin 3, (∀ l, l ≠ k ↔ l = i ∨ l = j) → {b | b ≠ ν.symm k} = ({ν.symm i, ν.symm j} : Set B) := fun k i j h => by
    ext b
    obtain ⟨l, rfl⟩ := ν.symm.surjective b
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ν.symm.injective.eq_iff, ne_eq]
    exact h l
  have hn : ∀ i j : Fin 3, i ≠ j → ν.symm i ≠ ν.symm j := fun i j h h' => h (ν.symm.injective h')
  rw [h 0 1 2 (by decide), h 1 0 2 (by decide), h 2 0 1 (by decide), card_par2 cs (hn 1 2 (by decide)), card_par2 cs (hn 0 2 (by decide)), card_par2 cs (hn 0 1 (by decide))]
end

section
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Type `H₃`: `59` elements with exactly one right descent, `15` positive roots. -/
theorem ji_H3 (Q : F18.CoxFactor) (h : P6TAB.HasType Q CoxeterMatrix.H₃) : {g : Q.G | ∃! b, Q.cs.IsRightDescent g b}.ncard = 59 ∧ (positiveRoots Q.cs).ncard = 15 := by
  obtain ⟨⟨c1, c2, -⟩, -⟩ := (P6TAB.unitProof_P6TAB.1 Q).1 h
  obtain ⟨e, he⟩ := h
  constructor
  · have h1 := card_one3 Q.cs e
    rw [c1, he, he, he] at h1
    simp only [Equiv.apply_symm_apply] at h1
    have h2 : ((120 / (2 * CoxeterMatrix.H₃ 1 2) : ℕ) - 1 : ℤ) + ((120 / (2 * CoxeterMatrix.H₃ 0 2) : ℕ) - 1) + ((120 / (2 * CoxeterMatrix.H₃ 0 1) : ℕ) - 1) = 59 := by decide
    exact_mod_cast h1.trans h2
  · let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
    have h1 := F26.coxnum Q.cs Q.irr χ'
    rw [F26.Opt.ncard_roots, Fintype.card_congr e, Fintype.card_fin, show χ'.order = 10 from c2] at h1
    omega
end

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The point `∑ x_j α_j / √2` of `L`, the sum over the nodes `j` other than the branch node `1`. -/
noncomputable def ptD {B : Type} [Fintype B] (ν : B ≃ Fin 4) (x : Fin 4 → ℝ) : B →₀ ℝ := ∑ j ∈ Finset.univ.erase 1, (x j / √2) • simpleRoot (ν.symm j)

/-- `j`, `k`, `l` are the three nodes `1`, `3`, `4` of `D₄` in some order (indices `0`, `2`, `3`). -/
def Tri (j k l : Fin 4) : Prop := j ≠ 1 ∧ k ≠ 1 ∧ l ≠ 1 ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
instance (j k l : Fin 4) : Decidable (Tri j k l) := by unfold Tri; infer_instance

/-- The caption of the figure of a chart in type `D₄` (nodes `0`, `1`, `2`, `3` for `1`, `2`, `3`, `4`). -/
def UNIT_D4F : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 4),
    (∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true, true] k) →
      let a : Fin 4 → (B →₀ ℝ) := fun k => simpleRoot (ν.symm k); let ω : Fin 4 → (B →₀ ℝ) := fun k => TWM.fundW M (ν.symm k)
      let w := cs.simple (ν.symm 0) * cs.simple (ν.symm 2) * cs.simple (ν.symm 3)
      let θ := a 0 + (2 : ℝ) • a 1 + a 2 + a 3
      let y := ptD ν; let lam := E1.lamP (Glue.toF16 χ) true
      let T : Fin 4 → Fin 4 → Fin 4 → Finset (B →₀ ℝ) := fun j k l => {a j, a j + a 1, a j + a 1 + a k, a j + a 1 + a l}
      let T₀ : Finset (B →₀ ℝ) := {a 0 + a 1 + a 2, a 0 + a 1 + a 3, a 2 + a 1 + a 3}
      -- the data of the block of `-ω₂`, the chart `C₀` and its walls
      (R0B.Stab cs (-(ω 1)) = {g | ∃ A : Finset (Fin 4), 1 ∉ A ∧ g = sA cs ν A} ∧ R0B.Lfix cs w = {v | ∃ x, v = y x} ∧ R0.NQ cs (-(ω 1)) = {γ | γ ∈ positiveRoots cs ∧ γ (ν.symm 1) ≠ 0} ∧
        R0.C0 χ true = {v | ∃ x, (∀ j, j ≠ 1 → 0 ≤ x j) ∧ v = y x} ∧ (∀ x x', y x = y x' ↔ ∀ j, j ≠ 1 → x j = x' j)) ∧
      -- the highest root, and the shaded triangle in its wall
      (θ ∈ R0.NQ cs (-(ω 1)) ∧ (∀ γ ∈ positiveRoots cs, ∀ b, γ b ≤ θ b) ∧ (∀ j, j ≠ 1 → E1.formP M θ (a j) = 0) ∧ (∀ x, E1.formP M θ (y x) = 0) ∧
        ∀ x, y x ∈ G2.Wall χ true θ ↔ ∀ j k l, Tri j k l → x j ≤ x k + x l) ∧
      -- the sides of the triangle
      (∀ j k l, Tri j k l → ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) →
        (y x ∈ G2.Wall χ true (a j + a 1) ↔ x j = x k + x l) ∧ (y x ∈ G2.Wall χ true (a 1 + a k + a l) ↔ x j = x k + x l)) ∧
      -- the points of the chart outside the old walls: the three pieces
      (∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → ((∀ γ ∈ R0.NQ cs (-(ω 1)), y x ∉ G2.Wall χ true γ) ↔ ∃ j k l, Tri j k l ∧ x k + x l < x j)) ∧
      -- the corner, the new atom and its midpoint
      (∀ j, j ≠ 1 → a j = y (Pi.single j √2) ∧ lam (a j) = ω j ∧ lam (a j + a 1) = ω j - ω 1 ∧ E3A.Flab (Glue.toF16 χ) true (a j) = a j + a 1 ∧
        R1.Mo χ true (a j) = ω j - (1 / 2 : ℝ) • ω 1 ∧ ω j - (1 / 2 : ℝ) • ω 1 = (1 / 2 : ℝ) • a j ∧
        R0.IsFree χ true {a j, a j + a 1} ∧ R0B.IsRealised χ true w 1 {a j, a j + a 1} ∧ R7.IsNew χ true (-(ω 1)) {a j, a j + a 1}) ∧
      -- the maximal free faces: one new face for each piece, with its cell, and one old face
      ((∀ S, (R0.IsFree χ true S ∧ ∀ S', R0.IsFree χ true S' → S ⊆ S' → S' = S) ↔ S = T₀ ∨ ∃ j k l, Tri j k l ∧ S = T j k l) ∧
        ¬ R7.IsNew χ true (-(ω 1)) T₀ ∧
        ∀ j k l, Tri j k l → R0B.IsRealised χ true w 1 (T j k l) ∧ R7.IsNew χ true (-(ω 1)) (T j k l) ∧
          ∀ x, (∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ y x = r • R1.Mo χ true (a j) + s • R1.Mo χ true (a j + a 1 + a k) + t • R1.Mo χ true (a j + a 1 + a l)) ↔
            (∀ i, i ≠ 1 → 0 ≤ x i) ∧ x k + x l ≤ x j)

section D4F
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 4}
set_option linter.unusedSectionVars false

theorem tri6 : ∀ j k l : Fin 4, Tri j k l → (j = 0 ∧ k = 2 ∧ l = 3) ∨ (j = 0 ∧ k = 3 ∧ l = 2) ∨ (j = 2 ∧ k = 0 ∧ l = 3) ∨ (j = 2 ∧ k = 3 ∧ l = 0) ∨ (j = 3 ∧ k = 0 ∧ l = 2) ∨ (j = 3 ∧ k = 2 ∧ l = 0) := by decide

theorem er1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide

theorem ptD_eq (x : Fin 4 → ℝ) : ptD ν x = (x 0 / √2) • simpleRoot (ν.symm 0) + (x 2 / √2) • simpleRoot (ν.symm 2) + (x 3 / √2) • simpleRoot (ν.symm 3) := by
  unfold ptD; rw [er1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

theorem ptD_at (x : Fin 4 → ℝ) (k : Fin 4) : ptD ν x (ν.symm k) = if k = 1 then 0 else x k / √2 := by
  rw [ptD_eq]; simp only [Finsupp.add_apply, Finsupp.smul_apply, sr_at, smul_eq_mul]
  fin_cases k <;> simp

theorem ptD_ext (x : Fin 4 → ℝ) (v : B →₀ ℝ) : v = ptD ν x ↔ v (ν.symm 1) = 0 ∧ ∀ k, k ≠ 1 → v (ν.symm k) = x k / √2 := by
  constructor
  · rintro rfl; exact ⟨by rw [ptD_at]; rfl, fun k hk => by rw [ptD_at, ite_eq_right hk]⟩
  · rintro ⟨h1, h2⟩
    refine vext (ν := ν) fun k => ?_
    rw [ptD_at]; split_ifs with h
    · rw [h, h1]
    · exact h2 k h

theorem cDD (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) : IsCart M ν fun k l => ct (mD4 k l) := cart_of hm (by decide)

/-- The pairings of the simple roots with a point of `L`. -/
theorem pairD (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) (x : Fin 4 → ℝ) (k : Fin 4) :
    E1.formP M (simpleRoot (ν.symm k)) (ptD ν x) = if k = 1 then -((x 0 + x 2 + x 3) / √2) else √2 * x k := by
  obtain ⟨e0, e1⟩ := ev01
  have hp := sq2p
  have hC := cDD hm
  have h2 : ∀ t : ℝ, t / √2 * 2 = √2 * t := fun t => by rw [dv2]; ring
  rw [ptD_eq, faddr, faddr, fsmulr, fsmulr, fsmulr, hC, hC, hC]
  fin_cases k
  · change x 0 / √2 * ev 2 + x 2 / √2 * ev 0 + x 3 / √2 * ev 0 = √2 * x 0; rw [evt, e0, h2]; ring
  · change x 0 / √2 * ev (-1) + x 2 / √2 * ev (-1) + x 3 / √2 * ev (-1) = -((x 0 + x 2 + x 3) / √2); rw [map_neg, e1]; ring
  · change x 0 / √2 * ev 0 + x 2 / √2 * ev 2 + x 3 / √2 * ev 0 = √2 * x 2; rw [evt, e0, h2]; ring
  · change x 0 / √2 * ev 0 + x 2 / √2 * ev 0 + x 3 / √2 * ev 2 = √2 * x 3; rw [evt, e0, h2]; ring

/-- The pairing of a root with a point of `L`, times `√2`. -/
theorem pairV (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) (x : Fin 4 → ℝ) (v : Fin 4 → Z2) :
    √2 * E1.formP M (vec ν v) (ptD ν x) = 2 * (ev (v 0) * x 0 + ev (v 2) * x 2 + ev (v 3) * x 3) - ev (v 1) * (x 0 + x 2 + x 3) := by
  have h : √2 * √2 = 2 := sq2
  rw [f_vec, Fin.sum_univ_four, pairD hm, pairD hm, pairD hm, pairD hm]
  rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), dv2]
  linear_combination (ev (v 0) * x 0 + ev (v 2) * x 2 + ev (v 3) * x 3 - ev (v 1) * (x 0 + x 2 + x 3) / 2) * h

/-- `λ_b` for a label `b` in coordinates, from the pairings. -/
theorem lamD (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false, true, true]) (b : B →₀ ℝ) (v : B →₀ ℝ)
    (h : ∀ k, E1.formP M (simpleRoot (ν.symm k)) v = if k = 1 then -b (ν.symm k) else b (ν.symm k)) : E1.lamP (Glue.toF16 χ) true b = v :=
  nondeg' (ν := ν) cs fun k => by
    rw [lamP_s cs χ hc, h]
    by_cases hk : k = 1
    · subst hk; rfl
    · rw [ite_eq_right hk, ite_eq_left ((by decide : ∀ k : Fin 4, k ≠ 1 → (![true, false, true, true] : Fin 4 → Bool) k = true) k hk)]

/-- The labels orthogonal to a root `γ` of a wall: a vector that is non-negative on all their vectors is non-negative on the wall. -/
theorem wall_nn (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false, true, true]) (g r : Fin 4 → Z2) (hg : vec ν g ∈ positiveRoots cs)
    (h : ∀ a, dl 1 g (lbD4p a) = 0 → nn (dl 1 r (lbD4p a))) {v : B →₀ ℝ} (hv : v ∈ G2.Wall χ true (vec ν g)) : 0 ≤ E1.formP M (vec ν r) v := by
  have hC := cDD hm
  have hcc : IsCol χ ν fun k => decide (k ≠ 1) := fun k => (hc k).trans (by fin_cases k <;> decide)
  obtain ⟨S, hS, hP, t, ht, rfl⟩ := ((G4.unitProof_G4 B W M cs χ true _ hg).2.1 _).1 hv
  have hsub : S ⊆ F16.aPos cs := by unfold F16.gammaC at hS; exact Finset.mem_powerset.1 ((@Finset.mem_filter _ _ (_) _ _).1 hS).1
  rw [fsumR]
  refine Finset.sum_nonneg fun b hb => ?_
  rw [fsmulr]
  refine mul_nonneg (ht b hb) ?_
  obtain ⟨a, rfl⟩ := lab_all hC lD4 hLD4p (hsub hb)
  rw [f_lam cs hcc]
  refine ev_nn (h a (ev_zero.1 ?_))
  rw [← f_lam cs hcc]; exact hP.2 _ hb

/-- A point of the triangle that lies on the sides given by the root `γ` lies in the wall of `γ`. -/
theorem wall_in (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false, true, true]) (g : Fin 4 → Z2) (hg : vec ν g ∈ positiveRoots cs) (x : Fin 4 → ℝ)
    (h1 : 0 ≤ x 0 + x 2 - x 3) (h2 : 0 ≤ x 0 + x 3 - x 2) (h3 : 0 ≤ x 2 + x 3 - x 0)
    (g1 : dl 1 g (lbD4p 7) = 0 ∨ x 0 + x 2 - x 3 = 0) (g2 : dl 1 g (lbD4p 8) = 0 ∨ x 0 + x 3 - x 2 = 0) (g3 : dl 1 g (lbD4p 9) = 0 ∨ x 2 + x 3 - x 0 = 0) : ptD ν x ∈ G2.Wall χ true (vec ν g) := by
  have hC := cDD hm
  have hcc : IsCol χ ν fun k => decide (k ≠ 1) := fun k => (hc k).trans (by fin_cases k <;> decide)
  have hp := sq2p
  obtain ⟨e0, e1⟩ := ev01
  let u : Fin 16 → ℝ := fun a => if a = 7 then (x 0 + x 2 - x 3) / √2 else if a = 8 then (x 0 + x 3 - x 2) / √2 else (x 2 + x 3 - x 0) / √2
  let S : Finset (B →₀ ℝ) := (({7, 8, 9} : Finset (Fin 16)).filter fun a => dl 1 g (lbD4p a) = 0).image fun a => vec ν (lbD4p a)
  have hinj : Function.Injective fun a => vec ν (lbD4p a) := fun a b h => hLD4p.2.2.2.1 (vec_inj h)
  have hT : S ⊆ SU ν lbD4p obD4p (fsD4p 43) := by
    unfold SU
    refine Finset.image_subset_image ((Finset.filter_subset _ _).trans ?_)
    decide +kernel
  have hgam : S ∈ F16.gammaC (Glue.toF16 χ) := HXG4WAux.gamma_mono (Glue.toF16 χ) ((stab_tab (cs := cs) hC lD4 hLD4p hOD4p hc _).2 ⟨43, rfl⟩).1 hT
  obtain ⟨t, ht⟩ : ∃ t : (B →₀ ℝ) → ℝ, ∀ a, t (vec ν (lbD4p a)) = u a := ⟨fun b => if h : ∃ a, b = vec ν (lbD4p a) then u h.choose else 0, fun a => by
    have h : ∃ a', vec ν (lbD4p a) = vec ν (lbD4p a') := ⟨a, rfl⟩
    beta_reduce; rw [dif_pos h, ← hinj h.choose_spec]⟩
  have l7 : E1.lamP (Glue.toF16 χ) true (vec ν (lbD4p 7)) = ptD ν ![1 / √2, 0, 1 / √2, 0] := lamD hm hc _ _ fun k => by
    rw [pairD hm, vec_at]; have : √2 * (1 / √2) = 1 := mul_one_div_cancel hp.ne'
    fin_cases k
    · exact this.trans e1.symm
    · change -((1 / √2 + 1 / √2 + 0) / √2) = -ev 1; rw [e1, add_zero, ← add_div, div_div, sq2]; norm_num
    · exact this.trans e1.symm
    · exact (mul_zero _).trans e0.symm
  have l8 : E1.lamP (Glue.toF16 χ) true (vec ν (lbD4p 8)) = ptD ν ![1 / √2, 0, 0, 1 / √2] := lamD hm hc _ _ fun k => by
    rw [pairD hm, vec_at]; have : √2 * (1 / √2) = 1 := mul_one_div_cancel hp.ne'
    fin_cases k
    · exact this.trans e1.symm
    · change -((1 / √2 + 0 + 1 / √2) / √2) = -ev 1; rw [e1, add_zero, ← add_div, div_div, sq2]; norm_num
    · exact (mul_zero _).trans e0.symm
    · exact this.trans e1.symm
  have l9 : E1.lamP (Glue.toF16 χ) true (vec ν (lbD4p 9)) = ptD ν ![0, 0, 1 / √2, 1 / √2] := lamD hm hc _ _ fun k => by
    rw [pairD hm, vec_at]; have : √2 * (1 / √2) = 1 := mul_one_div_cancel hp.ne'
    fin_cases k
    · exact (mul_zero _).trans e0.symm
    · change -((0 + 1 / √2 + 1 / √2) / √2) = -ev 1; rw [e1, zero_add, ← add_div, div_div, sq2]; norm_num
    · exact this.trans e1.symm
    · exact this.trans e1.symm
  have hu : ∀ a, a ∈ ({7, 8, 9} : Finset (Fin 16)) → 0 ≤ u a ∧ (dl 1 g (lbD4p a) = 0 ∨ u a = 0) := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨div_nonneg h1 hp.le, g1.imp id fun h => by change (x 0 + x 2 - x 3) / √2 = 0; rw [h, zero_div]⟩
    · exact ⟨div_nonneg h2 hp.le, g2.imp id fun h => by change (x 0 + x 3 - x 2) / √2 = 0; rw [h, zero_div]⟩
    · exact ⟨div_nonneg h3 hp.le, g3.imp id fun h => by change (x 2 + x 3 - x 0) / √2 = 0; rw [h, zero_div]⟩
  refine ((G4.unitProof_G4 B W M cs χ true _ hg).2.1 _).2 ⟨S, hgam, ⟨hg.1, fun b hb => ?_⟩, t, fun b hb => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [f_lam cs hcc, (Finset.mem_filter.1 ha).2, e0]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [ht]; exact (hu a (Finset.mem_filter.1 ha).1).1
  · symm
    rw [Finset.sum_image fun a _ b _ h => hinj h, Finset.sum_filter_of_ne, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ht, ht, ht, l7, l8, l9, ptD_ext]
    · change _ ∧ _
      have q : ∀ (y : Fin 4 → ℝ) k, ptD ν y (ν.symm k) = if k = 1 then 0 else y k / √2 := ptD_at
      refine ⟨by simp only [Finsupp.add_apply, Finsupp.smul_apply, q]; simp, fun k hk => ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, q, smul_eq_mul, ite_eq_right hk]
      change (x 0 + x 2 - x 3) / √2 * _ + ((x 0 + x 3 - x 2) / √2 * _ + (x 2 + x 3 - x 0) / √2 * _) = _
      fin_cases k
      · change _ * (1 / √2 / √2) + (_ * (1 / √2 / √2) + _ * (0 / √2)) = x 0 / √2; rw [div_div 1, sq2]; ring
      · exact absurd rfl hk
      · change _ * (1 / √2 / √2) + (_ * (0 / √2) + _ * (1 / √2 / √2)) = x 2 / √2; rw [div_div 1, sq2]; ring
      · change _ * (0 / √2) + (_ * (1 / √2 / √2) + _ * (1 / √2 / √2)) = x 3 / √2; rw [div_div 1, sq2]; ring
    · intro a ha h
      by_contra h'
      exact h (by rw [ht, (hu a ha).2.resolve_left h', zero_smul])

end D4F

set_option maxHeartbeats 3200000 in
theorem unitProof_D4F : UNIT_D4F := by
  intro B W _ M _ _ cs χ ν hm hc a ω w θ y lam T T₀
  have hC := cDD hm
  have hcc : IsCol χ ν fun k => decide (k ≠ 1) := fun k => (hc k).trans (by fin_cases k <;> decide)
  have hp := sq2p
  obtain ⟨e0, e1⟩ := ev01
  have hJ : ∀ k l : Fin 4, k ≠ 1 → l ≠ 1 → k ≠ l → ct (mD4 k l) = 0 := by decide
  have c1 : Ctr (1 : Fin 4) pD4 := by unfold Ctr; decide +kernel
  have c0 : Ctr0 (1 : Fin 4) pD4 := by unfold Ctr0; decide +kernel
  have hw : w = sA cs ν (Finset.univ.erase 1) := rep_inj (ν := ν) cs fun k => by
    have h := sa_word (cs := cs) hC hJ [0, 2, 3] (by decide) (by decide) (simpleRoot (ν.symm k))
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc] at h
    rw [show w = cs.simple (ν.symm 0) * cs.simple (ν.symm 2) * cs.simple (ν.symm 3) from rfl, h, sa_act hC hJ (Finset.notMem_erase _ _)]
    rfl
  have hA0 : sA cs ν ∅ = 1 := by unfold sA; rw [Finset.toList_empty, List.map_nil, cs.wordProd_nil]
  have hNQ : ∀ γ, γ ∈ R0.NQ cs (-(ω 1)) ↔ ∃ i, pD4 i 1 ≠ 0 ∧ γ = vec ν (pD4 i) := fun γ => nq_neg cs hC lD4 c1 γ
  have hpos : ∀ i, vec ν (pD4 i) ∈ positiveRoots cs := fun i => (pos_iff hC lD4 _).2 ⟨i, rfl⟩
  have v4 : ∀ p q r s : Z2, vec ν ![p, q, r, s] = ev p • a 0 + ev q • a 1 + ev r • a 2 + ev s • a 3 := fun p q r s => by rw [vec_eq, Fin.sum_univ_four]; rfl
  have hθ : θ = vec ν ![1, 2, 1, 1] := by rw [v4, e1, evt]; simp only [one_smul]; rfl
  have hθp : vec ν ![1, 2, 1, 1] ∈ positiveRoots cs := hpos 11
  have ypair := fun x v => pairV hm (ν := ν) x v
  have hzero : ∀ {t : ℝ}, √2 * t = 0 ↔ t = 0 := fun {t} => ⟨fun h => (mul_eq_zero.1 h).resolve_left hp.ne', fun h => by rw [h, mul_zero]⟩
  have hnn : ∀ {t : ℝ}, 0 ≤ √2 * t ↔ 0 ≤ t := fun {t} => mul_nonneg_iff_of_pos_left hp
  -- the wall of `θ`
  have wθ : ∀ x, y x ∈ G2.Wall χ true θ ↔ 0 ≤ x 0 + x 2 - x 3 ∧ 0 ≤ x 0 + x 3 - x 2 ∧ 0 ≤ x 2 + x 3 - x 0 := fun x => by
    rw [hθ]
    constructor
    · intro h
      have g1 := hnn.2 (wall_nn hm hc ![1, 2, 1, 1] ![1, 1, 1, 0] hθp (by decide +kernel) h)
      have g2 := hnn.2 (wall_nn hm hc ![1, 2, 1, 1] ![1, 1, 0, 1] hθp (by decide +kernel) h)
      have g3 := hnn.2 (wall_nn hm hc ![1, 2, 1, 1] ![0, 1, 1, 1] hθp (by decide +kernel) h)
      change 0 ≤ √2 * E1.formP M _ (ptD ν x) at g1 g2 g3
      rw [pairV hm] at g1 g2 g3
      change 0 ≤ 2 * (ev 1 * x 0 + ev 1 * x 2 + ev 0 * x 3) - ev 1 * (x 0 + x 2 + x 3) at g1
      change 0 ≤ 2 * (ev 1 * x 0 + ev 0 * x 2 + ev 1 * x 3) - ev 1 * (x 0 + x 2 + x 3) at g2
      change 0 ≤ 2 * (ev 0 * x 0 + ev 1 * x 2 + ev 1 * x 3) - ev 1 * (x 0 + x 2 + x 3) at g3
      rw [e0, e1] at g1 g2 g3
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact wall_in hm hc _ hθp x h1 h2 h3 (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel))
  -- the pairings with the eight roots
  have pr : ∀ x (p q r s : Z2), √2 * E1.formP M (vec ν ![p, q, r, s]) (y x) = 2 * (ev p * x 0 + ev r * x 2 + ev s * x 3) - ev q * (x 0 + x 2 + x 3) := fun x p q r s => pairV hm x _
  have wz : ∀ x g, y x ∈ G2.Wall χ true (vec ν g) → √2 * E1.formP M (vec ν g) (y x) = 0 := fun x g h => by rw [h.1, mul_zero]
  have side : ∀ (g : Fin 4 → Z2) x, vec ν g ∈ positiveRoots cs → 0 ≤ x 0 + x 2 - x 3 → 0 ≤ x 0 + x 3 - x 2 → 0 ≤ x 2 + x 3 - x 0 →
      (dl 1 g (lbD4p 7) = 0 ∨ x 0 + x 2 - x 3 = 0) → (dl 1 g (lbD4p 8) = 0 ∨ x 0 + x 3 - x 2 = 0) → (dl 1 g (lbD4p 9) = 0 ∨ x 2 + x 3 - x 0 = 0) → y x ∈ G2.Wall χ true (vec ν g) :=
    fun g x h h1 h2 h3 g1 g2 g3 => wall_in hm hc g h x h1 h2 h3 g1 g2 g3
  have S0A : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → (y x ∈ G2.Wall χ true (vec ν ![1, 1, 0, 0]) ↔ x 0 = x 2 + x 3) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h; have := wz x _ h; rw [pr, e0, e1] at this; linarith
    · intro h; exact side _ x (hpos 4) (by linarith) (by linarith) (by linarith) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr (by linarith))
  have S0B : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → (y x ∈ G2.Wall χ true (vec ν ![0, 1, 1, 1]) ↔ x 0 = x 2 + x 3) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h; have := wz x _ h; rw [pr, e0, e1] at this; linarith
    · intro h; exact side _ x (hpos 9) (by linarith) (by linarith) (by linarith) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr (by linarith))
  have Q0A : a 0 + a 1 = vec ν ![1, 1, 0, 0] := by rw [v4, e0, e1]; module
  have Q0B : a 1 + a 2 + a 3 = vec ν ![0, 1, 1, 1] := by rw [v4, e0, e1]; module
  have Q0B' : a 1 + a 3 + a 2 = vec ν ![0, 1, 1, 1] := by rw [v4, e0, e1]; module
  have S2A : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → (y x ∈ G2.Wall χ true (vec ν ![0, 1, 1, 0]) ↔ x 2 = x 0 + x 3) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h; have := wz x _ h; rw [pr, e0, e1] at this; linarith
    · intro h; exact side _ x (hpos 5) (by linarith) (by linarith) (by linarith) (Or.inl (by decide +kernel)) (Or.inr (by linarith)) (Or.inl (by decide +kernel))
  have S2B : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → (y x ∈ G2.Wall χ true (vec ν ![1, 1, 0, 1]) ↔ x 2 = x 0 + x 3) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h; have := wz x _ h; rw [pr, e0, e1] at this; linarith
    · intro h; exact side _ x (hpos 8) (by linarith) (by linarith) (by linarith) (Or.inl (by decide +kernel)) (Or.inr (by linarith)) (Or.inl (by decide +kernel))
  have Q2A : a 2 + a 1 = vec ν ![0, 1, 1, 0] := by rw [v4, e0, e1]; module
  have Q2B : a 1 + a 0 + a 3 = vec ν ![1, 1, 0, 1] := by rw [v4, e0, e1]; module
  have Q2B' : a 1 + a 3 + a 0 = vec ν ![1, 1, 0, 1] := by rw [v4, e0, e1]; module
  have S3A : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → (y x ∈ G2.Wall χ true (vec ν ![0, 1, 0, 1]) ↔ x 3 = x 0 + x 2) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h; have := wz x _ h; rw [pr, e0, e1] at this; linarith
    · intro h; exact side _ x (hpos 6) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel))
  have S3B : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → (y x ∈ G2.Wall χ true (vec ν ![1, 1, 1, 0]) ↔ x 3 = x 0 + x 2) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h; have := wz x _ h; rw [pr, e0, e1] at this; linarith
    · intro h; exact side _ x (hpos 7) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel))
  have Q3A : a 3 + a 1 = vec ν ![0, 1, 0, 1] := by rw [v4, e0, e1]; module
  have Q3B : a 1 + a 0 + a 2 = vec ν ![1, 1, 1, 0] := by rw [v4, e0, e1]; module
  have Q3B' : a 1 + a 2 + a 0 = vec ν ![1, 1, 1, 0] := by rw [v4, e0, e1]; module
  -- the points outside the old walls
  have out : ∀ x, (∀ i, i ≠ 1 → 0 ≤ x i) → ((∀ γ ∈ R0.NQ cs (-(ω 1)), y x ∉ G2.Wall χ true γ) ↔ ∃ j k l, Tri j k l ∧ x k + x l < x j) := fun x hx => by
    have h0 := hx 0 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    constructor
    · intro h
      by_contra h'
      have q : ∀ j k l, Tri j k l → x j ≤ x k + x l := fun j k l ht => by by_contra h''; exact h' ⟨j, k, l, ht, lt_of_not_ge h''⟩
      refine h θ ((hNQ _).2 ⟨11, by decide +kernel, hθ⟩) ((wθ x).2 ⟨?_, ?_, ?_⟩)
      · have := q 3 0 2 (by decide); linarith
      · have := q 2 0 3 (by decide); linarith
      · have := q 0 2 3 (by decide); linarith
    · rintro ⟨j, k, l, ht, hlt⟩ γ hγ hW
      obtain ⟨i, hi, rfl⟩ := (hNQ γ).1 hγ
      have key : x 0 = x 2 + x 3 ∨ x 2 = x 0 + x 3 ∨ x 3 = x 0 + x 2 ∨ x 0 + x 2 + x 3 = 0 ∨ (0 ≤ x 0 + x 2 - x 3 ∧ 0 ≤ x 0 + x 3 - x 2 ∧ 0 ≤ x 2 + x 3 - x 0) := by
        by_cases h11 : i = 11
        · subst h11; exact Or.inr (Or.inr (Or.inr (Or.inr ((wθ x).1 (hθ ▸ hW)))))
        · have hz := wz x _ hW
          rw [pairV hm] at hz
          fin_cases i
          · exact absurd (by decide +kernel) hi
          · change 2 * (ev 0 * x 0 + ev 0 * x 2 + ev 0 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; right; right; right; left; linarith
          · exact absurd (by decide +kernel) hi
          · exact absurd (by decide +kernel) hi
          · change 2 * (ev 1 * x 0 + ev 0 * x 2 + ev 0 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; left; linarith
          · change 2 * (ev 0 * x 0 + ev 1 * x 2 + ev 0 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; right; left; linarith
          · change 2 * (ev 0 * x 0 + ev 0 * x 2 + ev 1 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; right; right; left; linarith
          · change 2 * (ev 1 * x 0 + ev 1 * x 2 + ev 0 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; right; right; left; linarith
          · change 2 * (ev 1 * x 0 + ev 0 * x 2 + ev 1 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; right; left; linarith
          · change 2 * (ev 0 * x 0 + ev 1 * x 2 + ev 1 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e0, e1] at hz; left; linarith
          · change 2 * (ev 1 * x 0 + ev 1 * x 2 + ev 1 * x 3) - ev 1 * (x 0 + x 2 + x 3) = 0 at hz; rw [e1] at hz; right; right; right; left; linarith
          · exact absurd rfl h11
      rcases tri6 j k l ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases key with h | h | h | h | ⟨h, h', h''⟩ <;> linarith
  -- the labels, `λ` and the midpoints
  have om : ∀ j k, E1.formP M (a k) (ω j) = if j = k then 1 else 0 := fun j k => omq cs k j
  have lamA : ∀ j, j ≠ 1 → lam (a j) = ω j := fun j hj => lamD hm hc _ _ fun k => by
    rw [om, sr_at]; revert hj; fin_cases j <;> fin_cases k <;> simp
  have lamB : ∀ j, j ≠ 1 → lam (a j + a 1) = ω j - ω 1 := fun j hj => lamD hm hc _ _ fun k => by
    rw [gsubr, om, om, Finsupp.add_apply, sr_at, sr_at]; revert hj; fin_cases j <;> fin_cases k <;> simp
  have b0 : vec ν (lbD4p 0) = a 0 := by change vec ν ![1, 0, 0, 0] = _; rw [v4, e0, e1]; module
  have b2 : vec ν (lbD4p 2) = a 2 := by change vec ν ![0, 0, 1, 0] = _; rw [v4, e0, e1]; module
  have b3 : vec ν (lbD4p 3) = a 3 := by change vec ν ![0, 0, 0, 1] = _; rw [v4, e0, e1]; module
  have b4 : vec ν (lbD4p 4) = a 0 + a 1 := Q0A.symm
  have b5 : vec ν (lbD4p 5) = a 2 + a 1 := Q2A.symm
  have b6 : vec ν (lbD4p 6) = a 3 + a 1 := Q3A.symm
  have b7 : vec ν (lbD4p 7) = a 0 + a 1 + a 2 := by change vec ν ![1, 1, 1, 0] = _; rw [v4, e0, e1]; module
  have b8 : vec ν (lbD4p 8) = a 0 + a 1 + a 3 := by change vec ν ![1, 1, 0, 1] = _; rw [v4, e0, e1]; module
  have b9 : vec ν (lbD4p 9) = a 2 + a 1 + a 3 := by change vec ν ![0, 1, 1, 1] = _; rw [v4, e0, e1]; module
  have fl : ∀ j, j ≠ 1 → E3A.Flab (Glue.toF16 χ) true (a j) = a j + a 1 := fun j hj => by
    have h : ∀ i, E3A.Flab (Glue.toF16 χ) true (vec ν (lbD4p i)) = vec ν (lbD4p (flD4p i)) := fun i => by rw [flab_vec hC hc, (hLD4p.2.2.2.2.2.2.1 i).1]
    fin_cases j
    · have := h 0; change E3A.Flab _ _ (vec ν (lbD4p 0)) = vec ν (lbD4p 4) at this; rw [b0, b4] at this; exact this
    · exact absurd rfl hj
    · have := h 2; change E3A.Flab _ _ (vec ν (lbD4p 2)) = vec ν (lbD4p 5) at this; rw [b2, b5] at this; exact this
    · have := h 3; change E3A.Flab _ _ (vec ν (lbD4p 3)) = vec ν (lbD4p 6) at this; rw [b3, b6] at this; exact this
  have half : ∀ j, j ≠ 1 → ω j - (1 / 2 : ℝ) • ω 1 = (1 / 2 : ℝ) • a j := fun j hj => nondeg' (ν := ν) cs fun k => by
    rw [gsubr, fsmulr, fsmulr]
    change E1.formP M (a k) (ω j) - _ * E1.formP M (a k) (ω 1) = _ * E1.formP M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm j))
    rw [om, om, hC]
    revert hj; fin_cases j <;> fin_cases k <;> intro hj
    all_goals first | exact absurd rfl hj | skip
    · change (1 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 2; rw [evt]; norm_num
    · change (0 : ℝ) - 1 / 2 * 1 = 1 / 2 * ev (-1); rw [map_neg, e1]; norm_num
    · change (0 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 0; rw [e0]; norm_num
    · change (0 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 0; rw [e0]; norm_num
    · change (0 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 0; rw [e0]; norm_num
    · change (0 : ℝ) - 1 / 2 * 1 = 1 / 2 * ev (-1); rw [map_neg, e1]; norm_num
    · change (1 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 2; rw [evt]; norm_num
    · change (0 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 0; rw [e0]; norm_num
    · change (0 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 0; rw [e0]; norm_num
    · change (0 : ℝ) - 1 / 2 * 1 = 1 / 2 * ev (-1); rw [map_neg, e1]; norm_num
    · change (0 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 0; rw [e0]; norm_num
    · change (1 : ℝ) - 1 / 2 * 0 = 1 / 2 * ev 2; rw [evt]; norm_num
  have moA : ∀ j, j ≠ 1 → R1.Mo χ true (a j) = ω j - (1 / 2 : ℝ) • ω 1 := fun j hj => by
    unfold R1.Mo; rw [fl j hj]; change (1 / 2 : ℝ) • (lam (a j) + lam (a j + a 1)) = _; rw [lamA j hj, lamB j hj]; module
  -- the free faces
  let Fr : Finset (Fin 45) := {0, 1, 2, 3, 4, 5, 6, 10, 11, 14, 15, 18, 19, 22, 23, 25, 31, 35, 39, 43}
  have hne : ∀ r, (obD4p r).Nonempty := fun r => (hOD4p.2.1 r).1
  have hd : ∀ r s, r ≠ s → Disjoint (obD4p r) (obD4p s) := fun r s h => (hOD4p.2.2.2.2.1 r s h).1
  have hsub : ∀ {U V : Finset (Fin 9)}, SU ν lbD4p obD4p U ⊆ SU ν lbD4p obD4p V ↔ U ⊆ V := su_inj hLD4p hne hd
  have hSi : ∀ {i j}, SU ν lbD4p obD4p (fsD4p i) = SU ν lbD4p obD4p (fsD4p j) → i = j := fun h => hOD4p.2.2.2.2.2.2 (Finset.Subset.antisymm (hsub.1 h.subset) (hsub.1 h.symm.subset))
  have dFr : ∀ i, (∀ b, ngD4p b = true → ∀ r ∈ fsD4p i, b ∉ obD4p r) ↔ i ∈ Fr := by decide +kernel
  have hfree : ∀ S, R0.IsFree χ true S ↔ ∃ i ∈ Fr, S = SU ν lbD4p obD4p (fsD4p i) := fun S => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, rfl⟩ := (stab_tab (cs := cs) hC lD4 hLD4p hOD4p hc S).1 ⟨h1, h2⟩
      refine ⟨i, (dFr i).1 fun b hb r hr hbr => ?_, rfl⟩
      obtain ⟨k, hk, hbk⟩ := (hLD4p.2.2.2.2.2.2.2 b).1 hb
      exact h3 (ν.symm k) ((hc k).trans hk) (by rw [← vec_sr, ← vec_neg, ← hbk]; exact (mem_SU hLD4p _ b).2 ⟨r, hr, hbr⟩)
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := (stab_tab (cs := cs) hC lD4 hLD4p hOD4p hc _).2 ⟨i, rfl⟩
      refine ⟨h1, h2, fun b hb hm' => ?_⟩
      obtain ⟨k, rfl⟩ := ν.symm.surjective b
      obtain ⟨c, hcc'⟩ := hLD4p.2.2.1 k
      rw [← vec_sr, ← vec_neg, hcc'] at hm'
      obtain ⟨r, hr, hcr⟩ := (mem_SU hLD4p _ c).1 hm'
      exact (dFr i).2 hi c ((hLD4p.2.2.2.2.2.2.2 c).2 ⟨k, (hc k).symm.trans hb, hcc'.symm⟩) r hr hcr
  have c7 : a 2 + a 1 + a 0 = a 0 + a 1 + a 2 := by abel
  have c8 : a 3 + a 1 + a 0 = a 0 + a 1 + a 3 := by abel
  have c9 : a 3 + a 1 + a 2 = a 2 + a 1 + a 3 := by abel
  have im4 : ∀ p q r s : Fin 16, (({p, q, r, s} : Finset (Fin 16)).image fun b => vec ν (lbD4p b)) = {vec ν (lbD4p p), vec ν (lbD4p q), vec ν (lbD4p r), vec ν (lbD4p s)} := fun p q r s => by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have t31 : SU ν lbD4p obD4p (fsD4p 31) = T 0 2 3 := by
    unfold SU; rw [show (fsD4p 31).biUnion obD4p = {0, 4, 7, 8} by decide +kernel, im4, b0, b4, b7, b8]
  have t35 : SU ν lbD4p obD4p (fsD4p 35) = T 2 0 3 := by
    unfold SU; rw [show (fsD4p 35).biUnion obD4p = {2, 5, 7, 9} by decide +kernel, im4, b2, b5, b7, b9, ← c7]
  have t39 : SU ν lbD4p obD4p (fsD4p 39) = T 3 0 2 := by
    unfold SU; rw [show (fsD4p 39).biUnion obD4p = {3, 6, 8, 9} by decide +kernel, im4, b3, b6, b8, b9, ← c8, ← c9]
  have t43 : SU ν lbD4p obD4p (fsD4p 43) = T₀ := by
    unfold SU; rw [show (fsD4p 43).biUnion obD4p = {7, 8, 9} by decide +kernel, Finset.image_insert, Finset.image_insert, Finset.image_singleton, b7, b8, b9]
  have tsw : ∀ j k l, T j k l = T j l k := fun j k l => by
    change ({a j, a j + a 1, a j + a 1 + a k, a j + a 1 + a l} : Finset (B →₀ ℝ)) = {a j, a j + a 1, a j + a 1 + a l, a j + a 1 + a k}
    rw [Finset.pair_comm (a j + a 1 + a k)]
  have hTr : ∀ j k l, Tri j k l → ∃ i, (i = 31 ∨ i = 35 ∨ i = 39) ∧ T j k l = SU ν lbD4p obD4p (fsD4p i) := fun j k l ht => by
    rcases tri6 j k l ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [⟨31, by decide, t31.symm⟩, ⟨31, by decide, (tsw _ _ _).trans t31.symm⟩, ⟨35, by decide, t35.symm⟩, ⟨35, by decide, (tsw _ _ _).trans t35.symm⟩, ⟨39, by decide, t39.symm⟩, ⟨39, by decide, (tsw _ _ _).trans t39.symm⟩]
  have dMax : ∀ i ∈ Fr, (∀ i' ∈ Fr, fsD4p i ⊆ fsD4p i' → i' = i) ↔ i = 43 ∨ i = 31 ∨ i = 35 ∨ i = 39 := by decide +kernel
  have pair01 : ∀ j, j ≠ 1 → ∃ i ∈ Fr, (i = 1 ∨ i = 2 ∨ i = 3) ∧ ({a j, a j + a 1} : Finset (B →₀ ℝ)) = SU ν lbD4p obD4p (fsD4p i) := fun j hj => by
    have im2 : ∀ p q : Fin 16, (({p, q} : Finset (Fin 16)).image fun b => vec ν (lbD4p b)) = {vec ν (lbD4p p), vec ν (lbD4p q)} := fun p q => by rw [Finset.image_insert, Finset.image_singleton]
    fin_cases j
    · refine ⟨1, by decide, by decide, ?_⟩; unfold SU; rw [show (fsD4p 1).biUnion obD4p = {0, 4} by decide +kernel, im2, b0, b4]; rfl
    · exact absurd rfl hj
    · refine ⟨2, by decide, by decide, ?_⟩; unfold SU; rw [show (fsD4p 2).biUnion obD4p = {2, 5} by decide +kernel, im2, b2, b5]; rfl
    · refine ⟨3, by decide, by decide, ?_⟩; unfold SU; rw [show (fsD4p 3).biUnion obD4p = {3, 6} by decide +kernel, im2, b3, b6]; rfl
  have hreal : ∀ S, R0.IsFree χ true S → R0B.IsRealised χ true w 1 S := fun S hS => by
    have := real_star (cs := cs) hC hJ lD4 c1 c0 hcc (A := ∅) (by decide) hS; rwa [hA0, ← hw] at this
  have dnew : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 31 ∨ i = 35 ∨ i = 39 → ∀ n, pD4 n 1 ≠ 0 → ∃ b, (∃ r ∈ fsD4p i, b ∈ obD4p r) ∧ dl 1 (pD4 n) (lbD4p b) ≠ 0 := by decide +kernel
  have hnew : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 31 ∨ i = 35 ∨ i = 39 → R7.IsNew χ true (-(ω 1)) (SU ν lbD4p obD4p (fsD4p i)) := fun i hi γ hγ hP => by
    obtain ⟨n, hn, rfl⟩ := (hNQ γ).1 hγ
    obtain ⟨b, hb, hb'⟩ := dnew i hi n hn
    have := hP.2 _ ((mem_SU hLD4p _ b).2 hb)
    rw [f_lam cs hcc] at this
    exact hb' (ev_zero.1 this)
  -- the cells
  have lamC : ∀ j k, j ≠ 1 → k ≠ 1 → j ≠ k → R1.Mo χ true (a j + a 1 + a k) = (1 / 2 : ℝ) • a j + (1 / 2 : ℝ) • a k := fun j k hj hk hjk => by
    have hfix : E3A.Flab (Glue.toF16 χ) true (a j + a 1 + a k) = a j + a 1 + a k := by
      have h : ∀ i, flD4p i = i → E3A.Flab (Glue.toF16 χ) true (vec ν (lbD4p i)) = vec ν (lbD4p i) := fun i hi => by rw [flab_vec hC hc, (hLD4p.2.2.2.2.2.2.1 i).1, hi]
      have h7 := h 7 (by decide); have h8 := h 8 (by decide); have h9 := h 9 (by decide)
      rw [b7] at h7; rw [b8] at h8; rw [b9] at h9
      revert hj hk hjk
      fin_cases j <;> fin_cases k <;> intro hj hk hjk
      all_goals first | exact absurd rfl hj | exact absurd rfl hk | exact absurd rfl hjk | exact h7 | exact h8 | exact h9 | (change E3A.Flab _ _ (a 2 + a 1 + a 0) = a 2 + a 1 + a 0; rw [c7]; exact h7) | (change E3A.Flab _ _ (a 3 + a 1 + a 0) = a 3 + a 1 + a 0; rw [c8]; exact h8) | (change E3A.Flab _ _ (a 3 + a 1 + a 2) = a 3 + a 1 + a 2; rw [c9]; exact h9)
    have hl : lam (a j + a 1 + a k) = ω j + ω k - ω 1 := lamD hm hc _ _ fun n => by
      rw [gsubr, faddr, om, om, om, Finsupp.add_apply, Finsupp.add_apply, sr_at, sr_at, sr_at]; revert hj hk hjk; fin_cases j <;> fin_cases k <;> fin_cases n <;> simp
    unfold R1.Mo; rw [hfix]
    change (1 / 2 : ℝ) • (lam _ + lam _) = _
    rw [hl, ← half j hj, ← half k hk]; module
  have yco : ∀ x v, y x = v ↔ 0 = v (ν.symm 1) ∧ ∀ k, k ≠ 1 → x k / √2 = v (ν.symm k) := fun x v => by
    rw [eq_comm, show v = y x ↔ _ from ptD_ext x v]; exact and_congr eq_comm (forall₂_congr fun _ _ => eq_comm)
  have as : ∀ j k : Fin 4, a j (ν.symm k) = if k = j then 1 else 0 := fun j k => sr_at j k
  refine ⟨⟨?_, ?_, ?_, ?_, fun x x' => ?_⟩, ⟨(hNQ _).2 ⟨11, by decide +kernel, hθ⟩, ?_, fun j hj => ?_, fun x => ?_, fun x => ?_⟩, ?_, out, fun j hj => ?_, ⟨fun S => ?_, ?_, fun j k l ht => ⟨?_, ?_, fun x => ?_⟩⟩⟩
  · ext g; have := stab_star (cs := cs) hC hJ lD4 c1 c0 (neg_ne_zero.2 one_ne_zero) g; rwa [neg_one_smul] at this
  · ext v; rw [hw]
    constructor
    · intro h
      have h1 : σ cs (sA cs ν (Finset.univ.erase 1)) v = -v := h
      rw [sa_act hC hJ (Finset.notMem_erase _ _), er1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
      have h2 : ∀ k, (v (ν.symm k) - (E1.formP M (a 0) v * a 0 (ν.symm k) + (E1.formP M (a 2) v * a 2 (ν.symm k) + E1.formP M (a 3) v * a 3 (ν.symm k)))) = -v (ν.symm k) := fun k => by
        have := congrArg (fun f => f (ν.symm k)) h1; exact this
      refine ⟨fun k => v (ν.symm k) * √2, (ptD_ext _ _).2 ⟨?_, fun k _ => (mul_div_cancel_right₀ _ hp.ne').symm⟩⟩
      have := h2 1; rw [as, as, as] at this; simp at this; linarith
    · rintro ⟨x, rfl⟩
      change σ cs _ (y x) = -(y x)
      rw [sa_act hC hJ (Finset.notMem_erase _ _), er1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change ptD ν x - (E1.formP M (simpleRoot (ν.symm 0)) (ptD ν x) • a 0 + (E1.formP M (simpleRoot (ν.symm 2)) (ptD ν x) • a 2 + E1.formP M (simpleRoot (ν.symm 3)) (ptD ν x) • a 3)) = -ptD ν x
      rw [pairD hm, pairD hm, pairD hm, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ptD_eq, dv2, dv2, dv2]
      change (_ • a 0 + _ • a 2 + _ • a 3) - _ = -(_ • a 0 + _ • a 2 + _ • a 3)
      module
  · ext γ; rw [hNQ]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hpos i, by rw [vec_at]; exact fun h => hi (ev_zero.1 h)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := (pos_iff hC lD4 γ).1 h1
      exact ⟨i, fun h => h2 (by rw [vec_at, h, e0]), rfl⟩
  · ext v
    have hfs : ∀ (t : B → ℝ) k, (∑ j ∈ Finset.univ.filter (fun j => χ.colour j = true), t j • (simpleRoot j : B →₀ ℝ)) (ν.symm k) = if k = 1 then 0 else t (ν.symm k) := fun t k => by
      rw [Finsupp.finsetSum_apply, Finset.sum_filter, ← Equiv.sum_comp ν.symm, Fin.sum_univ_four]
      simp only [hc, Finsupp.smul_apply, sr_at]
      fin_cases k <;> simp
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun k => t (ν.symm k) * √2, fun j _ => mul_nonneg (ht _) hp.le, (ptD_ext _ _).2 ⟨by rw [hfs]; rfl, fun k hk => by rw [hfs, ite_eq_right hk, mul_div_cancel_right₀ _ hp.ne']⟩⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun b => if ν b = 1 then 0 else x (ν b) / √2, fun b => ?_, ((ptD_ext _ _).2 ⟨by rw [hfs]; rfl, fun k hk => ?_⟩).symm⟩
      · beta_reduce; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (hx _ h) hp.le
      · rw [hfs, ite_eq_right hk, ν.apply_symm_apply, ite_eq_right hk]
  · rw [show y x = y x' ↔ _ from ptD_ext x' (y x)]
    have q : ∀ (x : Fin 4 → ℝ) k, y x (ν.symm k) = if k = 1 then 0 else x k / √2 := ptD_at
    constructor
    · rintro ⟨-, h⟩ j hj; have := h j hj; rw [q, ite_eq_right hj] at this; exact (div_left_inj' hp.ne').1 this
    · intro h; exact ⟨by rw [q]; rfl, fun k hk => by rw [q, ite_eq_right hk, h k hk]⟩
  · intro γ hγ b
    obtain ⟨i, rfl⟩ := (pos_iff hC lD4 γ).1 hγ
    obtain ⟨k, rfl⟩ := ν.symm.surjective b
    rw [hθ, vec_at, vec_at]
    have := ev_nn ((by decide +kernel : ∀ i k, nn ((![1, 2, 1, 1] : Fin 4 → Z2) k + -(pD4 i k))) i k)
    rw [map_add, map_neg] at this; linarith
  · rw [hθ, ← show vec ν (sr j) = a j from vec_sr j, f_vv hC, (by decide +kernel : ∀ j, j ≠ 1 → dt (fun k l => ct (mD4 k l)) ![1, 2, 1, 1] (sr j) = 0) j hj, e0]
  · rw [hθ]; refine hzero.1 ?_; rw [pr, e1, evt]; ring
  · rw [wθ]
    constructor
    · rintro ⟨h1, h2, h3⟩ j k l ht
      rcases tri6 j k l ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · intro h
      have := h 3 0 2 (by decide); have := h 2 0 3 (by decide); have := h 0 2 3 (by decide)
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro j k l ht x hx
    rcases tri6 j k l ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [Q0A, Q0B]; exact ⟨S0A x hx, S0B x hx⟩
    · rw [Q0A, Q0B', add_comm (x 3)]; exact ⟨S0A x hx, S0B x hx⟩
    · rw [Q2A, Q2B]; exact ⟨S2A x hx, S2B x hx⟩
    · rw [Q2A, Q2B', add_comm (x 3)]; exact ⟨S2A x hx, S2B x hx⟩
    · rw [Q3A, Q3B]; exact ⟨S3A x hx, S3B x hx⟩
    · rw [Q3A, Q3B', add_comm (x 2)]; exact ⟨S3A x hx, S3B x hx⟩
  · obtain ⟨i, hi, hi', hS⟩ := pair01 j hj
    have hf : R0.IsFree χ true {a j, a j + a 1} := (hfree _).2 ⟨i, hi, hS⟩
    refine ⟨((yco _ _).2 ⟨?_, fun k hk => ?_⟩).symm, lamA j hj, lamB j hj, fl j hj, moA j hj, half j hj, hf, hreal _ hf, hS ▸ hnew i (by tauto)⟩
    · rw [as, ite_eq_right (Ne.symm hj)]
    · rw [as]; by_cases h : k = j
      · subst h; rw [Pi.single_eq_same, ite_eq_left rfl, div_self hp.ne']
      · rw [Pi.single_eq_of_ne h, ite_eq_right h, zero_div]
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, rfl⟩ := (hfree S).1 h1
      rcases (dMax i hi).1 fun i' hi' h => hSi (h2 _ ((hfree _).2 ⟨i', hi', rfl⟩) (hsub.2 h)) with rfl | rfl | rfl | rfl
      · exact Or.inl t43
      · exact Or.inr ⟨0, 2, 3, by decide, t31⟩
      · exact Or.inr ⟨2, 0, 3, by decide, t35⟩
      · exact Or.inr ⟨3, 0, 2, by decide, t39⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ : ∃ i, (i = 43 ∨ i = 31 ∨ i = 35 ∨ i = 39) ∧ S = SU ν lbD4p obD4p (fsD4p i) := by
        rcases h with rfl | ⟨j, k, l, ht, rfl⟩
        · exact ⟨43, Or.inl rfl, t43.symm⟩
        · obtain ⟨i, hi, h⟩ := hTr j k l ht; exact ⟨i, Or.inr hi, h⟩
      have hiF : i ∈ Fr := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      refine ⟨(hfree _).2 ⟨i, hiF, rfl⟩, fun S' hS' hs => ?_⟩
      obtain ⟨i', hi', rfl⟩ := (hfree S').1 hS'
      rw [(dMax i hiF).2 hi i' hi' (hsub.1 hs)]
  · intro h
    refine h θ ((hNQ _).2 ⟨11, by decide +kernel, hθ⟩) ⟨hθ ▸ hθp.1, fun b hb => ?_⟩
    rw [← t43] at hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hb
    rw [hθ, f_lam cs hcc, (by decide +kernel : ∀ n ∈ (fsD4p 43).biUnion obD4p, dl 1 ![1, 2, 1, 1] (lbD4p n) = 0) n hn, e0]
  · obtain ⟨i, hi, h⟩ := hTr j k l ht
    exact hreal _ ((hfree _).2 ⟨i, by rcases hi with rfl | rfl | rfl <;> decide, h⟩)
  · obtain ⟨i, hi, h⟩ := hTr j k l ht; rw [h]; exact hnew i (by tauto)
  · obtain ⟨hj, hk, hl, hjk, hjl, hkl⟩ := ht
    rw [moA j hj, half j hj, lamC j k hj hk hjk, lamC j l hj hl hjl]
    have ev' : ∀ (r s t : ℝ) n, (r • ((1 / 2 : ℝ) • a j) + s • ((1 / 2 : ℝ) • a j + (1 / 2 : ℝ) • a k) + t • ((1 / 2 : ℝ) • a j + (1 / 2 : ℝ) • a l)) (ν.symm n) =
        (r + s + t) / 2 * (if n = j then 1 else 0) + s / 2 * (if n = k then 1 else 0) + t / 2 * (if n = l then 1 else 0) := fun r s t n => by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, as, smul_eq_mul]; ring
    have dv : ∀ {p q : ℝ}, p / √2 = q → p = q * √2 := fun {p q} h => (div_eq_iff hp.ne').1 h
    constructor
    · rintro ⟨r, s, t, hr, hs, ht', h⟩
      obtain ⟨-, h2⟩ := (yco _ _).1 h
      have hx1 := dv (h2 j hj); have hx2 := dv (h2 k hk); have hx3 := dv (h2 l hl)
      rw [ev'] at hx1 hx2 hx3
      simp [hjk, hjl, hkl, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl] at hx1 hx2 hx3
      have p1 := mul_nonneg hr hp.le; have p2 := mul_nonneg hs hp.le; have p3 := mul_nonneg ht' hp.le
      refine ⟨fun i hi => ?_, by nlinarith⟩
      have : i = j ∨ i = k ∨ i = l := (by decide : ∀ i j k l : Fin 4, i ≠ 1 → Tri j k l → i = j ∨ i = k ∨ i = l) i j k l hi ⟨hj, hk, hl, hjk, hjl, hkl⟩
      rcases this with rfl | rfl | rfl <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hh : ∀ t : ℝ, t * √2 / 2 = t / √2 := fun t => (dv2 t).symm
      refine ⟨(x j - x k - x l) * √2, x k * √2, x l * √2, mul_nonneg (by linarith) hp.le, mul_nonneg (h1 k hk) hp.le, mul_nonneg (h1 l hl) hp.le, (yco _ _).2 ⟨?_, fun n hn => ?_⟩⟩
      · rw [ev', ite_eq_right (Ne.symm hj), ite_eq_right (Ne.symm hk), ite_eq_right (Ne.symm hl)]; ring
      · rw [ev', dv2]
        have : n = j ∨ n = k ∨ n = l := (by decide : ∀ i j k l : Fin 4, i ≠ 1 → Tri j k l → i = j ∨ i = k ∨ i = l) n j k l hn ⟨hj, hk, hl, hjk, hjl, hkl⟩
        rcases this with rfl | rfl | rfl <;> simp [hjk, hjl, hkl, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl] <;> ring

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The closed ray of a vector. -/
def ryV {B : Type} (v : B →₀ ℝ) : Set (B →₀ ℝ) := {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • v}

/-- The line `L` has two chambers, and each has one chart ray. -/
def UNIT_A2R : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i j : B),
    (∀ k, k = i ∨ k = j) → i ≠ j → M i j = 3 → χ.colour i = e →
    (∀ D, D3.IsLChamber cs (TWM.fundW M j) (cs.simple i) D ↔ D = ryV (simpleRoot i) ∨ D = ryV (-simpleRoot i)) ∧ ryV (simpleRoot i : B →₀ ℝ) ≠ ryV (-simpleRoot i) ∧
    ∀ D, D3.IsLChamber cs (TWM.fundW M j) (cs.simple i) D → D3.chartRays χ e (TWM.fundW M j) (cs.simple i) D = {D}

theorem ryV_rk {B : Type} [Fintype B] {v : B →₀ ℝ} (hv : v ≠ 0) : Module.finrank ℝ (Submodule.span ℝ (ryV v)) = 1 := by
  have : Submodule.span ℝ (ryV v) = Submodule.span ℝ {v} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨1, zero_le_one, (one_smul _ _).symm⟩))
    rintro _ ⟨t, -, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  rw [this]; exact finrank_span_singleton hv

theorem unitProof_A2R : UNIT_A2R := by
  intro B W _ M _ _ cs χ e i j hU hij hm hi
  have f := a2f cs χ e hU hij hm hi
  obtain ⟨hbv, hst, hel, hL, -, -, -, -, -, -, -⟩ := a2_part4 hU hij hi f
  let α : B →₀ ℝ := simpleRoot i
  let q := TWM.fundW M j
  have h0 : α ≠ 0 := Glue.simpleRoot_ne_zero i
  have haa : E1.formP M α α = 2 := f.ii
  have hPhi : ∀ γ, γ ∈ R0.PhiQ cs q ↔ γ = α ∨ γ = -α := fun γ => by
    have key : ∀ γ ∈ positiveRoots cs, E1.formP M γ (TWM.fundW M j) = 0 → γ = α := by
      rw [posE f]
      refine ⟨fun _ => rfl, fun h => ?_, fun h => ?_⟩
      · rw [f.ojj] at h; norm_num at h
      · rw [fadd, f.oij, f.ojj] at h; norm_num at h
    constructor
    · intro hγ
      rcases root_cases hγ.1 with h2 | h2
      · exact Or.inl (key γ h2 hγ.2)
      · exact Or.inr (neg_eq_iff_eq_neg.1 (key _ h2 (by rw [fnegl, hγ.2, neg_zero])))
    · rintro (rfl | rfl)
      · exact ⟨(Glue.simpleRoot_mem_positiveRoots cs i).1, f.oij⟩
      · exact ⟨(Glue.neg_mem_roots_iff cs _).2 (Glue.simpleRoot_mem_positiveRoots cs i).1, by rw [fnegl, f.oij, neg_zero]⟩
  have hV : ∀ v, v ∈ R0.VQ cs q ↔ ∃ t : ℝ, v = t • α := fun v => by
    have : R0.VQ cs q = Submodule.span ℝ {α} := by
      unfold R0.VQ
      refine le_antisymm (Submodule.span_le.2 fun γ hγ => ?_) (Submodule.span_mono (Set.singleton_subset_iff.2 ((hPhi α).2 (Or.inl rfl))))
      rcases (hPhi γ).1 hγ with rfl | rfl
      · exact Submodule.mem_span_singleton_self _
      · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    rw [this, Submodule.mem_span_singleton]; exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
  have hLf : ∀ v, v ∈ R0B.Lfix cs (cs.simple i) ↔ ∃ t : ℝ, v = t • α := fun v => by rw [hL]; rfl
  have hαL : α ∈ R0B.Lfix cs (cs.simple i) := (hLf α).2 ⟨1, (one_smul _ _).symm⟩
  have hne : ∀ γ ∈ R0.PhiQ cs q, ¬ ∀ z ∈ R0B.Lfix cs (cs.simple i), E1.formP M γ z = 0 := fun γ hγ h => by
    have := h α hαL
    rcases (hPhi γ).1 hγ with rfl | rfl
    · rw [haa] at this; norm_num at this
    · rw [fnegl, haa] at this; norm_num at this
  -- the sign conditions for a multiple of `α`
  have sg : ∀ (τ : (B →₀ ℝ) → SignType) (r : ℝ), (∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ (r • α)) = τ γ) → ∀ s : ℝ,
      (∀ γ ∈ R0.PhiQ cs q, (τ γ = 0 → E1.formP M γ (s • α) = 0) ∧ (τ γ = 1 → 0 ≤ E1.formP M γ (s • α)) ∧ (τ γ = -1 → E1.formP M γ (s • α) ≤ 0)) ↔ (r = 0 → s = 0) ∧ (0 < r → 0 ≤ s) ∧ (r < 0 → s ≤ 0) := fun τ r hτ s => by
    have e1 : E1.formP M α (s • α) = 2 * s := by rw [fsmulr, haa]; ring
    have e2 : E1.formP M (-α) (s • α) = -(2 * s) := by rw [fnegl, e1]
    have r1 : E1.formP M α (r • α) = 2 * r := by rw [fsmulr, haa]; ring
    have r2 : E1.formP M (-α) (r • α) = -(2 * r) := by rw [fnegl, r1]
    have t1 := hτ α ((hPhi _).2 (Or.inl rfl)); have t2 := hτ (-α) ((hPhi _).2 (Or.inr rfl))
    rw [r1] at t1; rw [r2] at t2
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := h α ((hPhi _).2 (Or.inl rfl))
      rw [e1, ← t1] at h1 h2 h3
      refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
      · have := h1 (by rw [hr, mul_zero, sign_zero]); linarith
      · have := h2 (sign_pos (by linarith)); linarith
      · have := h3 (sign_neg (by linarith)); linarith
    · rintro ⟨h1, h2, h3⟩ γ hγ
      rcases (hPhi γ).1 hγ with rfl | rfl
      · rw [e1, ← t1, sign_eq_zero_iff, sign_eq_one_iff, sign_eq_neg_one_iff]
        exact ⟨fun h => by rw [h1 (by linarith), mul_zero], fun h => by have := h2 (by linarith); linarith, fun h => by have := h3 (by linarith); linarith⟩
      · rw [e2, ← t2, sign_eq_zero_iff, sign_eq_one_iff, sign_eq_neg_one_iff]
        exact ⟨fun h => by rw [h1 (by linarith), mul_zero, neg_zero], fun h => by have := h3 (by linarith); linarith, fun h => by have := h2 (by linarith); linarith⟩
  have ryp : ∀ s : ℝ, s • α ∈ ryV α ↔ 0 ≤ s := fun s => ⟨fun ⟨t, ht, h⟩ => by rw [smul_left_injective ℝ h0 h]; exact ht, fun h => ⟨s, h, rfl⟩⟩
  have ryn' : ∀ s : ℝ, s • α ∈ ryV (-α) ↔ s ≤ 0 := fun s => ⟨fun ⟨t, ht, h⟩ => by
    rw [smul_neg, ← neg_smul] at h; rw [smul_left_injective ℝ h0 h]; linarith, fun h => ⟨-s, by linarith, by rw [neg_smul, smul_neg, neg_neg]⟩⟩
  have ryL : ∀ v, v ∈ ryV α ∨ v ∈ ryV (-α) → ∃ t : ℝ, v = t • α := by
    rintro v (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
    · exact ⟨t, rfl⟩
    · exact ⟨-t, by rw [smul_neg, neg_smul]⟩
  have lf : ∀ (τ : (B →₀ ℝ) → SignType) (r : ℝ), (∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ (r • α)) = τ γ) → ∀ s : ℝ, s • α ∈ R5.LFaceOf cs q (cs.simple i) τ ↔ (r = 0 → s = 0) ∧ (0 < r → 0 ≤ s) ∧ (r < 0 → s ≤ 0) := fun τ r hτ s => by
    rw [← sg τ r hτ s]
    exact ⟨fun h γ hγ => h.2 γ hγ (hne γ hγ), fun h => ⟨(hLf _).2 ⟨s, rfl⟩, fun γ hγ _ => h γ hγ⟩⟩
  have ff : ∀ (τ : (B →₀ ℝ) → SignType) (r : ℝ), (∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ (r • α)) = τ γ) → ∀ s : ℝ, s • α ∈ R5.FanFaceOf cs q τ ↔ (r = 0 → s = 0) ∧ (0 < r → 0 ≤ s) ∧ (r < 0 → s ≤ 0) := fun τ r hτ s => by
    rw [← sg τ r hτ s]
    exact ⟨fun h => h.2, fun h => ⟨(hV _).2 ⟨s, rfl⟩, h⟩⟩
  have eqP : ∀ D : Set (B →₀ ℝ), (∀ v ∈ D, ∃ t : ℝ, v = t • α) → (∀ s : ℝ, s • α ∈ D ↔ 0 ≤ s) → D = ryV α := fun D h1 h2 => by
    ext v; constructor
    · intro h; obtain ⟨t, rfl⟩ := h1 v h; exact (ryp t).2 ((h2 t).1 h)
    · intro h; obtain ⟨t, rfl⟩ := ryL v (Or.inl h); exact (h2 t).2 ((ryp t).1 h)
  have eqN : ∀ D : Set (B →₀ ℝ), (∀ v ∈ D, ∃ t : ℝ, v = t • α) → (∀ s : ℝ, s • α ∈ D ↔ s ≤ 0) → D = ryV (-α) := fun D h1 h2 => by
    ext v; constructor
    · intro h; obtain ⟨t, rfl⟩ := h1 v h; exact (ryn' t).2 ((h2 t).1 h)
    · intro h; obtain ⟨t, rfl⟩ := ryL v (Or.inr h); exact (h2 t).2 ((ryn' t).1 h)
  have rkL : Module.finrank ℝ (Submodule.span ℝ (R0B.Lfix cs (cs.simple i))) = 1 := by
    have : Submodule.span ℝ (R0B.Lfix cs (cs.simple i)) = Submodule.span ℝ {α} := by
      refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) (Submodule.span_mono (Set.singleton_subset_iff.2 hαL))
      obtain ⟨t, rfl⟩ := (hLf v).1 hv; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [this]; exact finrank_span_singleton h0
  have hD : ∀ D, D3.IsLChamber cs q (cs.simple i) D ↔ D = ryV α ∨ D = ryV (-α) := fun D => by
    constructor
    · rintro ⟨⟨τ, ⟨y, hy, hτ⟩, rfl⟩, hr⟩
      rw [rkL] at hr
      obtain ⟨r, rfl⟩ := (hLf y).1 hy
      have hτ' := fun γ hγ => hτ γ hγ (hne γ hγ)
      have hsub : ∀ v ∈ R5.LFaceOf cs q (cs.simple i) τ, ∃ t : ℝ, v = t • α := fun v hv => (hLf v).1 hv.1
      rcases lt_trichotomy r 0 with h | h | h
      · exact Or.inr (eqN _ hsub fun s => by rw [lf τ r hτ' s]; exact ⟨fun h' => h'.2.2 h, fun h' => ⟨fun h'' => absurd h'' h.ne, fun h'' => absurd h'' h.not_gt, fun _ => h'⟩⟩)
      · exfalso
        obtain ⟨v, hv, hv0⟩ := rk1 hr
        obtain ⟨t, rfl⟩ := hsub v hv
        exact hv0 (by rw [((lf τ r hτ' t).1 hv).1 h, zero_smul])
      · exact Or.inl (eqP _ hsub fun s => by rw [lf τ r hτ' s]; exact ⟨fun h' => h'.2.1 h, fun h' => ⟨fun h'' => absurd h'' h.ne', fun _ => h', fun h'' => absurd h'' h.not_gt⟩⟩)
    · have mk : ∀ r : ℝ, R5.IsLFace cs q (cs.simple i) (R5.LFaceOf cs q (cs.simple i) fun γ => SignType.sign (E1.formP M γ (r • α))) := fun r => ⟨_, ⟨r • α, (hLf _).2 ⟨r, rfl⟩, fun _ _ _ => rfl⟩, rfl⟩
      rintro (rfl | rfl)
      · have h := eqP (R5.LFaceOf cs q (cs.simple i) fun γ => SignType.sign (E1.formP M γ ((1 : ℝ) • α))) (fun v hv => (hLf v).1 hv.1) fun s => by
          rw [lf _ 1 (fun _ _ => rfl) s]; exact ⟨fun h' => h'.2.1 one_pos, fun h' => ⟨fun h'' => absurd h'' one_ne_zero, fun _ => h', fun h'' => absurd h'' (by norm_num)⟩⟩
        exact ⟨h ▸ mk 1, (ryV_rk h0).trans rkL.symm⟩
      · have h := eqN (R5.LFaceOf cs q (cs.simple i) fun γ => SignType.sign (E1.formP M γ ((-1 : ℝ) • α))) (fun v hv => (hLf v).1 hv.1) fun s => by
          rw [lf _ (-1) (fun _ _ => rfl) s]; exact ⟨fun h' => h'.2.2 (by norm_num), fun h' => ⟨fun h'' => absurd h'' (by norm_num), fun h'' => absurd h'' (by norm_num), fun _ => h'⟩⟩
        exact ⟨h ▸ mk (-1), (ryV_rk (neg_ne_zero.2 h0)).trans rkL.symm⟩
  have hdiff : ryV α ≠ ryV (-α) := fun h => by
    have := (ryn' 1).1 (h ▸ (ryp 1).2 zero_le_one); norm_num at this
  -- the ray of `α` lies in the nearest chamber and in `C₀`
  have hcard : 1 < Fintype.card B := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  have irr : IsIrreducible M := by
    have a1 : (coxeterGraph M).Adj i j := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl (by rw [hm]; decide)⟩
    refine ⟨⟨i⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨i, fun v => ?_⟩⟩
    rcases hU v with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact a1.reachable
  have hfl : E3A.Flab (Glue.toF16 χ) e α = α + simpleRoot j := (a2_part1 hU hij hi f).2.2.2.2 1
  have hMo : R1.Mo χ e α = (1 / 2 : ℝ) • α := by
    unfold R1.Mo; rw [hfl]
    have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
    have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
    have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
    have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [α, f.ext', fsmulr, faddr, f.la, f.lb, Finsupp.add_apply, eii, ejj, eij, eji, f.ii, f.ji]; norm_num
  have hDq : ∀ t : ℝ, 0 ≤ t → t • α ∈ R2.Dq χ e q := fun t ht => by
    have h1 : (1 / 2 : ℝ) • α ∈ R2.Dq χ e q := by
      rw [← hMo]
      have hPo : E1.formP M α (R1.Po χ e α) = 0 := by
        unfold R1.Po; rw [hfl, fsmulr, gsubr]
        have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
        have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
        simp only [α, f.la, Finsupp.add_apply, eii, eji]; norm_num
      refine (R2.unitProof_R2 B W M cs irr hcard χ e q hbv).2.1 α (Glue.simpleRoot_mem_positiveRoots cs i) ?_ fun δ hδ => ?_
      · rw [hfl]; exact ((posE f (fun γ => γ ∈ positiveRoots cs)).1 fun γ hγ => hγ).2.2
      · rcases (hPhi δ).1 hδ with rfl | rfl
        · exact hPo
        · rw [fnegl, hPo, neg_zero]
    refine ⟨(hV _).2 ⟨t, rfl⟩, fun γ hγ s hs => ?_⟩
    obtain ⟨h2, h3⟩ := h1.2 γ hγ s hs
    rw [fsmulr] at h2 h3 ⊢
    exact ⟨fun h => by have := h2 h; exact mul_nonpos_of_nonneg_of_nonpos ht (by linarith), fun h => by have := h3 h; exact mul_nonneg ht (by linarith)⟩
  have hC0 : ∀ t : ℝ, 0 ≤ t → t • α ∈ R0.C0 χ e := fun t ht => by
    refine ⟨fun b => if b = i then t else 0, fun b => by beta_reduce; split_ifs; exacts [ht, le_rfl], ?_⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) fun b _ hb => by beta_reduce; rw [ite_eq_right hb, zero_smul]]; beta_reduce; rw [ite_eq_left rfl]
  have hsα : σ cs (cs.simple i) α = -α := by simp only [α, f.ext', f.a1, f.b1, HXR5.fP_neg, f.ii, f.ji]; norm_num
  have hinv : (cs.simple i)⁻¹ = cs.simple i := cs.inv_simple i
  have chart : ∀ D, D = ryV α ∨ D = ryV (-α) → R6.IsChartCone χ e q (cs.simple i) D := by
    rintro D (rfl | rfl)
    · refine ⟨⟨fun γ => SignType.sign (E1.formP M γ ((1 : ℝ) • α)), ⟨_, (hV _).2 ⟨1, rfl⟩, fun _ _ => rfl⟩, (eqP (R5.FanFaceOf cs q fun γ => SignType.sign (E1.formP M γ ((1 : ℝ) • α))) (fun v hv => (hV v).1 hv.1) fun s => ?_).symm⟩, fun v hv => (hLf v).2 (ryL v (Or.inl hv)), 1, by rw [hst]; exact Or.inl rfl, ?_, ?_⟩
      · rw [ff _ 1 (fun _ _ => rfl) s]; exact ⟨fun h' => h'.2.1 one_pos, fun h' => ⟨fun h'' => absurd h'' one_ne_zero, fun _ => h', fun h'' => absurd h'' (by norm_num)⟩⟩
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [inv_one, rep1]; exact hDq t ht
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [inv_one, rep1]; exact hC0 t ht
    · refine ⟨⟨fun γ => SignType.sign (E1.formP M γ ((-1 : ℝ) • α)), ⟨_, (hV _).2 ⟨-1, rfl⟩, fun _ _ => rfl⟩, (eqN (R5.FanFaceOf cs q fun γ => SignType.sign (E1.formP M γ ((-1 : ℝ) • α))) (fun v hv => (hV v).1 hv.1) fun s => ?_).symm⟩, fun v hv => (hLf v).2 (ryL v (Or.inr hv)), cs.simple i, by rw [hst]; exact Or.inr rfl, ?_, ?_⟩
      · rw [ff _ (-1) (fun _ _ => rfl) s]; exact ⟨fun h' => h'.2.2 (by norm_num), fun h' => ⟨fun h'' => absurd h'' (by norm_num), fun h'' => absurd h'' (by norm_num), fun _ => h'⟩⟩
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [hinv, map_smul, map_neg, hsα, neg_neg]; exact hDq t ht
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [hinv, map_smul, map_neg, hsα, neg_neg]; exact hC0 t ht
  refine ⟨hD, hdiff, fun D h => ?_⟩
  have hD' := (hD D).1 h
  have hrk : Module.finrank ℝ (Submodule.span ℝ D) = 1 := by rcases hD' with rfl | rfl; exacts [ryV_rk h0, ryV_rk (neg_ne_zero.2 h0)]
  ext R
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Set.mem_singleton_iff.2 (Set.Subset.antisymm h1 ?_)
    obtain ⟨v, hv, hv0⟩ := rk1 h3
    have go : ∀ β : B →₀ ℝ, D = ryV β → D ⊆ R := fun β hβ => by
      have := h1 hv; rw [hβ] at this
      obtain ⟨r, hr, rfl⟩ := this
      have hr' : 0 < r := lt_of_le_of_ne hr fun h => hv0 (by rw [← h, zero_smul])
      rw [hβ]; rintro _ ⟨t, ht, rfl⟩
      have := fan_sc cs h2.1 hv (t := t / r) (by positivity)
      rwa [smul_smul, div_mul_cancel₀ _ hr'.ne'] at this
    rcases hD' with h | h
    · exact go _ h
    · exact go _ h
  · intro hR; rw [Set.mem_singleton_iff.1 hR]; exact ⟨subset_rfl, chart D hD', hrk⟩

/-- A group of type `D₄` has `12` elements of square `-1`. -/
def UNIT_D4SQ : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (ν : B ≃ Fin 4), (∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) →
    {g : W | ∀ v, σ cs (g ^ 2) v = -v}.ncard = 12

set_option maxHeartbeats 1600000 in
theorem dSq : (Finset.univ.filter fun i : Fin 192 => ∀ k, mv (gD4 i) (gD4 i k) = -sr k).card = 12 := by decide +kernel

theorem unitProof_D4SQ : UNIT_D4SQ := by
  intro B W _ M _ _ cs ν hm
  have hC := cDD hm
  rw [← dSq, ← Set.ncard_coe_finset]
  symm
  have key : ∀ i, (∀ v, σ cs ((el cs ν wD4 i) ^ 2) v = -v) ↔ ∀ k, mv (gD4 i) (gD4 i k) = -sr k := fun i => by
    have h1 : ∀ k, σ cs ((el cs ν wD4 i) ^ 2) (simpleRoot (ν.symm k)) = vec ν (mv (gD4 i) (gD4 i k)) := fun k => by rw [pow_two, repm, el_sr hC hGD4, el_vec hC hGD4]
    constructor
    · intro h k; refine vec_inj (ν := ν) ?_; rw [← h1, h, vec_neg, vec_sr]
    · intro h
      have h5 : σ cs ((el cs ν wD4 i) ^ 2) = -LinearMap.id := by
        refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
        have h6 := h1 (ν b)
        rw [ν.symm_apply_apply, h, vec_neg, vec_sr, ν.symm_apply_apply] at h6; exact h6
      intro v; rw [h5]; rfl
  refine Set.ncard_congr (fun i _ => el cs ν wD4 i) (fun i hi => (key i).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2) (fun i j _ _ h => el_inj hC hGD4 h) fun g hg => ?_
  obtain ⟨i, rfl⟩ := el_surj (cs := cs) hC hGD4 g
  exact ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (key i).1 hg⟩), rfl⟩

section FV2
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The numbers of the join-irreducible elements of the weak order (the elements with exactly one right descent) and of the walls (one for each positive root) in the types `A₂`, `B₂`, `A₃`, `B₃`, `D₄`, `H₃`;
the general count, for every finite Coxeter group: the sum over the nodes `k` of `|W| / |W_{I ∖ k}| - 1`. -/
def UNIT_JI : Prop :=
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    let ji := {g : W | ∃! b, cs.IsRightDescent g b}.ncard; let pos := (positiveRoots cs).ncard
    ((ji : ℤ) = ∑ k : B, ((Nat.card W / Nat.card (F2.CoxParabolic.parabolic cs {i | i ≠ k}) : ℕ) - 1 : ℤ)) ∧
    (∀ ν : B ≃ Fin 2, (∀ k l, M (ν.symm k) (ν.symm l) = mA2 k l) → ji = 4 ∧ pos = 3) ∧ (∀ ν : B ≃ Fin 2, (∀ k l, M (ν.symm k) (ν.symm l) = mB2 k l) → ji = 6 ∧ pos = 4) ∧
    (∀ ν : B ≃ Fin 3, (∀ k l, M (ν.symm k) (ν.symm l) = mA3 k l) → ji = 11 ∧ pos = 6) ∧ (∀ ν : B ≃ Fin 3, (∀ k l, M (ν.symm k) (ν.symm l) = mB3 k l) → ji = 23 ∧ pos = 9) ∧
    (∀ ν : B ≃ Fin 4, (∀ k l, M (ν.symm k) (ν.symm l) = mD4 k l) → ji = 44 ∧ pos = 12)) ∧
  ∀ Q : F18.CoxFactor, P6TAB.HasType Q CoxeterMatrix.H₃ → {g : Q.G | ∃! b, Q.cs.IsRightDescent g b}.ncard = 59 ∧ (positiveRoots Q.cs).ncard = 15

set_option maxHeartbeats 1600000 in
theorem unitProof_JI : UNIT_JI := by
  refine ⟨fun B W _ M _ _ cs => ⟨card_one cs, fun ν hm => ?_, fun ν hm => ?_, fun ν hm => ?_, fun ν hm => ?_, fun ν hm => ?_⟩, ji_H3⟩
  · exact ji_tab cs (cart_of hm (by decide)) lA2' hGA2 (by decide +kernel) (by decide +kernel)
  · exact ji_tab cs (cart_of hm (by decide)) lB2 hGB2 (by decide +kernel) (by decide +kernel)
  · exact ji_tab cs (cart_of hm (by decide)) lA3 hGA3 (by decide +kernel) (by decide +kernel)
  · exact ji_tab cs (cart_of hm (by decide)) lB3 hGB3 (by decide +kernel) (by decide +kernel)
  · exact ji_tab cs (cart_of hm (by decide)) lD4 hGD4 (by decide +kernel) (by decide +kernel)

end FV2

end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP DIMC
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The numbers of the cycles of odd length (the fixed points are cycles of length one) and of even length. -/
def cOdd {N : ℕ} (w : Equiv.Perm (Fin N)) : ℕ := (w.cycleType.filter Odd).card + (N - w.support.card)
def cEven {N : ℕ} (w : Equiv.Perm (Fin N)) : ℕ := (w.cycleType.filter Even).card

/-- `W = S_{n+1}` with the adjacent transpositions, type `A_n`. -/
def UNIT_S7 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))), (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) →
    ∀ (χ : F16.Bicolouring cs) (F : F16.Refl) (w : Equiv.Perm (Fin (n + 1))),
      let Q := P4TR.QA hn cs χ; let co := cOdd w; let ce := cEven w
      fixP Q w = (co : ℤ) + ce - 1 ∧ fixN Q w = ce ∧ (∀ b : Q.B, ¬ Br Q b) ∧
      ∃ m : ℕ, n + 1 = co + 2 * m ∧ (nonreal Q w : ℤ) = 2 * ((m : ℤ) - ce) ∧ SG2.rJ Q F w = sizeJ Q F - m + ce ∧
        LTJ.sg ((n : ℤ) - SG2.rJ Q F w) = LTJ.sg (sizeJ' Q F) * LTJ.sg ((ce : ℤ) + m) ∧
        ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → ∀ φ, LTJ.Induced Q g φ →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (sizeJ' Q F) = LTJ.sg ((ce : ℤ) + m) * SG2.NF Q F w ∧ |LinearMap.trace ℚ _ (φ (Fintype.card Q.B))| = SG2.NF Q F w

/-- The dimension of a real eigenspace does not change over `ℂ`. -/
theorem eig_real {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (f : V →ₗ[ℝ] V) (r : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ f) (r : ℂ)) = Module.finrank ℝ (LinearMap.ker (f - r • LinearMap.id)) := by
  have h1 : Module.End.eigenspace (LinearMap.baseChange ℂ f) (r : ℂ) = LinearMap.ker (LinearMap.baseChange ℂ (f - r • LinearMap.id)) := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply]
    have : (r : ℂ) • x = r • x := Complex.coe_smul r x
    rw [this]
  rw [h1]
  have e := LinearMap.tensorKerEquiv ℂ ℂ (f - r • LinearMap.id)
  have h2 := LinearEquiv.finrank_eq e
  rw [Module.finrank_baseChange] at h2
  exact h2.symm

theorem unitProof_S7 : UNIT_S7 := by
  intro n hn cs hcs χ F w Q co ce
  have hE : DC13.eN w = ce := DC13.eN_eq w
  have hO : DC13.oN w = co := DC13.oN_eq w
  have hcard : (P4TR.cycs w).card = co + ce := by rw [DC13.card_cycs, hE, hO]
  have m1 : DC13.mult 1 w = co + ce - 1 := by
    unfold DC13.mult
    simp only [one_pow, Finset.filter_true, ite_true]; rw [hcard]
  have m2 : DC13.mult (-1) w = ce := by
    unfold DC13.mult
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    simp only [hne, ite_false, Nat.sub_zero]
    rw [← hE]; unfold DC13.eN
    congr 1
    exact Finset.filter_congr fun C _ => by rw [neg_one_pow_eq_one_iff_even hne]
  have pos : 0 < co + ce := by
    rw [← hcard]; exact Finset.card_pos.2 ⟨_, DC13.cyO_mem w 0⟩
  have f1 : fixP Q w = (co : ℤ) + ce - 1 := by
    have h := RT.mult_eq_eigD cs hcs w 1
    rw [m1] at h
    have h2 := eig_real (CoxeterSystem.geometricRepresentation cs w) 1
    rw [Complex.ofReal_one] at h2
    have h3 : fixP Q w = ((co + ce - 1 : ℕ) : ℤ) := by
      rw [h]; unfold RT.eigD fixP
      rw [h2, one_smul]; rfl
    rw [h3]; push_cast [Nat.cast_sub (show 1 ≤ co + ce by omega)]; ring
  have f2 : fixN Q w = ce := by
    have h := RT.mult_eq_eigD cs hcs w (-1)
    rw [m2] at h
    have h2 := eig_real (CoxeterSystem.geometricRepresentation cs w) (-1)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h2
    have h4 : (CoxeterSystem.geometricRepresentation cs w - (-1 : ℝ) • LinearMap.id) = CoxeterSystem.geometricRepresentation cs w + LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      change CoxeterSystem.geometricRepresentation cs w v - (-1 : ℝ) • v = CoxeterSystem.geometricRepresentation cs w v + v
      module
    rw [h4] at h2
    rw [h]; unfold RT.eigD fixN
    rw [h2]; rfl
  have hbr : ∀ b : Q.B, ¬ Br Q b := HXSG4BRAux.no_branch Q (MulEquiv.refl _) (fun i => by
    change (cs.simple i).IsSwap
    rw [hcs i]; exact ⟨_, _, (Fin.castSucc_lt_succ (i := i)).ne, rfl⟩)
  have hSJ : sizeJ Q F + sizeJ' Q F = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q.B)) (fun j => InJ Q F j)
    have h2 : (Finset.univ : Finset Q.B).card = n := Fintype.card_fin n
    rw [h2] at h
    unfold sizeJ sizeJ'
    exact_mod_cast h
  have hs := SG1.unitProof_SG1 Q F w
  have hr := two_rJ Q F w
  have hc0 : corrJ Q F w = 0 := ((unitProof_CORR Q F w).2.2.2.2.2.2 hbr).1
  have h12 := hs.1.2
  obtain ⟨p, hp⟩ := hs.1.1
  have ht : twoR Q F w = fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F - corrJ Q F w := rfl
  rw [hc0, f1, f2] at ht
  rw [hc0] at h12
  have hsg : LTJ.sg ((n : ℤ) - SG2.rJ Q F w) = LTJ.sg (sizeJ' Q F) * LTJ.sg ((ce : ℤ) + (ce + p : ℕ)) := by
    rw [← sg_add, show (n : ℤ) - SG2.rJ Q F w = sizeJ' Q F + (ce + (ce + p : ℕ)) + (-ce + -ce) by push_cast; omega, sg_add _ (-(ce : ℤ) + -ce), sg_even ⟨_, rfl⟩, mul_one]
  refine ⟨f1, f2, hbr, ce + p, by omega, by push_cast; omega, by push_cast; omega, hsg, fun g hg φ hφ => ?_⟩
  have htr := ((unitProof_TRACE Q w).1 F g hg φ hφ).1
  have hn' : (Fintype.card Q.B : ℤ) = n := by exact_mod_cast Fintype.card_fin n
  rw [htr, hn', hsg]
  refine ⟨?_, ?_⟩
  · have := sg_sq (sizeJ' Q F)
    linear_combination (LTJ.sg ((ce : ℤ) + (ce + p : ℕ)) * SG2.NF Q F w) * this
  · rw [← sg_add, abs_mul, abs_of_pos (nf_pos Q F w)]
    have h1 : ∀ k, |LTJ.sg k| = 1 := fun k => by
      have := sg_sq k
      rw [← abs_mul_abs_self] at this
      nlinarith [abs_nonneg (LTJ.sg k)]
    rw [h1, one_mul]

end REM3

namespace REM3

/-- One exchange of two neighbouring letters that commute. -/
def Swp {B : Type} (M : CoxeterMatrix B) (c d : List B) : Prop := ∃ u v : List B, ∃ a b : B, M a b = 2 ∧ c = u ++ a :: b :: v ∧ d = u ++ b :: a :: v

/-- Two words of one Coxeter element differ by exchanges of neighbouring letters that commute. -/
def UNIT_WORDS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c d : List B), L84F.IsCoxWord c → L84F.IsCoxWord d →
    (cs.wordProd c = cs.wordProd d ↔ Relation.ReflTransGen (Swp M) c d)

section Words
open F16 P3RL L84F
open scoped Classical
variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem swp_cons {s : B} {c d : List B} (h : Relation.ReflTransGen (Swp M) c d) : Relation.ReflTransGen (Swp M) (s :: c) (s :: d) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨u, v, a, b, hm, rfl, rfl⟩ := h
    exact ih.tail ⟨s :: u, v, a, b, hm, rfl, rfl⟩

/-- A letter that commutes with all the letters of `u` moves to the front. -/
theorem to_front {s : B} (v : List B) : ∀ u : List B, (∀ a ∈ u, M s a = 2) → Relation.ReflTransGen (Swp M) (s :: (u ++ v)) (u ++ s :: v)
  | [], _ => .refl
  | a :: u, h => by
    refine Relation.ReflTransGen.head ⟨[], u ++ v, s, a, h a List.mem_cons_self, rfl, rfl⟩ ?_
    exact swp_cons (to_front v u fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem swp_of_order : ∀ c d : List B, c.Nodup → d.Nodup → (∀ i, i ∈ c ↔ i ∈ d) → (∀ i j, i ≠ j → M i j ≠ 2 → Before c i j → Before d i j) → Relation.ReflTransGen (Swp M) c d
  | [], d, _, _, h, _ => by
    have : d = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by simpa using (h i).2 hi
    rw [this]
  | s :: c, d, hc, hd, h, ho => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((h s).1 List.mem_cons_self)
    have hc' := List.nodup_cons.1 hc
    have hd1 := List.nodup_middle.1 hd
    have hd' := List.nodup_cons.1 hd1
    have hmem : ∀ i, i ∈ c ↔ i ∈ u ++ v := fun i => by
      have h1 := h i
      rw [List.mem_cons, List.mem_append, List.mem_cons] at h1
      rw [List.mem_append]
      constructor
      · intro hi
        have hne : i ≠ s := fun e => hc'.1 (e ▸ hi)
        have := h1.1 (Or.inr hi); tauto
      · intro hi
        have hne : i ≠ s := fun e => hd'.1 (e ▸ List.mem_append.2 hi)
        have := h1.2 (by tauto); tauto
    have hu : ∀ a ∈ u, M s a = 2 := fun a ha => by
      by_contra hm
      have hac : a ∈ c := (hmem a).2 (List.mem_append_left _ ha)
      have hsa : s ≠ a := fun e => hc'.1 (e ▸ hac)
      have h1 := ho s a hsa hm (before_cons.2 (Or.inr ⟨rfl, hac⟩))
      have h2 : Before (u ++ s :: v) a s := by
        unfold Before
        exact (List.singleton_sublist.2 ha).append (List.singleton_sublist.2 List.mem_cons_self)
      have h3 : List.Pairwise (fun x y => ¬ (x = s ∧ y = a)) (u ++ s :: v) := by
        have h4 : List.idxOf a (u ++ s :: v) < List.idxOf s (u ++ s :: v) := by
          have hsu : s ∉ u := fun hs => hd'.1 (List.mem_append_left _ hs)
          rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hsu]
          have := List.idxOf_lt_length_of_mem ha
          omega
        exfalso
        have h5 : ∀ (l : List B) (x y : B), l.Nodup → Before l x y → x ≠ y → List.idxOf x l < List.idxOf y l := by
          intro l
          induction l with
          | nil => intro x y _ hb; simpa using (before_mem hb).1
          | cons t l ih =>
            intro x y hn hb hxy
            have hn' := List.nodup_cons.1 hn
            rcases before_cons.1 hb with h | ⟨rfl, h⟩
            · have hx := (before_mem h).1; have hy := (before_mem h).2
              rw [List.idxOf_cons_ne _ (fun e => hn'.1 (by rw [e]; exact hx)), List.idxOf_cons_ne _ (fun e => hn'.1 (by rw [e]; exact hy))]
              exact Nat.succ_lt_succ (ih x y hn'.2 h hxy)
            · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxy]; exact Nat.succ_pos _
        exact absurd (h5 _ s a hd h1 hsa) (not_lt.2 h4.le)
      have := (List.pairwise_iff_forall_sublist.1 h3) h1
      exact this ⟨rfl, rfl⟩
    refine (swp_cons (swp_of_order c (u ++ v) hc'.2 hd'.2 hmem fun i j hij hm hb => ?_)).trans (to_front v u hu)
    have h1 := ho i j hij hm (before_cons.2 (Or.inl hb))
    have hi : i ≠ s := fun e => hc'.1 (e ▸ (before_mem hb).1)
    have hj : j ≠ s := fun e => hc'.1 (e ▸ (before_mem hb).2)
    unfold Before at h1 ⊢
    have h2 := h1.erase s
    rw [List.erase_append_right _ (fun hs => hd'.1 (List.mem_append_left _ hs)), List.erase_cons_head] at h2
    rwa [List.erase_of_not_mem (by simp [hi.symm, hj.symm])] at h2

theorem EF_simple (c : List B) {i j : B} (hij : i ≠ j) : EF M c (simpleRoot i) (simpleRoot j) = if Before c i j then ip M (simpleRoot i) (simpleRoot j) else 0 := by
  unfold EF
  have h0 : ∑ k, (simpleRoot i : B →₀ ℝ) k * (simpleRoot j : B →₀ ℝ) k = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases h : k = i
    · subst h; rw [show (simpleRoot j : B →₀ ℝ) k = 0 from Finsupp.single_eq_of_ne hij, mul_zero]
    · rw [show (simpleRoot i : B →₀ ℝ) k = 0 from Finsupp.single_eq_of_ne h, zero_mul]
  rw [h0, zero_add, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk => ?_, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ hk => ?_]
  · rw [show (simpleRoot i : B →₀ ℝ) i = 1 from Finsupp.single_eq_same, show (simpleRoot j : B →₀ ℝ) j = 1 from Finsupp.single_eq_same, mul_one, mul_one]
  · rw [show (simpleRoot j : B →₀ ℝ) k = 0 from Finsupp.single_eq_of_ne hk]; simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [show (simpleRoot i : B →₀ ℝ) k = 0 from Finsupp.single_eq_of_ne hk]; simp

theorem ip_ss (i j : B) (hM : M i j ≠ 0) (hij : i ≠ j) (hm : M i j ≠ 2) : ip M (simpleRoot i) (simpleRoot j) ≠ 0 := by
  unfold ip
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  have h3 : (3 : ℝ) ≤ M i j := by exact_mod_cast (show 3 ≤ M i j by omega)
  have : 0 < Real.cos (Real.pi / M i j) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < M i j by linarith)], by
    rw [div_lt_div_iff_of_pos_left Real.pi_pos (by linarith) two_pos]; linarith⟩
  intro h; linarith

end Words

open F16 in
theorem unitProof_WORDS : UNIT_WORDS := by
  classical
  intro B W _ M _ _ cs c d hc hd
  constructor
  · intro h
    have hE := ((unitProof_RHO B W M cs c hc).2.2.2.2.1 d hd).2 h
    refine swp_of_order c d hc.1 hd.1 (fun i => ⟨fun _ => hd.2 i, fun _ => hc.2 i⟩) fun i j hij hm hb => ?_
    have h1 := congrFun (congrFun hE (simpleRoot i)) (simpleRoot j)
    rw [EF_simple c hij, EF_simple d hij, ite_eq_left hb] at h1
    by_contra hn
    rw [ite_eq_right hn] at h1
    have h0 : M i j ≠ 0 := by
      rw [← F16.Glue.orderOf_simple_mul_simple cs i j]; exact (orderOf_pos _).ne'
    exact ip_ss i j h0 hij hm h1
  · intro h
    induction h with
    | refl => rfl
    | @tail x y hx h ih =>
      have hcw : L84F.IsCoxWord x → cs.wordProd x = cs.wordProd y := fun _ => by
        obtain ⟨u, v, a, b, hm, rfl, rfl⟩ := h
        have hab : cs.simple a * cs.simple b = cs.simple b * cs.simple a := by
          have h2 : (cs.simple a * cs.simple b) ^ 2 = 1 := by rw [← hm]; exact cs.simple_mul_simple_pow a b
          have h3 : (cs.simple a * cs.simple b) * (cs.simple a * cs.simple b) = 1 := by rw [← pow_two]; exact h2
          have h4 := mul_eq_one_iff_eq_inv.1 h3
          rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4; exact h4
        rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_cons, ← mul_assoc (cs.simple a), hab, mul_assoc]
      have hxw : L84F.IsCoxWord x := by
        have : c.Perm x := by
          clear ih hcw h
          induction hx with
          | refl => exact .refl _
          | tail _ h ih =>
            obtain ⟨u, v, a, b, -, rfl, rfl⟩ := h
            exact ih.trans ((List.Perm.swap b a v).append_left u)
        exact ⟨this.nodup_iff.1 hc.1, fun i => this.mem_iff.1 (hc.2 i)⟩
      exact (ih hxw).trans (hcw hxw)

open F26

/-- For `q` in the open chamber `u C`, `N(q)` is the set of the positive roots whose hyperplanes separate `C` from `u C`. -/
def UNIT_SEPN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (u : W), ∀ q ∈ Chb cs u,
    R0.NQ cs q = {γ | γ ∈ positiveRoots cs ∧ (∀ x ∈ Chb cs 1, 0 < E1.formP M γ x) ∧ ∀ y ∈ Chb cs u, E1.formP M γ y < 0} ∧ R0.NQ cs q = W4B.invSet cs u

theorem unitProof_SEPN : UNIT_SEPN := by
  intro B W _ M _ _ cs u q hq
  have hr : ∀ γ ∈ positiveRoots cs, CoxeterSystem.geometricRepresentation cs u⁻¹ γ ∈ positiveRoots cs ∨ -CoxeterSystem.geometricRepresentation cs u⁻¹ γ ∈ positiveRoots cs := fun γ hγ =>
    root_cases (Glue.geometricRepresentation_mem_roots cs _ hγ.1)
  constructor
  · ext γ
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx => ch_sign hx (by rw [inv_one, show CoxeterSystem.geometricRepresentation cs 1 γ = γ from Glue.geometricRepresentation_one_apply cs γ]; exact h1), fun y hy => ?_⟩
      rcases hr γ h1 with h | h
      · exact absurd (ch_sign hq h) (not_lt.2 h2.le)
      · exact ch_sign' hy h
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3 q hq⟩
  · ext γ
    constructor
    · rintro ⟨h1, h2⟩
      rcases hr γ h1 with h | h
      · exact absurd (ch_sign hq h) (not_lt.2 h2.le)
      · exact ⟨h1, h.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ch_sign' hq ?_⟩
      rcases hr γ h1 with h | h
      · exact (not_pos_neg h ⟨(Glue.neg_mem_roots_iff cs _).2 h.1, h2⟩).elim
      · exact h

/-- Different labels span different rays, and every face of the cone of a cluster face `S` (the part where a linear form that is not negative on the cone vanishes) is the cone of exactly one subset of `S`; every such cone is a face. -/
def UNIT_RAYS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    (∀ b ∈ aPos cs, ∀ b' ∈ aPos cs, ∀ t : ℝ, 0 < t → (b = t • b' ∨ E1.lamP (Glue.toF16 χ) e b = t • E1.lamP (Glue.toF16 χ) e b') → b = b') ∧
    ∀ S ∈ F16.gammaC (Glue.toF16 χ),
      (∀ f : (B →₀ ℝ) →ₗ[ℝ] ℝ, (∀ y ∈ G4.LamCone χ e S, 0 ≤ f y) → ∃! T, T ⊆ S ∧ {y | y ∈ G4.LamCone χ e S ∧ f y = 0} = G4.LamCone χ e T) ∧
      ∀ T ⊆ S, ∃ f : (B →₀ ℝ) →ₗ[ℝ] ℝ, (∀ y ∈ G4.LamCone χ e S, 0 ≤ f y) ∧ {y | y ∈ G4.LamCone χ e S ∧ f y = 0} = G4.LamCone χ e T

theorem unitProof_RAYS : UNIT_RAYS := by
  classical
  intro B W _ M _ _ cs χ e
  refine ⟨fun b hb b' hb' t ht h => ?_, fun S hS => ?_⟩
  · have hl : ∀ x y : B →₀ ℝ, E1.lamP (Glue.toF16 χ) e x = t • E1.lamP (Glue.toF16 χ) e y → x = t • y := fun x y h => by
      have h3 := (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.2.1
      change W3.lamP (Glue.toF16 χ) e x = t • W3.lamP (Glue.toF16 χ) e y at h
      rw [← h3 x, ← h3 y, h, map_smul, map_smul, smul_sub]
    have hbt : b = t • b' := h.elim id (hl b b')
    have hrt : ∀ x ∈ aPos cs, x ∈ roots cs := fun x hx => by
      have hx' : x ∈ (aPos cs : Set (B →₀ ℝ)) := Finset.mem_coe.2 hx
      rw [Glue.coe_aPos] at hx'
      rcases hx' with h | ⟨i, rfl⟩
      · exact h.1
      · exact (Glue.neg_mem_roots_iff cs _).2 (Glue.simpleRoot_mem_positiveRoots cs i).1
    have hn : ∀ x ∈ aPos cs, F16.CoxeterMatrix.geometricForm M x x = 1 := fun x hx => F48.RootApi.geometricForm_root_self cs (hrt x hx)
    have h1 := hn b hb
    rw [hbt, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hn b' hb'] at h1
    have h2 : t = 1 := by nlinarith
    rw [hbt, h2, one_smul]
  have hli := (V3.unitProof_V3 B W M cs (Glue.toF16 χ) S hS).2.2 e
  set lam : (B →₀ ℝ) → B →₀ ℝ := E1.lamP (Glue.toF16 χ) e with hlam
  have uq : ∀ f g : (B →₀ ℝ) → ℝ, ∑ b ∈ S, f b • lam b = ∑ b ∈ S, g b • lam b → ∀ b ∈ S, f b = g b := fun f g h b hb => by
    have h1 : ∑ x : S, (f x - g x) • lam (x : B →₀ ℝ) = 0 := by
      rw [Finset.sum_coe_sort S fun x => (f x - g x) • lam x]
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [h, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h1 ⟨b, hb⟩)
  have ex : ∀ T ⊆ S, ∀ t : (B →₀ ℝ) → ℝ, ∑ b ∈ T, t b • lam b = ∑ b ∈ S, (if b ∈ T then t b else 0) • lam b := fun T hT t => by
    rw [← Finset.sum_subset hT fun b _ hb => by rw [ite_eq_right hb, zero_smul]]
    exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb]
  -- a vector of the cone lies in the cone of `T` exactly when its coordinates outside `T` are zero
  have mem : ∀ T ⊆ S, ∀ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) → (∑ b ∈ S, t b • lam b ∈ G4.LamCone χ e T ↔ ∀ b ∈ S, b ∉ T → t b = 0) := fun T hT t ht => by
    constructor
    · rintro ⟨r, -, hr⟩ b hb hbT
      change _ = ∑ b ∈ T, r b • lam b at hr
      rw [ex T hT] at hr
      rw [uq _ _ hr b hb, ite_eq_right hbT]
    · intro h
      refine ⟨t, fun b hb => ht b (hT hb), ?_⟩
      change _ = ∑ b ∈ T, t b • lam b
      rw [ex T hT]
      exact Finset.sum_congr rfl fun b hb => by
        by_cases hbT : b ∈ T
        · rw [ite_eq_left hbT]
        · rw [ite_eq_right hbT, h b hb hbT]
  have sub : ∀ T ⊆ S, G4.LamCone χ e T ⊆ G4.LamCone χ e S := fun T hT => by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨fun b => if b ∈ T then t b else 0, fun b _ => ?_, ex T hT t⟩
    beta_reduce; split_ifs with h; exacts [ht b h, le_rfl]
  have gen : ∀ b ∈ S, lam b = ∑ x ∈ S, (if x = b then (1 : ℝ) else 0) • lam x := fun b hb => by
    rw [Finset.sum_eq_single_of_mem b hb fun x _ hx => by rw [ite_eq_right hx, zero_smul], ite_eq_left rfl, one_smul]
  have inj : ∀ T ⊆ S, ∀ T' ⊆ S, G4.LamCone χ e T ⊆ G4.LamCone χ e T' → T ⊆ T' := fun T hT T' hT' h b hb => by
    by_contra hn
    have h1 : lam b ∈ G4.LamCone χ e T := by
      rw [gen b (hT hb)]
      refine (mem T hT _ fun x _ => by split_ifs <;> norm_num).2 fun x _ hx => ite_eq_right fun h' => hx (by rw [h']; exact hb)
    have h2 := h h1
    rw [gen b (hT hb)] at h2
    have := (mem T' hT' _ fun x _ => by split_ifs <;> norm_num).1 h2 b (hT hb) hn
    rw [ite_eq_left rfl] at this; exact one_ne_zero this
  have face : ∀ f : (B →₀ ℝ) →ₗ[ℝ] ℝ, (∀ b ∈ S, 0 ≤ f (lam b)) → {y | y ∈ G4.LamCone χ e S ∧ f y = 0} = G4.LamCone χ e (S.filter fun b => f (lam b) = 0) := fun f hf => by
    have hfs : ∀ t : (B →₀ ℝ) → ℝ, f (∑ b ∈ S, t b • lam b) = ∑ b ∈ S, t b * f (lam b) := fun t => by
      rw [map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
    ext y
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h0⟩
      change f (∑ b ∈ S, t b • lam b) = 0 at h0
      refine (mem _ (Finset.filter_subset _ _) t ht).2 fun b hb hbT => ?_
      rw [hfs] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (ht x hx) (hf x hx)).1 h0 b hb
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd (Finset.mem_filter.2 ⟨hb, h⟩) hbT
    · intro hy
      have hyS : y ∈ G4.LamCone χ e S := sub _ (Finset.filter_subset _ _) hy
      refine ⟨hyS, ?_⟩
      obtain ⟨t, ht, rfl⟩ := hyS
      have h1 := (mem _ (Finset.filter_subset _ _) t ht).1 hy
      change f (∑ b ∈ S, t b • lam b) = 0
      rw [hfs]
      refine Finset.sum_eq_zero fun b hb => ?_
      by_cases h : f (lam b) = 0
      · rw [h, mul_zero]
      · rw [h1 b hb fun h' => h (Finset.mem_filter.1 h').2, zero_mul]
  constructor
  · intro f hf
    have hf' : ∀ b ∈ S, 0 ≤ f (lam b) := fun b hb => hf _ (by
      rw [gen b hb]; exact ⟨_, fun x _ => by beta_reduce; split_ifs <;> norm_num, rfl⟩)
    refine ⟨S.filter fun b => f (lam b) = 0, ⟨Finset.filter_subset _ _, face f hf'⟩, fun T ⟨hT, h⟩ => ?_⟩
    have h2 := h.symm.trans (face f hf')
    exact Finset.Subset.antisymm (inj _ hT _ (Finset.filter_subset _ _) h2.le) (inj _ (Finset.filter_subset _ _) _ hT h2.ge)
  · intro T hT
    obtain ⟨f, hf⟩ : ∃ f : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ b ∈ S, f (lam b) = if b ∈ T then 0 else 1 := by
      let g : S → ℝ := fun b => if (b : B →₀ ℝ) ∈ T then 0 else 1
      obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Finsupp.linearCombination ℝ g).comp hli.repr)
      refine ⟨f, fun b hb => ?_⟩
      have hm : lam b ∈ Submodule.span ℝ (Set.range fun b : S => lam (b : B →₀ ℝ)) := Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
      have h1 := LinearMap.congr_fun hf ⟨lam b, hm⟩
      have h2 := hli.repr_eq_single ⟨b, hb⟩ ⟨lam b, hm⟩ rfl
      change f (lam b) = Finsupp.linearCombination ℝ g (hli.repr ⟨lam b, hm⟩) at h1
      rw [h1, h2, Finsupp.linearCombination_single, one_smul]
    have hf' : ∀ b ∈ S, 0 ≤ f (lam b) := fun b hb => by rw [hf b hb]; split_ifs <;> norm_num
    have hTe : (S.filter fun b => f (lam b) = 0) = T := by
      ext b; rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; by_contra hn; rw [hf b h1, ite_eq_right hn] at h2; exact one_ne_zero h2
      · intro h; exact ⟨hT h, by rw [hf b (hT h), ite_eq_left h]⟩
    refine ⟨f, ?_, by rw [face f hf', hTe]⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [map_sum]
    exact Finset.sum_nonneg fun b hb => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (ht b hb) (hf' b hb)

end REM3

namespace REM3

/-- The labels of the positions of a word `u = (s_{i_1}, s_{i_2}, ...)` of simple reflections: the vectors `s_{i_1} ⋯ s_{i_{l-1}} α_{i_l}`. -/
def posLab {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : List B) : Set (B →₀ ℝ) :=
  {β | ∃ (v : List B) (k : B) (t : List B), u = v ++ k :: t ∧ β = L84F.gr cs (cs.wordProd v) (F16.simpleRoot k)}

/-- Let `c` be a Coxeter element, `u` a reduced initial part of `c c c ⋯`. The set `P` of its roots is the set of the positive roots that the inverse of its product sends negative (so it does not change under exchanges of neighbouring letters that commute, and more generally for each reduced word of the same element); `P` is an ideal at `c`, and the complement of `P` in the positive roots is a filter at `c`. -/
def UNIT_INITIAL : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), L84F.IsCoxWord c →
    ∀ (n : ℕ) (u : List B), u <+: (List.replicate n c).flatten → cs.IsReduced u →
      posLab cs u = {β | β ∈ F16.positiveRoots cs ∧ -(L84F.gr cs (cs.wordProd u)⁻¹ β) ∈ F16.positiveRoots cs} ∧
      (∀ u' : List B, cs.IsReduced u' → cs.wordProd u' = cs.wordProd u → posLab cs u' = posLab cs u) ∧
      P3RL.IsIdeal cs c (posLab cs u) ∧ P3RL.IsFilter cs c (F16.positiveRoots cs \ posLab cs u)

section Initial
open F16 P3RL L84F
open scoped Classical
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem posLab_nil (cs : CoxeterSystem M W) : posLab cs [] = ∅ := by
  ext β; constructor
  · rintro ⟨v, k, t, h, -⟩; simp at h
  · intro h; exact h.elim

theorem posLab_cons (cs : CoxeterSystem M W) (k : B) (u : List B) : posLab cs (k :: u) = {simpleRoot k} ∪ gr cs (cs.simple k) '' posLab cs u := by
  ext β; constructor
  · rintro ⟨v, j, t, h, rfl⟩
    rcases v with _ | ⟨a, v⟩
    · rw [List.nil_append, List.cons.injEq] at h
      left; rw [cs.wordProd_nil, gr_one, ← h.1]; rfl
    · rw [List.cons_append, List.cons.injEq] at h
      right; exact ⟨_, ⟨v, j, t, h.2, rfl⟩, by rw [cs.wordProd_cons, gr_mul, h.1]⟩
  · rintro (h | ⟨_, ⟨v, j, t, rfl, rfl⟩, rfl⟩)
    · exact ⟨[], k, u, rfl, by rw [cs.wordProd_nil, gr_one]; exact h⟩
    · exact ⟨k :: v, j, t, rfl, by rw [cs.wordProd_cons, gr_mul]⟩

variable [Fintype B] [Finite W]

theorem red_tail (cs : CoxeterSystem M W) {k : B} {u : List B} (h : cs.IsReduced (k :: u)) : cs.IsReduced u := by
  simpa using h.drop 1

theorem red_pos (cs : CoxeterSystem M W) {k : B} {u : List B} (h : cs.IsReduced (k :: u)) :
    gr cs (cs.wordProd u)⁻¹ (simpleRoot k) ∈ positiveRoots cs := by
  have h' := red_tail cs h
  refine ⟨Glue.geometricRepresentation_mem_roots cs _ (sr_pos cs k).1, Glue.nonneg_of_length_lt cs _ _ ?_⟩
  have e : (cs.wordProd u)⁻¹ * cs.simple k = (cs.wordProd (k :: u))⁻¹ := by rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
  rw [e, cs.length_inv, cs.length_inv, h, h']; simp

theorem posLab_inv (cs : CoxeterSystem M W) : ∀ u : List B, cs.IsReduced u →
    posLab cs u = {β | β ∈ positiveRoots cs ∧ -(gr cs (cs.wordProd u)⁻¹ β) ∈ positiveRoots cs}
  | [], _ => by
    rw [posLab_nil]; ext β; constructor
    · intro h; exact h.elim
    · rintro ⟨h1, h2⟩
      rw [cs.wordProd_nil, inv_one, gr_one] at h2
      exact not_pos_neg h1 h2
  | k :: u, hr => by
    have ih := posLab_inv cs u (red_tail cs hr)
    have hk := red_pos cs hr
    have hss : ∀ x, gr cs (cs.simple k) (gr cs (cs.simple k) x) = x := fun x => by
      rw [← gr_mul, cs.simple_mul_simple_self, gr_one]
    have hsk : gr cs (cs.simple k) (simpleRoot k) = -simpleRoot k := gr_simple_self cs k
    have hw : ∀ x, gr cs (cs.wordProd (k :: u))⁻¹ x = gr cs (cs.wordProd u)⁻¹ (gr cs (cs.simple k) x) := fun x => by
      rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, gr_mul]
    rw [posLab_cons, ih]
    ext β; constructor
    · rintro (h | ⟨y, ⟨h1, h2⟩, rfl⟩)
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        refine ⟨sr_pos cs k, ?_⟩
        rw [hw, hsk, map_neg, neg_neg]; exact hk
      · have hne : y ≠ simpleRoot k := fun e => by rw [e] at h2; exact not_pos_neg hk h2
        exact ⟨gr_pos cs k h1 hne, by rw [hw, hss]; exact h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hb : β = simpleRoot k
      · exact Or.inl hb
      · right; exact ⟨gr cs (cs.simple k) β, ⟨gr_pos cs k h1 hb, by rw [hw] at h2; exact h2⟩, hss β⟩

theorem flat_rot (k : B) (c : List B) : ∀ m : ℕ, c ++ (List.replicate m (k :: c)).flatten ++ [k] = (List.replicate (m + 1) (c ++ [k])).flatten
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ (n := m + 1), List.flatten_cons, ← flat_rot k c m, List.replicate_succ, List.flatten_cons]
    simp

theorem init_ideal (cs : CoxeterSystem M W) : ∀ (u c : List B), IsCoxWord c → ∀ n, u <+: (List.replicate n c).flatten → cs.IsReduced u →
    ∀ y ∈ posLab cs u, ∀ x ∈ positiveRoots cs, x ≠ y → Prec M c x y → x ∈ posLab cs u
  | [], c, _, n, _, _ => by intro y hy; rw [posLab_nil] at hy; exact hy.elim
  | k :: u, c, hc, n, hp, hr => by
    obtain ⟨c', m, rfl, hp'⟩ : ∃ (c' : List B) (m : ℕ), c = k :: c' ∧ u <+: c' ++ (List.replicate m (k :: c')).flatten := by
      rcases n with _ | m
      · simp at hp
      · rcases c with _ | ⟨a, c'⟩
        · simp at hp
        · rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.cons_prefix_cons] at hp
          obtain ⟨rfl, h⟩ := hp
          exact ⟨c', m, rfl, h⟩
    have hP := (P3RL.unitProof_P3RL B W M cs (k :: c') hc).2 [k] (List.nodup_singleton k) (by
      intro i hi j hj hij; rw [List.mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij)
    obtain ⟨h1, h2⟩ := hP.1 c' hc rfl
    obtain ⟨-, -, h3, h4⟩ := hP.2 ⟨c', hc, rfl⟩ (c' ++ [k]) h1 h2
    have hwk : cs.wordProd [k] = cs.simple k := by simp
    rw [hwk] at h3
    have ih := init_ideal cs u (c' ++ [k]) h1 (m + 1) (by rw [← flat_rot]; exact hp'.trans (List.prefix_append _ _)) (red_tail cs hr)
    have hss : ∀ x, gr cs (cs.simple k) (gr cs (cs.simple k) x) = x := fun x => by
      rw [← gr_mul, cs.simple_mul_simple_self, gr_one]
    have hpos : ∀ y ∈ posLab cs u, y ∈ positiveRoots cs := fun y hy => by rw [posLab_inv cs u (red_tail cs hr)] at hy; exact hy.1
    have hmem : ∀ i, i ∈ [k] ↔ i = k := fun i => List.mem_singleton
    have hal : ∀ x : B →₀ ℝ, x ≠ simpleRoot k → x ∉ alph [k] := fun x hx ⟨i, hi, e⟩ => hx (by rw [e, (hmem i).1 hi])
    have hpc : ∀ y ∈ posLab cs (k :: u), y ∈ positiveRoots cs := fun y hy => by rw [posLab_inv cs _ hr] at hy; exact hy.1
    intro y hy x hx hxy hpr
    have hypos := hpc y hy
    rw [posLab_cons] at hy ⊢
    by_cases hyk : y = simpleRoot k
    · rw [hyk] at hpr hxy
      exact absurd hpr (h4 k List.mem_cons_self x hx hxy).1
    by_cases hxk : x = simpleRoot k
    · exact Or.inl hxk
    rcases hy with hy | ⟨z, hz, rfl⟩
    · exact absurd hy hyk
    right
    have h5 := (h3 x hx _ hypos hxy (hal x hxk) (hal _ hyk)).1 hpr
    rw [hss] at h5
    exact ⟨gr cs (cs.simple k) x, ih z hz _ (gr_pos cs k hx hxk) (fun e => hxy (by rw [← e, hss])) h5, hss x⟩

end Initial

theorem unitProof_INITIAL : UNIT_INITIAL := by
  intro B W _ M _ _ cs c hc n u hu hr
  have hinv := posLab_inv cs u hr
  have hid : P3RL.IsIdeal cs c (posLab cs u) := ⟨fun β hβ => by rw [hinv] at hβ; exact hβ.1, init_ideal cs u c hc n hu hr⟩
  exact ⟨hinv, fun u' hr' he => by rw [posLab_inv cs u' hr', hinv, he], hid, (unitProof_RHO B W M cs c hc).2.2.2.2.2.2 _ hid⟩

end REM3

namespace REM3

open Classical in
/-- For each positive root `γ` the wall `Σ_γ` is the unique shard in the hyperplane of `γ` that the congruence `Θ_c` does not remove. `K` is the set of the shards that `Θ_c` does not remove. The two hypotheses are the two cited theorems of Reading, for the fan of the cluster faces (the `c`-Cambrian fan, Proposition 2.15): `h815` (Reading 2011, Proposition 8.15) says that each root hyperplane has exactly one shard that is not removed; `h6` (Reading 2011, Section 6) says that the maximal cones of the fan are the closures of the connected components of the complement of the union of these shards. -/
def UNIT_KEPT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (e : Bool)
    (K : Set (Set (B →₀ ℝ))), (∀ S ∈ K, ∃ γ ∈ F16.positiveRoots cs, P3SHD.IsShard cs γ S) →
    ∀ (_h815 : ∀ γ ∈ F16.positiveRoots cs, ∃! S, S ∈ K ∧ P3SHD.IsShard cs γ S)
      (_h6 : ∀ C : Set (B →₀ ℝ), (∃ S ∈ F16.gammaC (F26.Glue.toF16 χ), S.card = Fintype.card B ∧ C = G4.LamCone χ e S) ↔
        ∃ x : B →₀ ℝ, x ∉ ⋃₀ K ∧ C = Finsupp.equivFunOnFinite ⁻¹'
          closure (connectedComponentIn (Finsupp.equivFunOnFinite '' (⋃₀ K)ᶜ) (Finsupp.equivFunOnFinite x))),
    ∀ γ ∈ F16.positiveRoots cs, G2.Wall χ e γ ∈ K ∧ ∀ S ∈ K, P3SHD.IsShard cs γ S → S = G2.Wall χ e γ

section Kept
open F26 P3SHD HXP3SHDAux
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A shard that contains a point of the open part of the wall is the wall. -/
theorem shard_eq_wall (χ : F26.Bicolouring cs) (e : Bool) {g x : B →₀ ℝ} (hg : g ∈ F16.positiveRoots cs) (hx : x ∈ G4c.Op χ e g)
    {S : Set (B →₀ ℝ)} (hS : IsShard cs g S) (hxS : x ∈ S) : S = G2.Wall χ e g := by
  obtain ⟨z, hz, rfl⟩ := hS
  let E : (B →₀ ℝ) ≃ (B → ℝ) := Finsupp.equivFunOnFinite
  have hzO : z ∈ G4c.Op χ e g := by
    refine ⟨((uncut_first χ e).1 hz).1, fun Ψ hΨ hn b hf => ?_⟩
    by_contra hlt
    let f := fun p : B → ℝ => E1.formP M b (E.symm p)
    have hfc : Continuous f := continuous_pair b
    have hfz : 0 ≤ f (E z) := by simpa [f] using le_of_not_gt hlt
    have hsub : connectedComponentIn (E '' uncut cs g) (E z) ⊆ {p | 0 ≤ f p} := by
      intro p hp
      by_contra hneg
      have hneg' : f p < 0 := not_le.1 hneg
      obtain ⟨q, hq, hzero⟩ := isPreconnected_connectedComponentIn.intermediate_value hp (mem_connectedComponentIn (Set.mem_image_of_mem E hz)) hfc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f p) (f (E z)) from ⟨hneg'.le, hfz⟩)
      obtain ⟨y, hy, rfl⟩ := connectedComponentIn_subset _ _ hq
      exact ((uncut_first χ e).1 hy).2 Ψ hΨ hn b hf (by simpa [f] using hzero)
    have h1 : E x ∈ {p | 0 ≤ f p} := closure_minimal hsub (isClosed_le continuous_const hfc) hxS
    have h2 := hx.2 Ψ hΨ hn b hf
    have h3 : 0 ≤ E1.formP M b x := by simpa [f] using h1
    linarith
  rw [strict_component χ e hg hzO, strict_closure χ e hg]

/-- A cone of codimension one has an inner point on no root hyperplane other than that of `g`. -/
theorem relint_avoid (χ : F26.Bicolouring cs) (e : Bool) {g : B →₀ ℝ} (hg : g ∈ F16.positiveRoots cs) {R : Finset (B →₀ ℝ)}
    (hR : R ∈ F16.gammaC (Glue.toF16 χ)) (hRc : R.card + 1 = Fintype.card B) (hgR : g ∈ G3.PhiS χ e R) :
    ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ R, 0 < t b) ∧ ∀ d ∈ F16.positiveRoots cs, E1.formP M d (∑ b ∈ R, t b • E1.lamP (Glue.toF16 χ) e b) = 0 → d = g := by
  classical
  set lam := E1.lamP (Glue.toF16 χ) e with hlam
  have hfin : (F16.positiveRoots cs).Finite := F26.Glue.positiveRoots_finite cs
  have hsum : ∀ (d : B →₀ ℝ) (t : (B →₀ ℝ) → ℝ), E1.formP M d (∑ b ∈ R, t b • lam b) = ∑ b ∈ R, t b * E1.formP M d (lam b) := fun d t => by
    unfold E1.formP; rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; ring
  -- a root orthogonal to all of `R` is `g`
  have hone : ∀ d ∈ F16.positiveRoots cs, (∀ b ∈ R, E1.formP M d (lam b) = 0) → d = g := fun d hd h => by
    have hdR : d ∈ G3.PhiS χ e R := ⟨hd.1, h⟩
    have hdim : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e R)) + R.card = Fintype.card B := F1C.unitProof_F1C B W M cs (F26.Glue.toF16 χ) e R hR
    have heq : Submodule.span ℝ {g} = Submodule.span ℝ (G3.PhiS χ e R) := by
      apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.singleton_subset_iff.mpr hgR))
      rw [finrank_span_singleton (F16.Glue.root_ne_zero cs hg.1)]; omega
    exact eq_of_mem_rootLine hg hd (heq.symm ▸ Submodule.subset_span hdR)
  -- powers of a small number as coefficients
  obtain ⟨idx, hidx⟩ : ∃ idx : (B →₀ ℝ) → ℕ, Set.InjOn idx R := by
    exact Set.countable_iff_exists_injOn.1 R.finite_toSet.countable
  let P : (B →₀ ℝ) → Polynomial ℝ := fun d => ∑ b ∈ R, Polynomial.monomial (idx b) (E1.formP M d (lam b))
  have hP : ∀ d ∈ F16.positiveRoots cs, d ≠ g → P d ≠ 0 := fun d hd hne h0 => hne (hone d hd fun b hb => by
    have h1 := congrArg (fun p => Polynomial.coeff p (idx b)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single_of_mem b hb fun c hc hcb => ite_eq_right fun h => hcb (hidx hc hb h), ite_eq_left rfl] at h1
    exact h1)
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ d ∈ F16.positiveRoots cs, d ≠ g → (P d).eval s ≠ 0 := by
    have hbad : (⋃ d ∈ {d | d ∈ F16.positiveRoots cs ∧ d ≠ g}, {s : ℝ | (P d).eval s = 0}).Finite :=
      Set.Finite.biUnion (hfin.subset (Set.sep_subset _ _)) fun d hd => by
        have := (P d).rootSet_finite ℝ
        refine this.subset fun s hs => ?_
        rw [Polynomial.mem_rootSet]; exact ⟨hP d hd.1 hd.2, by simpa using hs⟩
    obtain ⟨s, h1, h2⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite hbad
    exact ⟨s, h1, fun d hd hne h => h2 (Set.mem_biUnion (show d ∈ {d | d ∈ F16.positiveRoots cs ∧ d ≠ g} from ⟨hd, hne⟩) h)⟩
  refine ⟨fun b => s ^ idx b, fun b _ => pow_pos hs0 _, fun d hd h => ?_⟩
  by_contra hne
  refine hs d hd hne ?_
  rw [hsum] at h
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [← h]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _

end Kept

theorem unitProof_KEPT : UNIT_KEPT := by
  classical
  intro B W _ M _ _ cs χ e K hK h815 h6 γ hγ
  let E : (B →₀ ℝ) ≃ (B → ℝ) := Finsupp.equivFunOnFinite
  obtain ⟨S₀, ⟨hS₀, hS₀γ⟩, huniq⟩ := h815 γ hγ
  suffices h : S₀ = G2.Wall χ e γ by
    refine ⟨h ▸ hS₀, fun S hS hSγ => ?_⟩
    rw [← h]; exact huniq S ⟨hS, hSγ⟩
  obtain ⟨R, hR, hRc, hγR⟩ := G4d.unitProof_G4d B W M cs χ e γ hγ
  obtain ⟨t, ht, hav⟩ := relint_avoid χ e hγ hR hRc hγR
  set x := ∑ b ∈ R, t b • E1.lamP (F26.Glue.toF16 χ) e b with hx
  have hxO : x ∈ G4c.Op χ e γ := G4b.unitProof_G4b B W M cs χ e γ hγ R hR hRc hγR t ht
  -- the union of the kept shards is closed
  have hKfin : K.Finite := by
    have hf : (F16.positiveRoots cs).Finite := F26.Glue.positiveRoots_finite cs
    choose! T hT using fun γ (hγ : γ ∈ F16.positiveRoots cs) => (h815 γ hγ)
    refine (hf.image T).subset fun S hS => ?_
    obtain ⟨δ, hδ, hSδ⟩ := hK S hS
    exact ⟨δ, hδ, ((hT δ hδ).2 S ⟨hS, hSδ⟩).symm⟩
  have hopen : IsOpen (E '' (⋃₀ K)ᶜ) := by
    rw [Set.image_compl_eq E.bijective, isOpen_compl_iff, Set.sUnion_eq_biUnion, Set.image_iUnion₂]
    refine hKfin.isClosed_biUnion fun S hS => ?_
    obtain ⟨δ, -, z, -, rfl⟩ := hK S hS
    rw [Set.image_preimage_eq _ E.surjective]; exact isClosed_closure
  have hxK : x ∈ ⋃₀ K := by
    by_contra hn
    obtain ⟨T, hT, hTc, hC⟩ := (h6 _).2 ⟨x, hn, rfl⟩
    have hUo : IsOpen (connectedComponentIn (E '' (⋃₀ K)ᶜ) (E x)) := hopen.connectedComponentIn
    have hxU : E x ∈ connectedComponentIn (E '' (⋃₀ K)ᶜ) (E x) := mem_connectedComponentIn (Set.mem_image_of_mem E hn)
    have hUC : ∀ y : B →₀ ℝ, E y ∈ connectedComponentIn (E '' (⋃₀ K)ᶜ) (E x) → y ∈ G4.LamCone χ e T := fun y hy => by
      rw [← hC]; exact subset_closure hy
    obtain ⟨s, hs, hxs⟩ := hUC x hxU
    have hli := (V3.unitProof_V3 B W M cs (F26.Glue.toF16 χ) T hT).2.2 e
    have uq : ∀ f g : (B →₀ ℝ) → ℝ, ∑ b ∈ T, f b • E1.lamP (F26.Glue.toF16 χ) e b = ∑ b ∈ T, g b • E1.lamP (F26.Glue.toF16 χ) e b → ∀ b ∈ T, f b = g b := fun f g h b hb => by
      have h1 : ∑ y : T, (f y - g y) • E1.lamP (F26.Glue.toF16 χ) e (y : B →₀ ℝ) = 0 := by
        rw [Finset.sum_coe_sort T fun y => (f y - g y) • E1.lamP (F26.Glue.toF16 χ) e y]
        simp only [sub_smul, Finset.sum_sub_distrib]; rw [h, sub_self]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h1 ⟨b, hb⟩)
    have hspos : ∀ b ∈ T, 0 < s b := fun b hb => by
      have hcont : Continuous fun ε : ℝ => E (x - ε • E1.lamP (F26.Glue.toF16 χ) e b) := by
        refine continuous_pi fun i => ?_
        change Continuous fun ε : ℝ => x i - ε * (E1.lamP (F26.Glue.toF16 χ) e b) i
        fun_prop
      have h0 : (fun ε : ℝ => E (x - ε • E1.lamP (F26.Glue.toF16 χ) e b)) 0 ∈ connectedComponentIn (E '' (⋃₀ K)ᶜ) (E x) := by
        change E (x - (0 : ℝ) • _) ∈ _
        rw [zero_smul, sub_zero]; exact hxU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds h0))
      have h1 := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      obtain ⟨r, hr, hxr⟩ := hUC _ h1
      have h2 : ∑ c ∈ T, (s c - if c = b then ε / 2 else 0) • E1.lamP (F26.Glue.toF16 χ) e c = ∑ c ∈ T, r c • E1.lamP (F26.Glue.toF16 χ) e c := by
        rw [← hxr, hxs]
        simp only [sub_smul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single_of_mem b hb fun c _ hc => by rw [ite_eq_right hc, zero_smul], ite_eq_left rfl]
      have h3 := uq _ _ h2 b hb
      rw [ite_eq_left rfl] at h3
      have := hr b hb; linarith
    have := ((F2A.unitProof_F2A B W M cs (F26.Glue.toF16 χ) e).2 R hR T hT t s ht hspos (by rw [← hx, hxs])).1
    rw [this] at hRc; omega
  obtain ⟨S, hS, hxS⟩ := hxK
  obtain ⟨δ, hδ, hSδ⟩ := hK S hS
  have hδγ : δ = γ := hav δ hδ (HXP3SHDAux.shard_subset hSδ hxS)
  subst hδγ
  rw [← huniq S ⟨hS, hSδ⟩]
  exact shard_eq_wall χ e hδ hxO hSδ hxS

end REM3

namespace REM3

open Polynomial in
/-- The numbers `h_j` of a shelling. For a shelling `F` of a pure complex whose facets have `d` vertices, the restriction face of a facet is the smallest set of vertices of the facet that lies in no earlier facet; the generating function of the sizes of the restriction faces is the `h`-polynomial of the complex, `Σ_s X^|s| (1 - X)^(d - |s|)` over all faces `s`; so the number `h_j` of the facets whose restriction face has `j` vertices is the same for every shelling of the complex. -/
def UNIT_HNUM : Prop :=
  ∀ (V : Type) [DecidableEq V] (m d : ℕ) (F : Fin m → Finset V), (∀ j, (F j).card = d) → P3HTOP.IsShelling F →
    (∀ j, P3HTOP.restr F j ⊆ F j ∧ ∀ s ⊆ F j, (¬ ∃ i : Fin m, i < j ∧ s ⊆ F i) ↔ P3HTOP.restr F j ⊆ s) ∧
    ∑ s ∈ P3HTOP.faces F, (X : ℤ[X]) ^ s.card * (1 - X) ^ (d - s.card) = ∑ j : Fin m, X ^ (P3HTOP.restr F j).card ∧
    (∀ k, (((Finset.univ : Finset (Fin m)).filter fun j => (P3HTOP.restr F j).card = k).card : ℤ) =
      (∑ s ∈ P3HTOP.faces F, (X : ℤ[X]) ^ s.card * (1 - X) ^ (d - s.card)).coeff k) ∧
    ∀ (m' : ℕ) (F' : Fin m' → Finset V), (∀ j, (F' j).card = d) → P3HTOP.IsShelling F' → P3HTOP.faces F' = P3HTOP.faces F →
      ∀ k, ((Finset.univ : Finset (Fin m')).filter fun j => (P3HTOP.restr F' j).card = k).card =
        ((Finset.univ : Finset (Fin m)).filter fun j => (P3HTOP.restr F j).card = k).card

section Hnum
open Polynomial P3HTOP
variable {V : Type} [DecidableEq V] {m : ℕ} {F : Fin m → Finset V}

/-- One interval of faces gives one power. -/
theorem interval_sum (R T : Finset V) (hRT : R ⊆ T) : ∑ s ∈ Finset.Icc R T, (X : ℤ[X]) ^ s.card * (1 - X) ^ (T.card - s.card) = X ^ R.card := by
  have hdisj {t : Finset V} (ht : t ∈ (T \ R).powerset) : Disjoint R t :=
    Finset.disjoint_left.mpr fun v hvR hvt => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht hvt)).2 hvR
  have hinj : Set.InjOn (fun t : Finset V => R ∪ t) ↑((T \ R).powerset) := by
    intro a ha b hb hab
    apply Finset.disjoint_injOn_union_left R (hdisj ha) (hdisj hb)
    simpa only [Finset.union_comm] using hab
  rw [Finset.Icc_eq_image_powerset hRT, Finset.sum_image hinj]
  have hc : (T \ R).card = T.card - R.card := Finset.card_sdiff_of_subset hRT
  calc _ = ∑ t ∈ (T \ R).powerset, (X : ℤ[X]) ^ R.card * (X ^ t.card * (1 - X) ^ ((T \ R).card - t.card)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.card_union_of_disjoint (hdisj ht), pow_add, mul_assoc, hc, Nat.sub_sub]
    _ = X ^ R.card * (X + (1 - X)) ^ (T \ R).card := by
        rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
    _ = X ^ R.card := by rw [add_sub_cancel, one_pow, mul_one]

theorem hpoly {d : ℕ} (hd : ∀ j, (F j).card = d) (hF : IsShelling F) :
    ∑ s ∈ faces F, (X : ℤ[X]) ^ s.card * (1 - X) ^ (d - s.card) = ∑ j : Fin m, X ^ (restr F j).card := by
  rw [HXP3HTOPAux.faces_eq_biUnion_intervals hF, Finset.sum_biUnion (HXP3HTOPAux.pairwiseDisjoint_intervals hF)]
  exact Finset.sum_congr rfl fun j _ => by
    have := interval_sum (restr F j) (F j) (Finset.filter_subset _ _)
    rw [hd j] at this; exact this

theorem hcoef {d : ℕ} (hd : ∀ j, (F j).card = d) (hF : IsShelling F) (k : ℕ) :
    (((Finset.univ : Finset (Fin m)).filter fun j => (restr F j).card = k).card : ℤ) =
      (∑ s ∈ faces F, (X : ℤ[X]) ^ s.card * (1 - X) ^ (d - s.card)).coeff k := by
  rw [hpoly hd hF, Polynomial.finsetSum_coeff, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_X_pow]; exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

end Hnum

theorem unitProof_HNUM : UNIT_HNUM := by
  intro V _ m d F hd hF
  refine ⟨fun j => ⟨Finset.filter_subset _ _, fun s hs => (HXP3HTOPAux.restr_subset_iff_first hF hs).symm⟩, hpoly hd hF, hcoef hd hF, fun m' F' hd' hF' he k => ?_⟩
  have h1 := hcoef hd hF k
  have h2 := hcoef hd' hF' k
  rw [he, ← h1] at h2
  exact_mod_cast h2

end REM3

namespace REM3
open F1 F16 F18 P3HT
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- When a rotation complex has only the empty face. If `u^N = 1` and `h + 2` does not divide `N k`, then the orbit complex of `R₀^k ∘ u` has only the empty face. So in type `A_n` with `n + 3` a prime (`A₂` and `A₄` in the print) every complex with `0 < k < h + 2` has only the empty face. -/
def UNIT_ROTEMPTY : Prop :=
  (∀ (Q : CoxFactor) (F : Refl) (N k : ℕ) (u : Q.G), u ^ N = 1 → ¬ (Q.chi.order + 2) ∣ N * k →
    orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[k] (act Q.cs u v)) = {∅}) ∧
  ∀ (n : ℕ) (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (χ : F16.Bicolouring cs), (n + 3).Prime →
    (P4TR.QA hn cs χ).chi.order = n + 1 ∧ ∀ (F : Refl) (k : ℕ), 0 < k → k < n + 3 → ∀ u : (P4TR.QA hn cs χ).G,
      orbitC (cpf (P4TR.QA hn cs χ).cs (P4TR.QA hn cs χ).chi) (fun v => (R0 (P4TR.QA hn cs χ) F)^[k] (act (P4TR.QA hn cs χ).cs u v)) = {∅}

theorem rotL_comp (B : Type) (a b : ℝ) : ROTCM.rotL B a ∘ₗ ROTCM.rotL B b = ROTCM.rotL B (a + b) := by
  refine LinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
  · change Real.cos a • (Real.cos b • x - Real.sin b • y) - Real.sin a • (Real.sin b • x + Real.cos b • y) = Real.cos (a + b) • x - Real.sin (a + b) • y
    rw [Real.cos_add, Real.sin_add]; module
  · change Real.sin a • (Real.cos b • x - Real.sin b • y) + Real.cos a • (Real.sin b • x + Real.cos b • y) = Real.sin (a + b) • x + Real.cos (a + b) • y
    rw [Real.cos_add, Real.sin_add]; module

theorem rotL_zero (B : Type) : ROTCM.rotL B 0 = LinearMap.id := by
  refine LinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
  · change Real.cos 0 • x - Real.sin 0 • y = x; rw [Real.cos_zero, Real.sin_zero]; module
  · change Real.sin 0 • x + Real.cos 0 • y = y; rw [Real.cos_zero, Real.sin_zero]; module

theorem rotL_fix {B : Type} {a : ℝ} {z : (B →₀ ℝ) × (B →₀ ℝ)} (h : ROTCM.rotL B a z = z) (hz : z ≠ 0) : Real.cos a = 1 := by
  obtain ⟨x, y⟩ := z
  have h1 : Real.cos a • x - Real.sin a • y = x := congrArg Prod.fst h
  have h2 : Real.sin a • x + Real.cos a • y = y := congrArg Prod.snd h
  by_contra hc
  have hs := Real.sin_sq_add_cos_sq a
  have hc1 : (2 - 2 * Real.cos a) ≠ 0 := fun h => hc (by linarith)
  have hx : (2 - 2 * Real.cos a) • x = 0 := by
    have e : (2 - 2 * Real.cos a) = (1 - Real.cos a) * (1 - Real.cos a) + Real.sin a * Real.sin a := by nlinarith
    have a1 : (1 - Real.cos a) • x = -(Real.sin a • y) := by rw [sub_smul, one_smul]; nth_rewrite 1 [← h1]; abel
    have a2 : (1 - Real.cos a) • y = Real.sin a • x := by rw [sub_smul, one_smul]; nth_rewrite 1 [← h2]; abel
    rw [e, add_smul, mul_smul, a1, smul_neg, smul_comm, a2, mul_smul]; abel
  have hy : (2 - 2 * Real.cos a) • y = 0 := by
    have e : (2 - 2 * Real.cos a) = (1 - Real.cos a) * (1 - Real.cos a) + Real.sin a * Real.sin a := by nlinarith
    have a1 : (1 - Real.cos a) • x = -(Real.sin a • y) := by rw [sub_smul, one_smul]; nth_rewrite 1 [← h1]; abel
    have a2 : (1 - Real.cos a) • y = Real.sin a • x := by rw [sub_smul, one_smul]; nth_rewrite 1 [← h2]; abel
    rw [e, add_smul, mul_smul, a2, smul_comm, a1, mul_smul, smul_neg]; abel
  exact hz (Prod.ext ((smul_eq_zero.1 hx).resolve_left hc1) ((smul_eq_zero.1 hy).resolve_left hc1))

theorem rowL_iter {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (j : ℕ) (u : W)
    {z : (B →₀ ℝ) × (B →₀ ℝ)} (h : ROTCM.rowL χ (j, u) z = z) (m : ℕ) :
    ROTCM.rotL B (m * (2 * Real.pi * (j : ℝ) / ((χ.order : ℝ) + 2)))
      ((F16.CoxeterSystem.geometricRepresentation cs (u ^ m)) z.1, (F16.CoxeterSystem.geometricRepresentation cs (u ^ m)) z.2) = z := by
  set θ := 2 * Real.pi * (j : ℝ) / ((χ.order : ℝ) + 2) with hθ
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, rotL_zero, pow_zero, map_one]; rfl
  | succ m ih =>
    have h' : ROTCM.rotL B θ ((F16.CoxeterSystem.geometricRepresentation cs u) z.1, (F16.CoxeterSystem.geometricRepresentation cs u) z.2) = z := h
    have hc : ∀ (g : W) (a : ℝ) (x : (B →₀ ℝ) × (B →₀ ℝ)), ROTCM.rotL B a ((F16.CoxeterSystem.geometricRepresentation cs g) x.1, (F16.CoxeterSystem.geometricRepresentation cs g) x.2) =
        ((F16.CoxeterSystem.geometricRepresentation cs g) (ROTCM.rotL B a x).1, (F16.CoxeterSystem.geometricRepresentation cs g) (ROTCM.rotL B a x).2) := by
      intro g a x
      refine Prod.ext ?_ ?_
      · change Real.cos a • _ - Real.sin a • _ = (F16.CoxeterSystem.geometricRepresentation cs g) (Real.cos a • x.1 - Real.sin a • x.2)
        rw [map_sub, map_smul, map_smul]; rfl
      · change Real.sin a • _ + Real.cos a • _ = (F16.CoxeterSystem.geometricRepresentation cs g) (Real.sin a • x.1 + Real.cos a • x.2)
        rw [map_add, map_smul, map_smul]; rfl
    have e : ((m + 1 : ℕ) : ℝ) * θ = θ + m * θ := by push_cast; ring
    rw [e, ← rotL_comp, LinearMap.comp_apply]
    have e2 : ((F16.CoxeterSystem.geometricRepresentation cs (u ^ (m + 1))) z.1, (F16.CoxeterSystem.geometricRepresentation cs (u ^ (m + 1))) z.2) =
        ((F16.CoxeterSystem.geometricRepresentation cs u) ((F16.CoxeterSystem.geometricRepresentation cs (u ^ m)) z.1),
          (F16.CoxeterSystem.geometricRepresentation cs u) ((F16.CoxeterSystem.geometricRepresentation cs (u ^ m)) z.2)) := by
      rw [pow_succ', map_mul]; rfl
    rw [e2, hc u _ ((F16.CoxeterSystem.geometricRepresentation cs (u ^ m)) z.1, (F16.CoxeterSystem.geometricRepresentation cs (u ^ m)) z.2), ih]
    exact h'

theorem rx_empty (Q : CoxFactor) (N j : ℕ) (u : Q.G) (hu : u ^ N = 1) (hd : ¬ (Q.chi.order + 2) ∣ N * j) :
    orbitC (cpf Q.cs Q.chi) (fun v => (Rx Q.chi)^[j] (act Q.cs u v)) = {∅} := by
  have hfix : ROTCM.rowFix Q.chi {(j, u)} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : ROTCM.rowL Q.chi (j, u) z = z := by
      unfold ROTCM.rowFix at hz
      simp only [Submodule.mem_iInf] at hz
      have h1 := hz (j, u) rfl
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1; exact h1
    by_contra hne
    have h2 := rowL_iter Q.chi j u hz' N
    rw [hu, map_one] at h2
    have h3 := rotL_fix h2 hne
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h3
    apply hd
    have hpos : ((Q.chi.order : ℝ) + 2) ≠ 0 := by positivity
    have hp := Real.pi_ne_zero
    have h4 : (m : ℝ) * ((Q.chi.order : ℝ) + 2) = N * j := by
      field_simp at hm; linarith
    have h5 : m * ((Q.chi.order : ℤ) + 2) = N * j := by exact_mod_cast h4
    exact Int.natCast_dvd_natCast.1 ⟨m, by push_cast; rw [← h5]; ring⟩
  have h := (ROTCM.unitProof_ROTCM.1 Q j u).2.2
  rw [hfix, finrank_bot] at h
  have hdim : (orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))).sup Finset.card = 0 := by
    have : dim (orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))) = -1 := by push_cast at h; omega
    unfold dim at this; omega
  change orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u)) = {∅}
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun A hA => Finset.card_eq_zero.1 (Nat.le_zero.1 (hdim ▸ Finset.le_sup (f := Finset.card) hA))⟩
  unfold orbitC
  refine Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩
  rw [Finset.biUnion_empty]
  exact (cpf_isComplex Q.cs Q.chi).1

theorem r0_empty (Q : CoxFactor) (F : Refl) (N k : ℕ) (u : Q.G) (hu : u ^ N = 1) (hd : ¬ (Q.chi.order + 2) ∣ N * k) :
    orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[k] (act Q.cs u v)) = {∅} := by
  have hact : ∀ v ∈ verts (cpf Q.cs Q.chi), act Q.cs u v ∈ verts (cpf Q.cs Q.chi) := fun v hv => (F56.Base.act_mem_verts Q u hv)
  cases F
  · have h := rx_empty Q N ((Q.chi.order + 1) * k) u hu fun hh => hd (by
      have h1 : (Q.chi.order + 2) ∣ N * ((Q.chi.order + 1) * k) + N * k := ⟨N * k, by ring⟩
      exact (Nat.dvd_add_right hh).1 h1)
    rw [← h]
    refine F56.Base.orbitC_congr _ (cpf_isComplex Q.cs Q.chi) _ _ fun v hv => ?_
    set x := act Q.cs u v
    have h1 := HXP3HT.r0_s_iter Q k (hact v hv)
    have h2 : ∀ (q : ℕ), ∀ z ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) * q] z = z := fun q z hz => by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, HXP3HT.rx_period Q hz, ih]
    have h3 := h2 k _ (HXP3HT.r0_iter_mem Q Refl.S k (hact v hv))
    rw [show (Q.chi.order + 2) * k = (Q.chi.order + 1) * k + k by ring, Function.iterate_add_apply, h1] at h3
    exact h3.symm
  · rw [← rx_empty Q N k u hu hd]
    exact F56.Base.orbitC_congr _ (cpf_isComplex Q.cs Q.chi) _ _ fun v hv => HXP3HT.r0_sr_iter Q k (hact v hv)

theorem unitProof_ROTEMPTY : UNIT_ROTEMPTY := by
  refine ⟨r0_empty, fun n hn cs χ hp => ?_⟩
  have ho : (P4TR.QA hn cs χ).chi.order = n + 1 := DICTA.typeA_order χ hn
  refine ⟨ho, fun F k hk hk' u => r0_empty _ F (n + 1).factorial k u ?_ ?_⟩
  · have h : ∀ g : Equiv.Perm (Fin (n + 1)), g ^ (n + 1).factorial = 1 := fun g => by
      have h := pow_card_eq_one (x := g)
      rwa [Fintype.card_perm, Fintype.card_fin] at h
    exact h u
  · rw [ho]
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := (Nat.Prime.dvd_factorial hp).1 h; omega
    · have := Nat.le_of_dvd hk h; omega

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-! Tables of `B₂`, `J = {1}`: the eight group elements and the six labels. -/
def gB2h : Fin 8 → Fin 2 → Fin 2 → Z2 := ![![![1, 0], ![0, 1]], ![![-1, 0], ![r2, 1]], ![![1, r2], ![0, -1]], ![![-1, -r2], ![r2, 1]], ![![1, r2], ![-r2, -1]], ![![-1, -r2], ![0, 1]], ![![1, 0], ![-r2, -1]], ![![-1, 0], ![0, -1]]]
def wB2h : Fin 8 → List (Fin 2) := ![[], [0], [1], [1, 0], [0, 1], [0, 1, 0], [1, 0, 1], [1, 0, 1, 0]]
def tmB2h : Fin 2 → Fin 8 → Fin 8 := ![![1, 0, 4, 5, 2, 3, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5]]
def lbB2p : Fin 6 → Fin 2 → Z2 := ![![1, 0], ![0, 1], ![1, r2], ![r2, 1], ![-1, 0], ![0, -1]]
def lmB2p : Fin 6 → Fin 2 → Z2 := ![![2, r2], ![-r2, -2], ![0, -r2], ![r2, 0], ![-2, -r2], ![r2, 2]]
def flB2p : Fin 6 → Fin 6 := ![2, 5, 0, 3, 4, 1]
def ngB2p : Fin 6 → Bool := ![false, false, false, false, true, false]
def cmB2p : Fin 6 → Fin 6 → Bool := ![![false, false, false, true, false, true], ![false, false, true, false, true, false], ![false, true, false, true, false, false], ![true, false, true, false, false, false], ![false, true, false, false, false, true], ![true, false, false, false, true, false]]

theorem hGB2h : GT (fun k l => ct (mB2 k l)) gB2h wB2h tmB2h := by unfold GT; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hLB2p : LT (fun k l => ct (mB2 k l)) ![true, false] pB2 lbB2p lmB2p flB2p ngB2p 2 := by unfold LT IsLb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem hCB2p : ∀ a b, a ≠ b → cp (fun k l => ct (mB2 k l)) ![true, false] 10 true (lbB2p a) (lbB2p b) = some (cmB2p a b) := by decide +kernel

/-- The vertices `(a, x)` (label number and point) in coordinates that the group element `k` fixes. -/
def vtl {n L G : ℕ} (gm : Fin G → Fin n → Fin n → Z2) (lm : Fin L → Fin n → Z2) (k : Fin G) : Finset (Fin L × (Fin n → Z2)) :=
  ((Finset.univ : Finset (Fin L × Fin G)).filter fun p => mv (gm k) (mv (gm p.2) (lm p.1)) = mv (gm p.2) (lm p.1)).image fun p => (p.1, mv (gm p.2) (lm p.1))

theorem cntA3 : ∀ k, (vtl gA3 lmA3p k).card ≠ 24 := by decide +kernel
theorem cntB2 : (vtl gB2h lmB2p 0).card = 24 := by decide +kernel
theorem cntC2 : (((Finset.univ : Finset (Fin 6)).powersetCard 2).filter fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b → cmB2p a b = true).card = 6 := by decide +kernel

section FV
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open F1 F16 F18 HXRF RHOP P3HT

/-- The number of the faces with `k` vertices. -/
def nf {V : Type} (X : Finset (Finset V)) (k : ℕ) : ℕ := (X.filter fun A => A.card = k).card

/-- For `w` of cycle type `(2, 2)` the orbit complex of `R₀³ ∘ w` has `f = (1, 24, 48)`, and no orbit complex of a single element has this `f`-vector; so it is not isomorphic to one. -/
def UNIT_A3H : Prop :=
  ∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 3), (∀ k l, Q.M (ν.symm k) (ν.symm l) = mA3 k l) → (∀ k, Q.chi.colour (ν.symm k) = ![true, false, true] k) →
    Q.chi.order = 4 ∧ (∃ x, F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q) x ≠ -x) ∧
    ∀ w : Q.G, IsConj (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) w → ∀ F : Refl,
      let K := orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[3] (act Q.cs w v))
      nf K 0 = 1 ∧ nf K 1 = 24 ∧ nf K 2 = 48 ∧ (∀ A ∈ K, A.card ≤ 2) ∧
      ∀ u : Q.G, nf (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) 1 ≠ 24 ∧ ¬ F11.SimpIso (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) K

theorem nf_iso {V V' : Type} [LinearOrder V] [LinearOrder V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} (h : F11.SimpIso X Y) (k : ℕ) : nf X k = nf Y k := by
  have key : ∀ {V V' : Type} [LinearOrder V] [LinearOrder V'] {X : Finset (Finset V)} {Y : Finset (Finset V')}, F11.SimpIso X Y → nf Y k ≤ nf X k := by
    intro V V' _ _ X Y ⟨e, he⟩
    obtain ⟨h1, h2⟩ := F11.Iso.faces_onto_of_map X Y e he
    refine (Finset.card_le_card (t := (X.filter fun A => A.card = k).image (F11.imageFace X Y e)) fun t ht => ?_).trans Finset.card_image_le
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, rfl⟩ := h2 t ht1
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hs, (h1 s hs).2 ▸ ht2⟩)
  exact le_antisymm (key (F11.simpIso_symm _ _ h)) (key h)

section Tab
variable (Q : CoxFactor) {n N L G : ℕ} {ν : Q.B ≃ Fin n} {C : Fin n → Fin n → Z2} {c : Fin n → Bool} {P : Fin N → Fin n → Z2} {gm : Fin G → Fin n → Fin n → Z2} {wd : Fin G → List (Fin n)} {tl : Fin n → Fin G → Fin G}
  {lab lm : Fin L → Fin n → Z2} {fl : Fin L → Fin L} {ng : Fin L → Bool} {D : Z2}

theorem gam1 {b : Q.B →₀ ℝ} (h : b ∈ F16.aPos Q.cs) : ({b} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi := gam_mk Q.chi (Finset.singleton_subset_iff.2 h) fun a ha d hd had =>
  absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hd).symm) had

theorem vtx_iff (v : CPFVtx Q.B) : v ∈ verts (cpf Q.cs Q.chi) ↔ v.root ∈ F16.aPos Q.cs ∧ ∃ g : Q.G, v.pt = F16.CoxeterSystem.geometricRepresentation Q.cs g (E1.lamP Q.chi true v.root) := by
  rw [F18.JoinApi.mem_verts_iff, F16.CpfApi.mem_cpf_iff]
  have hx : ∀ (g : Q.G) a, F16.CoxeterSystem.geometricRepresentation Q.cs g (xv Q.chi a) = F16.CoxeterSystem.geometricRepresentation Q.cs (g * Q.chi.prod false) (E1.lamP Q.chi true a) := fun g a => by
    rw [HXP6I3Aux.xv_eq_white_lamP, map_mul]; rfl
  constructor
  · rintro ⟨f, hf, u, h⟩
    obtain ⟨a, ha, rfl⟩ := (h v).1 (Finset.mem_singleton_self v)
    exact ⟨((F16.CpfApi.mem_gammaC_iff Q.chi f).1 hf).1 ha, _, hx u a⟩
  · rintro ⟨h1, g, h2⟩
    refine ⟨{v.root}, gam1 Q h1, g * (Q.chi.prod false)⁻¹, fun z => ?_⟩
    have h3 : (⟨v.root, F16.CoxeterSystem.geometricRepresentation Q.cs (g * (Q.chi.prod false)⁻¹) (xv Q.chi v.root)⟩ : CPFVtx Q.B) = v := by
      rw [hx, inv_mul_cancel_right, ← h2]
    constructor
    · intro hz; rw [Finset.mem_singleton.1 hz]; exact ⟨_, Finset.mem_singleton_self _, h3⟩
    · rintro ⟨a, ha, rfl⟩; rw [Finset.mem_singleton.1 ha, h3]; exact Finset.mem_singleton_self _

/-- The vertices of `CPF(W)` that the group element number `k` fixes, counted in the table. -/
theorem fix_cnt (hC : IsCart Q.M ν C) (hP : IsList C P) (hG : GT C gm wd tl) (hL : LT C c P lab lm fl ng D) (hc : ∀ k, Q.chi.colour (ν.symm k) = c k) (k : Fin G) :
    ((verts (cpf Q.cs Q.chi)).filter fun v => F16.CoxeterSystem.geometricRepresentation Q.cs (el Q.cs ν wd k) v.pt = v.pt).card = (vtl gm lm k).card := by
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hc' : IsCol χ' ν c := hc
  have hD : ev D ≠ 0 := fun h => hL.2.2.2.2.1 (ev_zero.1 h)
  have hlm : ∀ a, vec ν (lm a) = ev D • E1.lamP Q.chi true (vec ν (lab a)) := fun a => lm_lam (χ := χ') Q.cs hC hc' hL a
  let Θ : Fin L × (Fin n → Z2) → CPFVtx Q.B := fun p => ⟨vec ν (lab p.1), (ev D)⁻¹ • vec ν p.2⟩
  have hΘ : Function.Injective Θ := fun p q h => by
    obtain ⟨h1, h2⟩ := CPFVtx.mk.inj h
    exact Prod.ext (hL.2.2.2.1 (vec_inj h1)) (vec_inj (smul_right_injective _ (inv_ne_zero hD) h2))
  have hpt : ∀ a i, (ev D)⁻¹ • vec ν (mv (gm i) (lm a)) = F16.CoxeterSystem.geometricRepresentation Q.cs (el Q.cs ν wd i) (E1.lamP Q.chi true (vec ν (lab a))) := fun a i => by
    rw [← el_vec (cs := Q.cs) hC hG, hlm, map_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]; rfl
  rw [← Finset.card_image_of_injective _ hΘ]
  congr 1
  ext v
  rw [Finset.mem_filter, vtx_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, g, h2⟩, h3⟩
    obtain ⟨a, ha⟩ := lab_all (cs := Q.cs) hC hP hL h1
    obtain ⟨i, rfl⟩ := el_surj (cs := Q.cs) hC hG g
    rw [ha, ← hpt] at h2
    refine ⟨(a, mv (gm i) (lm a)), Finset.mem_image.2 ⟨(a, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
    · rw [h2, map_smul] at h3
      have h4 := smul_right_injective _ (inv_ne_zero hD) h3
      have h5 := (el_vec (cs := Q.cs) hC hG k (mv (gm i) (lm a))).symm.trans h4
      exact vec_inj h5
    · cases v; exact congrArg₂ CPFVtx.mk ha.symm h2.symm
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨⟨a, i⟩, h1, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨⟨(lb_iff (cs := Q.cs) hC hP _).2 ⟨_, hL.1 a, rfl⟩, _, hpt a i⟩, ?_⟩
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ ((ev D)⁻¹ • vec ν (mv (gm i) (lm a))) = (ev D)⁻¹ • vec ν (mv (gm i) (lm a))
    rw [map_smul]
    congr 1
    exact (el_vec (cs := Q.cs) hC hG k (mv (gm i) (lm a))).trans (congrArg _ (Finset.mem_filter.1 h1).2)

end Tab

theorem nf_one {V : Type} [LinearOrder V] (X : Finset (Finset V)) : nf X 1 = (verts X).card := by
  refine (Finset.card_bij (fun v _ => ({v} : Finset V)) (fun v hv => ?_) (fun v _ v' _ h => Finset.singleton_injective h) fun s hs => ?_).symm
  · exact Finset.mem_filter.2 ⟨(F18.JoinApi.mem_verts_iff X v).1 hv, Finset.card_singleton v⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h2
    exact ⟨v, (F18.JoinApi.mem_verts_iff X v).2 h1, rfl⟩

theorem act_cnt (Q : CoxFactor) (u : Q.G) : nf (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) 1 = ((verts (cpf Q.cs Q.chi)).filter fun v => F16.CoxeterSystem.geometricRepresentation Q.cs u v.pt = v.pt).card := by
  rw [← nf_iso ((P3FLAT.unitProof_P3P87 Q).1 u).2.2.1, nf_one]
  congr 1
  ext v
  have hm : ∀ x, x ∈ P3FLAT.FixS Q.cs u ↔ F16.CoxeterSystem.geometricRepresentation Q.cs u x = x := fun x => by
    unfold P3FLAT.FixS; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  rw [Finset.mem_filter, F18.JoinApi.mem_verts_iff (cpf Q.cs Q.chi), F18.JoinApi.mem_verts_iff]
  unfold P3FLAT.CPFX
  rw [Finset.mem_filter]
  simp only [Finset.mem_singleton, forall_eq, hm]

/-- The face numbers of `CPF(B₂)`. -/
theorem f_B2 (Q : CoxFactor) (ν : Q.B ≃ Fin 2) (hC : IsCart Q.M ν fun k l => ct (mB2 k l)) (hc : ∀ k, Q.chi.colour (ν.symm k) = ![true, false] k) :
    nf (cpf Q.cs Q.chi) 1 = 24 ∧ nf (cpf Q.cs Q.chi) 2 = 48 := by
  have hcard : Fintype.card Q.B = 2 := by rw [Fintype.card_congr ν, Fintype.card_fin]
  constructor
  · rw [nf_one, ← cntB2, ← fix_cnt Q hC lB2 hGB2h hLB2p hc 0]
    congr 1
    refine (Finset.filter_true_of_mem fun v _ => ?_).symm
    have h : el Q.cs ν wB2h 0 = 1 := Q.cs.wordProd_nil
    rw [h, map_one]; rfl
  · let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
    have hG : Nat.card Q.G = 8 := by
      rw [← Nat.card_congr (Equiv.ofBijective (el Q.cs ν wB2h) ⟨el_inj hC hGB2h, el_surj hC hGB2h⟩), Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcm : ∀ a b, a ≠ b → (F16.Compat Q.chi (vec ν (lbB2p a)) (vec ν (lbB2p b)) ↔ cmB2p a b = true) := fun a b hab =>
      cp_spec (χ := χ') hC hc 10 true _ _ ((lb_iff (cs := Q.cs) hC lB2 _).2 ⟨_, hLB2p.1 a, rfl⟩) ((lb_iff (cs := Q.cs) hC lB2 _).2 ⟨_, hLB2p.1 b, rfl⟩)
        (fun h => hab (hLB2p.2.2.2.1 h)) _ (hCB2p a b hab)
    have hi : Function.Injective fun a => vec ν (lbB2p a) := fun a b h => hLB2p.2.2.2.1 (vec_inj h)
    have hcl : (P6V.clusters Q.chi).card = 6 := by
      rw [← cntC2, ← Finset.card_image_of_injective _ (Finset.image_injective hi)]
      congr 1
      ext S
      rw [HXP6TABAux.mem_clusters, hcard, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi S).1 h1
        obtain ⟨t, -, rfl⟩ := Finset.subset_image_iff.1 (show S ⊆ (Finset.univ : Finset (Fin 6)).image fun a => vec ν (lbB2p a) from fun b hb => by
          obtain ⟨a, rfl⟩ := lab_all (cs := Q.cs) hC lB2 hLB2p (h3 hb); exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
        rw [Finset.card_image_of_injective _ hi] at h2
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h2⟩, fun a ha b hb hab =>
          (hcm a b hab).1 (h4 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) fun h => hab (hi h))⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
        refine ⟨gam_mk Q.chi (fun b hb => ?_) fun b hb d hd hbd => ?_, by rw [Finset.card_image_of_injective _ hi]; exact (Finset.mem_powersetCard.1 h1).2⟩
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
          exact (lb_iff (cs := Q.cs) hC lB2 _).2 ⟨_, hLB2p.1 a, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hd
          have hne : a ≠ a' := fun h => hbd (by rw [h])
          exact (hcm a a' hne).2 (h2 a ha a' ha' hne)
    have hf := HXP6TABAux.card_facets Q
    rw [hG, hcl] at hf
    refine Eq.trans ?_ hf
    unfold nf
    congr 1
    ext s
    rw [Finset.mem_filter, F60.Ridge.facet_iff, hcard]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨f, hf, u, h⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi s).1 h1
      have e : s = F60.Ridge.FF Q.cs Q.chi f u := by
        ext v; rw [h v, F60.Ridge.mem_FF]
      exact ⟨f, hf, by rw [← F60.Ridge.card_FF Q.cs Q.chi f u, ← e, h2], u, e⟩
    · rintro ⟨f, hf, h1, u, rfl⟩
      refine ⟨(F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).2 ⟨f, hf, u, fun v => F60.Ridge.mem_FF Q.cs Q.chi f u v⟩, by rw [F60.Ridge.card_FF, h1]⟩

/-- The folded group of `A₃` has the inner products of `B₂`. -/
theorem fold_A3 (Q : CoxFactor) (ν : Q.B ≃ Fin 3) (hC : IsCart Q.M ν fun k l => ct (mA3 k l)) (hc : ∀ k, Q.chi.colour (ν.symm k) = ![true, false, true] k)
    {δ : Equiv.Perm Q.B} (h0 : δ (ν.symm 0) = ν.symm 2) (h1 : δ (ν.symm 1) = ν.symm 1) (h2 : δ (ν.symm 2) = ν.symm 0)
    {Q' : CoxFactor} {orb : Q'.B → Finset Q.B} {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G} (hF : HXTW25.IsFold Q δ Q' orb Lm ψ) :
    ∃ ν' : Q'.B ≃ Fin 2, IsCart Q'.M ν' (fun k l => ct (mB2 k l)) ∧ ∀ k, Q'.chi.colour (ν'.symm k) = ![true, false] k := by
  have hne : ∀ {k l : Fin 3}, k ≠ l → ν.symm k ≠ ν.symm l := fun h h' => h (ν.symm.injective h')
  obtain ⟨a, ha⟩ := hF.orb_cover (ν.symm 0)
  obtain ⟨b, hb⟩ := hF.orb_cover (ν.symm 1)
  have oa : orb a = {ν.symm 0, ν.symm 2} := by have := hF.orb_eq a _ ha; rw [h0] at this; rw [this] <;> rfl
  have ob : orb b = {ν.symm 1} := by have := hF.orb_eq b _ hb; rw [h1] at this; rw [this]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
  have hab : a ≠ b := fun h => by
    have h3 : ν.symm 0 ∈ orb b := h ▸ ha
    rw [ob, Finset.mem_singleton] at h3; exact hne (by decide) h3
  have hall : ∀ d, d = a ∨ d = b := fun d => by
    obtain ⟨i, hi⟩ := hF.orb_ne d
    obtain ⟨k, rfl⟩ := ν.symm.surjective i
    have h3 := hF.orb_eq d _ hi
    fin_cases k
    · left; refine hF.orb_inj ?_; rw [oa, h3]; change ({ν.symm 0, δ (ν.symm 0)} : Finset Q.B) = _; rw [h0] <;> rfl
    · right; refine hF.orb_inj ?_; rw [ob, h3]; change ({ν.symm 1, δ (ν.symm 1)} : Finset Q.B) = _; rw [h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
    · left; refine hF.orb_inj ?_; rw [oa, h3]; change ({ν.symm 2, δ (ν.symm 2)} : Finset Q.B) = _; rw [h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_comm
  let e : Fin 2 ≃ Q'.B := Equiv.ofBijective ![a, b] ⟨fun k l h => by fin_cases k <;> fin_cases l <;> first | rfl | exact absurd h hab | exact absurd h hab.symm,
    fun d => (hall d).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩
  have e0 : e 0 = a := rfl
  have e1 : e 1 = b := rfl
  have La : Lm (F16.simpleRoot a) = (√2)⁻¹ • (F16.simpleRoot (ν.symm 0) + F16.simpleRoot (ν.symm 2)) := by
    have := hF.lm_simple a
    rw [oa, Finset.sum_pair (hne (by decide)), Finset.card_pair (hne (by decide))] at this
    rw [Nat.cast_ofNat] at this; exact this
  have Lb : Lm (F16.simpleRoot b) = F16.simpleRoot (ν.symm 1) := by
    have := hF.lm_simple b
    rw [ob, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, Real.sqrt_one, inv_one, one_smul] at this; exact this
  have cc : ∀ k l, E1.formP Q.M (F16.simpleRoot (ν.symm k)) (F16.simpleRoot (ν.symm l)) = ev (ct (mA3 k l)) := hC
  have v2 : ev (ct 1) = 2 := by rw [show ct 1 = 2 by decide]; exact evt
  have v1 : ev (ct 3) = -1 := by rw [show ct 3 = -1 by decide, map_neg, map_one]
  have v0 : ev (ct 2) = 0 := by rw [show ct 2 = 0 by decide, map_zero]
  have v4 : ev (ct 4) = -√2 := by rw [show ct 4 = ⟨0, -1⟩ by decide, ev_val]; push_cast; ring
  have s2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have s22 : (√2)⁻¹ * 2 = √2 := by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); have h3 : √2 ≠ 0 := by positivity
                                   field_simp; linarith
  have fadd : ∀ x y z : Q.B →₀ ℝ, E1.formP Q.M (x + y) z = E1.formP Q.M x z + E1.formP Q.M y z := fun x y z => by unfold E1.formP; rw [map_add, LinearMap.add_apply]; ring
  have faddr : ∀ x y z : Q.B →₀ ℝ, E1.formP Q.M z (x + y) = E1.formP Q.M z x + E1.formP Q.M z y := fun x y z => by unfold E1.formP; rw [map_add]; ring
  have fsm : ∀ (t : ℝ) (x z : Q.B →₀ ℝ), E1.formP Q.M (t • x) z = t * E1.formP Q.M x z := fun t x z => by unfold E1.formP; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have fsmr : ∀ (t : ℝ) (x z : Q.B →₀ ℝ), E1.formP Q.M z (t • x) = t * E1.formP Q.M z x := fun t x z => by unfold E1.formP; rw [map_smul, smul_eq_mul]; ring
  have fN : ∀ d, E1.formP Q.M (Lm (F16.simpleRoot d)) (Lm (F16.simpleRoot d)) = 2 := fun d => by
    rcases hall d with rfl | rfl
    · rw [La, fsm, fsmr, fadd, faddr, faddr, cc, cc, cc, cc]
      change _ * (_ * (ev (ct 1) + ev (ct 2) + (ev (ct 2) + ev (ct 1)))) = _
      rw [v2, v0, ← mul_assoc, s2]; norm_num
    · rw [Lb]; exact (cc 1 1).trans v2
  have hsim : ∀ d y, F16.CoxeterSystem.geometricRepresentation Q.cs (ψ (Q'.cs.simple d)) (Lm y) = Lm y - (E1.formP Q'.M (F16.simpleRoot d) y) • Lm (F16.simpleRoot d) := fun d y => by
    have h3 := hF.equivar (Q'.cs.simple d) y
    unfold HXTW25.sig at h3
    rw [← h3, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]; rfl
  have hiso : ∀ d y, E1.formP Q.M (Lm (F16.simpleRoot d)) (Lm y) = E1.formP Q'.M (F16.simpleRoot d) y := fun d y => by
    have h3 : E1.formP Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs (ψ (Q'.cs.simple d)) (Lm (F16.simpleRoot d))) (F16.CoxeterSystem.geometricRepresentation Q.cs (ψ (Q'.cs.simple d)) (Lm y)) = E1.formP Q.M (Lm (F16.simpleRoot d)) (Lm y) := by
      unfold E1.formP; rw [F16.Glue.geometricForm_geometricRepresentation]
    have hdd : E1.formP Q'.M (F16.simpleRoot d) (F16.simpleRoot d) = 2 := by unfold E1.formP; rw [F16.Glue.geometricForm_simpleRoot_self]; norm_num
    rw [hsim, hsim, hdd] at h3
    have e3 : Lm (F16.simpleRoot d) - (2 : ℝ) • Lm (F16.simpleRoot d) = (-1 : ℝ) • Lm (F16.simpleRoot d) := by module
    have e4 : Lm y - E1.formP Q'.M (F16.simpleRoot d) y • Lm (F16.simpleRoot d) = Lm y + (-E1.formP Q'.M (F16.simpleRoot d) y) • Lm (F16.simpleRoot d) := by module
    rw [e3, e4, fsm, faddr, fsmr, fN] at h3; linarith
  refine ⟨e.symm, fun k l => ?_, fun k => ?_⟩
  · rw [Equiv.symm_symm]
    refine (hiso _ _).symm.trans ?_
    fin_cases k <;> fin_cases l
    · exact (fN a).trans v2.symm
    · change E1.formP Q.M (Lm (F16.simpleRoot a)) (Lm (F16.simpleRoot b)) = ev (ct 4)
      rw [La, Lb, fsm, fadd, cc, cc]
      change _ * (ev (ct 3) + ev (ct 3)) = _
      rw [v1, v4]; linarith [s22]
    · change E1.formP Q.M (Lm (F16.simpleRoot b)) (Lm (F16.simpleRoot a)) = ev (ct 4)
      rw [La, Lb, fsmr, faddr, cc, cc]
      change _ * (ev (ct 3) + ev (ct 3)) = _
      rw [v1, v4]; linarith [s22]
    · exact (fN b).trans v2.symm
  · rw [Equiv.symm_symm]
    fin_cases k
    · exact (hF.colour a _ ha).trans (hc 0)
    · exact (hF.colour b _ hb).trans (hc 1)

theorem unitProof_A3H : UNIT_A3H := by
  intro Q ν hm hc
  have hC := cAA (M := Q.M) hm
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have ho : Q.chi.order = 4 := ord_of (χ := χ') hC hc (by norm_num) (by decide +kernel) (by decide +kernel)
  have heven : Even Q.chi.order := by rw [ho]; decide
  have hx : ∃ x, F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q) x ≠ -x := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := el_surj (cs := Q.cs) hC hGA3 (w0 Q)
    have h1 : ∀ k, gA3 i k = -sr k := fun k => vec_inj (ν := ν) (by rw [← el_sr (cs := Q.cs) hC hGA3, hi, vec_neg, vec_sr]; exact h _)
    exact (by decide +kernel : ∀ i, ¬ ∀ k, gA3 i k = -sr k) i h1
  refine ⟨ho, hx, fun w hw F => ?_⟩
  have hδ1 : HXRF.U01Aux.oppPerm Q ≠ 1 := fun h => by
    obtain ⟨x, hx⟩ := hx
    refine hx ?_
    have h1 := LFOLD.opp_neg Q x
    rw [h] at h1
    have h2 : Finsupp.mapDomain (1 : Equiv.Perm Q.B) x = x := Finsupp.mapDomain_id
    rwa [h2] at h1
  obtain ⟨⟨hδM, hδc⟩, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  set δ := HXRF.U01Aux.oppPerm Q with hδ
  have hc1 : ∀ i, Q.chi.colour i = false → i = ν.symm 1 := fun i hi => by
    obtain ⟨k, rfl⟩ := ν.symm.surjective i
    rw [hc] at hi
    exact congrArg _ ((by decide : ∀ k : Fin 3, (![true, false, true] : Fin 3 → Bool) k = false → k = 1) k hi)
  have d1 : δ (ν.symm 1) = ν.symm 1 := hc1 _ (by rw [hδc, hc]; rfl)
  have hinv : ∀ i, δ (δ i) = i := fun i => by rw [← Equiv.Perm.mul_apply, hδ2]; rfl
  have d02 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have d0 : δ (ν.symm 0) = ν.symm 2 := by
    obtain ⟨k, hk⟩ := ν.symm.surjective (δ (ν.symm 0))
    rcases d02 k with rfl | rfl | rfl
    · exfalso
      refine hδ1 (Equiv.ext fun i => ?_)
      obtain ⟨l, rfl⟩ := ν.symm.surjective i
      rcases d02 l with rfl | rfl | rfl
      · exact hk.symm
      · exact d1
      · obtain ⟨m, hm⟩ := ν.symm.surjective (δ (ν.symm 2))
        rcases d02 m with rfl | rfl | rfl
        · have h3 := δ.injective (hm.symm.trans hk); exact absurd (ν.symm.injective h3) (by decide)
        · have h3 := δ.injective (hm.symm.trans d1.symm); exact absurd (ν.symm.injective h3) (by decide)
        · exact hm.symm
    · have h3 := δ.injective (hk.symm.trans d1.symm); exact absurd (ν.symm.injective h3) (by decide)
    · exact hk.symm
  have d2 : δ (ν.symm 2) = ν.symm 0 := by rw [← d0, hinv]
  obtain ⟨⟨Q', orb, Lm, ψ, hF⟩, hall⟩ := LFOLD3.unitProof_LFOLD3.1 Q heven hδ1
  obtain ⟨X, -, ⟨q, hXq⟩, hiso, -⟩ := hall Q' orb Lm ψ hF w
  obtain ⟨ν', hC', hc'⟩ := fold_A3 Q ν hC hc d0 d1 d2 hF
  have hcard : Fintype.card Q'.B = 2 := by rw [Fintype.card_congr ν', Fintype.card_fin]
  -- the eigenvalue `-1` of `w` has multiplicity at least two
  have hX : X = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le X) ?_)
    rw [Module.finrank_finsupp_self, hcard]
    obtain ⟨g, hg⟩ := isConj_iff.1 hw
    have hrep : ∀ (g h : Q.G) x, F16.CoxeterSystem.geometricRepresentation Q.cs (g * h) x = F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.CoxeterSystem.geometricRepresentation Q.cs h x) := fun g h x => by rw [map_mul]; rfl
    have hs : ∀ k l : Fin 3, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple (ν.symm k)) (F16.simpleRoot (ν.symm l)) = F16.simpleRoot (ν.symm l) - ev (ct (mA3 k l)) • F16.simpleRoot (ν.symm k) := fun k l => by
      rw [F16.Glue.geometricRepresentation_simple_apply]; congr 2; exact hC k l
    have v2 : ev (ct 1) = 2 := by rw [show ct 1 = 2 by decide]; exact evt
    have v0 : ev (ct 2) = 0 := by rw [show ct 2 = 0 by decide, map_zero]
    have hy : ∀ l : Fin 2, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) (F16.simpleRoot (ν.symm (![0, 2] l))) = -F16.simpleRoot (ν.symm (![0, 2] l)) := fun l => by
      fin_cases l
      · change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.simpleRoot (ν.symm 0)) = -F16.simpleRoot (ν.symm 0)
        rw [hrep, hs, map_sub, map_smul, hs, hs]
        change (_ - ev (ct 1) • _) - ev (ct 2) • _ = _
        rw [v2, v0]; module
      · change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.simpleRoot (ν.symm 2)) = -F16.simpleRoot (ν.symm 2)
        rw [hrep, hs, map_sub, map_smul, hs]
        change (_ - ev (ct 2) • _) - ev (ct 1) • (_ - ev (ct 2) • _) = _
        rw [v2, v0]; module
    let y : Fin 2 → (Q.B →₀ ℝ) := fun l => F16.CoxeterSystem.geometricRepresentation Q.cs (q * g) (F16.simpleRoot (ν.symm (![0, 2] l)))
    have hyX : ∀ l, y l ∈ X.map Lm := fun l => by
      rw [hXq]
      refine ⟨F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.simpleRoot (ν.symm (![0, 2] l))), ?_, (hrep q g _).symm⟩
      refine (LFOLD3.mem_negEig Q w _).2 ?_
      rw [← hg, hrep, hrep, ← hrep g⁻¹ g, inv_mul_cancel, map_one]
      change F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.simpleRoot (ν.symm (![0, 2] l)))) = _
      rw [hy, map_neg]
    have hli : LinearIndependent ℝ y := by
      have h1 : LinearIndependent ℝ (fun b : Q.B => (F16.simpleRoot b : Q.B →₀ ℝ)) := Finsupp.linearIndependent_single_one ℝ Q.B
      have h2 := h1.comp (fun l : Fin 2 => ν.symm (![0, 2] l)) fun k l h => (by decide : Function.Injective (![0, 2] : Fin 2 → Fin 3)) (ν.symm.injective h)
      exact h2.map' (F16.CoxeterSystem.geometricRepresentation Q.cs (q * g)) (LinearMap.ker_eq_bot.2 (F16.Glue.geometricRepresentation_apply_injective Q.cs _))
    have h3 : 2 ≤ Module.finrank ℝ (X.map Lm) := by
      have h4 := (LinearIndependent.of_comp (X.map Lm).subtype (v := fun l => (⟨y l, hyX l⟩ : X.map Lm)) hli).fintype_card_le_finrank
      rwa [Fintype.card_fin] at h4
    exact h3.trans (Submodule.finrank_map_le Lm X)
  have hKe : orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[3] (act Q.cs w v)) = LFOLD.halfRot Q w := by
    refine F56.Base.orbitC_congr _ (cpf_isComplex Q.cs Q.chi) _ _ fun v hv => ?_
    have h3 : (Q.chi.order + 2) / 2 = 3 := by rw [ho]
    have hv' := F56.Base.act_mem_verts Q w hv
    rw [h3]
    have b1 := (HXP3HT.p86 Q F).2.1 heven _ hv'
    have b2 := (HXP3HT.p86 Q Refl.SR).2.1 heven _ hv'
    rw [h3] at b1 b2
    rw [b1, ← b2, HXP3HT.r0_sr_iter Q 3 hv']
  have hXc : P3FLAT.CPFX Q'.cs Q'.chi X = cpf Q'.cs Q'.chi := by
    unfold P3FLAT.CPFX; rw [hX]; exact Finset.filter_true_of_mem fun s _ v _ => Submodule.mem_top
  rw [hXc, ← hKe] at hiso
  intro K
  have hn := nf_iso hiso
  obtain ⟨f1, f2⟩ := f_B2 Q' ν' hC' hc'
  have hu : ∀ u : Q.G, nf (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) 1 ≠ 24 := fun u => by
    obtain ⟨i, rfl⟩ := el_surj (cs := Q.cs) hC hGA3 u
    rw [act_cnt, fix_cnt Q hC lA3 hGA3 hLA3p hc]; exact cntA3 i
  refine ⟨?_, (hn 1).trans f1, (hn 2).trans f2, fun A hA => ?_, fun u => ⟨hu u, fun h => hu u ((nf_iso h 1).trans ((hn 1).trans f1))⟩⟩
  · rw [hn 0]; unfold nf
    rw [Finset.card_eq_one]
    refine ⟨∅, Finset.ext fun s => ?_⟩
    rw [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (cpf_isComplex Q'.cs Q'.chi).1, h⟩⟩
  · by_contra h
    have h3 : 0 < nf K A.card := Finset.card_pos.2 ⟨A, Finset.mem_filter.2 ⟨hA, rfl⟩⟩
    rw [hn] at h3
    obtain ⟨s, hs⟩ := Finset.card_pos.1 h3
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    obtain ⟨f, hf, u, h4⟩ := (F16.CpfApi.mem_cpf_iff Q'.cs Q'.chi s).1 hs1
    have h5 : s = F60.Ridge.FF Q'.cs Q'.chi f u := by ext v; rw [h4 v, F60.Ridge.mem_FF]
    have h6 := HXP6TABAux.gammaC_le Q' hf
    rw [h5, F60.Ridge.card_FF] at hs2; omega

end FV
end REM3

namespace REM3

section NC
open F1 F16

/-- For noncrossing `x`, `y`, `x ≤_T y` exactly when `Mov(x) ⊆ Mov(y)`. a set `f` of pairwise compatible positive roots has exactly one element `x_f ∈ NC` with `Mov(x_f) = span f`; it is a product of the reflections of the roots of `f`, each once, and its reflection length is `|f|`. for `x ∈ NC` the cones on the `f` with `x_f ≤_T x`, that is, with all roots in `Φ_x`, meet in common faces, cover the cone spanned by `Φ_x⁺`, and each lies in one with `ℓ_T(x)` spanning roots. -/
def UNIT_NCN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    let Mov : W → Set (B →₀ ℝ) := fun x => {v | ∀ u ∈ PRINTBR.fixSp cs x, CoxeterMatrix.geometricForm M v u = 0}
    (∀ x ∈ PRINTBR.NC cs χ, ∀ y ∈ PRINTBR.NC cs χ, PRINTBR.absOrd cs x y ↔ Mov x ⊆ Mov y) ∧
    (∀ f ∈ gammaC χ, (∀ b ∈ f, b ∈ positiveRoots cs) → ∃ x ∈ PRINTBR.NC cs χ, PRINTBR.reflLen cs x = f.card ∧
      Mov x = (Submodule.span ℝ (f : Set (B →₀ ℝ)) : Set (B →₀ ℝ)) ∧
      (∃ (l : List (B →₀ ℝ)) (ts : List W), l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ f) ∧ List.Forall₂ (IsRootReflection cs) l ts ∧ x = ts.prod) ∧
      (∀ y ∈ PRINTBR.NC cs χ, Mov y = (Submodule.span ℝ (f : Set (B →₀ ℝ)) : Set (B →₀ ℝ)) → y = x) ∧
      ∀ y ∈ PRINTBR.NC cs χ, PRINTBR.absOrd cs x y ↔ ∀ b ∈ f, b ∈ Mov y) ∧
    ∀ x ∈ PRINTBR.NC cs χ, let Δ : Set (Finset (B →₀ ℝ)) := {f | f ∈ gammaC χ ∧ ∀ b ∈ f, b ∈ positiveRoots cs ∧ b ∈ Mov x}
      (∀ v : B →₀ ℝ, (∃ (s : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ), (∀ b ∈ s, b ∈ positiveRoots cs ∧ b ∈ Mov x) ∧ (∀ b ∈ s, 0 ≤ t b) ∧ v = ∑ b ∈ s, t b • b) ↔
        ∃ f ∈ Δ, ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ f, 0 ≤ t b) ∧ v = ∑ b ∈ f, t b • b) ∧
      (∀ f ∈ Δ, ∀ f' ∈ Δ, ∀ t t' : (B →₀ ℝ) → ℝ, (∀ b ∈ f, 0 < t b) → (∀ b ∈ f', 0 < t' b) → ∑ b ∈ f, t b • b = ∑ b ∈ f', t' b • b →
        f = f' ∧ ∀ b ∈ f, t b = t' b) ∧
      ∀ f ∈ Δ, ∃ f' ∈ Δ, f ⊆ f' ∧ f'.card = PRINTBR.reflLen cs x

theorem unitProof_NCN : UNIT_NCN := by
  classical
  intro B W _ M _ _ cs hirr χ Mov
  let G := CoxeterMatrix.geometricForm M
  have hsymm : ∀ u v, G u v = G v u := fun u v => F9.Glue.geometricForm_comm (M := M) u v
  have hG : G.Nondegenerate := F73.RootApi.geometricForm_nondegenerate cs
  have hrefl : G.IsRefl := fun u v h => by rw [hsymm]; exact h
  have hpM : ∀ x, ∀ b ∈ positiveRoots cs, (b ∈ S9NC.pOf cs x ↔ b ∈ Mov x) := fun x b hb => ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  have hfix : ∀ x y, Mov x ⊆ Mov y → PRINTBR.fixSp cs y ≤ PRINTBR.fixSp cs x := fun x y h v hv =>
    S9NC.fix_of_orth cs x v fun γ hγ => h (show γ ∈ Mov x from hγ.2) v hv
  have h1 : ∀ x ∈ PRINTBR.NC cs χ, ∀ y ∈ PRINTBR.NC cs χ, (PRINTBR.absOrd cs x y ↔ Mov x ⊆ Mov y) := fun x hx y hy =>
    ⟨fun h v hv u hu => hv u (S9NC.fix_anti cs h hu), fun h => HXKPNCFAux.absOrd_of_fixed_le cs (HXPRINTBR.fix_c_bot cs χ) hx hy (hfix x y h)⟩
  have hone : ∀ w : W, PRINTBR.reflLen cs w = 0 → w = 1 := fun w h => by
    obtain ⟨ts, a, -, b⟩ := S9NC.len_exists cs w
    rw [h] at a
    rw [← b, List.length_eq_zero_iff.1 a]; rfl
  have hanti : ∀ x y, PRINTBR.absOrd cs x y → PRINTBR.absOrd cs y x → y = x := fun x y a b => by
    have a' : PRINTBR.reflLen cs x + PRINTBR.reflLen cs (x⁻¹ * y) = PRINTBR.reflLen cs y := a
    have b' : PRINTBR.reflLen cs y + PRINTBR.reflLen cs (y⁻¹ * x) = PRINTBR.reflLen cs x := b
    exact (inv_mul_eq_one.1 (hone (x⁻¹ * y) (by omega))).symm
  have hL : F48.LevelsL1 χ := HXP1AAux.hL cs hirr χ
  have h2 : ∀ f ∈ gammaC χ, (∀ b ∈ f, b ∈ positiveRoots cs) → ∃ x ∈ PRINTBR.NC cs χ, PRINTBR.reflLen cs x = f.card ∧
      Mov x = (Submodule.span ℝ (f : Set (B →₀ ℝ)) : Set (B →₀ ℝ)) ∧
      (∃ (l : List (B →₀ ℝ)) (ts : List W), l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ f) ∧ List.Forall₂ (IsRootReflection cs) l ts ∧ x = ts.prod) ∧
      (∀ y ∈ PRINTBR.NC cs χ, Mov y = (Submodule.span ℝ (f : Set (B →₀ ℝ)) : Set (B →₀ ℝ)) → y = x) ∧
      ∀ y ∈ PRINTBR.NC cs χ, PRINTBR.absOrd cs x y ↔ ∀ b ∈ f, b ∈ Mov y := by
    intro f hf hp
    obtain ⟨a1, a2, a3⟩ := S9NC.jv_facts cs χ hirr hf hp
    have hsub := ((S9NC.mem_gC χ f).1 hf).1
    have hmem := F48.JvList.mem_jvList cs χ hL hsub
    have hnd := F48.JvList.jvList_nodup cs χ hL f
    have hall : List.Forall₂ (IsRootReflection cs) (F48.JvList.jvList χ f) ((F48.JvList.jvList χ f).map (F16.rootRefl cs)) := by
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      exact fun b hb => F48.RootApi.isRootReflection_rootRefl cs (hp b ((hmem b).1 hb)).1
    have hprod := F48.JvList.jvProd_eq cs χ f
    have hlen : PRINTBR.reflLen cs ((F48.JvList.jvList χ f).map (F16.rootRefl cs)).prod = (F48.JvList.jvList χ f).length := by
      rw [← hprod, a2, F48.JvList.length_jvList cs χ hL hsub]
    have hF : ∀ v, v ∈ PRINTBR.fixSp cs (F48.jvProd χ f) ↔ ∀ b ∈ f, G b v = 0 := fun v => by
      rw [hprod, S9NC.fix_eq cs hall hlen]
      exact ⟨fun h b hb => h b ((hmem b).2 hb), fun h b hb => h b ((hmem b).1 hb)⟩
    have hM : Mov (F48.jvProd χ f) = (Submodule.span ℝ (f : Set (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
      have e1 : G.orthogonal (Submodule.span ℝ (f : Set (B →₀ ℝ))) = PRINTBR.fixSp cs (F48.jvProd χ f) := by
        ext v
        rw [hF, LinearMap.BilinForm.mem_orthogonal_iff]
        constructor
        · exact fun h b hb => h b (Submodule.subset_span hb)
        · intro h u hu
          change G u v = 0
          induction hu using Submodule.span_induction with
          | mem u hu => exact h u hu
          | zero => rw [map_zero]; rfl
          | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
          | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
      have e2 := LinearMap.BilinForm.orthogonal_orthogonal hG hrefl (Submodule.span ℝ (f : Set (B →₀ ℝ)))
      rw [e1] at e2
      rw [← e2]
      ext v
      rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
      exact ⟨fun h u hu => (hsymm u v).trans (h u hu), fun h u hu => (hsymm v u).trans (h u hu)⟩
    refine ⟨F48.jvProd χ f, a1, a2, hM, ⟨_, _, hnd, hmem, hall, hprod⟩, fun y hy hy' => ?_, fun y hy => ?_⟩
    · exact hanti _ _ ((h1 _ a1 y hy).2 (by rw [hM, hy'])) ((h1 y hy _ a1).2 (by rw [hM, hy']))
    · rw [a3 y hy]
      exact ⟨fun h b hb => (h b hb).2, fun h b hb => ⟨hp b hb, h b hb⟩⟩
  refine ⟨h1, h2, fun x hx => ?_⟩
  intro Δ
  set π := x⁻¹ * PRINTBR.coxC χ
  have hK : ∀ f, f ∈ S9NC.Kf cs χ π ↔ f ∈ Δ := fun f => by
    rw [S9NC.mem_Kf]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, fun c hc => ⟨(b c hc).1, ((S9NC.kr cs χ hx (b c hc).1).2 (b c hc).2).2⟩⟩
    · rintro ⟨a, b⟩
      exact ⟨a, fun c hc => ⟨(b c hc).1, (S9NC.kr cs χ hx (b c hc).1).1 ⟨(b c hc).1, (b c hc).2⟩⟩⟩
  obtain ⟨-, -, -, hadd⟩ := S9NC.fan_facts cs χ hirr π
  refine ⟨fun v => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    have key : ∃ κ ∈ S9NC.Kf cs χ π, ∃ r : (B →₀ ℝ) → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ κ → r v = 0) ∧ ∑ v ∈ κ, r v • id v = ∑ b ∈ s, t b • b := by
      induction s using Finset.induction_on with
      | empty => exact ⟨∅, (S9NC.Kf_cx cs χ π).1, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
      | insert a s ha ih =>
        obtain ⟨κ, h3, r, h4, h5, h6⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)) fun b hb => ht b (Finset.mem_insert_of_mem hb)
        have hsing : ({a} : Finset (B →₀ ℝ)) ∈ S9NC.Kf cs χ π := by
          have h7 := hs a (Finset.mem_insert_self a s)
          refine (hK _).2 ⟨(S9NC.mem_gC χ _).2 ⟨Finset.singleton_subset_iff.2 ((F16.mem_aPos cs a).2 (Or.inl h7.1)), fun b hb c hc hbc => ?_⟩, fun b hb => ?_⟩
          · exact absurd ((Finset.mem_singleton.1 hb).trans (Finset.mem_singleton.1 hc).symm) hbc
          · rw [Finset.mem_singleton.1 hb]; exact h7
        obtain ⟨κ', k1, r', k2, k3, k4⟩ := hadd _ hsing κ h3 (fun v => if v = a then t a else 0) r
          (fun v => by split_ifs; exacts [ht a (Finset.mem_insert_self a s), le_rfl]) h4
          (fun v hv => by rw [ite_eq_right (fun h => hv (Finset.mem_singleton.2 h))]) h5
        refine ⟨κ', k1, r', k2, k3, ?_⟩
        rw [k4, h6, Finset.sum_insert ha, Finset.sum_singleton, ite_eq_left rfl]; rfl
    obtain ⟨κ, h3, r, h4, -, h6⟩ := key
    exact ⟨κ, (hK κ).1 h3, r, fun b _ => h4 b, h6.symm⟩
  · rintro ⟨f, hf, t, ht, rfl⟩
    exact ⟨f, t, hf.2, ht, rfl⟩
  · intro f hf f' hf' t t' ht ht' h
    have e := S9NC.fan_uniq cs χ hf.1 hf'.1 (fun b => if b ∈ f then t b else 0) (fun b => if b ∈ f' then t' b else 0)
      (fun b => by split_ifs with hb; exacts [(ht b hb).le, le_rfl]) (fun b => by split_ifs with hb; exacts [(ht' b hb).le, le_rfl])
      (fun b hb => ite_eq_right hb) (fun b hb => ite_eq_right hb)
      (by rw [Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb], h]; exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb])
    have hff : f = f' := by
      ext b
      have h3 := congrFun e b
      constructor
      · intro hb
        by_contra hb'
        rw [ite_eq_left hb, ite_eq_right hb'] at h3
        exact (ht b hb).ne' h3
      · intro hb
        by_contra hb'
        rw [ite_eq_right hb', ite_eq_left hb] at h3
        exact (ht' b hb).ne h3
    refine ⟨hff, fun b hb => ?_⟩
    have h3 := congrFun e b
    rwa [ite_eq_left hb, ite_eq_left (hff ▸ hb)] at h3
  · intro f hf
    let P := (gammaC χ).filter fun g => f ⊆ g ∧ ∀ b ∈ g, b ∈ S9NC.pOf cs x
    obtain ⟨g, hg, hmax⟩ := P.exists_max_image Finset.card ⟨f, Finset.mem_filter.2 ⟨hf.1, Finset.Subset.refl f, fun b hb => ⟨(hf.2 b hb).1, (hf.2 b hb).2⟩⟩⟩
    obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hg
    refine ⟨g, ⟨g1, fun b hb => ⟨(g3 b hb).1, (g3 b hb).2⟩⟩, g2, S9NC.facet_card cs χ hirr hx ⟨⟨g1, g3⟩, fun T hT hT' hs => ?_⟩⟩
    exact (Finset.eq_of_subset_of_card_le hs (hmax T (Finset.mem_filter.2 ⟨hT, g2.trans hs, hT'⟩))).symm

end NC

end REM3

namespace REM3

section Small
open F1 F16

/-- The two maps `F`, `F'` permute the labels, and each squares to the identity. -/
def UNIT_LABPERM : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    Set.BijOn (E3A.Flab χ e) (aPos cs) (aPos cs) ∧ Set.BijOn (E3A.Flab' χ e) (aPos cs) (aPos cs) ∧
    ∀ b ∈ aPos cs, E3A.Flab χ e (E3A.Flab χ e b) = b ∧ E3A.Flab' χ e (E3A.Flab' χ e b) = b

theorem unitProof_LABPERM : UNIT_LABPERM := by
  intro B W _ M _ _ cs χ e
  have h1 : ∀ e, Set.BijOn (F49.tauC χ e) (aPos cs) (aPos cs) := fun e =>
    Set.InvOn.bijOn (f' := F49.tauC χ e) ⟨fun b hb => (F49.BaseApi.tau_eq16 cs χ).2.2.2 e b hb, fun b hb => (F49.BaseApi.tau_eq16 cs χ).2.2.2 e b hb⟩
      ((F49.BaseApi.tau_aPos16 cs χ).1 e) ((F49.BaseApi.tau_aPos16 cs χ).1 e)
  have e1 : E3A.Flab χ e = F49.tauC χ (!e) := funext fun b => HXE3AAux.flab_eq χ e b
  have e2 : E3A.Flab' χ e = F49.tauC χ e := funext fun b => HXE3AAux.flab'_eq χ e b
  rw [e1, e2]
  exact ⟨h1 _, h1 _, fun b hb => ⟨(F49.BaseApi.tau_eq16 cs χ).2.2.2 _ b hb, (F49.BaseApi.tau_eq16 cs χ).2.2.2 _ b hb⟩⟩

/-- In dimension `0` every listing of the facets is a shelling. -/
def UNIT_SHELLZ : Prop :=
  ∀ (V : Type) [DecidableEq V] (m : ℕ) (F : Fin m → Finset V), Function.Injective F → (∀ j, (F j).card = 1) → P3HTOP.IsShelling F

theorem unitProof_SHELLZ : UNIT_SHELLZ := by
  intro V _ m F hF hc j s hs
  rintro ⟨i, hij, hi⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (hc j)
  refine ⟨v, by rw [hv]; exact Finset.mem_singleton_self v, ?_, i, hij, by rw [hv]; simp⟩
  intro x hx
  exfalso
  have h1 : x = v := by have := hs hx; rwa [hv, Finset.mem_singleton] at this
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (hc i)
  have h2 : v = u := by have := hi hx; rwa [hu, Finset.mem_singleton, h1] at this
  exact hij.ne (hF (by rw [hu, hv, h2]))

/-- A convex part of a simplicial cone, cut out by a strict linear inequality, can meet each of two walls of the cone and miss their intersection. -/
def UNIT_TWOWALL : Prop :=
  ∃ X : Set (ℝ × ℝ), X = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 < p.1 + p.2} ∧ Convex ℝ X ∧ (∃ p ∈ X, p.1 = 0) ∧ (∃ p ∈ X, p.2 = 0) ∧ ¬ ∃ p ∈ X, p.1 = 0 ∧ p.2 = 0

theorem unitProof_TWOWALL : UNIT_TWOWALL := by
  refine ⟨_, rfl, ?_, ⟨(0, 2), by norm_num, rfl⟩, ⟨(2, 0), by norm_num, rfl⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ ⟨c, d⟩ ⟨h4, h5, h6⟩ s t hs ht hst
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Set.mem_ofPred_eq] at *
    refine ⟨by positivity, by positivity, ?_⟩
    rcases hs.eq_or_lt with h | h
    · have : t = 1 := by linarith
      subst this; rw [← h]; linarith
    · nlinarith
  · rintro ⟨p, ⟨-, -, h⟩, h1, h2⟩
    rw [h1, h2] at h; norm_num at h

/-- The complement of an ideal at `c` in the positive roots is a filter at `c`, and the other way round. -/
def UNIT_IDEALC : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] (cs : CoxeterSystem M W) (c : List B) (P : Set (B →₀ ℝ)), P ⊆ positiveRoots cs →
    (P3RL.IsIdeal cs c P ↔ P3RL.IsFilter cs c (positiveRoots cs \ P))

theorem unitProof_IDEALC : UNIT_IDEALC := by
  intro B W _ M _ cs c P hP
  constructor
  · rintro ⟨-, h⟩
    exact ⟨Set.sdiff_subset, fun x hx y hy hxy hp => ⟨hy, fun hyP => hx.2 (h y hyP x hx.1 hxy hp)⟩⟩
  · rintro ⟨-, h⟩
    refine ⟨hP, fun y hy x hx hxy hp => ?_⟩
    by_contra hxP
    exact (h x ⟨hx, hxP⟩ y (hP hy) hxy hp).2 hy

end Small

section Atoms
open F1 F16 L84F MSTHM2 P3RL
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- so the labels of an atom of `Θ_w` that is a face form one `τ`-orbit, and each of them occurs once. -/
def UNIT_ATOMTH : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), ∀ X ∈ cpfD cs c Set.univ,
    (∀ v ∈ X, ∀ v' ∈ X, v.root = v'.root → v = v') ∧
    ∀ (τ : Equiv.Perm B) (w : W) (v : CPFVtx B), (∀ k : ℕ, (Th cs τ w)^[k] v ∈ X) →
      (∀ k : ℕ, ((Th cs τ w)^[k] v).root = (tw τ)^[k] v.root) ∧
      ∀ k l : ℕ, (tw τ)^[k] v.root = (tw τ)^[l] v.root ↔ (Th cs τ w)^[k] v = (Th cs τ w)^[l] v

theorem unitProof_ATOMTH : UNIT_ATOMTH := by
  intro B W _ M _ _ cs c X hX
  have h1 : ∀ v ∈ X, ∀ v' ∈ X, v.root = v'.root → v = v' := by
    obtain ⟨S, g, -, -, rfl⟩ := (cpfSet_finite cs c Set.univ).mem_toFinset.1 hX
    intro v hv v' hv' h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hv'
    have : a = a' := h
    rw [this]
  refine ⟨h1, fun τ w v hv => ?_⟩
  have h2 : ∀ k : ℕ, ((Th cs τ w)^[k] v).root = (tw τ)^[k] v.root := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  refine ⟨h2, fun k l => ⟨fun h => h1 _ (hv k) _ (hv l) (by rw [h2, h2, h]), fun h => by rw [← h2, ← h2, h]⟩⟩

end Atoms

section Swap
open F1 F16 F18 HXRF P3HT
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The two colourings have inverse maps `R₀`, so the complexes of one are those of the other with `h + 2 - k` in place of `k`. -/
def UNIT_ROTSW : Prop :=
  ∀ Q : CoxFactor, (∀ v ∈ verts (cpf Q.cs Q.chi), R0 Q Refl.S (R0 Q Refl.SR v) = v ∧ R0 Q Refl.SR (R0 Q Refl.S v) = v) ∧
    ∀ (k : ℕ) (w : Q.G), k ≤ Q.chi.order + 2 →
      orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q Refl.S)^[k] (act Q.cs w v)) = orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q Refl.SR)^[Q.chi.order + 2 - k] (act Q.cs w v))

theorem unitProof_ROTSW : UNIT_ROTSW := by
  intro Q
  have h1 : ∀ v ∈ verts (cpf Q.cs Q.chi), R0 Q Refl.SR (R0 Q Refl.S v) = v := fun v hv => by
    rw [HXP3HT.r0_sr Q (HXP3HT.r0_mem Q Refl.S hv)]; exact HXP3HT.r0_s Q hv
  have h2 : ∀ v ∈ verts (cpf Q.cs Q.chi), R0 Q Refl.S (R0 Q Refl.SR v) = v := fun v hv => by
    have h3 := HXP3HT.r0_mem Q Refl.SR hv
    have h4 := h1 _ h3
    have h5 := HXP3HT.r0_mem Q Refl.S h3
    refine HXP3HT.rx_iter_inj Q 1 h5 hv ?_
    rw [Function.iterate_one, ← HXP3HT.r0_sr Q h5, ← HXP3HT.r0_sr Q hv]; exact h4
  refine ⟨fun v hv => ⟨h2 v hv, h1 v hv⟩, fun k w hk => F56.Base.orbitC_congr _ (F56.Base.cpf_isComplex' Q) _ _ fun v hv => ?_⟩
  have hu := F56.Base.act_mem_verts Q w hv
  generalize act Q.cs w v = u at hu ⊢
  -- `SR^[k] (S^[k] u) = u`
  have h6 : ∀ (k : ℕ) (u : CPFVtx Q.B), u ∈ verts (cpf Q.cs Q.chi) → (R0 Q Refl.SR)^[k] ((R0 Q Refl.S)^[k] u) = u := fun k => by
    induction k with
    | zero => exact fun u _ => rfl
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h1 _ (HXP3HT.r0_iter_mem Q Refl.S k hu)]
      exact ih u hu
  have h7 : (R0 Q Refl.SR)^[Q.chi.order + 2] u = u := (HXP3HT.iter_fix Q Refl.SR _ hu).2 (HXP3HT.rx_period Q hu)
  have h8 := HXP3HT.r0_iter_mem Q Refl.S k hu
  have h9 := HXP3HT.r0_iter_mem Q Refl.SR (Q.chi.order + 2 - k) hu
  refine HXP3HT.rx_iter_inj Q k h8 h9 ?_
  have e : ∀ (k : ℕ) (u : CPFVtx Q.B), u ∈ verts (cpf Q.cs Q.chi) → (R0 Q Refl.SR)^[k] u = (F16.Rx Q.chi)^[k] u := fun k u hu => HXP3HT.r0_sr_iter Q k hu
  rw [← e k _ h8, ← e k _ h9, h6 k u hu, ← Function.iterate_add_apply, Nat.add_sub_cancel' hk, h7]

end Swap

end REM3

namespace REM3

open F26

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The cone on the vectors in `s`. -/
def cn (s : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) := {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ x ∈ s, 0 ≤ t x) ∧ y = ∑ x ∈ s, t x • x}

omit [Fintype B] in
theorem cn_mono {s T : Finset (B →₀ ℝ)} (h : T ⊆ s) : cn T ⊆ cn s := by
  classical
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨fun x => if x ∈ T then t x else 0, fun x _ => by dsimp only; split_ifs with h1; exacts [ht x h1, le_rfl], ?_⟩
  rw [← Finset.sum_subset h fun x _ hx => by dsimp only; rw [ite_eq_right hx, zero_smul]]
  exact Finset.sum_congr rfl fun x hx => by dsimp only; rw [ite_eq_left hx]

omit [Fintype B] in
theorem cn_mem {s : Finset (B →₀ ℝ)} {x : B →₀ ℝ} (hx : x ∈ s) : x ∈ cn s := by
  classical
  refine ⟨fun z => if z = x then 1 else 0, fun z _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [Finset.sum_ite_eq', hx]

/-- A cone on a part of the spanning vectors of a simplicial face of the fan is a face of the fan. -/
theorem part_fan (q : B →₀ ℝ) {s : Finset (B →₀ ℝ)} (hC : R5.IsFanFace cs q (cn s)) (hs : LinearIndependent ℝ (fun x : s => (x : B →₀ ℝ)))
    {T : Finset (B →₀ ℝ)} (hT : T ⊆ s) : R5.IsFanFace cs q (cn T) := by
  classical
  set x : B →₀ ℝ := ∑ z ∈ T, z with hx
  have hxC : x ∈ cn s := cn_mono hT ⟨fun _ => 1, fun _ _ => zero_le_one, by rw [hx]; exact Finset.sum_congr rfl fun z _ => (one_smul _ _).symm⟩
  have hxV := HXR5.fanFace_sub_VQ cs q hC hxC
  have hC' := hC
  obtain ⟨σ, -, hCσ⟩ := hC
  have hfs : ∀ (γ : B →₀ ℝ) (S : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ), E1.formP M γ (∑ z ∈ S, t z • z) = ∑ z ∈ S, t z * E1.formP M γ z := by
    intro γ S t
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, fz]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HXR5.fP_add, HXR5.fP_smul, ih]
  have hfx : ∀ γ, E1.formP M γ x = ∑ z ∈ T, E1.formP M γ z := fun γ => by
    have := hfs γ T fun _ => 1
    simpa only [one_smul, one_mul, ← hx] using this
  have hsg : ∀ γ ∈ R0.PhiQ cs q, (∀ z ∈ cn s, 0 ≤ E1.formP M γ z) ∨ ∀ z ∈ cn s, E1.formP M γ z ≤ 0 := by
    intro γ hγ
    have h : ∀ z ∈ cn s, _ := fun z hz => (show z ∈ R5.FanFaceOf cs q σ from hCσ ▸ hz).2 γ hγ
    rcases hσ : σ γ with _ | _ | _
    · exact Or.inl fun z hz => ((h z hz).1 hσ).ge
    · exact Or.inr fun z hz => (h z hz).2.2 hσ
    · exact Or.inl fun z hz => (h z hz).2.1 hσ
  refine ⟨fun γ => SignType.sign (E1.formP M γ x), ⟨x, hxV, fun _ _ => rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hyC := cn_mono hT hy
    have hyV := HXR5.fanFace_sub_VQ cs q hC' hyC
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨hyV, fun γ hγ => ?_⟩
    have hz : ∀ z ∈ T, z ∈ cn s := fun z hz => cn_mem (hT hz)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h0 := sign_eq_zero_iff.1 h
      rw [hfx] at h0
      rw [hfs]
      refine Finset.sum_eq_zero fun z hzT => ?_
      have : E1.formP M γ z = 0 := by
        rcases hsg γ hγ with h1 | h1
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun z hz' => h1 z (hz z hz')).1 h0 z hzT
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun z hz' => h1 z (hz z hz')).1 h0 z hzT
      rw [this, mul_zero]
    · rcases hsg γ hγ with h1 | h1
      · exact h1 _ hyC
      · exact absurd (sign_eq_one_iff.1 h) (not_lt.2 (h1 x hxC))
    · rcases hsg γ hγ with h1 | h1
      · exact absurd (sign_eq_neg_one_iff.1 h) (not_lt.2 (h1 x hxC))
      · exact h1 _ hyC
  · rintro y ⟨hyV, hy⟩
    have hxσ : x ∈ R5.FanFaceOf cs q σ := hCσ ▸ hxC
    have hfin : (R0.PhiQ cs q).Finite := (HXG4cAux.roots_fin cs).subset fun γ h => h.1
    obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ x ≠ 0 → ε * |E1.formP M γ y| ≤ |E1.formP M γ x| := by
      have : ∀ T : Finset (B →₀ ℝ), ∃ ε : ℝ, 0 < ε ∧ ∀ γ ∈ T, E1.formP M γ x ≠ 0 → ε * |E1.formP M γ y| ≤ |E1.formP M γ x| := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact ⟨1, one_pos, by simp⟩
        | insert a T _ ih =>
          obtain ⟨ε, hε, h⟩ := ih
          by_cases ha : E1.formP M a x = 0
          · refine ⟨ε, hε, fun γ hγ h0 => ?_⟩
            rcases Finset.mem_insert.1 hγ with rfl | hγ
            · exact absurd ha h0
            · exact h γ hγ h0
          · have hp : 0 < |E1.formP M a x| := abs_pos.2 ha
            have hq : 0 < |E1.formP M a y| + 1 := by positivity
            refine ⟨min ε (|E1.formP M a x| / (|E1.formP M a y| + 1)), lt_min hε (div_pos hp hq), fun γ hγ h0 => ?_⟩
            rcases Finset.mem_insert.1 hγ with rfl | hγ
            · calc _ ≤ |E1.formP M γ x| / (|E1.formP M γ y| + 1) * |E1.formP M γ y| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
                _ ≤ |E1.formP M γ x| / (|E1.formP M γ y| + 1) * (|E1.formP M γ y| + 1) := by
                  apply mul_le_mul_of_nonneg_left _ (div_pos hp hq).le; linarith
                _ = _ := div_mul_cancel₀ _ hq.ne'
            · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (h γ hγ h0)
      obtain ⟨ε, h1, h2⟩ := this hfin.toFinset
      exact ⟨ε, h1, fun γ hγ => h2 γ (hfin.mem_toFinset.2 hγ)⟩
    have hmem : x + (-ε) • y ∈ cn s := by
      rw [hCσ]
      refine ⟨Submodule.add_mem _ hxV (Submodule.smul_mem _ _ hyV), fun γ hγ => ?_⟩
      have h1 := hxσ.2 γ hγ
      have e1 : E1.formP M γ (x + (-ε) • y) = E1.formP M γ x + (-ε) * E1.formP M γ y := by rw [HXR5.fP_add, HXR5.fP_smul]
      by_cases h0 : E1.formP M γ x = 0
      · have h2 := (hy γ hγ).1 (by simp [h0])
        rw [e1, h0, h2]; simp
      · have h3 := hεP γ hγ h0
        have h4 : |(-ε) * E1.formP M γ y| ≤ |E1.formP M γ x| := by rw [abs_mul, abs_neg, abs_of_pos hε]; exact h3
        rw [e1]
        refine ⟨fun h => absurd (h1.1 h) h0, fun h => ?_, fun h => ?_⟩
        · have h5 := h1.2.1 h
          rw [abs_of_nonneg h5] at h4
          have := neg_abs_le ((-ε) * E1.formP M γ y); linarith
        · have h5 := h1.2.2 h
          rw [abs_of_nonpos h5] at h4
          have := le_abs_self ((-ε) * E1.formP M γ y); linarith
    have hyC : y ∈ cn s := by
      rw [hCσ]
      refine ⟨hyV, fun γ hγ => ?_⟩
      have h1 := hxσ.2 γ hγ
      have h2 := hy γ hγ
      refine ⟨fun h => h2.1 (sign_eq_zero_iff.2 (h1.1 h)), fun h => ?_, fun h => ?_⟩
      · rcases (h1.2.1 h).lt_or_eq with h3 | h3
        · exact h2.2.1 (sign_eq_one_iff.2 h3)
        · exact (h2.1 (sign_eq_zero_iff.2 h3.symm)).ge
      · rcases (h1.2.2 h).lt_or_eq with h3 | h3
        · exact h2.2.2 (sign_eq_neg_one_iff.2 h3)
        · exact (h2.1 (sign_eq_zero_iff.2 h3)).le
    obtain ⟨b, hb, hb'⟩ := hmem
    obtain ⟨c, hc, hc'⟩ := hyC
    have hxs : x = ∑ z ∈ s, (if z ∈ T then (1 : ℝ) else 0) • z := by
      rw [hx, ← Finset.sum_subset hT fun z _ hz => by rw [ite_eq_right hz, zero_smul]]
      exact Finset.sum_congr rfl fun z hz => by rw [ite_eq_left hz, one_smul]
    have hsum : ∑ z ∈ s, (b z + ε * c z - if z ∈ T then 1 else 0) • z = 0 := by
      simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hb', ← hxs, mul_smul, ← Finset.smul_sum, ← hc']
      module
    have hli := (linearIndepOn_finset_iff (R := ℝ) (s := s) (v := fun z : B →₀ ℝ => z)).1 hs _ hsum
    refine ⟨c, fun z hz => hc z (hT hz), ?_⟩
    rw [hc', Finset.sum_subset hT fun z hz hzT => ?_]
    have h1 := hli z hz
    rw [ite_eq_right hzT] at h1
    have h2 := hb z hz
    have h3 := mul_nonneg hε.le (hc z hz)
    have h4 : ε * c z = 0 := by linarith
    rw [(mul_eq_zero.1 h4).resolve_left hε.ne', zero_smul]

omit [Fintype B] in
theorem ray_cn (x : B →₀ ℝ) : cn {x} = {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • x} := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t x, ht x (Finset.mem_singleton_self x), Finset.sum_singleton _ _⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨fun _ => t, fun _ _ => ht, (Finset.sum_singleton _ _).symm⟩

omit [Fintype B] in
theorem ray_rk {x : B →₀ ℝ} (hx0 : x ≠ 0) : Module.finrank ℝ (Submodule.span ℝ (cn {x})) = 1 := by
  have hspan : Submodule.span ℝ (cn {x}) = Submodule.span ℝ {x} := by
    rw [ray_cn]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨t, _, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · rintro _ rfl; exact ⟨1, zero_le_one, (one_smul _ _).symm⟩
  rw [hspan]; exact finrank_span_singleton hx0
end

/-- For a chamber `D` of `L`, the cone `C(D)` on the chart rays of `D` is a chart cone in `D`, and it is the largest one. -/
def UNIT_CDMAX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 1 < Fintype.card B →
    ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q → ∀ u : W, R0B.IsElliptic cs q u → ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D →
      let CD : Set (B →₀ ℝ) := {y | ∃ (s : Finset (B →₀ ℝ)) (k : (B →₀ ℝ) → ℝ), (↑s ⊆ ⋃₀ D3.chartRays χ e q u D) ∧ (∀ v ∈ s, 0 ≤ k v) ∧ y = ∑ v ∈ s, k v • v}
      R6.IsChartCone χ e q u CD ∧ CD ⊆ D ∧ ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C → C ⊆ D → C ⊆ CD

theorem unitProof_CDMAX : UNIT_CDMAX := by
  classical
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu D hD CD
  obtain ⟨-, -, hR3, hR4⟩ := R5.unitProof_R5 B W M cs hirr hcard χ e q hq u hu
  obtain ⟨hDf, hDL⟩ : R5.IsFanFace cs q D ∧ D ⊆ R0B.Lfix cs u := by
    have : D ∈ {C | R5.IsLFace cs q u C} := hD.1
    rw [← hR3] at this; exact this
  obtain ⟨s, hs, hDs⟩ := hR4 D hDf hDL
  have hDs' : D = cn s := hDs
  have hchart := ((unitProof_CHART B W M cs hirr hcard χ e q hq).2.2 u hu).1
  -- a cone on spanning vectors of a chart cone or of `D` lies in `C(D)` if its rays are chart rays
  have hbig : ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C → C ⊆ D → C ⊆ CD := by
    intro C hC hCD
    obtain ⟨s', hs', hCs⟩ := hR4 C hC.1 hC.2.1
    have hCs' : C = cn s' := hCs
    have hray : ∀ x ∈ s', cn {x} ∈ D3.chartRays χ e q u D := fun x hx => by
      have hsub : cn {x} ⊆ C := hCs' ▸ cn_mono (Finset.singleton_subset_iff.2 hx)
      have hfan := part_fan (cs := cs) q (hCs' ▸ hC.1) hs' (Finset.singleton_subset_iff.2 hx)
      have hrk := ray_rk (hs'.ne_zero ⟨x, hx⟩ : x ≠ 0)
      exact ⟨hsub.trans hCD, (hchart C hC.1 hC.2.1).1 hC _ hsub hfan hrk, hrk⟩
    rw [hCs']
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨s', t, fun x hx => ⟨_, hray x hx, cn_mem (Finset.mem_singleton_self x)⟩, ht, rfl⟩
  -- `D` is closed under combinations
  have hadd : ∀ (S : Finset (B →₀ ℝ)) (k : (B →₀ ℝ) → ℝ) (T : Finset (B →₀ ℝ)), (∀ v ∈ S, v ∈ cn T) → (∀ v ∈ S, 0 ≤ k v) → ∑ v ∈ S, k v • v ∈ cn T := by
    intro S k T hS hk
    choose! t ht ht' using hS
    refine ⟨fun x => ∑ v ∈ S, k v * t v x, fun x hx => Finset.sum_nonneg fun v hv => mul_nonneg (hk v hv) (ht v hv x hx), ?_⟩
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h := congrArg (fun z => k v • z) (ht' v hv)
    rw [h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  have hsubD : CD ⊆ D := by
    rintro _ ⟨S, k, hS, hk, rfl⟩
    rw [hDs']
    refine hadd S k s (fun v hv => ?_) hk
    obtain ⟨R, hR, hvR⟩ := hS hv
    exact hDs' ▸ hR.1 hvR
  -- the spanning vectors of `D` on chart rays
  let T := s.filter fun x => R6.IsChartCone χ e q u (cn {x})
  have hT : T ⊆ s := Finset.filter_subset _ _
  have hTfan := part_fan (cs := cs) q (hDs' ▸ hDf) hs hT
  -- a ray in `D` that is a face of the fan is the ray of a spanning vector
  have hone : ∀ R : Set (B →₀ ℝ), R ⊆ D → R5.IsFanFace cs q R → Module.finrank ℝ (Submodule.span ℝ R) = 1 → R ⊆ R0B.Lfix cs u → ∃ x ∈ s, R = cn {x} := by
    intro R hRD hRf hRk hRL
    obtain ⟨s', hs', hRs⟩ := hR4 R hRf hRL
    have hRs' : R = cn s' := hRs
    have hcard1 : s'.card = 1 := by
      have h1 : Submodule.span ℝ R = Submodule.span ℝ (s' : Set (B →₀ ℝ)) := by
        rw [hRs']
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono fun x hx => cn_mem hx)
        rintro _ ⟨t, -, rfl⟩
        exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx)
      rw [h1] at hRk
      rw [← hRk]; exact (finrank_span_finset_eq_card (R := ℝ) (s := s') hs').symm
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hcard1
    have hr0 : r ≠ 0 := hs'.ne_zero ⟨r, Finset.mem_singleton_self r⟩
    have hrD : r ∈ cn s := hDs' ▸ hRD (hRs' ▸ cn_mem (Finset.mem_singleton_self r))
    obtain ⟨t, ht, hrt⟩ := hrD
    obtain ⟨x, hx, htx⟩ : ∃ x ∈ s, t x ≠ 0 := by
      by_contra h
      push Not at h
      exact hr0 (by rw [hrt]; exact Finset.sum_eq_zero fun x hx => by rw [h x hx, zero_smul])
    have htx' : 0 < t x := lt_of_le_of_ne (ht x hx) htx.symm
    -- `x` lies on the ray `R`
    have hxR : x ∈ R := by
      obtain ⟨σ, -, hσ⟩ := hRf
      obtain ⟨σD, -, hσD⟩ := hDf
      have hrR : r ∈ R5.FanFaceOf cs q σ := hσ ▸ hRs' ▸ cn_mem (Finset.mem_singleton_self r)
      have hxD : ∀ z ∈ s, z ∈ R5.FanFaceOf cs q σD := fun z hz => hσD ▸ hDs' ▸ cn_mem hz
      rw [hσ]
      have hform : ∀ γ, E1.formP M γ r = ∑ z ∈ s, t z * E1.formP M γ z := by
        intro γ
        rw [hrt]
        have : ∀ S : Finset (B →₀ ℝ), E1.formP M γ (∑ z ∈ S, t z • z) = ∑ z ∈ S, t z * E1.formP M γ z := by
          intro S
          induction S using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Finset.sum_empty, fz]
          | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HXR5.fP_add, HXR5.fP_smul, ih]
        exact this s
      refine ⟨(hxD x hx).1, fun γ hγ => ?_⟩
      have h1 := hrR.2 γ hγ
      have hs3 : (∀ z ∈ s, 0 ≤ E1.formP M γ z) ∨ ∀ z ∈ s, E1.formP M γ z ≤ 0 := by
        rcases hh : σD γ with _ | _ | _
        · exact Or.inl fun z hz => (((hxD z hz).2 γ hγ).1 hh).ge
        · exact Or.inr fun z hz => ((hxD z hz).2 γ hγ).2.2 hh
        · exact Or.inl fun z hz => ((hxD z hz).2 γ hγ).2.1 hh
      have hle : ∀ (_ : ∀ z ∈ s, 0 ≤ E1.formP M γ z), t x * E1.formP M γ x ≤ E1.formP M γ r := fun h => by
        rw [hform]; exact Finset.single_le_sum (f := fun z => t z * E1.formP M γ z) (fun z hz => mul_nonneg (ht z hz) (h z hz)) hx
      have hge : ∀ (_ : ∀ z ∈ s, E1.formP M γ z ≤ 0), E1.formP M γ r ≤ t x * E1.formP M γ x := fun h => by
        rw [hform]
        have := Finset.single_le_sum (f := fun z => -(t z * E1.formP M γ z)) (fun z hz => by have := mul_nonpos_of_nonneg_of_nonpos (ht z hz) (h z hz); linarith) hx
        rw [Finset.sum_neg_distrib] at this; linarith
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h2 := h1.1 h
        rcases hs3 with h3 | h3
        · have := hle h3; have := h3 x hx; nlinarith
        · have := hge h3; have := h3 x hx; nlinarith
      · have h2 := h1.2.1 h
        rcases hs3 with h3 | h3
        · exact h3 x hx
        · have := hge h3; have := h3 x hx; nlinarith
      · have h2 := h1.2.2 h
        rcases hs3 with h3 | h3
        · have := hle h3; have := h3 x hx; nlinarith
        · exact h3 x hx
    have hx0 : x ≠ 0 := hs.ne_zero ⟨x, hx⟩
    rw [hRs', ray_cn] at hxR
    obtain ⟨c, hc, hxc⟩ := hxR
    have hc0 : 0 < c := lt_of_le_of_ne hc fun h => hx0 (by rw [hxc, ← h, zero_smul])
    refine ⟨x, hx, ?_⟩
    rw [hRs', ray_cn, ray_cn]
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a / c, by positivity, by rw [hxc, smul_smul, div_mul_cancel₀ _ hc0.ne']⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a * c, by positivity, by rw [hxc, smul_smul]⟩
  have hCT : cn T = CD := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨T, t, fun x hx => ?_, ht, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨cn {x}, ⟨hDs' ▸ cn_mono (Finset.singleton_subset_iff.2 h1), h2, ray_rk (hs.ne_zero ⟨x, h1⟩)⟩, cn_mem (Finset.mem_singleton_self x)⟩
    · rintro _ ⟨S, k, hS, hk, rfl⟩
      refine hadd S k T (fun v hv => ?_) hk
      obtain ⟨R, hR, hvR⟩ := hS hv
      obtain ⟨x, hx, rfl⟩ := hone R hR.1 hR.2.1.1 hR.2.2 hR.2.1.2.1
      exact cn_mono (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hx, hR.2.1⟩)) hvR
  refine ⟨?_, hsubD, hbig⟩
  rw [← hCT]
  have hTL : cn T ⊆ R0B.Lfix cs u := (hCT ▸ hsubD).trans hDL
  refine (hchart _ hTfan hTL).2 fun R hR hRf hRk => ?_
  have hRL := hR.trans hTL
  obtain ⟨x, hx, rfl⟩ := hone R (hR.trans (hCT ▸ hsubD)) hRf hRk hRL
  -- `x` is one of the vectors of `T`
  have hxT : x ∈ cn T := hR (cn_mem (Finset.mem_singleton_self x))
  obtain ⟨t, ht, hxt⟩ := hxT
  have hmem : x ∈ T := by
    by_contra hxT
    have hsum : ∑ z ∈ s, ((if z ∈ T then t z else 0) - if z = x then 1 else 0) • z = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', hx, ite_true]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT, ← hxt, sub_self]
    have := (linearIndepOn_finset_iff (R := ℝ) (s := s) (v := fun z : B →₀ ℝ => z)).1 hs _ hsum x hx
    rw [ite_eq_right hxT, ite_eq_left rfl] at this
    norm_num at this
  exact (Finset.mem_filter.1 hmem).2

end REM3

namespace REM3

section Chi
open F1 F16 F18 HXRF
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The reduced Euler characteristic of a complex with the face numbers `f` (the empty face first). -/
def eul : List ℤ → ℤ
  | [] => 0
  | a :: l => -a - eul l

/-- The columns of the reduced Euler characteristic: `χ̃ = (-1)^(r_J(w) - 1) N_F(w)` in general, and the numbers of the tables from the face numbers. -/
def UNIT_CHI : Prop :=
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G), ((∑ A ∈ Kfw Q.cs Q.chi F w, -((-1 : ℤ) ^ A.card) : ℤ) : ℚ) = (-1 : ℚ) ^ (SG2.rJ Q F w - 1) * SG2.NF Q F w) ∧
  ((eul [1, 8, 12] = -5 ∧ eul [1, 12, 16] = -5 ∧ eul [1, 8, 10] = -3 ∧ eul [1, 2] = 1 ∧ eul [1] = -1 ∧ eul [1, 6] = 5 ∧ eul [1, 4] = 3) ∧
   (eul [1, 14, 24] = -11 ∧ eul [1, 6, 8] = -3 ∧ eul [1, 10, 12] = -3 ∧ eul [1, 12] = 11) ∧
   (eul [1, 24, 96, 96] = 23 ∧ eul [1, 24, 80, 64] = 7 ∧ eul [1, 24, 72, 56] = 7 ∧ eul [1, 6, 6] = -1 ∧ eul [1, 4, 4] = -1 ∧ eul [1, 24] = 23 ∧ eul [1, 8] = 7))

theorem unitProof_CHI : UNIT_CHI := by
  refine ⟨fun Q F w => ?_, by decide⟩
  have h1 : ∀ k : ℤ, LTJ.sg k = (-1 : ℚ) ^ k := fun k => by
    unfold LTJ.sg
    rcases Int.even_or_odd k with h | h
    · rw [h.neg_one_zpow, h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow, h.neg_one_zpow]; norm_num
  have h2 : SG2.NF Q F w = LTJ.sg (SG2.rJ Q F w - 1) * ((∑ A ∈ Kfw Q.cs Q.chi F w, -((-1 : ℤ) ^ A.card) : ℤ) : ℚ) := rfl
  rw [h2, h1, ← mul_assoc, ← mul_zpow]; norm_num

end Chi

end REM3

namespace REM3

section Mov
open F1 F16

/-- a product of the reflections of `k` positive roots has reflection length `k` exactly when the roots are linearly independent; and then the moved space, the orthogonal space of the fixed space, is the span of the roots. The reflections `s_β` with `s_β ≤_T x`, `x ∈ NC`, are those of the roots in `Mov(x)`. -/
def UNIT_MOVSP : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    let Mov : W → Set (B →₀ ℝ) := fun x => {v | ∀ u ∈ PRINTBR.fixSp cs x, CoxeterMatrix.geometricForm M v u = 0}
    (∀ (k : ℕ) (t : Fin k → W) (β : Fin k → B →₀ ℝ), (∀ j, β j ∈ positiveRoots cs ∧ IsRootReflection cs (β j) (t j)) →
      (PRINTBR.reflLen cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β) ∧
      (LinearIndependent ℝ β → Mov (List.ofFn t).prod = (Submodule.span ℝ (Set.range β) : Set (B →₀ ℝ)))) ∧
    (IsIrreducible M → ∀ χ : Bicolouring cs, ∀ x ∈ PRINTBR.NC cs χ, ∀ β ∈ positiveRoots cs, ∀ t : W, IsRootReflection cs β t →
      (PRINTBR.absOrd cs t x ↔ β ∈ Mov x))

theorem unitProof_MOVSP : UNIT_MOVSP := by
  classical
  intro B W _ M _ _ cs Mov
  let G := CoxeterMatrix.geometricForm M
  have hsymm : ∀ u v, G u v = G v u := fun u v => F9.Glue.geometricForm_comm (M := M) u v
  have hG : G.Nondegenerate := F73.RootApi.geometricForm_nondegenerate cs
  have hrefl : G.IsRefl := fun u v h => by rw [hsymm]; exact h
  have h0 : ∀ (k : ℕ) (t : Fin k → W) (β : Fin k → B →₀ ℝ), (∀ j, β j ∈ positiveRoots cs ∧ IsRootReflection cs (β j) (t j)) →
      (PRINTBR.reflLen cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β) ∧
      (LinearIndependent ℝ β → Mov (List.ofFn t).prod = (Submodule.span ℝ (Set.range β) : Set (B →₀ ℝ))) := by
    intro k t β hβ
    have h1 : PRINTBR.reflLen cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β :=
      F9.carter_reduced_iff_linearIndependent cs t β hβ
    refine ⟨h1, fun hli => ?_⟩
    have hall : List.Forall₂ (IsRootReflection cs) (List.ofFn β) (List.ofFn t) := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h2 h3 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact (hβ _).2
    have hF : ∀ v, v ∈ PRINTBR.fixSp cs (List.ofFn t).prod ↔ ∀ j, G (β j) v = 0 := fun v => by
      rw [S9NC.fix_eq cs hall (by rw [h1.2 hli, List.length_ofFn])]
      constructor
      · exact fun h j => h _ (List.mem_ofFn.2 ⟨j, rfl⟩)
      · intro h γ hγ
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hγ
        exact h j
    have e1 : G.orthogonal (Submodule.span ℝ (Set.range β)) = PRINTBR.fixSp cs (List.ofFn t).prod := by
      ext v
      rw [hF, LinearMap.BilinForm.mem_orthogonal_iff]
      constructor
      · exact fun h j => h _ (Submodule.subset_span ⟨j, rfl⟩)
      · intro h u hu
        change G u v = 0
        induction hu using Submodule.span_induction with
        | mem u hu => obtain ⟨j, rfl⟩ := hu; exact h j
        | zero => rw [map_zero]; rfl
        | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
        | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    have e2 := LinearMap.BilinForm.orthogonal_orthogonal hG hrefl (Submodule.span ℝ (Set.range β))
    rw [e1] at e2
    rw [← e2]
    ext v
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h u hu => (hsymm u v).trans (h u hu), fun h u hu => (hsymm v u).trans (h u hu)⟩
  refine ⟨h0, fun hirr χ x hx β hβ t ht => ?_⟩
  have h2 := h0 1 (fun _ => t) (fun _ => β) fun _ => ⟨hβ, ht⟩
  have hne : β ≠ 0 := by
    rintro rfl
    obtain ⟨w, i, h, -⟩ := ht
    have h3 := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
    rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h3
    have h4 := DFunLike.congr_fun h3 i
    simp [simpleRoot] at h4
  have h3 := h2.2 (LinearIndependent.of_subsingleton (0 : Fin 1) hne)
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Set.range_const] at h3
  have htn : t ∈ PRINTBR.NC cs χ := by
    have hg : ({β} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
      refine (S9NC.mem_gC χ _).2 ⟨Finset.singleton_subset_iff.2 ((F16.mem_aPos cs β).2 (Or.inl hβ)), fun b hb c hc hbc => ?_⟩
      exact absurd ((Finset.mem_singleton.1 hb).trans (Finset.mem_singleton.1 hc).symm) hbc
    obtain ⟨y, hy, -, -, ⟨l, ts, hnd, hl, hall, rfl⟩, -⟩ := (unitProof_NCN B W M cs hirr χ).2.1 _ hg fun b hb => by rw [Finset.mem_singleton.1 hb]; exact hβ
    have hl' : l = [β] := by
      have h4 : l.Perm [β] := (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton β)).2 fun b => by rw [hl, Finset.mem_singleton, List.mem_singleton]
      exact List.perm_singleton.1 h4
    subst hl'
    obtain ⟨t', rfl, ht'⟩ : ∃ t', ts = [t'] ∧ IsRootReflection cs β t' := by
      cases hall with
      | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩
    have : t = t' := by
      refine F9.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
      exact (S9NC.refl_apply cs ht v).trans (S9NC.refl_apply cs ht' v).symm
    rw [this]; simpa using hy
  rw [(unitProof_NCN B W M cs hirr χ).1 t htn x hx]
  constructor
  · intro h
    refine h ?_
    change β ∈ Mov t
    rw [h3]; exact Submodule.mem_span_singleton_self β
  · intro h v hv
    change v ∈ Mov t at hv
    rw [h3] at hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    intro u hu
    rw [map_smul, LinearMap.smul_apply, h u hu, smul_zero]

end Mov

end REM3

namespace REM3

/-- one clause for each group of claims (the places are in the header and beside each clause). -/
def UNIT_REM3 : Prop :=
  UNIT_RHO ∧
  UNIT_THETA ∧
  UNIT_CORR ∧
  UNIT_TRACE ∧
  UNIT_DIHED ∧
  UNIT_CELLS ∧
  UNIT_WALLU ∧
  UNIT_TOPS ∧
  UNIT_WALLS ∧
  UNIT_MID ∧
  UNIT_SLICE ∧
  UNIT_ENOTSYM ∧
  UNIT_KEEP ∧
  UNIT_W1 ∧
  UNIT_CHART ∧
  UNIT_STAR ∧
  UNIT_TAUA ∧
  UNIT_LABORD ∧
  UNIT_FIXTH ∧
  UNIT_REGION ∧
  UNIT_RANK3 ∧
  UNIT_RANK1 ∧
  UNIT_NORM ∧
  UNIT_ROT ∧
  UNIT_LATT ∧
  UNIT_COUNT ∧
  UNIT_NEGFIX ∧
  UNIT_BRIDGE ∧
  UNIT_GEN ∧
  UNIT_HADD ∧
  UNIT_BS ∧
  UNIT_COLOUR ∧
  UNIT_SUPP ∧
  UNIT_DNCOL ∧
  UNIT_D2K ∧
  UNIT_DEX ∧
  UNIT_E6 ∧
  UNIT_E6N ∧
  UNIT_D4SQ ∧
  UNIT_JI ∧
  UNIT_S7 ∧
  UNIT_A2 ∧
  UNIT_A2N ∧
  UNIT_A2R ∧
  UNIT_B2 ∧
  UNIT_B2N ∧
  UNIT_A3D ∧
  UNIT_A3F ∧
  UNIT_B3D ∧
  UNIT_B3F ∧
  UNIT_AB3N ∧
  UNIT_TAB3 ∧
  UNIT_TABD4 ∧
  UNIT_D4F ∧
  UNIT_WORDS ∧
  UNIT_SEPN ∧
  UNIT_RAYS ∧
  UNIT_INITIAL ∧
  UNIT_KEPT ∧
  UNIT_HNUM ∧
  UNIT_ROTEMPTY ∧
  UNIT_A3H ∧
  UNIT_LABPERM ∧
  UNIT_SHELLZ ∧
  UNIT_TWOWALL ∧
  UNIT_MOVSP ∧
  UNIT_NCN ∧
  UNIT_IDEALC ∧
  UNIT_ATOMTH ∧
  UNIT_ROTSW ∧
  UNIT_CHI ∧
  UNIT_CDMAX

theorem unitProof_REM3 : UNIT_REM3 :=
  ⟨unitProof_RHO, unitProof_THETA, unitProof_CORR, unitProof_TRACE, unitProof_DIHED, unitProof_CELLS, unitProof_WALLU, unitProof_TOPS, unitProof_WALLS, unitProof_MID, unitProof_SLICE, unitProof_ENOTSYM, unitProof_KEEP, unitProof_W1, unitProof_CHART, unitProof_STAR, unitProof_TAUA, unitProof_LABORD, unitProof_FIXTH, unitProof_REGION, unitProof_RANK3, unitProof_RANK1, unitProof_NORM, unitProof_ROT, unitProof_LATT, unitProof_COUNT, unitProof_NEGFIX, unitProof_BRIDGE, unitProof_GEN, unitProof_HADD, unitProof_BS, unitProof_COLOUR, unitProof_SUPP, unitProof_DNCOL, unitProof_D2K, unitProof_DEX, unitProof_E6, unitProof_E6N, unitProof_D4SQ, unitProof_JI, unitProof_S7, unitProof_A2, unitProof_A2N, unitProof_A2R, unitProof_B2, unitProof_B2N, unitProof_A3D, unitProof_A3F, unitProof_B3D, unitProof_B3F, unitProof_AB3N, unitProof_TAB3, unitProof_TABD4, unitProof_D4F, unitProof_WORDS, unitProof_SEPN, unitProof_RAYS, unitProof_INITIAL, unitProof_KEPT, unitProof_HNUM, unitProof_ROTEMPTY, unitProof_A3H, unitProof_LABPERM, unitProof_SHELLZ, unitProof_TWOWALL, unitProof_MOVSP, unitProof_NCN, unitProof_IDEALC, unitProof_ATOMTH, unitProof_ROTSW, unitProof_CHI, unitProof_CDMAX⟩

end REM3

