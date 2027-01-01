/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.Base
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace HalfApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-! ### The alternating products of an odd number of factors -/

/-- Two more factors of the alternating product `x y x ⋯` (definitional). -/
theorem altProd_add_two {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    F16.altProd x y (k + 2) = x * (y * F16.altProd x y k) := rfl

/-- `x y x ⋯ x` with `2 e + 1` factors is `(x y)^e x`. -/
theorem altProd_odd_right {G : Type*} [Monoid G] (x y : G) (e : ℕ) :
    F16.altProd x y (2 * e + 1) = (x * y) ^ e * x := by
  induction e with
  | zero => simp [F16.altProd]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, altProd_add_two, ih, pow_succ']
    simp only [mul_assoc]

/-- `x y x ⋯ x` with `2 e + 1` factors is `x (y x)^e`. -/
theorem altProd_odd_left {G : Type*} [Monoid G] (x y : G) (e : ℕ) :
    F16.altProd x y (2 * e + 1) = x * (y * x) ^ e := by
  induction e with
  | zero => simp [F16.altProd]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, altProd_add_two, ih, pow_succ']
    simp only [mul_assoc]

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `w₀ = (c_b c_w)^e c_b = c_w (c_b c_w)^e`. -/
theorem longest_odd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {e : ℕ} (he : χ.order = 2 * e + 1) :
    F16.longest cs Set.univ = (χ.prod true * χ.prod false) ^ e * χ.prod true ∧
      F16.longest cs Set.univ = χ.prod false * (χ.prod true * χ.prod false) ^ e := by
  have hAW : χ.AWWord :=
    (F16.Glue.awWord_iff_F9 χ).2 (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ))
  obtain ⟨h1, h2⟩ := hAW
  rw [he, altProd_odd_right] at h1
  rw [he, altProd_odd_left] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- `h = 2 e + 1` odd, `a` on a level `Π^(i)` with `i ≤ h`: `S R^(e+2) a = -σ(w₀) a`.  The level count `q = 1`:
`R^(e+2) a = -σ(c^(e+1)) a` lies on the level `Π^(i+1)`, which is not `Π^(0)`, so `S = σ(c_b)` there, and
`c_b c^(e+1) = c_w c^e = w₀`. -/
theorem odd_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : F47.LevelsL1 χ) {e : ℕ} (he : χ.order = 2 * e + 1) {i : ℕ}
    (hi : i ≤ χ.order) {a : B →₀ ℝ} (hai : a ∈ lev χ i) :
    Sphi χ ((Rphi χ)^[e + 2] a) =
      -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) := by
  have hbb : χ.prod true * χ.prod true = 1 := F20.Glue.prod_mul_self cs (F20.Glue.ofF16 χ) true
  have hi1 : i ≤ χ.order + 1 := by omega
  have hinv := (F47.HalfApi.iterate_eq cs χ hL hi1 hai (e + 2)).2
  have hlev := F47.Shared.lev_iterate cs χ hL hi1 hai (e + 2)
  have hq : (i + 2 * (e + 2)) / (χ.order + 2) = 1 := by
    rw [show i + 2 * (e + 2) = (i + 1) + (χ.order + 2) by omega,
      Nat.add_div_right _ (by omega : 0 < χ.order + 2),
      Nat.div_eq_of_lt (by omega : i + 1 < χ.order + 2)]
  have hmod : (i + 2 * (e + 2)) % (χ.order + 2) = i + 1 := by
    rw [show i + 2 * (e + 2) = (i + 1) + (χ.order + 2) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hq, pow_one, neg_one_smul, show e + 2 - 1 = e + 1 by omega] at hinv
  rw [hmod] at hlev
  have hnot : (Rphi χ)^[e + 2] a ∉ lev χ 0 := fun h0 => by
    have := F47.Shared.lev_unique cs χ hL (by omega : 0 ≤ χ.order + 1)
      (by omega : i + 1 ≤ χ.order + 1) h0 hlev
    omega
  have hw0 : χ.prod true * (χ.prod true * χ.prod false) ^ (e + 1) = F16.longest cs Set.univ := by
    rw [(longest_odd cs hirr χ he).2, pow_succ', ← mul_assoc, ← mul_assoc, hbb, one_mul]
  rw [F47.Shared.sphi_of_not_mem_lev_zero χ hnot, hinv, map_neg,
    ← F16.Glue.geometricRepresentation_mul_apply, hw0]

/-- `h = 2 e + 1` odd, `j` black: `S R^(e+2) (-α_j) = -σ(w₀) (-α_j)`.  The level count `q = 2`:
`R^(e+2) (-α_j) = σ(c^e) (-α_j)` lies on `Π^(0)`, which `S` fixes, and `w₀ = c^e c_b` with `σ(c_b) (-α_j) = α_j`. -/
theorem odd_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : F47.LevelsL1 χ) {e : ℕ} (he : χ.order = 2 * e + 1) {j : B}
    (hj : χ.colour j = true) :
    Sphi χ ((Rphi χ)^[e + 2] (-simpleRoot j)) =
      -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (-simpleRoot j)) := by
  have hai : -simpleRoot j ∈ lev χ (χ.order + 1) := by
    rw [(F47.Shared.top_levels cs χ hL).2]
    exact ⟨j, hj, rfl⟩
  have hinv := (F47.HalfApi.iterate_eq cs χ hL le_rfl hai (e + 2)).2
  have hlev := F47.Shared.lev_iterate cs χ hL le_rfl hai (e + 2)
  have hdiv : χ.order + 1 + 2 * (e + 2) = (χ.order + 2) * 2 := by omega
  have hq : (χ.order + 1 + 2 * (e + 2)) / (χ.order + 2) = 2 := by
    rw [hdiv]
    exact Nat.mul_div_cancel_left 2 (by omega)
  have hmod : (χ.order + 1 + 2 * (e + 2)) % (χ.order + 2) = 0 := by
    rw [hdiv]
    exact Nat.mul_mod_right _ _
  rw [hq, neg_one_sq, one_smul, show e + 2 - 2 = e by omega] at hinv
  rw [hmod, F47.Shared.lev_zero] at hlev
  obtain ⟨t, ht, hteq⟩ := hlev
  have hc : ∃ i, χ.colour i = false ∧ (Rphi χ)^[e + 2] (-simpleRoot j) = -simpleRoot i := ⟨t, ht, hteq⟩
  have hS : Sphi χ ((Rphi χ)^[e + 2] (-simpleRoot j)) = (Rphi χ)^[e + 2] (-simpleRoot j) := by
    unfold F16.Sphi
    rw [ite_eq_left hc]
  have hcb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (-simpleRoot j) = simpleRoot j :=
    F20.TauApi.TauInt.prod_neg_simpleRoot_self cs (F20.Glue.ofF16 χ) hj
  rw [hS, hinv, (longest_odd cs hirr χ he).1, F16.Glue.geometricRepresentation_mul_apply, hcb, map_neg]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite irreducible `W`
and every bicolouring, `ι = -w₀` equals `R^{(h+2)/2}` on `Φ_{≥-1}` when `h` is even, and `S R^{(h+3)/2}` (`= τ_w R^{(h+1)/2}`)
when `h` is odd. -/
theorem half_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (Even χ.order → ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) ∧
      (Odd χ.order → ∀ a ∈ aPos cs, Sphi χ ((Rphi χ)^[(χ.order + 3) / 2] a) =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) := by
  refine ⟨fun heven => F47.rhalf cs hirr χ (F51.Base.levelsL1_F47 cs hirr χ) heven, fun hodd a ha => ?_⟩
  obtain ⟨e, he⟩ := hodd
  have hL := F51.Base.levelsL1_F47 cs hirr χ
  rw [show (χ.order + 3) / 2 = e + 2 by omega]
  obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha
  by_cases hih : i ≤ χ.order
  · exact odd_low cs hirr χ hL he hih hai
  · have hi' : i = χ.order + 1 := by omega
    subst hi'
    rw [(F47.Shared.top_levels cs χ hL).2] at hai
    obtain ⟨j, hj, rfl⟩ := hai
    exact odd_top cs hirr χ hL he hj

end Exports

end HalfApi

end F51
