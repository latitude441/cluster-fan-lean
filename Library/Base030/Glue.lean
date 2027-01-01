/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Basic
public import Library.Base020.Main
public import Library.Base020.MainOpt
public import Library.Base020.Glue
public import Library.Base020.TauApi
public import Library.Base020.VecApi
public import Library.Base016.MainOpt
public import Library.Base016.Glue
public import Library.Base019.Main
public import Library.Base022.Main
public import Library.Base026.Main
public import Library.Base009.Main
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Real

/-! ## 1. rfl bridges -/

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F20 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F20.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F20 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F20.CoxeterSystem.geometricRepresentation cs := rfl

theorem longest_eq_F20 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F20.longest cs K := rfl

theorem opp_eq_F20 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F20.opp cs K := rfl

theorem simpleRoot_eq_F20 (i : B) : simpleRoot i = F20.simpleRoot i := rfl

theorem roots_eq_F20 (cs : CoxeterSystem M W) : roots cs = F20.roots cs := rfl

theorem positiveRoots_eq_F20 (cs : CoxeterSystem M W) : positiveRoots cs = F20.positiveRoots cs := rfl

theorem isIrreducible_iff_F20 (M : CoxeterMatrix B) : IsIrreducible M ↔ F20.IsIrreducible M := Iff.rfl

/-- field by field. -/
def toF20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF20 {cs : CoxeterSystem M W} (χ : F20.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF22 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F22.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF26 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF20_toF20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF20 (toF20 χ) = χ := rfl

theorem toF20_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF20 χ).colour = χ.colour := rfl

theorem prod_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF20 χ).prod b := rfl

theorem order_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF20 χ).order := rfl

end Bridges

def reflTo : Refl → F20.Refl
  | Refl.S => F20.Refl.S
  | Refl.SR => F20.Refl.SR

theorem reflTo_colour (F : Refl) : (reflTo F).colour = F.colour := by cases F <;> rfl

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

theorem tauC_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    tauC χ = F20.tauC (toF20 χ) := rfl

theorem tauOrbit_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    tauOrbit χ = F20.tauOrbit (toF20 χ) := rfl

theorem Flab_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    Flab χ F = F20.Flab (toF20 χ) (reflTo F) := by
  cases F <;> rfl

theorem Aset_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : Equiv.Perm B) (F : Refl) :
    Aset χ θ F = F20.Aset (toF20 χ) θ (reflTo F) := by
  cases F <;> rfl

theorem qWalk_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    qWalk χ t k = F20.qWalk (toF20 χ) t k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [qWalk, F20.qWalk, ih]; rfl

theorem qMid_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    qMid χ = F20.qMid (toF20 χ) := by
  funext t; exact qWalk_eq_F20 χ t _

theorem kapF_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    kapF χ F = F20.kapF (toF20 χ) (reflTo F) := by
  cases F <;> rfl

theorem ZF_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    ZF χ F = F20.ZF (toF20 χ) (reflTo F) := by
  cases F <;> rfl

theorem midF_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    midF χ F = F20.midF (toF20 χ) (reflTo F) := by
  cases F <;> simp only [midF, F20.midF, qMid_eq_F20] <;> rfl

theorem mF_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    mF χ F = F20.mF (toF20 χ) (reflTo F) := by
  cases F <;> simp only [mF, F20.mF, qMid_eq_F20] <;> rfl

theorem Bset_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : Equiv.Perm B) (F : Refl) :
    Bset χ θ F = F20.Bset (toF20 χ) θ (reflTo F) := by
  cases F <;> simp only [Bset, F20.Bset, qMid_eq_F20] <;> rfl

theorem awList_eq_F20 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e k = F20.awList (toF20 χ) e k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [awList, F20.awList, ih]; rfl

theorem awList_eq_F26 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e k = F26.awList (toF26 χ) e k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [awList, F26.awList, ih]; rfl

theorem xv_eq_F22 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : xv χ = F22.xv (toF22 χ) := rfl

end CPFBridges

section Layers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem hsc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k :=
  F26.hsc cs

/-- both alternating colour-class words of `h` factors are reduced (`W` finite irreducible). -/
theorem hred [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ e, cs.IsReduced (awList χ e χ.order) := by
  intro e
  rw [awList_eq_F26]
  exact F26.hred cs hirr (toF26 χ) e

theorem hred_F20 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ e, cs.IsReduced (F20.awList (toF20 χ) e (toF20 χ).order) := by
  intro e
  rw [← awList_eq_F20]
  exact hred cs hirr χ e

/-- the support of a root is connected. -/
theorem supp_b [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((coxeterGraph M).induce (β.support : Set B)).Connected :=
  F19.supp_b cs

theorem supp_c [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k :=
  F19.supp_c cs

/-- every positive root is `σ(s_{j_1} ⋯ s_{j_m}) α_k` with all letters and `k` in its support. -/
theorem supp_desc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ positiveRoots cs, ∃ (l : List B) (k : B), (∀ j ∈ l, β j ≠ 0) ∧ β k ≠ 0 ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot k) = β :=
  F19.supp_desc cs

/-- `Sphi = τ_b`, `Rphi = τ_b τ_w` on `V`; `Sphi ∘ Rphi = τ_w` on `Φ_{≥-1}`; each `τ_e` an involution on
`Φ_{≥-1}`. -/
theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a :=
  F20.tau_eq cs (toF20 χ)

/-- each `τ_e` maps `Φ_{≥-1}` into itself; `Rphi` is a bijection of `Φ_{≥-1}`. -/
theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
  F20.tau_aPos cs (toF20 χ) (F26.hsc cs)

/-- `Rphi` has a period on `Φ_{≥-1}`. -/
theorem Rphi_periodic [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∃ p, 0 < p ∧ ∀ a ∈ aPos cs, (Rphi χ)^[p] a = a :=
  F20.TauApi.Rphi_periodic cs (toF20 χ) (F26.hsc cs)

/-- on a nonnegative vector `τ_e` is the linear `σ(c_e)`. -/
theorem tauC_of_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (a : B →₀ ℝ) (ha : IsNonneg a) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a :=
  F20.TauApi.tauC_of_nonneg cs (toF20 χ) e a ha

/-- `σ(c_e)` maps a positive root other than the `α_i` of colour `e` to a positive root. -/
theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs :=
  F20.TauApi.prod_mem_positiveRoots cs (toF20 χ) e β hβ hne

/-- compatibility on `Φ_{≥-1}` is symmetric,
`Rphi`- and `τ_e`-invariant; `-α_i ∥ β` iff `β_i = 0` for positive `β`; distinct negative simple roots are compatible;
no root is compatible with itself. -/
theorem ifr22 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
        (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
      (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
      ∀ a, ¬ Compat χ a a := by
  obtain ⟨D, hFZ⟩ := F26.hfz cs (toF26 χ)
  obtain ⟨h1, h2, h3, h4⟩ := F20.ifr22 cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) D hFZ
  exact ⟨fun a ha b hb hab => ⟨(h1 a ha b hb hab).1, (h1 a ha b hb hab).2.1, (h1 a ha b hb hab).2.2.1⟩,
    h2, h3, h4⟩

/-- the `F`-fixed almost positive
roots are exactly `A_F ∪ B_F`. -/
theorem twLabels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (F : Refl) :
    ∀ a ∈ aPos cs, (Flab χ F a = a ↔ a ∈ Aset χ (Equiv.refl B) F ∪ Bset χ (Equiv.refl B) F) := by
  intro a ha
  have hθ : F20.thetaV (Equiv.refl B) a = a :=
    Finsupp.ext fun i => F20.Glue.thetaV_apply (Equiv.refl B) a i
  have h := F20.twLabels cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) (Equiv.refl B)
    (fun _ _ => rfl) (fun _ => rfl) (reflTo F) a ha
  rw [hθ] at h
  rw [Flab_eq_F20, Aset_eq_F20, Bset_eq_F20]
  exact h

theorem bch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (heven : Even χ.order) (F : Refl) :
    Set.InjOn (qMid χ) {t | χ.colour t = kapF χ F} ∧
      (midF χ F).ncard = (Finset.univ.filter fun t => χ.colour t = kapF χ F).card ∧
      midF χ F ⊆ positiveRoots cs ∧
      (∀ t, χ.colour t = kapF χ F → Flab χ F (qMid χ t) = qMid χ (opp cs Set.univ t)) ∧
      (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ s, χ.colour s = kapF χ F →
        xv χ (mF χ F s) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (ZF χ F) (ω s)) ∧
      (∀ a ∈ midF χ F, ∀ b ∈ midF χ F, a ≠ b → Compat χ a b) ∧
      Set.InjOn (mF χ F) {t | χ.colour t = kapF χ F} := by
  rw [qMid_eq_F20, midF_eq_F20, kapF_eq_F20, Flab_eq_F20, mF_eq_F20, ZF_eq_F20]
  exact F20.bch cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) heven (reflTo F)

/-- `x_{c_b v} = -c_w x_v`. -/
theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cb cs (toF20 χ) v

/-- `x_{c_w v} = -c⁻¹ c_w x_v`. -/
theorem xv_cw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cw cs (toF20 χ) v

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

theorem s_part [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ v : B →₀ ℝ,
        xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
          v.filter (fun i => χ.colour i = false)) ∧
      (∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod true) v = v →
        (2 : ℝ) • xv χ v = v.filter (fun i => χ.colour i = false)) ∧
      (∀ v : B →₀ ℝ,
        xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
          CoxeterSystem.geometricRepresentation cs (χ.prod false) (v.filter (fun i => χ.colour i = true))) ∧
      ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod false) v = v →
        (2 : ℝ) • xv χ v =
          CoxeterSystem.geometricRepresentation cs (χ.prod false) (v.filter (fun i => χ.colour i = true)) :=
  F22.s_part cs (toF22 χ)

/-- `q_2(t) = α_t`. -/
theorem qWalk_one [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    qWalk χ t 1 = simpleRoot t := by
  rw [qWalk_eq_F20]
  exact F20.TauApi.qWalk_one cs (toF20 χ) t

/-- every walk value is an almost positive root. -/
theorem qWalk_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ t k, qWalk χ t k ∈ aPos cs := by
  intro t k
  rw [qWalk_eq_F20]
  exact F20.TauApi.qWalk_mem_aPos cs (toF20 χ) (F26.hsc cs) t k

/-- the walk is reversible (the step map sends `q_{k+2}` back to `q_{k+1}`). -/
theorem qWalk_back [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ t k, tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (k + 1)) = qWalk χ t k := by
  intro t k
  rw [qWalk_eq_F20, qWalk_eq_F20]
  exact F20.TauApi.qWalk_back cs (toF20 χ) (F26.hsc cs) t k

theorem qWalk_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) (k : ℕ) (hk : k ≤ χ.order) :
    qWalk χ t (k + 1) = CoxeterSystem.geometricRepresentation cs
      (χ.prod (if k % 2 = 0 then χ.colour t else !χ.colour t)) (qWalk χ t k) := by
  rw [qWalk_eq_F20, qWalk_eq_F20]
  exact F20.VecApi.qWalk_step cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) t k hk

/-- `q_2, …, q_{h+1}` are positive roots and `q_{h+2} = -α_{ι t}`. -/
theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  have h := F20.path_P cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) t
  refine ⟨fun j h1 h2 => ?_, ?_⟩
  · rw [qWalk_eq_F20]; exact h.1 j h1 h2
  · rw [qWalk_eq_F20]; exact h.2

/-- the `⟨τ_b, τ_w⟩`-orbit of `-α_t` is the walk; for `ι t = t`: `h` even,
the orbit is `{q_j : 1 ≤ j ≤ L}`, `q_L` positive and fixed by `τ^{(L)}`. -/
theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  have hq : (fun j => qWalk χ t (j - 1)) = (fun j => F20.qWalk (toF20 χ) t (j - 1)) :=
    funext fun j => qWalk_eq_F20 χ t (j - 1)
  rw [hq, qWalk_eq_F20]
  exact F20.path_O cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) t

/-- every almost positive root lies on a walk; every `R`-orbit meets `-Π`. -/
theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  obtain ⟨h1, h2⟩ := F20.path_E cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs)
  refine ⟨fun a ha => ?_, h2⟩
  obtain ⟨t, j, hj1, hj2, hq⟩ := h1 a ha
  exact ⟨t, j, hj1, hj2, by rw [qWalk_eq_F20]; exact hq⟩

/-- `c = c_b c_w`. -/
theorem path_V [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ) :
    (χ.colour t = false →
      (2 * m + 1 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 1 - 1)) =
        (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω t)) ∧
      (2 * m + 2 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 2 - 1)) =
        -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t)))) ∧
      (χ.colour t = true →
        (2 * m + 1 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 1 - 1)) =
          -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ m)⁻¹ (ω t))) ∧
        (2 * m + 2 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 2 - 1)) =
          (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ m) (ω t))) := by
  rw [qWalk_eq_F20, qWalk_eq_F20]
  exact F20.path_V cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) ω hω t m

/-- `h` even ⇒ `w₀ = c^{h/2}`; `h` even iff `ι` keeps the colours. -/
theorem path_COR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order → longest cs Set.univ = (χ.prod true * χ.prod false) ^ (χ.order / 2)) ∧
      (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) :=
  F20.path_COR cs hirr (toF20 χ)

/-- walk reversal `q_{h+3-j}(t) = q_j(ι t)`. -/
theorem twPath_b [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ t j, 1 ≤ j → j ≤ χ.order + 2 →
      qWalk χ t (χ.order + 3 - j - 1) = qWalk χ (opp cs Set.univ t) (j - 1) := by
  intro t j h1 h2
  rw [qWalk_eq_F20, qWalk_eq_F20]
  exact F20.twPath_b cs hirr (toF20 χ) (hred_F20 cs hirr χ) (F26.hsc cs) t j h1 h2

end Layers

section GlueFacts

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a ∈ Φ_{≥-1}` iff `a` is a positive root or a negative simple root. -/
theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i :=
  F20.Glue.mem_aPos cs a

/-- `1 - σ(c)` is bijective and `x_a - c x_a = a`. -/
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

/-- `x_a = y` iff `y - c y = a` (prove facts about `xv` only through this, never by unfolding
`Classical.epsilon`). -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a :=
  F20.Glue.xv_eq_iff cs (toF20 χ) a y

/-- A class product is an involution: `c_b c_b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F20.Glue.prod_mul_self cs (toF20 χ) b

/-- `σ(c_b) v = v - Σ_{colour i = b} 2 B(α_i, v) α_i`. -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.prod_apply cs (toF20 χ) b v

/-- `σ(w₀) α_i = -α_{ι i}`. -/
theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) :=
  F20.Glue.longest_simpleRoot cs i

/-- `w₀² = 1`. -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) :
    longest cs Set.univ * longest cs Set.univ = 1 :=
  F20.Glue.longest_mul_self cs

theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F20.Glue.lemmaCC cs hirr (toF20 χ)

/-- both alternating products of `h` class products are `w₀`. -/
theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    F9.altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
      F9.altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ :=
  F20.Glue.lemmaAW_word cs hirr (toF20 χ)

/-- fundamental weights exist (finite `W`). -/
theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F20.Glue.exists_isFundamentalWeights cs

/-- Two distinct nodes of one colour have `M i j = 2`. -/
theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F20.Glue.coxeterMatrix_eq_two_of_colour_eq (toF20 χ) hij h

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F20.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF20 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F20.Glue.colour_ne_of_adj (toF20 χ) h

/-- `σ(w w') v = σ(w) (σ(w') v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F20.Glue.geometricRepresentation_mul_apply cs w w' v

/-- `σ(1) v = v`. -/
theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F20.Glue.geometricRepresentation_one_apply cs v

/-- `B(σ(w) u, σ(w) v) = B(u, v)`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) = CoxeterMatrix.geometricForm M u v :=
  F20.Glue.geometricForm_geometricRepresentation cs w u v

/-- the form is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F20.Glue.geometricForm_comm u v

/-- the form is positive definite for finite `W`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F20.Glue.geometricForm_pos cs v hv

/-- `σ(s_i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F20.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `α_i ≠ 0`. -/
theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F20.Glue.simpleRoot_ne_zero i

/-- `α_i ∈ Φ`. -/
theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F20.Glue.simpleRoot_mem_roots cs i

/-- `-β ∈ Φ ↔ β ∈ Φ`. -/
theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) : -β ∈ roots cs ↔ β ∈ roots cs :=
  F20.Glue.neg_mem_roots_iff cs β

/-- Every root is nonnegative or nonpositive, not both. -/
theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F20.Glue.root_nonneg_or_nonpos cs

/-- `σ(w)` maps roots to roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F20.Glue.geometricRepresentation_mem_roots cs w hβ

end GlueFacts

end Glue

end F30
