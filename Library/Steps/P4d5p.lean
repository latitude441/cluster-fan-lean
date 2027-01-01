/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg5f
public import Library.Steps.Sg1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4D5P

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The permutation of `v1`: `0 -> 1 -> 2 -> 3 -> 0`, `4` fixed. -/
def σ1 : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩

/-- `v1`: a negative cycle of length 4 on the coordinates 0..3 and the fifth coordinate negated. -/
def V1 : LCDNE.SPerm 5 := ⟨σ1, ![1, 1, 1, -1, -1], by decide⟩

/-- The permutation of `v2`: `(0 1)(2 3)`, `4` fixed. -/
def σ2 : Equiv.Perm (Fin 5) := ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩

/-- `v2`: two negative cycles of length 2 and the fifth coordinate fixed. -/
def V2 : LCDNE.SPerm 5 := ⟨σ2, ![1, -1, 1, -1, 1], by decide⟩

def UNIT_P4D5P : Prop :=
  LCDNE.InD V1 ∧ LCDNE.InD V2 ∧
  LCDNE.Zr V1 = LCDNE.Zr V2 ∧
  LCDNE.Zr V1 = {r | r ∈ LCDNE.Roots 5 ∧ r 4 = 0} ∧
  LCDNE.qneg V1 = 1 ∧ LCDNE.qneg V2 = 2 ∧
  ∀ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec 5), SG5BR.IsDModel Q 5 T →
    ∀ w1 w2 : Q.G,
      (∀ x, T (F16.CoxeterSystem.geometricRepresentation Q.cs w1 x) = LCDNE.act V1 (T x)) →
      (∀ x, T (F16.CoxeterSystem.geometricRepresentation Q.cs w2 x) = LCDNE.act V2 (T x)) →
      RP Q {x | grp Q w1 x = x ∨ grp Q w1 x = -x} = RP Q {x | grp Q w2 x = x ∨ grp Q w2 x = -x} ∧
      RHOP.bw Q w1 = 0 ∧ RHOP.bw Q w2 = 1

end P4D5P

namespace HXP4D5PAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP P4D5P

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem act1 (y : LCDNE.Vec 5) :
    LCDNE.act V1 y 0 = -y 3 ∧ LCDNE.act V1 y 1 = y 0 ∧ LCDNE.act V1 y 2 = y 1 ∧ LCDNE.act V1 y 3 = y 2 ∧
      LCDNE.act V1 y 4 = -y 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [LCDNE.act, V1, σ1]

theorem act2 (y : LCDNE.Vec 5) :
    LCDNE.act V2 y 0 = -y 1 ∧ LCDNE.act V2 y 1 = y 0 ∧ LCDNE.act V2 y 2 = -y 3 ∧ LCDNE.act V2 y 3 = y 2 ∧
      LCDNE.act V2 y 4 = y 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [LCDNE.act, V2, σ2]

theorem eig1 (y : LCDNE.Vec 5) :
    (LCDNE.act V1 y = y ∨ LCDNE.act V1 y = -y) ↔ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := act1 y
  constructor
  · rintro (h | h)
    · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      rw [a0] at h0; rw [a1] at h1; rw [a2] at h2; rw [a3] at h3
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      rw [a0, Pi.neg_apply] at h0; rw [a1, Pi.neg_apply] at h1; rw [a2, Pi.neg_apply] at h2
      rw [a3, Pi.neg_apply] at h3
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩
    right
    funext k
    fin_cases k
    · simp [a0, h0, h3]
    · simp [a1, h0, h1]
    · simp [a2, h1, h2]
    · simp [a3, h2, h3]
    · simp [a4]

theorem eig2 (y : LCDNE.Vec 5) :
    (LCDNE.act V2 y = y ∨ LCDNE.act V2 y = -y) ↔ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := act2 y
  constructor
  · rintro (h | h)
    · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      rw [a0] at h0; rw [a1] at h1; rw [a2] at h2; rw [a3] at h3
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      rw [a0, Pi.neg_apply] at h0; rw [a1, Pi.neg_apply] at h1; rw [a2, Pi.neg_apply] at h2
      rw [a3, Pi.neg_apply] at h3
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩
    left
    funext k
    fin_cases k
    · simp [a0, h0, h1]
    · simp [a1, h0, h1]
    · simp [a2, h2, h3]
    · simp [a3, h2, h3]
    · simp [a4]

theorem zr_eq : LCDNE.Zr V1 = LCDNE.Zr V2 := by
  ext r
  simp only [LCDNE.Zr, Set.mem_setOf_eq, eig1, eig2]

theorem zr_d4 : LCDNE.Zr V1 = {r | r ∈ LCDNE.Roots 5 ∧ r 4 = 0} := by
  ext r
  simp only [LCDNE.Zr, Set.mem_setOf_eq, eig1]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, ?_⟩
    have := h (Pi.single 4 (1 : ℝ)) (by simp)
    simpa [LCDNE.dot, Fin.sum_univ_five, Pi.single_apply] using this
  · rintro ⟨hr, h4⟩
    refine ⟨hr, fun x ⟨x0, x1, x2, x3⟩ => ?_⟩
    simp [LCDNE.dot, Fin.sum_univ_five, x0, x1, x2, x3, h4]

theorem inD1 : LCDNE.InD V1 := by unfold LCDNE.InD; decide
theorem inD2 : LCDNE.InD V2 := by unfold LCDNE.InD; decide
theorem q1 : LCDNE.qneg V1 = 1 := by decide
theorem q2 : LCDNE.qneg V2 = 2 := by decide

theorem coxSide (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec 5) (w : Q.G) (V : LCDNE.SPerm 5)
    (hT : ∀ x, T (F16.CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act V (T x)) (x : Q.B →₀ ℝ) :
    (grp Q w x = x ∨ grp Q w x = -x) ↔ (LCDNE.act V (T x) = T x ∨ LCDNE.act V (T x) = -(T x)) := by
  have e : ∀ y, (grp Q w x = y) ↔ (LCDNE.act V (T x) = T y) := by
    intro y
    rw [← hT x, ← T.injective.eq_iff]
    rfl
  rw [e x, e (-x), map_neg]

end HXP4D5PAux

theorem P4D5P.unitProof_P4D5P : P4D5P.UNIT_P4D5P := by
  refine ⟨HXP4D5PAux.inD1, HXP4D5PAux.inD2, HXP4D5PAux.zr_eq, HXP4D5PAux.zr_d4, HXP4D5PAux.q1, HXP4D5PAux.q2, ?_⟩
  intro Q T hD w1 w2 hT1 hT2
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    rw [HXP4D5PAux.coxSide Q T w1 P4D5P.V1 hT1 x, HXP4D5PAux.coxSide Q T w2 P4D5P.V2 hT2 x,
      HXP4D5PAux.eig1, HXP4D5PAux.eig2]
  · have hb := (SG5F.unitProof_S5A 5 (by norm_num) Q T hD w1 P4D5P.V1 HXP4D5PAux.inD1 hT1)
    rw [HXP4D5PAux.q1] at hb
    have hle := (SG1.unitProof_SG1 Q F16.Refl.S w1).2.2.1
    have hne : RHOP.bw Q w1 ≠ 1 := fun h => by
      have := (hb.mp h).2
      exact absurd this (by decide)
    omega
  · exact (SG5F.unitProof_S5A 5 (by norm_num) Q T hD w2 P4D5P.V2 HXP4D5PAux.inD2 hT2).mpr
      (by rw [HXP4D5PAux.q2]; decide)
