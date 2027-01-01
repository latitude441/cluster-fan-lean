/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7V

/-- The first identity of the proof of Proposition 5.7, for any finite-dimensional complex space with `R` of finite order,
`S` an involution inverting `R`, and `w` commuting with both. -/
def UNIT_P7VANT : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R S w : V →ₗ[ℂ] V) (l : ℕ), 0 < l → R ^ l = 1 →
    S * S = 1 → S * R * S = R ^ (l - 1) → w * R = R * w → w * S = S * w →
    ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      ∀ hmap : ∀ x ∈ Module.End.eigenspace R ε, (w * S) x ∈ Module.End.eigenspace R ε,
        LinearMap.trace ℂ V (w * S) + ε * LinearMap.trace ℂ V (w * S * R) =
          2 * LinearMap.trace ℂ (Module.End.eigenspace R ε) ((w * S).restrict hmap)

end P7V

namespace HXP7VANTAux

open scoped BigOperators

private theorem trace_add_trace_mul_of_fixed
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q A : V →ₗ[ℂ] V) (l : ℕ) (hl : 0 < l) (hQ : Q ^ (2 * l) = 1)
    (hQAQ : Q * A * Q = A) (E : Submodule ℂ V)
    (hfixed : ∀ x, x ∈ E ↔ Q x = x) (hmap : ∀ x ∈ E, A x ∈ E) :
    LinearMap.trace ℂ V A + LinearMap.trace ℂ V (A * Q) =
      2 * LinearMap.trace ℂ E (A.restrict hmap) := by
  let F : V →ₗ[ℂ] V := ∑ k ∈ Finset.range (2 * l), Q ^ k
  -- The geometric sum lands in the fixed subspace and scales it by its length.
  have hQF : Q * F = F := by
    have h : (Q - 1) * F = 0 := by
      simpa only [F, hQ, sub_self] using mul_geom_sum Q (2 * l)
    simpa only [sub_mul, one_mul, sub_eq_zero] using h
  have hF (x : V) (hx : Q x = x) : F x = (2 * (l : ℂ)) • x := by
    have hp (k : ℕ) : (Q ^ k) x = x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
    calc
      F x = (2 * l : ℕ) • x := by
        simp only [F, LinearMap.sum_apply, hp, Finset.sum_const, Finset.card_range]
      _ = (2 * (l : ℂ)) • x := by
        rw [← Nat.cast_smul_eq_nsmul ℂ]
        push_cast
        rfl
  let G : V →ₗ[ℂ] E :=
    F.codRestrict E fun x => (hfixed (F x)).2 (DFunLike.congr_fun hQF x)
  have hG : G.comp (A.comp E.subtype) = (2 * (l : ℂ)) • A.restrict hmap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change F (A (x : V)) = (2 * (l : ℂ)) • A (x : V)
    exact hF _ ((hfixed _).1 (hmap _ x.property))
  have htraceF :
      LinearMap.trace ℂ V (A * F) = (2 * (l : ℂ)) * LinearMap.trace ℂ E (A.restrict hmap) :=
    calc
      LinearMap.trace ℂ V (A * F) = LinearMap.trace ℂ V ((A.comp E.subtype).comp G) := rfl
      _ = LinearMap.trace ℂ E (G.comp (A.comp E.subtype)) :=
        LinearMap.trace_comp_comm' G (A.comp E.subtype)
      _ = _ := by rw [hG, map_smul, smul_eq_mul]
  -- Cyclicity moves one copy of Q across the trace, where Q * A * Q = A.
  let t (k : ℕ) : ℂ := LinearMap.trace ℂ V (A * Q ^ k)
  have hstep (k : ℕ) : t (k + 1 + 1) = t k := by
    change LinearMap.trace ℂ V (A * Q ^ (k + 1 + 1)) = LinearMap.trace ℂ V (A * Q ^ k)
    calc
      LinearMap.trace ℂ V (A * Q ^ (k + 1 + 1)) =
          LinearMap.trace ℂ V (A * Q * Q ^ k * Q) := by
        rw [show k + 1 + 1 = 1 + k + 1 by omega, pow_add Q (1 + k) 1, pow_add Q 1 k]
        simp only [pow_one, mul_assoc]
      _ = LinearMap.trace ℂ V ((Q * (A * Q)) * Q ^ k) :=
        LinearMap.trace_mul_cycle ℂ (A * Q) (Q ^ k) Q
      _ = _ := by rw [← mul_assoc Q A Q, hQAQ]
  have hsum (m : ℕ) : (∑ k ∈ Finset.range (2 * m), t k) = (m : ℂ) * (t 0 + t 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ' t (2 * m + 1),
        Finset.sum_range_succ' (fun k => t (k + 1)) (2 * m)]
      simp only [hstep, ih, Nat.zero_add, Nat.cast_succ]
      ring
  have htraceSum : LinearMap.trace ℂ V (A * F) =
      (l : ℂ) * (LinearMap.trace ℂ V A + LinearMap.trace ℂ V (A * Q)) := by
    simpa only [F, Finset.mul_sum, map_sum, t, pow_zero, pow_one, mul_one] using hsum l
  have hl' : (l : ℂ) ≠ 0 := by
    exact_mod_cast (show l ≠ 0 by omega)
  refine mul_left_cancel₀ hl' ?_
  rw [← htraceSum, htraceF]
  ring

end HXP7VANTAux

theorem P7V.unitProof_P7VANT : P7V.UNIT_P7VANT := by
  intro V _ _ _ R S w l hl hRl hSS hSRS hwR _hwS ε hsign hmap
  let Q : V →ₗ[ℂ] V := ε • R
  let A : V →ₗ[ℂ] V := w * S
  have hε : ε * ε = 1 := by
    rcases hsign with rfl | rfl <;> norm_num
  have hQsq : Q ^ 2 = R ^ 2 := by
    simp only [Q, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, hε, one_smul]
  have hQ : Q ^ (2 * l) = 1 := by
    rw [pow_mul, hQsq, ← pow_mul, Nat.mul_comm 2 l, pow_mul, hRl, one_pow]
  have hSRSR : S * R * S * R = 1 := by
    rw [hSRS, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l), hRl]
  have hRSR : R * S * R = S := by
    calc
      R * S * R = S * (S * R * S * R) := by simp only [← mul_assoc, hSS, one_mul]
      _ = S := by rw [hSRSR, mul_one]
  have hRAR : R * A * R = A := by
    calc
      R * A * R = w * (R * S * R) := by simp only [A, ← mul_assoc, hwR]
      _ = A := by rw [hRSR]
  have hQAQ : Q * A * Q = A := by
    simp only [Q, smul_mul_assoc, mul_smul_comm, smul_smul, hε, hRAR, one_smul]
  have hfixed (x : V) : x ∈ Module.End.eigenspace R ε ↔ Q x = x := by
    rw [Module.End.mem_eigenspace_iff]
    change R x = ε • x ↔ ε • R x = x
    constructor
    · intro hx
      rw [hx, smul_smul, hε, one_smul]
    · intro hx
      calc
        R x = ε • (ε • R x) := by rw [smul_smul, hε, one_smul]
        _ = ε • x := by rw [hx]
  have hAQ : A * Q = ε • (w * S * R) := by
    change A * (ε • R) = ε • (A * R)
    rw [mul_smul_comm]
  have h := HXP7VANTAux.trace_add_trace_mul_of_fixed Q A l hl hQ hQAQ
    (Module.End.eigenspace R ε) hfixed hmap
  rw [hAQ, map_smul, smul_eq_mul] at h
  exact h
