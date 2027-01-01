/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

namespace DegR

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- B-EPS: `2 B(u, w) = ⟨⟨u, σ(t₋) w⟩⟩ - ⟨⟨u, σ(t₊) w⟩⟩` with `⟨⟨,⟩⟩ = epsForm c` (formula (C), `Glue.tElt_apply`,
coordinate by coordinate). -/
theorem two_mul_form_eq [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (u w : B →₀ ℝ) :
    2 * CoxeterMatrix.geometricForm M u w =
      epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c false) w) -
        epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c true) w) := by
  rw [Glue.form_eq_sum_univ u w]
  unfold epsForm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Glue.tElt_apply cs c hc false w j, Glue.tElt_apply cs c hc true w j]
  cases c j <;> simp <;> ring

theorem key_identity [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (v : B →₀ ℝ) :
    epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c true) v)
        (CoxeterSystem.geometricRepresentation cs (tElt cs c true) v) =
      -2 * CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs (tElt cs c true) v) -
        epsForm c v v := by
  have h1 := two_mul_form_eq cs c hc v (CoxeterSystem.geometricRepresentation cs (tElt cs c true) v)
  rw [Glue.tElt_apply_apply cs c hc true v] at h1
  have h2 := Glue.fz_b cs c hc false v (CoxeterSystem.geometricRepresentation cs (tElt cs c true) v)
  rw [Bool.not_false] at h2
  linarith

/-- `⟨⟨c*, c*⟩⟩ = 0`: along an induced label-3 path the colours alternate (`Glue.colour_iff`), and the path has an
even number `2 q + 2` of nodes, so the signed sum of the `2 q + 2` coordinates `1` of `c*` vanishes. -/
theorem eps_cStar_self [Fintype B] {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) : epsForm c (b2cStar p) (b2cStar p) = 0 := by
  have hlin : ∀ w : B →₀ ℝ, epsForm c (b2cStar p) w = ∑ s, epsForm c (simpleRoot (p s)) w := by
    intro w
    unfold epsForm b2cStar
    simp only [Finsupp.finsetSum_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlin]
  simp only [Glue.epsForm_simpleRoot_left, Glue.cStar_apply_self hp.1, mul_one]
  have hs : ∀ s : Fin (2 * q + 2), (if c (p s) then (1 : ℝ) else -1) =
      (if c (p 0) then (1 : ℝ) else -1) * (if Even (s : ℕ) then 1 else -1) := by
    intro s
    have h := Glue.colour_iff hp hc s
    by_cases he : Even (s : ℕ)
    · rw [ite_eq_left he, mul_one, h.mpr he]
    · have hne : c (p s) ≠ c (p 0) := fun h' => he (h.mp h')
      rw [ite_eq_right he]
      cases h1 : c (p s) <;> cases h2 : c (p 0) <;> simp_all
  rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.mul_sum]
  have halt : ∀ n : ℕ, ∑ s ∈ Finset.range (2 * n + 2), (if Even s then (1 : ℝ) else -1) = 0 := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ]
    | succ n ih =>
      rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : Even (2 * n + 2) := ⟨n + 1, by ring⟩
      have h2 : ¬ Even (2 * n + 2 + 1) := by
        rw [Nat.not_even_iff_odd]
        exact ⟨n + 1, by ring⟩
      rw [ite_eq_left h1, ite_eq_right h2]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun s => if Even s then (1 : ℝ) else -1) (2 * q + 2), halt q, mul_zero]

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the library's
own configuration. The hypotheses of the theorem of record `deg_r` and `c (p 0) = true` (the colour class `Y` of
`p 0` is the class `+`): `swap_col_tau` for `b2Fc`, `swap_col` for
`fzD`. `τ₊ = σ(t₊)` on `c*`, `Fc* ∈ Φ⁺`; `σ(t₊) Fc* = c*`; `⟨⟨c*, c*⟩⟩ = 0`; -/
theorem deg_r_plus [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (h0 : c (p 0) = true) :
    fzD cs c (b2cStar p) (b2Fc cs c p) =
        max (-2 * CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p)) 0 ∧
      (fzD cs c (b2cStar p) (b2Fc cs c p) = 0 ↔
        0 ≤ CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p)) := by
  have hcs := Glue.cStar_mem_positiveRoots cs p hp
  have hfc := Glue.Fc_mem_positiveRoots cs p hp c hc
  have hFc : b2Fc cs c p = CoxeterSystem.geometricRepresentation cs (tElt cs c true) (b2cStar p) := by
    unfold b2Fc
    rw [h0]
  have hT : CoxeterSystem.geometricRepresentation cs (tElt cs c true) (b2Fc cs c p) = b2cStar p := by
    rw [hFc, Glue.tElt_apply_apply cs c hc true]
  have hkey := key_identity cs c hc (b2cStar p)
  rw [← hFc, eps_cStar_self hp c hc, sub_zero] at hkey
  have hD : fzD cs c (b2cStar p) (b2Fc cs c p) =
      max (-2 * CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p)) 0 := by
    unfold fzD
    rw [Glue.tau_of_mem_positiveRoots cs c true hfc, hT, Glue.tau_of_mem_positiveRoots cs c true hcs, ← hFc,
      eps_cStar_self hp c hc, hkey, max_comm (0 : ℝ), max_assoc, max_self]
  refine ⟨hD, ?_⟩
  rw [hD, max_eq_right_iff]
  constructor <;> intro h <;> linarith

end Exports

end DegR

end F28
