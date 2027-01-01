/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanplace
public import Library.Steps.Fanperron

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANWEIGHT

open F1 F16 F74 FANPLACE

/-- `φ(u) = sin(π (u + 1)/(h + 1))`. -/
noncomputable def ph (h : ℕ) (u : ℝ) : ℝ := Real.sin (Real.pi * (u + 1) / ((h : ℝ) + 1))

/-- Formula (4.phi) and Lemma 4.11: the zeros, the symmetry, the recursion and the sign of `φ`, and `φ(u)/sin(π u/h)` is strictly decreasing for `0 < u < h`.

Source. Lemma 4.11 of an earlier version of "Cluster parking functions and the doubled cluster fan"; it is not printed in the present version.

Hand proof. `ph(u) = sin(pi (u+1)/(h+1))`. The zeros at `-1` and `h`, the symmetry `ph(u) = ph(h-1-u)` and the sign on `(-1, h)` are properties of the sine on `[0, pi]`, and the recursion is the addition theorem.
For the quotient put `N = h - u`. By the symmetries of the sine, `ph(u) = sin(pi N/(h+1))` and `sin(pi u/h) = sin(pi N/h)`. For `0 < a < b` and `0 < N` with `b N < pi`, the quotient `sin(a N)/sin(b N)` is strictly increasing in `N`: the sign of its
derivative is the sign of `a cos(a N) sin(b N) - b sin(a N) cos(b N)`, which is positive. Take `a = pi/(h+1)`, `b = pi/h`. As `N` decreases in `u`, the quotient is strictly decreasing in `u` on `(0, h)`.

Fidelity. Every integer `h >= 2` and real `u`. The wording of the earlier version was not compared. -/
def RATIO : Prop :=
  ∀ h : ℕ, 2 ≤ h → ph h (-1) = 0 ∧ ph h (h : ℝ) = 0 ∧ (∀ u : ℝ, ph h u = ph h (h - 1 - u)) ∧
    (∀ u : ℝ, ph h (u - 1) + ph h (u + 1) = 2 * Real.cos (Real.pi / ((h : ℝ) + 1)) * ph h u) ∧ (∀ u : ℝ, -1 < u → u < h → 0 < ph h u) ∧
    StrictAntiOn (fun u : ℝ => ph h u / Real.sin (Real.pi * u / h)) (Set.Ioo 0 (h : ℝ))

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- The places `x` with `s ≤ t_x ≤ s + h - 1`. Their roots are the positive roots of frame `s`. -/
noncomputable def Win (χ : Bicolouring cs) (s : ℤ) : Finset (ℤ × B) := ((Finset.Icc s (s + χ.order - 1)) ×ˢ Finset.univ).filter (Pl χ)

/-- `r = ∑ c_x p_x φ(t_x - s)` for some expression `v = ∑ c_x d_x` with `c_x ≥ 0` and `s ≤ t_x ≤ s + h - 1`. -/
def Exp (χ : Bicolouring cs) (p : B → ℝ) (s : ℤ) (v : B →₀ ℝ) (r : ℝ) : Prop :=
  ∃ c : ℤ × B → ℝ, (∀ x, 0 ≤ c x) ∧ v = ∑ x ∈ Win χ s, c x • dd χ x ∧ r = ∑ x ∈ Win χ s, c x * (p x.2 * ph χ.order ((x.1 : ℝ) - s))

/-- The weight `W_s(v)`: the smallest of these numbers. -/
noncomputable def Wt (χ : Bicolouring cs) (p : B → ℝ) (s : ℤ) (v : B →₀ ℝ) : ℝ := sInf {r | Exp χ p s v r}

end Defs

/-- The linear map `Λ` of Section 4.4: for the Perron vector `p` of `Γ` there are linear forms `C`, `S` (the real and the imaginary part of `Λ`) with
`Λ(d_x) = p_x exp(π i t_x/h)` for all places `x`. -/
def LAMBDA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ p : B → ℝ, (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
      ∃ C S : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ x, Pl χ x → C (dd χ x) = p x.2 * Real.cos (Real.pi * x.1 / χ.order) ∧ S (dd χ x) = p x.2 * Real.sin (Real.pi * x.1 / χ.order)

/-- The properties of `W_s` that the text states: the minimum exists for `v ≥ 0` in frame `s`, `W_s` is sublinear, and `W_s(v) > 0` for `v ≠ 0`. -/
def MINIMUM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p : B → ℝ, (∀ i, 0 < p i) → ∀ s : ℤ,
      (∀ v, Nonneg χ ω s v → IsLeast {r | Exp χ p s v r} (Wt χ p s v) ∧ (v ≠ 0 → 0 < Wt χ p s v) ∧ ∀ r : ℝ, 0 ≤ r → Wt χ p s (r • v) = r * Wt χ p s v) ∧
      ∀ v v', Nonneg χ ω s v → Nonneg χ ω s v' → Wt χ p s (v + v') ≤ Wt χ p s v + Wt χ p s v'

/-- Lemma 4.13: if `0 ≤ v'_i ≤ v_i` for all coordinates in frame `s`, then `W_s(v') ≤ W_s(v)`.

Source. Lemma 4.13 of an earlier version of "Cluster parking functions and the doubled cluster fan"; it is not printed in the present version.

Hand proof. The weight of `v` is the least cost `sum c_x p_x ph(t_x - s)` of an expression `v = sum c_x d_x` with `c_x >= 0` and places in the window of frame `s`.
(1) One root and one coordinate. Let `x` be in the window and lower the coordinate `i` of `d_x` in frame `s` to zero. If `d_x` is a simple root of the frame, the result is `d_x` or 0. Otherwise the result is a nonnegative combination of roots `d_z` whose times lie
between `t_x` and one end of the window. There is a linear form `L` with `L(d_z) = p_z sin(pi (t_z - s)/h)` (or with the time moved by one, at the other end), and it has the same value at `d_x` and at the result, because it is zero at the subtracted root. By `FANWEIGHT.RATIO` the
quotient of `ph` and this sine is monotone, so the cost of the result is at most the quotient at `x` times `L`, and that is the cost of `d_x`.
(2) One coordinate of a vector `v`. To lower the coordinate from `c` to `c - tau`, take in an optimal expression for each root the combination of `d_x` and its lowered vector with the weights `1 - tau/c` and `tau/c`. By (1) the cost does not increase.
(3) Lower the coordinates one after the other from `v` to `v'`.

Fidelity. `v'` and `v - v'` are nonnegative in frame `s`, that is, `0 <= v'_i <= v_i`. The weight is defined as an infimum; that it is a minimum is a separate statement of the same file. The wording of the earlier version was not compared. -/
def MONOTONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p : B → ℝ, (∀ i, 0 < p i) → (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
      ∀ (s : ℤ) (v v' : B →₀ ℝ), Nonneg χ ω s v' → Nonneg χ ω s (v - v') → Wt χ p s v' ≤ Wt χ p s v

def UNIT_FANWEIGHT : Prop := RATIO ∧ LAMBDA ∧ MINIMUM ∧ MONOTONE

end FANWEIGHT

namespace FANWEIGHT

open F1 F16 F74 FANPLACE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem num_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) {H : ℝ} (hH : b * H ≤ Real.pi) {N : ℝ} (h0 : 0 < N) (h1 : N < H) :
    0 < a * Real.cos (a * N) * Real.sin (b * N) - b * Real.sin (a * N) * Real.cos (b * N) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x))
      ((b ^ 2 - a ^ 2) * (Real.sin (a * x) * Real.sin (b * x))) x := fun x => by
    have e1 : HasDerivAt (fun x : ℝ => a * x) a x := by simpa using (hasDerivAt_id x).const_mul a
    have e2 : HasDerivAt (fun x : ℝ => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
    have := ((e1.cos.const_mul a).mul e2.sin).sub ((e1.sin.const_mul b).mul e2.cos)
    convert this using 1
    ring
  have hb : 0 < b := ha.trans hab
  have hm : StrictMonoOn (fun x => a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x)) (Set.Icc 0 H) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 H) (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hbx : b * x < Real.pi := (mul_lt_mul_of_pos_left hx.2 hb).trans_le hH
    have hax : a * x < Real.pi := (mul_lt_mul_of_pos_right hab hx.1).trans hbx
    exact mul_pos (by nlinarith) (mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx.1) hax) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hx.1) hbx))
  have := hm ⟨le_rfl, (h0.trans h1).le⟩ ⟨h0.le, h1.le⟩ h0
  simpa using this

theorem quot_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) {H : ℝ} (hH : b * H ≤ Real.pi) : StrictMonoOn (fun N => Real.sin (a * N) / Real.sin (b * N)) (Set.Ioo 0 H) := by
  have hb : 0 < b := ha.trans hab
  have hs : ∀ x ∈ Set.Ioo 0 H, 0 < Real.sin (b * x) := fun x hx => Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hx.1) ((mul_lt_mul_of_pos_left hx.2 hb).trans_le hH)
  have hd : ∀ x ∈ Set.Ioo 0 H, HasDerivAt (fun N => Real.sin (a * N) / Real.sin (b * N))
      ((a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x)) / Real.sin (b * x) ^ 2) x := fun x hx => by
    have e1 : HasDerivAt (fun x : ℝ => a * x) a x := by simpa using (hasDerivAt_id x).const_mul a
    have e2 : HasDerivAt (fun x : ℝ => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
    have := e1.sin.div e2.sin (hs x hx).ne'
    convert this using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 H) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  exact div_pos (num_pos ha hab hH hx.1 hx.2) (pow_pos (hs x hx) 2)

theorem ph_symm (h : ℕ) (u : ℝ) : ph h u = ph h (h - 1 - u) := by
  unfold ph
  have : (h : ℝ) + 1 ≠ 0 := by positivity
  rw [← Real.sin_pi_sub]; congr 1; field_simp; ring

theorem ph_pos (h : ℕ) {u : ℝ} (h0 : -1 < u) (h1 : u < h) : 0 < ph h u := by
  have hp : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; have : 0 < u + 1 := by linarith
                                          positivity) ?_
  rw [div_lt_iff₀ hp]; nlinarith [Real.pi_pos]

theorem ratio : RATIO := by
  intro h hh
  have hp : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hh' : (0 : ℝ) < h := by positivity
  refine ⟨by unfold ph; simp, ?_, ph_symm h, fun u => ?_, fun u => ph_pos h, ?_⟩
  · unfold ph; rw [mul_div_assoc, div_self hp.ne', mul_one, Real.sin_pi]
  · unfold ph
    rw [show Real.pi * (u - 1 + 1) / ((h : ℝ) + 1) = Real.pi * (u + 1) / (h + 1) - Real.pi / (h + 1) by ring,
      show Real.pi * (u + 1 + 1) / ((h : ℝ) + 1) = Real.pi * (u + 1) / (h + 1) + Real.pi / (h + 1) by ring, Real.sin_sub, Real.sin_add]; ring
  · have hq := quot_mono (a := Real.pi / (h + 1)) (b := Real.pi / h) (by positivity) (div_lt_div_of_pos_left Real.pi_pos hh' (by linarith)) (H := h) (by rw [div_mul_cancel₀ _ hh'.ne'])
    have e : ∀ u : ℝ, ph h u / Real.sin (Real.pi * u / h) = Real.sin (Real.pi / (h + 1) * (h - u)) / Real.sin (Real.pi / h * (h - u)) := fun u => by
      congr 1
      · unfold ph; rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
      · rw [← Real.sin_pi_sub]; congr 1; field_simp
    intro u hu v hv huv
    simp only [e]
    exact hq ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

/-- The reflection representation. -/
noncomputable abbrev ρr (cs : CoxeterSystem M W) (g : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs g

theorem pl_iff (t : ℤ) (j : B) : Pl χ (t + 1, j) ↔ ¬ Pl χ (t, j) := by
  have := SGINST.tc_succ t
  unfold SGINST.tc at this
  unfold Pl
  simp only
  rw [this]; cases χ.colour j <;> cases decide (t % 2 = 1) <;> decide

theorem pl_iff' (t : ℤ) (j : B) : Pl χ (t - 1, j) ↔ ¬ Pl χ (t, j) := by
  have := pl_iff cs χ (t - 1) j
  rw [sub_add_cancel] at this
  rw [this, not_not]

/-- A linear form with values `p_x f(t_x)` on the roots, for a solution `f` of the recursion. -/
theorem form {p : B → ℝ} {κ : ℝ} (hp : (FANPERRON.Gam M).mulVec p = κ • p) (f : ℤ → ℝ) (hf : ∀ t, f (t - 1) + f (t + 1) = κ * f t) :
    ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ x, Pl χ x → L (dd χ x) = p x.2 * f x.1 := by
  classical
  let val : B → ℝ := fun i => if Pl χ (0, i) then p i * f 0 else -(p i * f (-1))
  let L : (B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ val
  have hL : ∀ i, L (simpleRoot i) = val i := fun i => by simp [L, simpleRoot]
  refine ⟨L, ?_⟩
  have base0 : ∀ i, Pl χ (0, i) → L (dd χ (0, i)) = p i * f 0 := fun i hi => by
    unfold dd; simp only; rw [Fs_zero, F16.Glue.geometricRepresentation_one_apply, hL]; simp only [val]; rw [ite_eq_left hi]
  have base1 : ∀ i, Pl χ (-1, i) → L (dd χ (-1, i)) = p i * f (-1) := fun i hi => by
    have h1 := dd_succ cs χ (t := -1) hi
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, Fs_zero, F16.Glue.geometricRepresentation_one_apply] at h1
    have h2 : dd χ (-1, i) = -simpleRoot i := by rw [h1, neg_neg]
    rw [h2, map_neg, hL]; simp only [val]
    have h3 : ¬ Pl χ (0, i) := by have := (pl_iff' cs χ 0 i).1; rw [zero_sub] at this; exact this hi
    rw [ite_eq_right h3, neg_neg]
  have mesh : ∀ (t : ℤ), (∀ i, Pl χ (t + 1, i) → L (dd χ (t + 1, i)) = p i * f (t + 1)) → ∀ i, Pl χ (t, i) →
      L (dd χ (t + 2, i)) + L (dd χ (t, i)) = p i * (κ * f (t + 1)) := by
    intro t ht i hi
    have h1 := congrArg L (n5 cs χ hi)
    rw [map_add, map_sum] at h1
    rw [h1]
    have h2 := congrFun hp i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [show p i * (κ * f (t + 1)) = (κ * p i) * f (t + 1) by ring, ← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hj : Pl χ (t + 1, j)
    · rw [ht j hj]; unfold Gm FANPERRON.Gam ip; rw [Matrix.of_apply]; ring
    · have h3 : Gm M i j = 0 := by
        unfold Gm ip
        by_cases e : i = j
        · rw [ite_eq_left e]
        · have : Pl χ (t, j) := not_not.1 fun h => hj ((pl_iff cs χ t j).2 h)
          rw [ite_eq_right e, SGINST.form_same cs χ e (by unfold Pl at this hi; rw [this, hi])]; simp
      have h4 : FANPERRON.Gam M i j = 0 := by rw [← h3]; unfold Gm FANPERRON.Gam ip; rw [Matrix.of_apply]
      rw [h3, h4]; ring
  have key : ∀ t : ℤ, (∀ i, Pl χ (t - 1, i) → L (dd χ (t - 1, i)) = p i * f (t - 1)) ∧ ∀ i, Pl χ (t, i) → L (dd χ (t, i)) = p i * f t := by
    intro t
    induction t using Int.induction_on with
    | zero => exact ⟨base1, base0⟩
    | succ n ih =>
      rw [add_sub_cancel_right]
      refine ⟨ih.2, fun i hi => ?_⟩
      have hi' : Pl χ ((n : ℤ) - 1, i) := (pl_iff' cs χ n i).2 ((pl_iff cs χ n i).1 hi)
      have h := mesh ((n : ℤ) - 1) (by rw [sub_add_cancel]; exact ih.2) i hi'
      rw [show (n : ℤ) - 1 + 2 = n + 1 by ring, sub_add_cancel, ih.1 i hi', ← hf] at h
      linarith
    | pred n ih =>
      refine ⟨fun i hi => ?_, ih.1⟩
      have h := mesh (-(n : ℤ) - 1 - 1) (by rw [sub_add_cancel]; exact ih.1) i hi
      have hi' : Pl χ (-(n : ℤ), i) := by have := pl_2 cs χ hi; rwa [show (-(n : ℤ) - 1 - 1, i).1 + 2 = -(n : ℤ) by simp; ring] at this
      rw [show -(n : ℤ) - 1 - 1 + 2 = -(n : ℤ) by ring, sub_add_cancel, ih.2 i hi', ← hf, sub_add_cancel] at h
      linarith
  exact fun x hx => (key x.1).2 x.2 hx

theorem lambda : LAMBDA := by
  intro B W _ _ M _ _ cs hM χ p hp
  obtain ⟨C, hC⟩ := form cs χ hp (fun t => Real.cos (Real.pi * t / χ.order)) (fun t => by
    push_cast
    rw [show Real.pi * ((t : ℝ) - 1) / χ.order = Real.pi * t / χ.order - Real.pi / χ.order by ring,
      show Real.pi * ((t : ℝ) + 1) / χ.order = Real.pi * t / χ.order + Real.pi / χ.order by ring, Real.cos_sub, Real.cos_add]; ring)
  obtain ⟨S, hS⟩ := form cs χ hp (fun t => Real.sin (Real.pi * t / χ.order)) (fun t => by
    push_cast
    rw [show Real.pi * ((t : ℝ) - 1) / χ.order = Real.pi * t / χ.order - Real.pi / χ.order by ring,
      show Real.pi * ((t : ℝ) + 1) / χ.order = Real.pi * t / χ.order + Real.pi / χ.order by ring, Real.sin_sub, Real.sin_add]; ring)
  exact ⟨C, S, fun x hx => ⟨hC x hx, hS x hx⟩⟩

theorem mem_Win {s : ℤ} {x : ℤ × B} : x ∈ Win χ s ↔ Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1 := by
  classical
  simp [Win]; tauto

theorem wt_pos {p : B → ℝ} (hp : ∀ i, 0 < p i) {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) : 0 < p x.2 * ph χ.order ((x.1 : ℝ) - s) := by
  obtain ⟨-, h1, h2⟩ := (mem_Win cs χ).1 hx
  have a : (s : ℝ) ≤ x.1 := by exact_mod_cast h1
  have b : (x.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast h2
  exact mul_pos (hp _) (ph_pos _ (by linarith) (by linarith))

theorem exp_nonneg {p : B → ℝ} (hp : ∀ i, 0 < p i) {s : ℤ} {v : B →₀ ℝ} {r : ℝ} (h : Exp χ p s v r) : 0 ≤ r := by
  obtain ⟨c, hc, -, rfl⟩ := h
  exact Finset.sum_nonneg fun x hx => mul_nonneg (hc x) (wt_pos cs χ hp hx).le

theorem exp_zero (p : B → ℝ) (s : ℤ) : Exp χ p s 0 0 := ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩

theorem exp_add {p : B → ℝ} {s : ℤ} {v v' : B →₀ ℝ} {r r' : ℝ} (h : Exp χ p s v r) (h' : Exp χ p s v' r') : Exp χ p s (v + v') (r + r') := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  obtain ⟨c', hc', rfl, rfl⟩ := h'
  exact ⟨fun x => c x + c' x, fun x => add_nonneg (hc x) (hc' x), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_smul _ _ _).symm,
    by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_mul _ _ _).symm⟩

theorem exp_smul {p : B → ℝ} {s : ℤ} {v : B →₀ ℝ} {r : ℝ} (h : Exp χ p s v r) {q : ℝ} (hq : 0 ≤ q) : Exp χ p s (q • v) (q * r) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact ⟨fun x => q * c x, fun x => mul_nonneg hq (hc x), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _,
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm⟩

theorem exp_sum {p : B → ℝ} {s : ℤ} {ι : Type*} (S : Finset ι) (v : ι → B →₀ ℝ) (r : ι → ℝ) (h : ∀ i ∈ S, Exp χ p s (v i) (r i)) :
    Exp χ p s (∑ i ∈ S, v i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using exp_zero cs χ p s
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact exp_add cs χ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exp_root (p : B → ℝ) {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) : Exp χ p s (dd χ x) (p x.2 * ph χ.order ((x.1 : ℝ) - s)) := by
  classical
  refine ⟨fun y => if y = x then 1 else 0, fun y => by beta_reduce; split_ifs <;> norm_num, ?_, ?_⟩
  · simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' (Win χ s) x, ite_eq_left hx]
  · simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' (Win χ s) x, ite_eq_left hx]

include hM hω in
theorem exp_ex (p : B → ℝ) {s : ℤ} {v : B →₀ ℝ} (hv : Nonneg χ ω s v) : ∃ r, Exp χ p s v r := by
  obtain ⟨Z, e, hZ, he, h⟩ := canon_ex cs χ hM hω s v
  have h1 := canon1 cs χ hM hω hZ he h hv
  have := exp_sum cs χ (p := p) (s := s) Z (fun z => e z • dd χ z) _ (fun z hz => exp_smul cs χ (exp_root cs χ p ((mem_Win cs χ).2 ⟨(hZ.1 z hz).1, h1 z hz⟩)) (he z hz).le)
  rw [← h] at this
  exact ⟨_, this⟩

theorem bdd {p : B → ℝ} (hp : ∀ i, 0 < p i) (s : ℤ) (v : B →₀ ℝ) : BddBelow {r | Exp χ p s v r} := ⟨0, fun r hr => exp_nonneg cs χ hp hr⟩

theorem least {p : B → ℝ} (hp : ∀ i, 0 < p i) {s : ℤ} {v : B →₀ ℝ} (hv : ∃ r, Exp χ p s v r) : IsLeast {r | Exp χ p s v r} (Wt χ p s v) := by
  classical
  obtain ⟨r0, c0, hc0, hv0, hr0⟩ := hv
  let I := {x // x ∈ Win χ s}
  let w : I → ℝ := fun x => p x.1.2 * ph χ.order ((x.1.1 : ℝ) - s)
  have hw : ∀ x, 0 < w x := fun x => wt_pos cs χ hp x.2
  let cost : (I → ℝ) → ℝ := fun c => ∑ x, c x * w x
  have hcost : Continuous cost := continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const
  let K : Set (I → ℝ) := {c | (∀ x, 0 ≤ c x) ∧ (∀ i : B, ∑ x, c x * (dd χ x.1) i = v i) ∧ cost c ≤ r0}
  have hKc : IsClosed K := by
    have e : K = (⋂ x : I, {c : I → ℝ | 0 ≤ c x}) ∩ ((⋂ i : B, {c : I → ℝ | ∑ x, c x * (dd χ x.1) i = v i}) ∩ {c | cost c ≤ r0}) := by
      ext c; simp only [K, Set.mem_inter_iff, Set.mem_iInter]; exact Iff.rfl
    rw [e]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      ((isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const) continuous_const).inter
        (isClosed_le hcost continuous_const))
  have hKb : K ⊆ Set.pi Set.univ fun x => Set.Icc 0 (r0 / w x) := by
    rintro c ⟨h1, -, h3⟩ x -
    refine ⟨h1 x, ?_⟩
    rw [le_div_iff₀ (hw x)]
    exact (Finset.single_le_sum (f := fun x => c x * w x) (fun y _ => mul_nonneg (h1 y) (hw y).le) (Finset.mem_univ x)).trans h3
  have hK : IsCompact K := (isCompact_univ_pi fun x => isCompact_Icc).of_isClosed_subset hKc hKb
  have trans1 : ∀ c : ℤ × B → ℝ, v = ∑ x ∈ Win χ s, c x • dd χ x → ∀ i : B, ∑ x : I, c x.1 * (dd χ x.1) i = v i := fun c h i => by
    rw [h, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort (Win χ s)]; rfl
  have trans2 : ∀ c : ℤ × B → ℝ, ∑ x ∈ Win χ s, c x * (p x.2 * ph χ.order ((x.1 : ℝ) - s)) = cost fun x : I => c x.1 := fun c => by
    rw [← Finset.sum_coe_sort (Win χ s)]
  have hne : (fun x : I => c0 x.1) ∈ K := ⟨fun x => hc0 x.1, trans1 c0 hv0, by rw [← trans2, ← hr0]⟩
  obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn ⟨_, hne⟩ hcost.continuousOn
  let c' : ℤ × B → ℝ := fun x => if h : x ∈ Win χ s then c ⟨x, h⟩ else 0
  have hc' : (fun x : I => c' x.1) = c := funext fun x => by simp only [c']; rw [dite_eq_left x.2]
  have hexp : Exp χ p s v (cost c) := by
    refine ⟨c', fun x => by simp only [c']; split_ifs; exacts [hcK.1 _, le_rfl], ?_, by rw [trans2, hc']⟩
    ext i
    rw [← hcK.2.1 i, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort (Win χ s)]
    exact Finset.sum_congr rfl fun x _ => by rw [← hc']; rfl
  have hl : IsLeast {r | Exp χ p s v r} (cost c) := by
    refine ⟨hexp, ?_⟩
    rintro r ⟨d, hd, hd1, rfl⟩
    rw [trans2]
    by_cases h : cost (fun x : I => d x.1) ≤ r0
    · exact hmin ⟨fun x => hd x.1, trans1 d hd1, h⟩
    · exact hcK.2.2.trans (not_le.1 h).le
  unfold Wt
  rw [hl.csInf_eq]; exact hl

theorem minimum : MINIMUM := by
  intro B W _ _ M _ _ cs hM χ ω hω p hp s
  have ex := fun v hv => exp_ex cs χ hM hω p (s := s) (v := v) hv
  refine ⟨fun v hv => ?_, fun v v' hv hv' => ?_⟩
  · have hl := least cs χ hp (ex v hv)
    refine ⟨hl, fun hne => ?_, fun r hr => ?_⟩
    · obtain ⟨c, hc, h1, h2⟩ := hl.1
      rw [h2]
      by_contra hn
      have h0 := le_antisymm (not_lt.1 hn) (Finset.sum_nonneg fun x hx => mul_nonneg (hc x) (wt_pos cs χ hp hx).le)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hc x) (wt_pos cs χ hp hx).le] at h0
      apply hne
      rw [h1]
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases mul_eq_zero.1 (h0 x hx) with h | h
      · rw [h, zero_smul]
      · exact absurd h (wt_pos cs χ hp hx).ne'
    · rcases hr.eq_or_lt with rfl | hr
      · rw [zero_smul, zero_mul]
        exact le_antisymm (csInf_le (bdd cs χ hp s 0) (exp_zero cs χ p s)) (le_csInf ⟨0, exp_zero cs χ p s⟩ fun r h => exp_nonneg cs χ hp h)
      · have h1 := exp_smul cs χ hl.1 hr.le
        refine le_antisymm (csInf_le (bdd cs χ hp s _) h1) (le_csInf ⟨_, h1⟩ fun q hq => ?_)
        have h2 := exp_smul cs χ hq (inv_nonneg.2 hr.le)
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h2
        have h3 := hl.2 h2
        rwa [inv_mul_eq_div, le_div_iff₀ hr, mul_comm] at h3
  · exact csInf_le (bdd cs χ hp s _) (exp_add cs χ (least cs χ hp (ex v hv)).1 (least cs χ hp (ex v' hv')).1)

include hω in
/-- The vectors `F_s α_i` and `F_s ω_i` are dual. -/
theorem dual (s : ℤ) (i j : B) : ip M (ρr cs (Fs χ s) (simpleRoot i)) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω j)) = if i = j then 1 else 0 := by
  unfold ρr
  rw [ip_rep]; unfold ip; rw [map_smul, smul_eq_mul, hω]
  by_cases h : i = j
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]; norm_num

include hM hω in
/-- The estimate for one root and one coordinate. -/
theorem star {p : B → ℝ} (hp : ∀ i, 0 < p i) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) (i : B) :
    ∃ r, r ≤ p x.2 * ph χ.order ((x.1 : ℝ) - s) ∧
      Exp χ p s (dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i)) r := by
  obtain ⟨hpx, h1, h2⟩ := (mem_Win cs χ).1 hx
  have h2h : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hpos : (0 : ℝ) < χ.order := by positivity
  obtain ⟨-, -, hsym, -, -, hanti⟩ := ratio χ.order h2h
  have w0 := (wt_pos cs χ hp hx).le
  set d' := dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i) with hd'
  -- a root of the frame
  have simp1 : ∀ j, dd χ x = ρr cs (Fs χ s) (simpleRoot j) → ∃ r, r ≤ p x.2 * ph χ.order ((x.1 : ℝ) - s) ∧ Exp χ p s d' r := by
    intro j hj
    by_cases e : j = i
    · refine ⟨0, w0, ?_⟩
      have : d' = 0 := by rw [hd', hj, dual cs χ hω, ite_eq_left e, e, one_smul, sub_self]
      rw [this]; exact exp_zero cs χ p s
    · refine ⟨_, le_rfl, ?_⟩
      have : d' = dd χ x := by rw [hd', hj, dual cs χ hω, ite_eq_right e, zero_smul, sub_zero]
      rw [this]; exact exp_root cs χ p hx
  have crd : ∀ y₀ : ℤ × B, Pl χ y₀ → y₀.2 = i → (y₀.1 = s ∨ y₀.1 = s + 1) → ∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) →
      ip M d' (ll χ ω y) = if y = y₀ then 0 else ip M (dd χ x) (ll χ ω y) := by
    intro y₀ hy₀ hi h0 y hy h
    have e1 : ∀ z : ℤ × B, Pl χ z → (z.1 = s ∨ z.1 = s + 1) → ll χ ω z = ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω z.2) := by
      rintro ⟨t, j⟩ hz (rfl | rfl)
      · rfl
      · exact (Fw cs χ hω hz).symm
    rw [e1 y hy h, hd', ip_sub, ip_smul, dual cs χ hω]
    by_cases e : y = y₀
    · rw [ite_eq_left e, ite_eq_left (by rw [e, hi]), ← hi, e]; ring
    · have hne : i ≠ y.2 := by
        intro h'
        apply e
        refine Prod.ext ?_ (by rw [hi, h'])
        rcases h0 with h0 | h0 <;> rcases h with h | h
        · rw [h, h0]
        · exfalso; have a : Pl χ (s, i) := by rw [← h0, ← hi]; exact hy₀
          have b : Pl χ (s + 1, i) := by rw [← h, h']; exact hy
          exact (pl_iff cs χ s i).1 b a
        · exfalso; have a : Pl χ (s + 1, i) := by rw [← h0, ← hi]; exact hy₀
          have b : Pl χ (s, i) := by rw [← h, h']; exact hy
          exact (pl_iff cs χ s i).1 a b
        · rw [h, h0]
      rw [ite_eq_right e, ite_eq_right hne]; ring
  have hsin : ∀ k : ℝ, 0 < k → k < χ.order → 0 < Real.sin (Real.pi * k / χ.order) := fun k a b =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hpos]; nlinarith [Real.pi_pos])
  have hq : ∀ k k' : ℝ, 0 < k → k ≤ k' → k' < χ.order → ph χ.order k' ≤ ph χ.order k / Real.sin (Real.pi * k / χ.order) * Real.sin (Real.pi * k' / χ.order) := by
    intro k k' a b c
    have := hanti.antitoneOn ⟨a, b.trans_lt c⟩ ⟨a.trans_le b, c⟩ b
    rwa [div_le_iff₀ (hsin k' (a.trans_le b) c)] at this
  by_cases hi : Pl χ (s, i)
  · -- the coordinate at the time `s`
    have hF : ρr cs (Fs χ s) (simpleRoot i) = dd χ (s, i) := rfl
    by_cases hk : x.1 = s
    · refine simp1 x.2 ?_
      unfold dd; rw [hk]
    · obtain ⟨Z, e, hZ, hv⟩ := (remove B W M cs hM χ ω hω s x (s, i) d' hpx hi h1 h2 (crd (s, i) hi rfl (Or.inl rfl))).1 rfl (by omega)
      obtain ⟨L, hL⟩ := form cs χ hP (fun t => Real.sin (Real.pi * ((t : ℝ) - s) / χ.order)) (fun t => by
        push_cast
        rw [show Real.pi * ((t : ℝ) - 1 - s) / χ.order = Real.pi * (t - s) / χ.order - Real.pi / χ.order by ring,
          show Real.pi * ((t : ℝ) + 1 - s) / χ.order = Real.pi * (t - s) / χ.order + Real.pi / χ.order by ring, Real.sin_sub, Real.sin_add]; ring)
      have hx1 : (s : ℝ) + 1 ≤ x.1 := by exact_mod_cast (show s + 1 ≤ x.1 by omega)
      have hx2 : (x.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast h2
      have hLd : L d' = p x.2 * Real.sin (Real.pi * ((x.1 : ℝ) - s) / χ.order) := by
        rw [hd', hF, map_sub, map_smul, hL _ hpx, hL _ hi]; simp
      have hex := exp_sum cs χ (p := p) (s := s) Z (fun z => e z • dd χ z) _ (fun z hz => exp_smul cs χ (exp_root cs χ p ((mem_Win cs χ).2 ⟨(hZ z hz).1, by have := (hZ z hz).2.1; omega, (hZ z hz).2.2.1⟩)) (hZ z hz).2.2.2)
      rw [← hv] at hex
      refine ⟨_, ?_, hex⟩
      have b1 : ∀ z ∈ Z, e z * (p z.2 * ph χ.order ((z.1 : ℝ) - s)) ≤
          ph χ.order ((x.1 : ℝ) - s) / Real.sin (Real.pi * ((x.1 : ℝ) - s) / χ.order) * (e z * L (dd χ z)) := by
        intro z hz
        obtain ⟨a1, a2, a3, a4⟩ := hZ z hz
        have a2' : (x.1 : ℝ) ≤ z.1 := by exact_mod_cast a2
        have a3' : (z.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast a3
        have := hq ((x.1 : ℝ) - s) ((z.1 : ℝ) - s) (by linarith) (by linarith) (by linarith)
        rw [hL z a1]
        calc _ = (e z * p z.2) * ph χ.order ((z.1 : ℝ) - s) := by ring
          _ ≤ (e z * p z.2) * _ := mul_le_mul_of_nonneg_left this (mul_nonneg a4 (hp _).le)
          _ = _ := by ring
      refine (Finset.sum_le_sum b1).trans (le_of_eq ?_)
      have b2 : ∑ z ∈ Z, e z * L (dd χ z) = L d' := by rw [hv, map_sum]; exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      rw [← Finset.mul_sum, b2, hLd]
      have := (hsin ((x.1 : ℝ) - s) (by linarith) (by linarith)).ne'
      rw [div_mul_eq_mul_div, div_eq_iff this]; ring
  · -- the coordinate at the time `s + 1`
    have hi1 : Pl χ (s + 1, i) := (pl_iff cs χ s i).2 hi
    have him : Pl χ (s - 1, i) := (pl_iff' cs χ s i).2 hi
    have hF : ρr cs (Fs χ s) (simpleRoot i) = -dd χ (s - 1, i) := by
      have := dd_succ cs χ (t := s - 1) (i := i) him
      rwa [sub_add_cancel] at this
    by_cases hk : x.1 = s + χ.order - 1
    · obtain ⟨st, hst⟩ := ex_st cs
      refine simp1 (st x.2) ?_
      have hb := pl_hb cs χ hM hst (t := x.1) (i := x.2) hpx
      rw [show x.1 - (χ.order : ℤ) = s - 1 by omega] at hb
      have e1 := dd_succ cs χ (t := s - 1) (i := st x.2) hb
      rw [sub_add_cancel] at e1
      have e2 := dd_h cs χ hM hst (s - 1, st x.2)
      simp only [st_inv cs hst x.2] at e2
      rw [show s - 1 + (χ.order : ℤ) = x.1 by omega] at e2
      exact e2.trans e1.symm
    · obtain ⟨Z, e, hZ, hv⟩ := (remove B W M cs hM χ ω hω s x (s + 1, i) d' hpx hi1 h1 h2 (crd (s + 1, i) hi1 rfl (Or.inr rfl))).2 rfl (by omega)
      obtain ⟨L, hL⟩ := form cs χ hP (fun t => Real.sin (Real.pi * ((t : ℝ) - s + 1) / χ.order)) (fun t => by
        push_cast
        rw [show Real.pi * ((t : ℝ) - 1 - s + 1) / χ.order = Real.pi * (t - s + 1) / χ.order - Real.pi / χ.order by ring,
          show Real.pi * ((t : ℝ) + 1 - s + 1) / χ.order = Real.pi * (t - s + 1) / χ.order + Real.pi / χ.order by ring, Real.sin_sub, Real.sin_add]; ring)
      have hx1 : (s : ℝ) ≤ x.1 := by exact_mod_cast h1
      have hx2 : (x.1 : ℝ) ≤ s + χ.order - 2 := by exact_mod_cast (show x.1 ≤ s + χ.order - 2 by omega)
      have hLd : L d' = p x.2 * Real.sin (Real.pi * ((x.1 : ℝ) - s + 1) / χ.order) := by
        rw [hd', hF, map_sub, map_smul, map_neg, hL _ hpx, hL _ him]; simp
      have refl : ∀ k : ℝ, Real.sin (Real.pi * (χ.order - 1 - k) / χ.order) = Real.sin (Real.pi * (k + 1) / χ.order) := fun k => by
        rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
      have hex := exp_sum cs χ (p := p) (s := s) Z (fun z => e z • dd χ z) _ (fun z hz => exp_smul cs χ (exp_root cs χ p ((mem_Win cs χ).2 ⟨(hZ z hz).1, (hZ z hz).2.1, by have := (hZ z hz).2.2.1; omega⟩)) (hZ z hz).2.2.2)
      rw [← hv] at hex
      refine ⟨_, ?_, hex⟩
      have b1 : ∀ z ∈ Z, e z * (p z.2 * ph χ.order ((z.1 : ℝ) - s)) ≤
          ph χ.order ((x.1 : ℝ) - s) / Real.sin (Real.pi * ((x.1 : ℝ) - s + 1) / χ.order) * (e z * L (dd χ z)) := by
        intro z hz
        obtain ⟨a1, a2, a3, a4⟩ := hZ z hz
        have a2' : (s : ℝ) ≤ z.1 := by exact_mod_cast a2
        have a3' : (z.1 : ℝ) ≤ x.1 := by exact_mod_cast a3
        have := hq (χ.order - 1 - ((x.1 : ℝ) - s)) (χ.order - 1 - ((z.1 : ℝ) - s)) (by linarith) (by linarith) (by linarith)
        rw [← hsym, ← hsym, refl, refl] at this
        rw [hL z a1]
        calc _ = (e z * p z.2) * ph χ.order ((z.1 : ℝ) - s) := by ring
          _ ≤ (e z * p z.2) * _ := mul_le_mul_of_nonneg_left this (mul_nonneg a4 (hp _).le)
          _ = _ := by ring
      refine (Finset.sum_le_sum b1).trans (le_of_eq ?_)
      have b2 : ∑ z ∈ Z, e z * L (dd χ z) = L d' := by rw [hv, map_sum]; exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      rw [← Finset.mul_sum, b2, hLd]
      have := (hsin ((x.1 : ℝ) - s + 1) (by linarith) (by linarith)).ne'
      rw [div_mul_eq_mul_div, div_eq_iff this]; ring

include hM hω in
/-- Lowering one coordinate. -/
theorem lower {p : B → ℝ} (hp : ∀ i, 0 < p i) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) {s : ℤ} {v : B →₀ ℝ} {r : ℝ} (hv : Exp χ p s v r)
    (i : B) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i))) :
    ∃ r', r' ≤ r ∧ Exp χ p s (v - τ • ρr cs (Fs χ s) (simpleRoot i)) r' := by
  rcases h0.eq_or_lt with rfl | hpos
  · exact ⟨r, le_rfl, by rw [zero_smul, sub_zero]; exact hv⟩
  obtain ⟨c, hc, h2, h3⟩ := hv
  set m := ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) with hm
  have hmp : 0 < m := hpos.trans_le h1
  choose q hq hq' using fun x : {x // x ∈ Win χ s} => star cs χ hM hω hp hP x.2 i
  set th := τ / m with hth
  have t0 : 0 ≤ th := by positivity
  have t1 : 0 ≤ 1 - th := by rw [hth, sub_nonneg, div_le_one hmp]; exact h1
  have hex := exp_sum cs χ (p := p) (s := s) (Finset.univ : Finset {x // x ∈ Win χ s}) _ _
    (fun x _ => exp_smul cs χ (exp_add cs χ (exp_smul cs χ (exp_root cs χ p x.2) t1) (exp_smul cs χ (hq' x) t0)) (hc x.1))
  have hex2 : Exp χ p s (v - τ • ρr cs (Fs χ s) (simpleRoot i))
      (∑ x : {x // x ∈ Win χ s}, c x.1 * ((1 - th) * (p x.1.2 * ph χ.order ((x.1.1 : ℝ) - s)) + th * q x)) := by
    convert hex using 1
    have hm2 : m = ∑ x ∈ Win χ s, c x * ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) := by
      rw [hm, h2, ip_sum]; exact Finset.sum_congr rfl fun x _ => ip_smul _ _ _
    have e1 : τ = th * m := by rw [hth, div_mul_cancel₀ _ hmp.ne']
    rw [e1, hm2, h2, Finset.sum_coe_sort (Win χ s) (fun x => c x • ((1 - th) • dd χ x + th • (dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i)))),
      Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by module
  refine ⟨_, ?_, hex2⟩
  rw [h3, ← Finset.sum_coe_sort (Win χ s)]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hc x.1)
  nlinarith [mul_le_mul_of_nonneg_left (hq x) t0]

theorem monotone : MONOTONE := by
  intro B W _ _ M _ _ cs hM χ ω hω p hp hP s v v' hv' hd
  classical
  have hv : Nonneg χ ω s v := fun i => by
    have a := hv' i; have b := hd i
    rw [ip_sub] at b; linarith
  let τ : B → ℝ := fun i => ip M (v - v') (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i))
  have hτ : ∀ i, 0 ≤ τ i := hd
  have hl := least cs χ hp (exp_ex cs χ hM hω p hv)
  have key : ∀ S : Finset B, ∃ r', r' ≤ Wt χ p s v ∧ Exp χ p s (v - ∑ i ∈ S, τ i • ρr cs (Fs χ s) (simpleRoot i)) r' := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨_, le_rfl, by rw [Finset.sum_empty, sub_zero]; exact hl.1⟩
    | insert i S hi ih =>
      obtain ⟨r1, h1, h2⟩ := ih
      have e : ip M (v - ∑ j ∈ S, τ j • ρr cs (Fs χ s) (simpleRoot j)) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) = ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) := by
        rw [ip_sub, ip_sum, Finset.sum_eq_zero, sub_zero]
        intro j hj
        rw [ip_smul, dual cs χ hω, ite_eq_right (by rintro rfl; exact hi hj), mul_zero]
      have h3 : τ i ≤ ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) := by
        have := hv' i
        simp only [τ]; rw [ip_sub]; unfold ρr; linarith
      obtain ⟨r2, h4, h5⟩ := lower cs χ hM hω hp hP h2 i (hτ i) (by rw [e]; exact h3)
      refine ⟨r2, h4.trans h1, ?_⟩
      rw [Finset.sum_insert hi, add_comm (τ i • _), ← sub_sub]; exact h5
  obtain ⟨r', h1, h2⟩ := key Finset.univ
  have e : v - ∑ i, τ i • ρr cs (Fs χ s) (simpleRoot i) = v' := by
    refine coord_ext cs χ hω s fun y hy h => ?_
    have e1 : ll χ ω y = ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω y.2) := by
      obtain ⟨t, j⟩ := y
      rcases h with h | h
      · simp only at h; subst h; rfl
      · simp only at h; subst h; exact (Fw cs χ hω hy).symm
    rw [e1, ip_sub, ip_sum, Finset.sum_eq_single y.2]
    · rw [ip_smul, dual cs χ hω, ite_eq_left rfl]; simp only [τ]; rw [ip_sub]; ring
    · intro j _ hj; rw [ip_smul, dual cs χ hω, ite_eq_right hj, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [e] at h2
  exact (csInf_le (bdd cs χ hp s _) h2).trans h1

theorem unitProof_FANWEIGHT : UNIT_FANWEIGHT := ⟨ratio, lambda, minimum, monotone⟩

end FANWEIGHT
