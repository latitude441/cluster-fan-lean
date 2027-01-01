/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii93u
public import Library.StepsL3s.L3split
public import Library.Base061.RankApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANRHO

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- The vector `l_x` of the place `x = (q, j)`: `x_q ω_j`, where `x_0 = c_false`, `x_1 = 1`, `x_(q+1) = x_q c_(q mod 2)` are the alternating products of the two colour products.
(A place is a pair `(q, j)` such that the colour of `j` is `q mod 2`.) -/
noncomputable def lv (ω : B → B →₀ ℝ) (x : ℕ × B) : B →₀ ℝ := ϱ (xw cs χ x.1) (ω x.2)

/-- Half of the root `d_x` of the place `x = (q, j)`: `d_x = x_q α_j` with `α_j = 2 simpleRoot j`. -/
noncomputable def rt (x : ℕ × B) : B →₀ ℝ := ϱ (xw cs χ x.1) (simpleRoot x.2)

/-- **`X`, with the coefficients `b`, is the carrier of the node `i` at the time `t`**: the elements of `X` are places in the window `[t - h, t + 1]`, they are pairwise
compatible (`⟨d_x, l_y⟩ = 0` for `x ≠ y` and time of `x` ≤ time of `y`), the coefficients are positive, and `l_(t-1,i) - l_(t+1,i) = ∑ b_x l_x`. -/
structure CarrierAt (ω : B → B →₀ ℝ) (t : ℕ) (i : B) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) : Prop where
  win : ∀ x ∈ X, t ≤ x.1 + χ.order ∧ x.1 ≤ t + 1
  plc : ∀ x ∈ X, bit χ x.2 = x.1 % 2
  cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → ⟪rt cs χ x, lv cs χ ω y⟫ = 0
  pos : ∀ x ∈ X, 0 < b x
  eq : lv cs χ ω (t - 1, i) - lv cs χ ω (t + 1, i) = ∑ x ∈ X, b x • lv cs χ ω x

/-- The angle `τ_x θ`, with `τ_x = t + 1 - (time of x)` and `θ = π/(h+2)`. -/
noncomputable def ta {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℕ) (x : ℕ × B) : ℝ := ((t : ℝ) + 1 - x.1) * ang χ

/-- The entry `N_ij` from the carrier `X`, `b` of the node `i` at the time `t`:
`[j joined to i] (cos θ Γ_ij - sin θ ∑_(x in X) b_x cot(τ_x θ) ⟨d_(t,j), l_x⟩) + ∑_(x in X, x = (., j)) sin θ b_x / sin(τ_x θ)`, with `Γ_ij = -2 ⟪simpleRoot i, simpleRoot j⟫`. -/
noncomputable def ent (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  (if i ≠ j ∧ M i j ≠ 2 then
      Real.cos (ang χ) * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin (ang χ) * ∑ x ∈ X, b x * Real.cot (ta χ t x) * ⟪rt cs χ (t, j), lv cs χ ω x⟫
    else 0) +
    ∑ x ∈ X with x.2 = j, Real.sin (ang χ) * b x / Real.sin (ta χ t x)

/-- **`N` is the matrix `N(W)`**: for each node `i` and each time `t ≥ h` such that `(t - 1, i)` is a place, the row `i` of `N` comes from a carrier of `i` at the time `t`. -/
def IsFanMatrix (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) : Prop :=
  ∀ (i : B) (t : ℕ), χ.order ≤ t → bit χ i ≠ t % 2 → ∃ X b, CarrierAt cs χ ω t i X b ∧ ∀ j, N i j = ent cs χ ω t X b i j

end Defs

/--
(1) each node has at each time exactly one carrier, and its places have the times `t - h + 1, …, t - 1`;
(2) there is exactly one matrix `N(W)`; it is the same for both colourings; its entries are `≥ 0`, and `N_ij > 0` if the nodes `i` and `j` are joined;
(3) **if the spectral radius of `N(W)` is greater than `2`, then each convex function on `V ⊕ iV` that is linear on each cone of the doubled cluster fan is linear**;
so no strictly convex function is linear on the cones, and the fan is neither the fan of the faces nor the normal fan of a convex polytope. -/
def UNIT_FANRHO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω →
      (∀ (i : B) (t : ℕ), χ.order ≤ t → bit χ i ≠ t % 2 → ∃ X b, CarrierAt cs χ ω t i X b ∧ (∀ x ∈ X, t + 1 ≤ x.1 + χ.order ∧ x.1 + 1 ≤ t) ∧
        ∀ X' b', CarrierAt cs χ ω t i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧
      (∃! N : Matrix B B ℝ, IsFanMatrix cs χ ω N) ∧
      ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →
        (∀ (χ' : Bicolouring cs) (ω' : B → B →₀ ℝ), IsFundamentalWeights M ω' → IsFanMatrix cs χ' ω' N) ∧
        (∀ i j, 0 ≤ N i j) ∧ (∀ i j, i ≠ j → M i j ≠ 2 → 0 < N i j) ∧
        (2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) → ∀ k, IsDecoration cs χ k →
          (∀ f, LinearOnCones cs χ ω k f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
          (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P)

/-! ## Vectors and roots of the places; the mirror -/

section Bas
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

theorem lv_two (q : ℕ) (j : B) : lv cs χ ω (q + 2, j) = ϱ (χ.prod true * χ.prod false) (lv cs χ ω (q, j)) := by
  unfold lv; rw [xw_two, F16.Glue.geometricRepresentation_mul_apply]

theorem rt_two (q : ℕ) (j : B) : rt cs χ (q + 2, j) = ϱ (χ.prod true * χ.prod false) (rt cs χ (q, j)) := by
  unfold rt; rw [xw_two, F16.Glue.geometricRepresentation_mul_apply]

include hω in
theorem two_rt {q : ℕ} {j : B} (h : bit χ j = q % 2) : (2 : ℝ) • rt cs χ (q, j) = lv cs χ ω (q, j) - lv cs χ ω (q + 2, j) := two_root cs χ hω h

include hω in
theorem pr_same (q : ℕ) (i j : B) : ⟪rt cs χ (q, i), lv cs χ ω (q, j)⟫ = if i = j then 1 else 0 := by
  unfold rt lv; rw [F16.Glue.geometricForm_geometricRepresentation]; exact hω j i

theorem rt_same (q : ℕ) (i j : B) : ⟪rt cs χ (q, i), rt cs χ (q, j)⟫ = ⟪simpleRoot i, simpleRoot j⟫ := by
  unfold rt; rw [F16.Glue.geometricForm_geometricRepresentation]

include hω in
/-- the antisymmetry of the products of roots and vectors -/
theorem antisym {p q : ℕ} {i j : B} (hp : bit χ i = p % 2) (hq : bit χ j = q % 2) : ⟪rt cs χ (p, i), lv cs χ ω (q, j)⟫ = -⟪rt cs χ (q, j), lv cs χ ω (p + 2, i)⟫ := by
  have h1 := congrArg (fun v => ⟪v, lv cs χ ω (q, j)⟫) (two_rt cs χ hω hp)
  have h2 := congrArg (fun v => ⟪v, lv cs χ ω (p + 2, i)⟫) (two_rt cs χ hω hq)
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at h1 h2
  have h3 : ⟪lv cs χ ω (q + 2, j), lv cs χ ω (p + 2, i)⟫ = ⟪lv cs χ ω (q, j), lv cs χ ω (p, i)⟫ := by
    rw [lv_two, lv_two, F16.Glue.geometricForm_geometricRepresentation]
  have h4 := F16.Glue.geometricForm_comm (M := M) (lv cs χ ω (q, j)) (lv cs χ ω (p + 2, i))
  have h5 := F16.Glue.geometricForm_comm (M := M) (lv cs χ ω (q, j)) (lv cs χ ω (p, i))
  linarith

include hω in
theorem form_wt (v : B →₀ ℝ) (j : B) : ⟪v, ω j⟫ = v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, Finsupp.add_apply]
  | single a r =>
    have e : (Finsupp.single a r : B →₀ ℝ) = r • simpleRoot a := by simp [simpleRoot]
    rw [e, map_smul, LinearMap.smul_apply, hω j a]
    simp [simpleRoot, Finsupp.single_apply]

include hω in
theorem wt_inj {i j : B} (h : ω i = ω j) : i = j := by
  by_contra hn
  have h1 := hω i i
  rw [h, hω j i, ite_eq_right hn] at h1
  simp at h1

variable (hM : IsIrreducible M)

theorem ord_pos : 1 ≤ χ.order := orderOf_pos _

theorem gam_pow (q : ℕ) : xw cs χ (2 * χ.order + q) = xw cs χ q := by
  rw [xw_pow, show (χ.prod true * χ.prod false) ^ χ.order = 1 from pow_orderOf_eq_one _, one_mul]

include hM hω in
theorem ord_two : 2 ≤ χ.order := by
  have h1 := ord_pos cs χ
  by_contra h
  obtain ⟨i⟩ := hM.1
  have h2 : χ.order = 1 := by omega
  have h3 := two_rt cs χ hω (j := i) (q := bit χ i) (by have := bit_le χ i; omega)
  have h4 := gam_pow cs χ (bit χ i)
  rw [h2, mul_one, add_comm] at h4
  unfold lv at h3
  simp only [h4, sub_self] at h3
  have h5 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h6 := rt_same cs χ (bit χ i) i i
  rw [h5, F16.Glue.geometricForm_simpleRoot_self] at h6
  simp at h6

include hM hω in
/-- the opposite node -/
theorem star_ex : ∃ st : B → B, (∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0) ∧
    ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j) := by
  choose st h1 h2 using chn_last (cs := cs) (χ := χ) hM hω
  refine ⟨st, h2, fun j q hq => ?_⟩
  have h3 := (chn_chain (cs := cs) (χ := χ) hω j χ.order).up hω χ.order (ord_pos cs χ) le_rfl q (by have := bit_le χ j; omega)
  unfold lv
  rw [h3, h1 j, map_neg, neg_neg]

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hs1 hs2 in
theorem rt_star (j : B) (q : ℕ) (hq : bit χ j = (q + χ.order) % 2) : rt cs χ (q + χ.order, j) = -rt cs χ (q, st j) := by
  have h0 := hs1 j
  have hb := bit_le χ j
  have hb' := bit_le χ (st j)
  have h1 := two_rt cs χ hω (q := q + χ.order) (j := j) hq
  have h2 := two_rt cs χ hω (q := q) (j := st j) (by omega)
  have h3 := hs2 j (q + 2) (by omega)
  rw [show q + 2 + χ.order = q + χ.order + 2 by ring] at h3
  rw [hs2 j q hq, h3] at h1
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  show (2 : ℝ) • rt cs χ (q + χ.order, j) = (2 : ℝ) • (-rt cs χ (q, st j))
  rw [h1, smul_neg, h2]; abel

include hω hs1 hs2 in
theorem st_inj {j j' : B} (h : st j = st j') : j = j' := by
  have h0 := hs1 j
  have h0' := hs1 j'
  have hb := bit_le χ j
  have hb' := bit_le χ j'
  rw [← h] at h0'
  have h1 := hs2 j (bit χ j + χ.order) (by omega)
  have h2 := hs2 j' (bit χ j + χ.order) (by omega)
  rw [← h, ← h1] at h2
  exact (wt_inj hω (F16.Glue.geometricRepresentation_apply_injective cs _ h2)).symm

/-- the mirror of the frame at the time `s + 1` -/
noncomputable def mr (s : ℕ) : W := xw cs χ (s + 1) * (xw cs χ s)⁻¹

theorem cl_sq (l : ℕ) : cl cs χ l * cl cs χ l = 1 := F44.Bridge.prod_mul_self cs χ _

theorem mr_xw (s m : ℕ) (hm : m ≤ s) : mr cs χ s * xw cs χ (s - m) = xw cs χ (s + 1 + m) := by
  induction m with
  | zero => unfold mr; simp
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 : xw cs χ (s - m) = xw cs χ (s - (m + 1)) * cl cs χ (s - (m + 1)) := by
      rw [show s - m = (s - (m + 1)) + 1 by omega]; rfl
    have h3 : xw cs χ (s + 1 + (m + 1)) = xw cs χ (s + 1 + m) * cl cs χ (s - (m + 1)) := by
      rw [cl_mod cs χ (l' := s + 1 + m) (show (s - (m + 1)) % 2 = (s + 1 + m) % 2 by omega)]; rfl
    rw [h3, ← h1, h2, mul_assoc, mul_assoc, cl_sq, mul_one]

theorem mr_sq (s : ℕ) : mr cs χ s * mr cs χ s = 1 := by
  have h : xw cs χ (s + 1) = xw cs χ s * cl cs χ s := rfl
  unfold mr
  rw [h]
  calc xw cs χ s * cl cs χ s * (xw cs χ s)⁻¹ * (xw cs χ s * cl cs χ s * (xw cs χ s)⁻¹) = xw cs χ s * (cl cs χ s * cl cs χ s) * (xw cs χ s)⁻¹ := by group
    _ = 1 := by rw [cl_sq, mul_one, mul_inv_cancel]

theorem mr_mr (s : ℕ) (v : B →₀ ℝ) : ϱ (mr cs χ s) (ϱ (mr cs χ s) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, mr_sq, F16.Glue.geometricRepresentation_one_apply]

include hω in
/-- the mirror maps the vector of a place at the time `q` to the vector of the same node at the time `2 (s + 1) - q` -/
theorem mr_lv (s : ℕ) {q : ℕ} {j : B} (hq : q ≤ 2 * (s + 1)) (hj : bit χ j = q % 2) : ϱ (mr cs χ s) (lv cs χ ω (q, j)) = lv cs χ ω (2 * (s + 1) - q, j) := by
  have low : ∀ {q : ℕ}, q ≤ s → bit χ j = q % 2 → ϱ (mr cs χ s) (lv cs χ ω (q, j)) = lv cs χ ω (2 * (s + 1) - q, j) := by
    intro q h hj
    obtain ⟨m, hm, rfl⟩ : ∃ m, m ≤ s ∧ q = s - m := ⟨s - q, by omega, by omega⟩
    unfold lv
    rw [← F16.Glue.geometricRepresentation_mul_apply, mr_xw cs χ s m hm, show 2 * (s + 1) - (s - m) = (s + 1 + m) + 1 by omega, xw_succ,
      cl_ne cs χ hω (show bit χ j ≠ (s + 1 + m) % 2 by omega)]
  rcases lt_trichotomy q (s + 1) with h | h | h
  · exact low (by omega) hj
  · subst h
    have e : lv cs χ ω (s + 1, j) = ϱ (xw cs χ s) (ω j) := by unfold lv; rw [xw_succ, cl_ne cs χ hω (show bit χ j ≠ s % 2 by omega)]
    rw [show 2 * (s + 1) - (s + 1) = s + 1 by omega]
    conv_lhs => rw [e]
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    have := mr_xw cs χ s 0 (by omega)
    rw [Nat.sub_zero, add_zero] at this
    rw [this]; rfl
  · have h1 := low (q := 2 * (s + 1) - q) (by omega) (by omega)
    rw [show 2 * (s + 1) - (2 * (s + 1) - q) = q by omega] at h1
    rw [← h1, mr_mr]

theorem cl_sr {i : B} {l : ℕ} (h : bit χ i = l % 2) (hω : IsFundamentalWeights M ω) : ϱ (cl cs χ l) (simpleRoot i) = -simpleRoot i := by
  have h1 := cl_root (cs := cs) (χ := χ) hω h
  rw [map_smul, ← smul_neg] at h1
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h1

include hω in
/-- the mirror changes the sign of the roots of the other colour -/
theorem mr_rt (s : ℕ) {j : B} (hj : bit χ j = s % 2) : ϱ (mr cs χ s) (rt cs χ (s + 1, j)) = -rt cs χ (s + 1, j) := by
  have h : xw cs χ (s + 1) = xw cs χ s * cl cs χ s := rfl
  have e : mr cs χ s * xw cs χ (s + 1) = xw cs χ (s + 1) * cl cs χ s := by
    unfold mr; nth_rewrite 2 [h]; group
  unfold rt
  rw [← F16.Glue.geometricRepresentation_mul_apply, e, F16.Glue.geometricRepresentation_mul_apply, cl_sr cs χ hj hω, map_neg]

include hω in
theorem rt_flip (s : ℕ) {j : B} (hj : bit χ j = s % 2) : rt cs χ (s + 1, j) = -rt cs χ (s, j) := by
  unfold rt; rw [xw_succ, cl_sr cs χ hj hω, map_neg]

end Bas

/-! ## The expansion of a vector in the window; the sign -/

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω in
theorem rt_lab {q : ℕ} {j : B} (h : bit χ j = q % 2) : lab cs χ (q / 2) j = rt cs χ (q, j) := lab_xw cs χ hω h

include hω hM in
theorem rt_lev {q : ℕ} {j : B} (hq : q ≤ χ.order + 1) (h : bit χ j = q % 2) : rt cs χ (q, j) ∈ lev χ q := by
  have h1 := lab_lev cs χ hM (q / 2) j (by omega)
  rwa [rt_lab cs χ hω h, show 2 * (q / 2) + bit χ j = q by omega] at h1

include hω hM in
theorem rt_aPos {q : ℕ} {j : B} (hq : q ≤ χ.order + 1) (h : bit χ j = q % 2) : rt cs χ (q, j) ∈ aPos cs := by
  have h1 := lab_ap cs χ hM (q / 2) j (by omega)
  rwa [rt_lab cs χ hω h] at h1

include hω hM in
/-- two places of the window with one root are equal -/
theorem rt_inj {x y : ℕ × B} (hx : x.1 ≤ χ.order + 1) (hy : y.1 ≤ χ.order + 1) (px : bit χ x.2 = x.1 % 2) (py : bit χ y.2 = y.1 % 2) (h : rt cs χ x = rt cs χ y) : x = y := by
  obtain ⟨q, i⟩ := x
  obtain ⟨p, j⟩ := y
  have h1 := HXT41.levIdx_eq cs hM χ hx (rt_lev cs χ hω hM hx px)
  have h2 := HXT41.levIdx_eq cs hM χ hy (rt_lev cs χ hω hM hy py)
  rw [h, h2] at h1
  have h3 : p = q := h1
  subst h3
  have h4 := F16.Glue.geometricRepresentation_apply_injective cs _ h
  have h5 : i = j := root_inj h4
  rw [h5]

include hω hM in
/-- each almost positive root is the root of a place of the window -/
theorem rt_surj {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ x : ℕ × B, x.1 ≤ χ.order + 1 ∧ bit χ x.2 = x.1 % 2 ∧ rt cs χ x = a := by
  have lv : ∀ t, t ≤ χ.order + 1 → ∀ b ∈ lev χ t, ∃ m i, 2 * m + bit χ i = t ∧ b = lab cs χ m i := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht b hb
      rcases Nat.lt_or_ge t 2 with h | h
      · interval_cases t
        · obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ b).1 hb
          exact ⟨0, j, by unfold bit; simp [hj], by rw [lab_zero]; simp [hj]⟩
        · obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_one_iff χ b).1 hb
          exact ⟨0, j, by unfold bit; simp [hj], by rw [lab_zero]; simp [hj]⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        obtain ⟨m, i, h1, h2⟩ := ih s (by omega) (by omega) _ ((HXT42.lev_add_two cs hM χ (by omega) b).1 hb)
        refine ⟨m + 1, i, by omega, ?_⟩
        rw [lab_succ, ← h2, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  obtain ⟨t, ⟨ht, h2⟩, -⟩ := (F44.OptApi.levelsL1_at cs hM χ).2.1 _ ha
  obtain ⟨m, i, h3, h4⟩ := lv t ht _ h2
  have hb := bit_le χ i
  exact ⟨(t, i), ht, by show bit χ i = t % 2; omega, by rw [h4, ← rt_lab cs χ hω (show bit χ i = t % 2 by omega), show t / 2 = m by omega]⟩

include hω hM in
/-- compatibility of two places is an orthogonality -/
theorem compat_pl {x y : ℕ × B} (hxy : x.1 ≤ y.1) (hy : y.1 ≤ χ.order + 1) (px : bit χ x.2 = x.1 % 2) (py : bit χ y.2 = y.1 % 2) :
    Compat χ (rt cs χ x) (rt cs χ y) ↔ ⟪rt cs χ x, lv cs χ ω y⟫ = 0 := by
  obtain ⟨q, i⟩ := x
  obtain ⟨p, j⟩ := y
  rw [F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hM χ) (F49.compat_c1 cs χ) hxy hy (rt_lev cs χ hω hM (hxy.trans hy) px) (rt_lev cs χ hω hM hy py),
    ← rt_lab cs χ hω py, lab_xv cs χ hM hω (p / 2) j (by have : bit χ j = p % 2 := py; have : p ≤ χ.order + 1 := hy; omega), wt_xw cs χ (l := p) py, map_smul, LinearMap.smul_apply, smul_eq_mul,
    F16.Glue.geometricForm_comm]
  show 1 / 2 * ⟪rt cs χ (q, i), lv cs χ ω (p, j)⟫ = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- a set of pairwise compatible places of the window, with positive coefficients -/
structure Pos (ω : B → B →₀ ℝ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) : Prop where
  win : ∀ x ∈ X, x.1 ≤ χ.order + 1
  plc : ∀ x ∈ X, bit χ x.2 = x.1 % 2
  cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → ⟪rt cs χ x, lv cs χ ω y⟫ = 0
  pos : ∀ x ∈ X, 0 < b x

variable {cs χ} in
include hω hM in
theorem Pos.gam {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (P : Pos cs χ ω X b) : X.image (rt cs χ) ∈ gammaC χ := by
  refine mem_gam cs χ (fun a ha => ?_) fun a ha c hc hac => ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact rt_aPos cs χ hω hM (P.win x hx) (P.plc x hx)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    have hne : x ≠ y := fun h => hac (by rw [h])
    rcases le_total x.1 y.1 with h | h
    · exact (compat_pl cs χ hω hM h (P.win y hy) (P.plc x hx) (P.plc y hy)).2 (P.cmp x hx y hy hne h)
    · have h1 := (compat_pl cs χ hω hM h (P.win x hx) (P.plc y hy) (P.plc x hx)).2 (P.cmp y hy x hx hne.symm h)
      have h2 := F44.Bridge.compat_symm cs hM χ (rt_aPos cs χ hω hM (P.win y hy) (P.plc y hy)) (rt_aPos cs χ hω hM (P.win x hx) (P.plc x hx)) hac.symm
      tauto

variable {cs χ} in
include hω hM in
theorem Pos.injOn {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (P : Pos cs χ ω X b) : Set.InjOn (rt cs χ) X := fun x hx y hy h =>
  rt_inj cs χ hω hM (P.win x hx) (P.win y hy) (P.plc x hx) (P.plc y hy) h

variable {cs χ} in
include hω hM in
/-- the expansion in the roots -/
theorem Pos.root {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (P : Pos cs χ ω X b) : ∃ w : (B →₀ ℝ) → ℝ, (∀ x ∈ X, w (rt cs χ x) = 2 * b x) ∧
    ∑ a ∈ X.image (rt cs χ), w a • a = (∑ x ∈ X, b x • lv cs χ ω x) - ϱ (χ.prod true * χ.prod false) (∑ x ∈ X, b x • lv cs χ ω x) := by
  classical
  have hI := P.injOn hω hM
  refine ⟨fun a => ∑ x ∈ X, if rt cs χ x = a then 2 * b x else 0, fun x hx => ?_, ?_⟩
  · beta_reduce
    rw [Finset.sum_eq_single x]
    · simp
    · intro y hy hyx
      rw [ite_eq_right fun h => hyx (hI hy hx h)]
    · intro h; exact absurd hx h
  · rw [Finset.sum_image hI, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have e : (∑ y ∈ X, if rt cs χ y = rt cs χ x then 2 * b y else 0) = 2 * b x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y hy hyx
        rw [ite_eq_right fun h => hyx (hI hy hx h)]
      · intro h; exact absurd hx h
    have h1 := two_rt cs χ hω (q := x.1) (j := x.2) (P.plc x hx)
    rw [lv_two] at h1
    beta_reduce
    rw [e, map_smul, ← smul_sub, mul_comm, mul_smul]
    exact congrArg (fun v => b x • v) h1

include hω hM in
/-- **uniqueness**: a vector has at most one expansion with positive coefficients on pairwise compatible places of the window -/
theorem pos_unique {X X' : Finset (ℕ × B)} {b b' : ℕ × B → ℝ} (P : Pos cs χ ω X b) (P' : Pos cs χ ω X' b') (e : ∑ x ∈ X, b x • lv cs χ ω x = ∑ x ∈ X', b' x • lv cs χ ω x) :
    X = X' ∧ ∀ x ∈ X, b x = b' x := by
  classical
  obtain ⟨w, h1, h2⟩ := P.root hω hM
  obtain ⟨w', h1', h2'⟩ := P'.root hω hM
  rw [e, ← h2'] at h2
  have key := (HXRF.U22tAux.rootFanCarriers3 { B := B, G := W, M := M, cs := cs, chi := χ, irr := hM } (∑ a ∈ X'.image (rt cs χ), w' a • a)).unique
    (y₁ := X.image (rt cs χ)) (y₂ := X'.image (rt cs χ))
    ⟨P.gam hω hM, w, fun a ha => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha; rw [h1 x hx]; exact mul_pos two_pos (P.pos x hx), h2⟩
    ⟨P'.gam hω hM, w', fun a ha => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha; rw [h1' x hx]; exact mul_pos two_pos (P'.pos x hx), rfl⟩
  have sub : ∀ {X X' : Finset (ℕ × B)} {b b' : ℕ × B → ℝ}, Pos cs χ ω X b → Pos cs χ ω X' b' → X.image (rt cs χ) = X'.image (rt cs χ) → X ⊆ X' := by
    intro X X' b b' P P' h x hx
    have h3 : rt cs χ x ∈ X'.image (rt cs χ) := by rw [← h]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h3
    rwa [← rt_inj cs χ hω hM (P'.win y hy) (P.win x hx) (P'.plc y hy) (P.plc x hx) hyx]
  have hX : X = X' := Finset.Subset.antisymm (sub P P' key) (sub P' P key.symm)
  refine ⟨hX, fun x hx => ?_⟩
  have li := F61.RankApi.face_roots_indep cs χ _ (P.gam hω hM)
  have e3 : ∑ a ∈ X.image (rt cs χ), (w a - w' a) • a = 0 := by
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, h2, key, sub_self]
  rw [← Finset.sum_coe_sort] at e3
  have e4 := Fintype.linearIndependent_iff.1 li (fun a => w a - w' a) e3 ⟨_, Finset.mem_image_of_mem _ hx⟩
  have h5 := h1 x hx
  have h6 := h1' x (hX ▸ hx)
  have e5 : w (rt cs χ x) - w' (rt cs χ x) = 0 := e4
  linarith

include hω hM in
/-- **existence** of the expansion -/
theorem pos_exists (v : B →₀ ℝ) : ∃ (X : Finset (ℕ × B)) (b : ℕ × B → ℝ), Pos cs χ ω X b ∧ v = ∑ x ∈ X, b x • lv cs χ ω x := by
  classical
  obtain ⟨T, ⟨hT, w, hw, he⟩, -⟩ := HXRF.U22tAux.rootFanCarriers3 { B := B, G := W, M := M, cs := cs, chi := χ, irr := hM } (v - ϱ (χ.prod true * χ.prod false) v)
  have hT' := (F16.CpfApi.mem_gammaC_iff χ T).1 hT
  haveI : Nonempty B := hM.1
  choose! f f1 f2 f3 using fun (a : B →₀ ℝ) (ha : a ∈ aPos cs) => rt_surj cs χ hω hM ha
  have fI : Set.InjOn f T := fun a ha c hc h => by rw [← f3 a (hT'.1 ha), ← f3 c (hT'.1 hc), h]
  have P : Pos cs χ ω (T.image f) fun x => w (rt cs χ x) / 2 := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy hle => ?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact f1 a (hT'.1 ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact f2 a (hT'.1 ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      refine (compat_pl cs χ hω hM hle (f1 c (hT'.1 hc)) (f2 a (hT'.1 ha)) (f2 c (hT'.1 hc))).1 ?_
      rw [f3 a (hT'.1 ha), f3 c (hT'.1 hc)]
      exact hT'.2 a ha c hc fun h => hxy (by rw [h])
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rw [f3 a (hT'.1 ha)]; exact half_pos (hw a ha)
  refine ⟨_, _, P, ?_⟩
  obtain ⟨w', h1, h2⟩ := P.root hω hM
  have e1 : (T.image f).image (rt cs χ) = T := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := T)]
    exact Finset.image_congr fun a ha => f3 a (hT'.1 ha)
  rw [e1] at h2
  have e2 : ∑ a ∈ T, w' a • a = ∑ a ∈ T, w a • a := Finset.sum_congr rfl fun a ha => by
    have := h1 (f a) (Finset.mem_image_of_mem _ ha)
    rw [f3 a (hT'.1 ha)] at this
    rw [this]; congr 1; ring
  rw [e2, he] at h2
  apply (F16.one_sub_cox_bijective cs χ).1.1
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  exact h2

/-! ### signs -/

include hω hM in
/-- **the sign**: the product of the root of a place and the vector of an earlier place is nonnegative -/
theorem sgn {x y : ℕ × B} (px : bit χ x.2 = x.1 % 2) (py : bit χ y.2 = y.1 % 2) (h1 : y.1 < x.1) (h2 : x.1 + 1 ≤ y.1 + χ.order) : 0 ≤ ⟪rt cs χ x, lv cs χ ω y⟫ := by
  obtain ⟨p, i⟩ := x
  obtain ⟨q, k⟩ := y
  dsimp only at px py h1 h2
  have hk := bit_le χ k
  have hp : ∀ {n : ℕ} {j : B} (k : B), 1 ≤ n → n ≤ χ.order → bit χ j = n % 2 → 0 ≤ rt cs χ (n, j) k := by
    intro n j k h1 h2 hj
    have h3 := F72.Lev.lev_pos cs hM χ (rt_lev cs χ hω hM (by omega) hj) h1 h2
    exact h3.2 k
  obtain ⟨m, d, hd, e1, e2⟩ : ∃ m d, 1 ≤ d ∧ q = 2 * m + bit χ k ∧ p = 2 * m + (bit χ k + d) := ⟨q / 2, p - q, by omega, by omega, by omega⟩
  have e3 : ⟪rt cs χ (p, i), lv cs χ ω (q, k)⟫ = ⟪rt cs χ (bit χ k + d, i), lv cs χ ω (bit χ k, k)⟫ := by
    unfold rt lv
    rw [e1, e2, xw_pow, xw_pow, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricForm_geometricRepresentation]
  rw [e3]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with h | h
  · rw [h, zero_add, antisym cs χ hω (p := d) (q := 0) (by omega) (by omega)]
    have h3 : rt cs χ (0, k) = -simpleRoot k := by
      have hc : χ.colour k = false := by unfold bit at h; revert h; cases χ.colour k <;> simp
      rw [← rt_lab cs χ hω (q := 0) (by omega), lab_zero, hc]; rfl
    have hc : χ.colour k = false := by unfold bit at h; revert h; cases χ.colour k <;> simp
    have h4 := F48.EdgeAux.apply_white_eq_form_xv cs χ hc (rt cs χ (d + 2, i))
    rw [← rt_lab cs χ hω (q := d + 2) (by omega), lab_xv cs χ hM hω ((d + 2) / 2) i (by omega), wt_xw cs χ (l := d + 2) (by omega), rt_lab cs χ hω (q := d + 2) (by omega), map_smul, smul_eq_mul] at h4
    rw [h3, map_neg, LinearMap.neg_apply, neg_neg]
    have h5 : ⟪simpleRoot k, lv cs χ ω (d + 2, i)⟫ = rt cs χ (d + 2, i) k := by
      rw [h4]; unfold lv; ring
    rw [h5]
    rcases Nat.lt_or_ge (d + 2) (χ.order + 1) with h6 | h6
    · exact hp k (by omega) (by omega) (by omega)
    · have h7 : d + 2 = χ.order + 1 := by omega
      have h8 := rt_lev cs χ hω hM (q := d + 2) (j := i) (by omega) (by omega)
      rw [h7] at h8 ⊢
      obtain ⟨j, hj, e⟩ := (HXT97.lev_top_iff cs hM χ _).1 h8
      have hne : j ≠ k := fun h => by rw [h, hc] at hj; simp at hj
      rw [e]; simp [simpleRoot, Finsupp.single_apply, hne]
  · rw [h]
    have h3 : lv cs χ ω (1, k) = ω k := by unfold lv; rw [xw_one, F16.Glue.geometricRepresentation_one_apply]
    rw [h3, form_wt hω]
    exact hp k (by omega) (by omega) (by omega)

end Fan

/-! ## Lemma 1: the carrier -/

section Lem1
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω in
/-- no place of a carrier has the time `t + 1` (Lemma 1, part (i)) -/
theorem CarrierAt.no_top {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) : ∀ x ∈ X, x.1 ≠ s + 2 := by
  rintro ⟨q, k⟩ hx rfl
  have pk : bit χ k = (s + 2) % 2 := C.plc _ hx
  have h1 := congrArg (fun v => ⟪rt cs χ (s, k), v⟫) C.eq
  simp only [Nat.add_sub_cancel, map_sub, map_sum, map_smul, smul_eq_mul] at h1
  rw [pr_same cs χ hω, antisym cs χ hω (p := s) (q := s + 1 + 1) (i := k) (j := i) (by omega) (by omega), pr_same cs χ hω, Finset.sum_eq_single (s + 2, k)] at h1
  · rw [antisym cs χ hω (p := s) (q := s + 2) (i := k) (j := k) (by omega) (by omega), pr_same cs χ hω, ite_eq_left rfl] at h1
    have h2 := C.pos _ hx
    have h3 : (0 : ℝ) ≤ if k = i then 1 else 0 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ if i = k then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · rintro ⟨p, j⟩ hy hne
    have pj : bit χ j = p % 2 := C.plc _ hy
    have := (C.win _ hy).2
    rw [antisym cs χ hω (p := s) (q := p) (i := k) (j := j) (by omega) pj, C.cmp _ hy _ hx hne (by simpa using this), neg_zero, mul_zero]
  · intro h; exact absurd hx h

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hs1 hs2 in
theorem st_st (j : B) : st (st j) = j := by
  have h0 := hs1 j
  have h0' := hs1 (st j)
  have hb := bit_le χ j
  have hb' := bit_le χ (st j)
  have h1 := hs2 j (bit χ j + χ.order) (by omega)
  have h2 := hs2 (st j) (bit χ j) (by omega)
  have h3 : lv cs χ ω (bit χ j + χ.order + χ.order, j) = lv cs χ ω (bit χ j, j) := by
    unfold lv; rw [show bit χ j + χ.order + χ.order = 2 * χ.order + bit χ j by ring, gam_pow]
  rw [h2, h3, neg_neg] at h1
  exact (wt_inj hω (F16.Glue.geometricRepresentation_apply_injective cs _ h1)).symm

include hω hM hs1 hs2 in
/-- the expansion of the root `d (h, i)` in the first window has no place at the time `0` -/
theorem no_bot {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (P : Pos cs χ ω X b) (hi : bit χ i = χ.order % 2)
    (e : lv cs χ ω (χ.order, i) - lv cs χ ω (χ.order + 2, i) = ∑ x ∈ X, b x • lv cs χ ω x) : ∀ x ∈ X, x.1 ≠ 0 := by
  rintro ⟨q, k⟩ hx rfl
  have pk : bit χ k = 0 % 2 := P.plc _ hx
  have h0 := hs1 i
  have hb' := bit_le χ (st i)
  have e1 := hs2 i 0 (by rw [zero_add]; exact hi)
  have e2 := hs2 i 2 (by omega)
  rw [zero_add] at e1
  rw [e1, show χ.order + 2 = 2 + χ.order by ring, e2] at e
  have h1 := congrArg (fun v => ⟪rt cs χ (0, k), v⟫) e
  simp only [map_sub, map_neg, map_sum, map_smul, smul_eq_mul] at h1
  rw [pr_same cs χ hω, antisym cs χ hω (p := 0) (q := 2) (i := k) (j := st i) (by omega) (by omega), pr_same cs χ hω, Finset.sum_eq_single (0, k)] at h1
  · rw [pr_same cs χ hω, ite_eq_left rfl] at h1
    have h2 := P.pos _ hx
    have h3 : (0 : ℝ) ≤ if k = st i then 1 else 0 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ if st i = k then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · rintro ⟨p, j⟩ hy hne
    rw [P.cmp _ hx _ hy hne.symm (Nat.zero_le _), mul_zero]
  · intro h; exact absurd hx h

include hω in
theorem CarrierAt.toPos {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) : Pos cs χ ω X b where
  win x hx := by have h1 := C.no_top hω hi x hx; have h2 := (C.win x hx).2; omega
  plc := C.plc
  cmp := C.cmp
  pos := C.pos

include hω hM in
/-- the carrier exists at the first times -/
theorem carrier_ex {s : ℕ} {i : B} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) : ∃ X b, CarrierAt cs χ ω (s + 1) i X b := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨X, b, P, e⟩ := pos_exists cs χ hω hM (lv cs χ ω (s, i) - lv cs χ ω (s + 2, i))
  refine ⟨X, b, fun x hx => ?_, P.plc, P.cmp, P.pos, e⟩
  have h1 := P.win x hx
  rcases Nat.lt_or_ge s χ.order with h | h
  · omega
  · obtain rfl : s = χ.order := by omega
    have := no_bot hω hM hs1 hs2 P hi e x hx
    omega

include hω hM in
theorem carrier_unique {s : ℕ} {i : B} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) {X X' : Finset (ℕ × B)} {b b' : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b)
    (C' : CarrierAt cs χ ω (s + 1) i X' b') : X = X' ∧ ∀ x ∈ X, b x = b' x :=
  pos_unique cs χ hω hM (C.toPos hω hi hs) (C'.toPos hω hi hs) (C.eq.symm.trans C'.eq)

/-- the mirror on the places: `(q, j)` goes to `(2 t - h - q, j*)`, `t = s + 1` -/
noncomputable def mir (χ : Bicolouring cs) (st : B → B) (s : ℕ) (x : ℕ × B) : ℕ × B := (2 * (s + 1) - χ.order - x.1, st x.2)

include hω hM hs1 hs2 in
/-- **the mirror maps a carrier to itself** (Lemma 1, part (ii)) -/
theorem CarrierAt.mirror {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    (∀ x ∈ X, mir χ st s x ∈ X) ∧ (∀ x ∈ X, b (mir χ st s x) = b x) ∧ (∀ x ∈ X, mir χ st s (mir χ st s x) = x) ∧
      (∀ x ∈ X, lv cs χ ω (mir χ st s x) = -ϱ (mr cs χ s) (lv cs χ ω x)) ∧ ∀ x ∈ X, rt cs χ (mir χ st s x) = -rt cs χ (2 * (s + 1) - x.1, x.2) := by
  classical
  have h2 := ord_two cs χ hω hM
  have hw : ∀ x ∈ X, s + 1 ≤ x.1 + χ.order ∧ x.1 ≤ s + 1 := fun x hx => by
    have h1 := C.no_top hω hi x hx; have h2 := C.win x hx; omega
  have m2 : ∀ x ∈ X, mir χ st s (mir χ st s x) = x := fun x hx => by
    have := hw x hx
    unfold mir
    exact Prod.ext (by show 2 * (s + 1) - χ.order - (2 * (s + 1) - χ.order - x.1) = x.1; omega) (st_st hω hs1 hs2 x.2)
  have l1 : ∀ x ∈ X, lv cs χ ω (mir χ st s x) = -ϱ (mr cs χ s) (lv cs χ ω x) := fun x hx => by
    have h3 := hw x hx
    have h4 := C.plc x hx
    have h5 := hs2 x.2 (2 * (s + 1) - χ.order - x.1) (by omega)
    rw [show 2 * (s + 1) - χ.order - x.1 + χ.order = 2 * (s + 1) - x.1 by omega] at h5
    have h6 := mr_lv cs χ hω s (q := x.1) (j := x.2) (by omega) h4
    show lv cs χ ω (2 * (s + 1) - χ.order - x.1, st x.2) = -ϱ (mr cs χ s) (lv cs χ ω (x.1, x.2))
    rw [h6, h5, neg_neg]
  have r1 : ∀ x ∈ X, rt cs χ (mir χ st s x) = -rt cs χ (2 * (s + 1) - x.1, x.2) := fun x hx => by
    have h3 := hw x hx
    have h4 := C.plc x hx
    have h5 := rt_star cs χ hω hs1 hs2 x.2 (2 * (s + 1) - χ.order - x.1) (by omega)
    rw [show 2 * (s + 1) - χ.order - x.1 + χ.order = 2 * (s + 1) - x.1 by omega] at h5
    rw [h5, neg_neg]; rfl
  have mI : Set.InjOn (mir χ st s) X := fun x hx y hy h => by rw [← m2 x hx, ← m2 y hy, h]
  have P' : Pos cs χ ω (X.image (mir χ st s)) (fun x => b (mir χ st s x)) := by
    refine ⟨fun x' hx' => ?_, fun x' hx' => ?_, fun x' hx' y' hy' hne hle => ?_, fun x' hx' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have := hw x hx
      show 2 * (s + 1) - χ.order - x.1 ≤ χ.order + 1; omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have h3 := hw x hx
      have h4 := C.plc x hx
      have h5 := hs1 x.2
      have h6 := bit_le χ (st x.2)
      show bit χ (st x.2) = (2 * (s + 1) - χ.order - x.1) % 2; omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have hxy : y ≠ x := fun h => hne (by rw [h])
      have h3 := hw x hx
      have h4 := hw y hy
      have px := C.plc x hx
      have py := C.plc y hy
      have hle' : y.1 ≤ x.1 := by
        have : 2 * (s + 1) - χ.order - x.1 ≤ 2 * (s + 1) - χ.order - y.1 := hle
        omega
      have h5 := C.cmp y hy x hx hxy hle'
      rw [r1 x hx, l1 y hy, mr_lv cs χ hω s (q := y.1) (j := y.2) (by omega) py, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      have e1 := congrArg (fun v => ⟪v, lv cs χ ω (2 * (s + 1) - y.1, y.2)⟫) (two_rt cs χ hω (q := 2 * (s + 1) - x.1) (j := x.2) (by omega))
      have e2 := congrArg (fun v => ⟪v, lv cs χ ω x⟫) (two_rt cs χ hω (q := y.1) (j := y.2) py)
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at e1 e2
      have e3 : ⟪lv cs χ ω (2 * (s + 1) - x.1, x.2), lv cs χ ω (2 * (s + 1) - y.1, y.2)⟫ = ⟪lv cs χ ω (x.1, x.2), lv cs χ ω (y.1, y.2)⟫ := by
        rw [← mr_lv cs χ hω s (q := x.1) (j := x.2) (by omega) px, ← mr_lv cs χ hω s (q := y.1) (j := y.2) (by omega) py, F16.Glue.geometricForm_geometricRepresentation]
      have e4 : ⟪lv cs χ ω (2 * (s + 1) - x.1 + 2, x.2), lv cs χ ω (2 * (s + 1) - y.1, y.2)⟫ = ⟪lv cs χ ω (x.1, x.2), lv cs χ ω (y.1 + 2, y.2)⟫ := by
        rw [show 2 * (s + 1) - y.1 = (2 * (s + 1) - (y.1 + 2)) + 2 by omega, lv_two, lv_two, F16.Glue.geometricForm_geometricRepresentation,
          ← mr_lv cs χ hω s (q := x.1) (j := x.2) (by omega) px, ← mr_lv cs χ hω s (q := y.1 + 2) (j := y.2) (by omega) (by omega), F16.Glue.geometricForm_geometricRepresentation]
      have e5 := F16.Glue.geometricForm_comm (M := M) (lv cs χ ω (x.1, x.2)) (lv cs χ ω (y.1, y.2))
      have e6 := F16.Glue.geometricForm_comm (M := M) (lv cs χ ω (x.1, x.2)) (lv cs χ ω (y.1 + 2, y.2))
      have e7 : ⟪rt cs χ (y.1, y.2), lv cs χ ω x⟫ = 0 := h5
      rw [e7] at e2
      have e8 : 2 * ⟪rt cs χ (2 * (s + 1) - x.1, x.2), lv cs χ ω (2 * (s + 1) - y.1, y.2)⟫ = 0 := by
        rw [e1, e3, e4, e5, e6]; exact e2.symm.trans (mul_zero 2)
      linarith
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      show 0 < b (mir χ st s (mir χ st s x))
      rw [m2 x hx]; exact C.pos x hx
  have e : ∑ x ∈ X, b x • lv cs χ ω x = ∑ x ∈ X.image (mir χ st s), b (mir χ st s x) • lv cs χ ω x := by
    rw [Finset.sum_image mI]
    have e1 : ∑ x ∈ X, b (mir χ st s (mir χ st s x)) • lv cs χ ω (mir χ st s x) = -ϱ (mr cs χ s) (∑ x ∈ X, b x • lv cs χ ω x) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [m2 x hx, l1 x hx, map_smul, smul_neg]
    rw [e1, ← C.eq, map_sub, Nat.add_sub_cancel, mr_lv cs χ hω s (q := s) (j := i) (by omega) hi, mr_lv cs χ hω s (q := s + 1 + 1) (j := i) (by omega) (by omega),
      show 2 * (s + 1) - s = s + 1 + 1 by omega, show 2 * (s + 1) - (s + 1 + 1) = s by omega, neg_sub]
  obtain ⟨u1, u2⟩ := pos_unique cs χ hω hM (C.toPos hω hi hs) P' e
  exact ⟨fun x hx => by rw [u1]; exact Finset.mem_image_of_mem _ hx, fun x hx => (u2 x hx).symm, m2, l1, r1⟩

include hω hM in
/-- **Lemma 1**: each place of a carrier has a time between `t - h + 1` and `t - 1` -/
theorem CarrierAt.times {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    ∀ x ∈ X, s + 2 ≤ x.1 + χ.order ∧ x.1 ≤ s := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨m1, -, -, -, r1⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
  have h2 := ord_two cs χ hω hM
  have key : ∀ x ∈ X, x.1 ≠ s + 1 := fun x hx h => by
    have h3 : (mir χ st s x).1 = s + 1 - χ.order := by show 2 * (s + 1) - χ.order - x.1 = _; omega
    have h4 := C.cmp _ (m1 x hx) x hx (fun h' => by rw [h'] at h3; omega) (by rw [h3, h]; omega)
    rw [r1 x hx, map_neg, LinearMap.neg_apply, show 2 * (s + 1) - x.1 = x.1 by omega] at h4
    have h5 := pr_same cs χ hω x.1 x.2 x.2
    rw [ite_eq_left rfl] at h5
    have h6 : ⟪rt cs χ (x.1, x.2), lv cs χ ω x⟫ = 1 := h5
    rw [h6] at h4; norm_num at h4
  intro x hx
  have h1 := C.no_top hω hi x hx
  have h3 := C.win x hx
  have h4 := key x hx
  have h5 := key _ (m1 x hx)
  have h6 : (mir χ st s x).1 = 2 * (s + 1) - χ.order - x.1 := rfl
  omega

end Lem1

/-! ## Lemma 2: the coefficients of a row -/

section Row
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω in
/-- the expansion of a vector in a frame -/
theorem frame (t : ℕ) (v : B →₀ ℝ) : v = ∑ j, ⟪rt cs χ (t, j), v⟫ • lv cs χ ω (t, j) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = ϱ (xw cs χ t) w := ⟨ϱ (xw cs χ t)⁻¹ v, (F16.Glue.geometricRepresentation_apply_inv_apply cs _ v).symm⟩
  conv_lhs => rw [expand cs hω w, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rt lv
  rw [F16.Glue.geometricForm_geometricRepresentation, map_smul]

/-- the vector `sum b_x cot (τ_x θ) l_x` -/
noncomputable def wv (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) : B →₀ ℝ := ∑ x ∈ X, (b x * Real.cot (ta χ t x)) • lv cs χ ω x

theorem cot_mirror (t : ℕ) (x : ℕ × B) (y : ℕ × B) (h : (y.1 : ℝ) = 2 * t - χ.order - x.1) : Real.cot (ta χ t y) = -Real.cot (ta χ t x) := by
  have e : ta χ t y = Real.pi - ta χ t x := by
    unfold ta; rw [h, ← ang_mul χ]; ring
  rw [e, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

include hω hM in
/-- the vector `sum b_x cot (τ_x θ) l_x` is orthogonal to the roots of the colour of `i` -/
theorem CarrierAt.wv_perp {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    {j : B} (hj : bit χ j = s % 2) : ⟪rt cs χ (s + 1, j), wv χ ω (s + 1) X b⟫ = 0 := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨m1, m2, m3, l1, -⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
  have hT := C.times hω hM hi hs hs'
  have fixed : ϱ (mr cs χ s) (wv χ ω (s + 1) X b) = wv χ ω (s + 1) X b := by
    unfold wv
    rw [map_sum]
    refine Finset.sum_nbij' (mir χ st s) (mir χ st s) m1 m1 m3 m3 fun x hx => ?_
    have h1 := hT x hx
    have h2 : (((mir χ st s x).1 : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) - χ.order - x.1 := by
      show ((2 * (s + 1) - χ.order - x.1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [cot_mirror (s + 1) x _ h2, m2 x hx, l1 x hx, map_smul, mul_neg, neg_smul, smul_neg, neg_neg]
  have h3 := F16.Glue.geometricForm_geometricRepresentation cs (mr cs χ s) (rt cs χ (s + 1, j)) (wv χ ω (s + 1) X b)
  rw [fixed, mr_rt cs χ hω s hj, map_neg, LinearMap.neg_apply] at h3
  linarith

include hω in
theorem up_eq {s : ℕ} {i j : B} (hi : bit χ i = s % 2) : ⟪rt cs χ (s + 1, j), lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)⟫ = if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫) := by
  have h1 := two_rt cs χ hω (q := s) (j := i) hi
  have h2 := rt_flip cs χ hω s hi
  have h3 : lv cs χ ω (s + 2, i) = ϱ (xw cs χ (s + 1)) (ω i) := by
    unfold lv; rw [show s + 2 = (s + 1) + 1 from rfl, xw_succ, cl_ne cs χ hω (show bit χ i ≠ (s + 1) % 2 by omega)]
  have h4 : lv cs χ ω (s, i) + lv cs χ ω (s + 2, i) = (2 : ℝ) • lv cs χ ω (s + 2, i) - (2 : ℝ) • rt cs χ (s + 1, i) := by
    rw [h2, smul_neg, h1, two_smul]; abel
  have h5 : ⟪rt cs χ (s + 1, j), lv cs χ ω (s + 2, i)⟫ = if j = i then 1 else 0 := by
    rw [h3]; exact pr_same cs χ hω (s + 1) j i
  rw [h4, map_sub, map_smul, map_smul, h5, rt_same, smul_eq_mul, smul_eq_mul, F16.Glue.geometricForm_comm (simpleRoot j)]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm, h, F16.Glue.geometricForm_simpleRoot_self]; norm_num
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; ring

include hω in
theorem CarrierAt.pair {s : ℕ} {i j : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) :
    ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ = -(2 * ⟪simpleRoot i, simpleRoot j⟫) := by
  have h1 := two_rt cs χ hω (q := s) (j := i) hi
  have h2 := rt_flip cs χ hω s hi
  have h3 := congrArg (fun v => ⟪rt cs χ (s + 1, j), v⟫) C.eq
  simp only [Nat.add_sub_cancel, map_sum, map_smul, smul_eq_mul] at h3
  rw [← h3, show s + 1 + 1 = s + 2 from rfl, ← h1, show rt cs χ (s, i) = -rt cs χ (s + 1, i) by rw [h2, neg_neg], smul_neg, map_neg, map_smul, rt_same, smul_eq_mul,
    F16.Glue.geometricForm_comm (simpleRoot j)]

/-- the coefficient of `l_(t,j)` in the relation of a row -/
noncomputable def pc (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  ⟪rt cs χ (s + 1, j), Real.cos (ang χ) • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin (ang χ) • wv χ ω (s + 1) X b⟫

theorem sin_ta {s : ℕ} {x : ℕ × B} (h1 : s + 2 ≤ x.1 + χ.order) (h2 : x.1 ≤ s) : 0 < Real.sin (ta χ (s + 1) x) ∧ 0 < Real.sin (ta χ (s + 1) x - ang χ) := by
  have h1' : ((s : ℝ) + 2) ≤ x.1 + χ.order := by exact_mod_cast h1
  have h2' : (x.1 : ℝ) ≤ s := by exact_mod_cast h2
  have ha := ang_pos χ
  have hL := ang_mul χ
  constructor
  · refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · unfold ta; push_cast; exact mul_pos (by linarith) ha
    · unfold ta; rw [← hL]; push_cast; exact mul_lt_mul_of_pos_right (by linarith) ha
  · have e : ta χ (s + 1) x - ang χ = ((s : ℝ) + 1 - x.1) * ang χ := by unfold ta; push_cast; ring
    rw [e]
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact mul_pos (by linarith) ha
    · rw [← hL]; exact mul_lt_mul_of_pos_right (by linarith) ha

include hω hM in
/-- the coefficients of the relation of a row -/
theorem CarrierAt.pc_eq {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    (bit χ j = s % 2 → pc χ ω s X b i j = 0) ∧ 0 ≤ pc χ ω s X b i j ∧ (i ≠ j ∧ M i j ≠ 2 → 0 < pc χ ω s X b i j) ∧
      pc χ ω s X b i j = if i ≠ j ∧ M i j ≠ 2 then
        Real.cos (ang χ) * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin (ang χ) * ∑ x ∈ X, b x * Real.cot (ta χ (s + 1) x) * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ else 0 := by
  have hT := C.times hω hM hi hs hs'
  have e0 : pc χ ω s X b i j = Real.cos (ang χ) * (if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫)) - Real.sin (ang χ) * ⟪rt cs χ (s + 1, j), wv χ ω (s + 1) X b⟫ := by
    unfold pc; rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul]
  have e1 : ⟪rt cs χ (s + 1, j), wv χ ω (s + 1) X b⟫ = ∑ x ∈ X, b x * Real.cot (ta χ (s + 1) x) * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := by
    unfold wv; rw [map_sum]; simp only [map_smul, smul_eq_mul]
  have same : bit χ j = s % 2 → pc χ ω s X b i j = 0 ∧ ¬ (i ≠ j ∧ M i j ≠ 2) := by
    intro hj
    have hc : χ.colour i = χ.colour j := by
      rw [(col_iff cs χ i s).2 hi, (col_iff cs χ j s).2 hj]
    refine ⟨?_, fun h => h.2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h.1 hc)⟩
    rw [e0, C.wv_perp hω hM hi hs hs' hj]
    by_cases h : i = j
    · rw [ite_eq_left h]; ring
    · rw [ite_eq_right h, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hc]; ring
  by_cases hj : bit χ j = s % 2
  · obtain ⟨h1, h2⟩ := same hj
    exact ⟨fun _ => h1, h1.ge, fun h => absurd h h2, by rw [h1, ite_eq_right h2]⟩
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    have g0 : ∀ x ∈ X, 0 ≤ ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => by
      have h1 := hT x hx
      have h2 := bit_le χ j
      exact sgn cs χ hω hM (x := (s + 1, j)) (y := x) (by show bit χ j = (s + 1) % 2; omega) (C.plc x hx) (by show x.1 < s + 1; omega) (by show s + 1 + 1 ≤ _; omega)
    have P := C.pair hω (j := j) hi
    have e2 : pc χ ω s X b i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ * (Real.sin (ta χ (s + 1) x - ang χ) / Real.sin (ta χ (s + 1) x)) := by
      rw [e0, e1, ite_eq_right hij, ← P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 := (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1
      rw [Real.sin_sub, Real.cot_eq_cos_div_sin]
      field_simp
    have pos : ∀ x ∈ X, 0 ≤ b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => mul_nonneg (C.pos x hx).le (g0 x hx)
    have rat : ∀ x ∈ X, 0 < Real.sin (ta χ (s + 1) x - ang χ) / Real.sin (ta χ (s + 1) x) := fun x hx => by
      have h1 := sin_ta (χ := χ) (hT x hx).1 (hT x hx).2
      exact div_pos h1.2 h1.1
    have nn : 0 ≤ pc χ ω s X b i j := by
      rw [e2]; exact Finset.sum_nonneg fun x hx => mul_nonneg (pos x hx) (rat x hx).le
    refine ⟨fun h => absurd h hj, nn, fun h => ?_, ?_⟩
    · refine lt_of_le_of_ne nn fun h0 => ?_
      rw [e2] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (pos x hx) (rat x hx).le).1 h0.symm
      have h2 : ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ = 0 := Finset.sum_eq_zero fun x hx => (mul_eq_zero.1 (h1 x hx)).resolve_right (rat x hx).ne'
      rw [P] at h2
      have h3 : ⟪simpleRoot i, simpleRoot j⟫ < 0 := by
        rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
        have h4 := F16.Glue.coxeterMatrix_ne_zero cs i j
        have h5 : M i j ≠ 1 := M.off_diagonal i j hij
        have h6 : 3 ≤ M i j := by have := h.2; omega
        have h7 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast h6
        have h9 := Real.pi_pos
        have h10 : 0 < Real.pi / M i j := by positivity
        have h11 : Real.pi / M i j < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
        have h8 : 0 < Real.cos (Real.pi / M i j) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h11⟩
        linarith
      linarith
    · by_cases h : i ≠ j ∧ M i j ≠ 2
      · rw [ite_eq_left h, e0, e1, ite_eq_right hij]
      · rw [ite_eq_right h]
        have h2 : M i j = 2 := by by_contra h'; exact h ⟨hij, h'⟩
        have h3 : ⟪simpleRoot i, simpleRoot j⟫ = 0 := by
          rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; simp
        rw [h3, mul_zero, neg_zero] at P
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg pos).1 P
        rw [e2]
        exact Finset.sum_eq_zero fun x hx => by rw [h4 x hx, zero_mul]

end Row

/-! ## The relation and the inequality of a row -/

section Rel
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- the map `v ↦ i ζ^n v` -/
noncomputable def iL (χ : Bicolouring cs) (n : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) where
  toFun v := (-Real.sin (n * ang χ) • v, Real.cos (n * ang χ) • v)
  map_add' v v' := by simp
  map_smul' r v := by ext <;> simp <;> ring

theorem zL_shift (n m : ℤ) (a : ℝ) (h : (m : ℝ) = n - a) (v : B →₀ ℝ) : zL χ m v = Real.cos (a * ang χ) • zL χ n v - Real.sin (a * ang χ) • iL χ n v := by
  rw [zL_apply, zL_apply, h, sub_mul, Real.cos_sub, Real.sin_sub]
  show _ = _ - Real.sin (a * ang χ) • (-Real.sin (n * ang χ) • v, Real.cos (n * ang χ) • v)
  ext <;> simp <;> ring

include hω in
/-- **the relation of a row** (Lemma 2), multiplied by `ζ^(t+2)`, `t = s + 1` -/
theorem CarrierAt.rel {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b)
    (hT : ∀ x ∈ X, s + 2 ≤ x.1 + χ.order ∧ x.1 ≤ s) :
    zL χ (s + 2 : ℕ) (lv cs χ ω (s, i)) + zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i)) =
      ∑ j, pc χ ω s X b i j • zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) +
        ∑ x ∈ X, (Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x)) • zL χ (x.1 + 1 : ℕ) (lv cs χ ω x) := by
  set u := lv cs χ ω (s, i) with hu
  set u' := lv cs χ ω (s + 2, i) with hu'
  have e1 := zL_shift (χ := χ) ((s + 3 : ℕ) : ℤ) ((s + 2 : ℕ) : ℤ) 1 (by push_cast; ring) u
  have e2 := zL_shift (χ := χ) ((s + 3 : ℕ) : ℤ) ((s + 4 : ℕ) : ℤ) (-1) (by push_cast; ring) u'
  rw [one_mul] at e1
  rw [neg_one_mul, Real.cos_neg, Real.sin_neg] at e2
  have e3 : ∑ j, pc χ ω s X b i j • zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) = zL χ (s + 3 : ℕ) (Real.cos (ang χ) • (u + u') - Real.sin (ang χ) • wv χ ω (s + 1) X b) := by
    conv_rhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (Real.cos (ang χ) • (u + u') - Real.sin (ang χ) • wv χ ω (s + 1) X b), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  have e4 : ∑ x ∈ X, (Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x)) • zL χ (x.1 + 1 : ℕ) (lv cs χ ω x) =
      Real.sin (ang χ) • zL χ (s + 3 : ℕ) (wv χ ω (s + 1) X b) - Real.sin (ang χ) • iL χ (s + 3 : ℕ) (u - u') := by
    have h1 : u - u' = ∑ x ∈ X, b x • lv cs χ ω x := C.eq
    rw [h1]; unfold wv
    rw [map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h2 := (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1
    have h3 := zL_shift (χ := χ) ((s + 3 : ℕ) : ℤ) ((x.1 + 1 : ℕ) : ℤ) (((s + 1 : ℕ) : ℝ) + 1 - x.1) (by push_cast; ring) (lv cs χ ω x)
    have h4 : (((s + 1 : ℕ) : ℝ) + 1 - x.1) * ang χ = ta χ (s + 1) x := rfl
    rw [h4] at h3
    rw [h3, map_smul, map_smul, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, Real.cot_eq_cos_div_sin]
    congr 2
    · field_simp
    · field_simp
  rw [e1, e2, e3, e4]
  simp only [map_sub, map_smul, map_add]
  module

theorem zL_half (e : ℕ) (v : B →₀ ℝ) : zL χ (e + (χ.order + 2) : ℕ) (-v) = zL χ (e : ℕ) v := by
  rw [zL_apply, zL_apply]
  have h : (((e + (χ.order + 2) : ℕ) : ℤ) : ℝ) * ang χ = ((e : ℕ) : ℤ) * ang χ + Real.pi := by
    rw [← ang_mul χ]; push_cast; ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi]
  simp

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

include hω hM hk hF in
/-- **the inequality of a row** -/
theorem CarrierAt.ineq {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    ∑ j, ent cs χ ω (s + 1) X b i j * VIII93U.ht F ω j ≤ 2 * VIII93U.ht F ω i := by
  classical
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have hT := C.times hω hM hi hs hs'
  have P := C.toPos hω hi hs
  have hD := P.gam hω hM
  have h2 := ord_two cs χ hω hM
  have ha := ang_pos χ
  have hL := ang_mul χ
  have s0 : 0 < Real.sin (ang χ) := Real.sin_pos_of_pos_of_lt_pi ha (by
    have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
    nlinarith)
  set r : ℕ × B → ℝ := fun x => Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) with hr
  have r0 : ∀ x ∈ X, 0 ≤ r x := fun x hx => div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1.le
  have R := C.rel hω hT
  have e1 : ∑ j, pc χ ω s X b i j • zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) = ∑ j with bit χ j = (s + 1) % 2, pc χ ω s X b i j • zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) := by
    symm
    refine Finset.sum_filter_of_ne fun j _ h => ?_
    by_contra h'
    have := bit_le χ j
    exact h (by rw [(C.pc_eq hω hM hi hs hs' j).1 (by omega), zero_smul])
  rw [e1] at R
  have I := FANPOLY.ineq cs χ hM hω hk hF hD ((Finset.univ.filter fun j => bit χ j = (s + 1) % 2).disjSum X)
    (Sum.elim (fun j => pc χ ω s X b i j) r) (Sum.elim (fun j => zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j))) fun x => zL χ (x.1 + 1 : ℕ) (lv cs χ ω x))
    (by
      intro y hy
      rcases Finset.mem_disjSum.1 hy with ⟨j, -, rfl⟩ | ⟨x, hx, rfl⟩
      · exact (C.pc_eq hω hM hi hs hs' j).2.1
      · exact r0 x hx)
    (by
      intro y hy
      rcases Finset.mem_disjSum.1 hy with ⟨j, hj, rfl⟩ | ⟨x, hx, rfl⟩
      · have hj' := (Finset.mem_filter.1 hj).2
        obtain ⟨e, he⟩ : ∃ e, s + 1 = e + χ.order := ⟨s + 1 - χ.order, by omega⟩
        have h3 := hs1 j
        have h4 := bit_le χ (st j)
        have h5 := hs2 j e (by rw [← he]; exact hj')
        have h6 : zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) = zL χ (e : ℕ) (lv cs χ ω (e, st j)) := by
          rw [he, h5, show s + 3 = e + (χ.order + 2) by omega, zL_half]
        show zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) ∈ _
        rw [h6]
        exact mem_c cs χ hω hM hk _ (by omega) (show bit χ (st j) = e by omega)
      · show zL χ (x.1 + 1 : ℕ) (lv cs χ ω x) ∈ _
        refine mem_d cs χ hω hM hk (P.win x hx) (P.plc x hx) ?_
        rw [rt_lab cs χ hω (P.plc x hx)]
        exact Finset.mem_image_of_mem _ hx)
    (by rw [R, Finset.sum_disjSum]; rfl)
  rw [Finset.sum_disjSum] at I
  simp only [Sum.elim_inl, Sum.elim_inr] at I
  unfold lv at I
  simp only [F_ht cs χ hF] at I
  have e2 : ∑ j with bit χ j = (s + 1) % 2, pc χ ω s X b i j * VIII93U.ht F ω j = ∑ j, pc χ ω s X b i j * VIII93U.ht F ω j := by
    refine Finset.sum_filter_of_ne fun j _ h => ?_
    by_contra h'
    have := bit_le χ j
    exact h (by rw [(C.pc_eq hω hM hi hs hs' j).1 (by omega), zero_mul])
  rw [e2] at I
  have e3 : ∑ j, ent cs χ ω (s + 1) X b i j * VIII93U.ht F ω j = ∑ j, pc χ ω s X b i j * VIII93U.ht F ω j + ∑ x ∈ X, r x * VIII93U.ht F ω x.2 := by
    rw [← Finset.sum_fiberwise X (fun x : ℕ × B => x.2) fun x => r x * VIII93U.ht F ω x.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ent
    rw [← (C.pc_eq hω hM hi hs hs' j).2.2.2, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [e3]
  linarith

include hω hM in
theorem CarrierAt.ent_nonneg {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    0 ≤ ent cs χ ω (s + 1) X b i j ∧ (i ≠ j → M i j ≠ 2 → 0 < ent cs χ ω (s + 1) X b i j) := by
  have hT := C.times hω hM hi hs hs'
  have h2 := ord_two cs χ hω hM
  have ha := ang_pos χ
  have hL := ang_mul χ
  have s0 : 0 < Real.sin (ang χ) := Real.sin_pos_of_pos_of_lt_pi ha (by
    have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
    nlinarith)
  have h3 : 0 ≤ ∑ x ∈ X with x.2 = j, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) := Finset.sum_nonneg fun x hx => by
    have hx := (Finset.mem_filter.1 hx).1
    exact div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1.le
  obtain ⟨-, h4, h5, h6⟩ := C.pc_eq hω hM hi hs hs' j
  unfold ent
  rw [← h6]
  exact ⟨by linarith, fun h7 h8 => by have := h5 ⟨h7, h8⟩; linarith⟩

end Rel

/-! ## The spectral radius -/

/-- **the bound of the spectral radius**: a nonnegative matrix with `N h ≤ c h` for one vector `h > 0` has all complex eigenvalues of absolute value at most `c` -/
theorem rho_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {h : ι → ℝ} (hp : ∀ i, 0 < h i) {c : ℝ} (hc : 0 ≤ c)
    (hN : ∀ i, ∑ j, N i j * h j ≤ c * h i) : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal c := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hv1 := Module.End.mem_eigenspace_iff.1 hv
  rw [Matrix.toLin'_apply] at hv1
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra hn; exact hv0 (funext fun a => by_contra fun h => hn ⟨a, h⟩)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun j => ‖v j‖ / h j) ⟨a, Finset.mem_univ a⟩
  set m := ‖v i‖ / h i with hm
  have m1 : ∀ j, ‖v j‖ ≤ m * h j := fun j => (div_le_iff₀ (hp j)).1 (hi j (Finset.mem_univ j))
  have m0 : 0 < m := lt_of_lt_of_le (div_pos (norm_pos_iff.2 ha) (hp a)) (hi a (Finset.mem_univ a))
  have e1 : μ * v i = ∑ j, (N i j : ℂ) * v j := by
    have := congrFun hv1 i
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; rfl
  have e2 : ‖μ‖ * ‖v i‖ ≤ c * ‖v i‖ := by
    rw [← norm_mul, e1]
    calc ‖∑ j, (N i j : ℂ) * v j‖ ≤ ∑ j, ‖(N i j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, m * (N i j * h j) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i j)]
          nlinarith [mul_le_mul_of_nonneg_left (m1 j) (h0 i j)]
      _ = m * ∑ j, N i j * h j := by rw [Finset.mul_sum]
      _ ≤ m * (c * h i) := mul_le_mul_of_nonneg_left (hN i) m0.le
      _ = c * ‖v i‖ := by rw [hm]; have := (hp i).ne'; field_simp
  have e3 : 0 < ‖v i‖ := by
    have : ‖v i‖ = m * h i := by rw [hm]; have := (hp i).ne'; field_simp
    rw [this]; exact mul_pos m0 (hp i)
  have e4 : ‖μ‖ ≤ c := le_of_mul_le_mul_right e2 e3
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal e4)

/-- a nonnegative vector `h` with `N h ≤ c h`, `N ≥ 0`, that is zero at one point, is zero on a connected graph with `N_ij > 0` on the edges -/
theorem zero_spread {ι : Type*} [Fintype ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {G : SimpleGraph ι} (hG : G.Connected) (hE : ∀ i j, G.Adj i j → 0 < N i j)
    {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) {c : ℝ} (hN : ∀ i, ∑ j, N i j * h j ≤ c * h i) {a : ι} (ha : h a = 0) (i : ι) : h i = 0 := by
  obtain ⟨w⟩ := hG.preconnected a i
  induction w with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    refine ih ?_
    have h1 := hN x
    rw [ha, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h0 x j) (hh j)).1 (le_antisymm h1 (Finset.sum_nonneg fun j _ => mul_nonneg (h0 x j) (hh j))) y (Finset.mem_univ y)
    exact (mul_eq_zero.1 h2).resolve_left (hE x y hxy).ne'

/-- **the step from the matrix to the heights**: if `N ≥ 0`, `N_ij > 0` on the edges of a connected graph, `h ≥ 0` and `N h ≤ 2 h`, and the spectral radius of `N` is greater than `2`, then `h = 0` -/
theorem heights_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {G : SimpleGraph ι} (hG : G.Connected) (hE : ∀ i j, G.Adj i j → 0 < N i j)
    {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (hN : ∀ i, ∑ j, N i j * h j ≤ 2 * h i) (hρ : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) (i : ι) : h i = 0 := by
  by_contra hi
  have hp : ∀ j, 0 < h j := fun j => lt_of_le_of_ne (hh j) fun hj => hi (zero_spread h0 hG hE hh hN hj.symm i)
  have h1 := rho_le h0 hp zero_le_two hN
  rw [ENNReal.ofReal_ofNat] at h1
  exact absurd hρ (not_lt.2 h1)

section Shift
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ}

/-- the shift of a place by the power `γ` -/
def up (x : ℕ × B) : ℕ × B := (x.1 + 2, x.2)

theorem up_inj : Function.Injective (up : ℕ × B → ℕ × B) := fun x y h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Nat.add_right_cancel h1) h2

theorem lv_up (x : ℕ × B) : lv cs χ ω (up x) = ϱ (χ.prod true * χ.prod false) (lv cs χ ω x) := lv_two cs χ x.1 x.2

theorem rt_up (x : ℕ × B) : rt cs χ (up x) = ϱ (χ.prod true * χ.prod false) (rt cs χ x) := rt_two cs χ x.1 x.2

/-- the numbers of a carrier do not depend on the time -/
theorem carrier_up {t : ℕ} (ht : 1 ≤ t) {i : B} (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) :
    CarrierAt cs χ ω (t + 2) i (X.image up) b ↔ CarrierAt cs χ ω t i X (fun x => b (up x)) := by
  have e1 : lv cs χ ω (t + 2 - 1, i) - lv cs χ ω (t + 2 + 1, i) = ϱ (χ.prod true * χ.prod false) (lv cs χ ω (t - 1, i) - lv cs χ ω (t + 1, i)) := by
    rw [map_sub, ← lv_up, ← lv_up]; unfold up; rw [show t + 2 - 1 = t - 1 + 2 by omega, show t + 2 + 1 = t + 1 + 2 by omega]
  have e2 : ∑ x ∈ X.image up, b x • lv cs χ ω x = ϱ (χ.prod true * χ.prod false) (∑ x ∈ X, b (up x) • lv cs χ ω x) := by
    rw [Finset.sum_image up_inj.injOn, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [lv_up, map_smul]
  constructor
  · intro C
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne hle => ?_, fun x hx => C.pos _ (Finset.mem_image_of_mem _ hx), ?_⟩
    · have := C.win _ (Finset.mem_image_of_mem up hx)
      have h : (up x).1 = x.1 + 2 := rfl
      omega
    · have := C.plc _ (Finset.mem_image_of_mem up hx)
      have h : (up x).1 = x.1 + 2 := rfl
      have h' : (up x).2 = x.2 := rfl
      rw [h, h'] at this; omega
    · have := C.cmp _ (Finset.mem_image_of_mem up hx) _ (Finset.mem_image_of_mem up hy) (fun h => hne (up_inj h)) (Nat.add_le_add_right hle 2)
      rwa [rt_up, lv_up, F16.Glue.geometricForm_geometricRepresentation] at this
    · have := C.eq
      rw [e1, e2] at this
      exact F16.Glue.geometricRepresentation_apply_injective cs _ this
  · intro C
    refine ⟨fun x' hx' => ?_, fun x' hx' => ?_, fun x' hx' y' hy' hne hle => ?_, fun x' hx' => ?_, by rw [e1, e2, C.eq]⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have := C.win x hx
      have h : (up x).1 = x.1 + 2 := rfl
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have := C.plc x hx
      have h : (up x).1 = x.1 + 2 := rfl
      have h' : (up x).2 = x.2 := rfl
      rw [h, h']; omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      rw [rt_up, lv_up, F16.Glue.geometricForm_geometricRepresentation]
      exact C.cmp x hx y hy (fun h => hne (by rw [h])) (Nat.le_of_add_le_add_right hle)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      exact C.pos x hx

theorem ent_up (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ent cs χ ω (t + 2) (X.image up) b i j = ent cs χ ω t X (fun x => b (up x)) i j := by
  have e0 : ∀ x : ℕ × B, ta χ (t + 2) (up x) = ta χ t x := fun x => by unfold ta up; push_cast; ring
  unfold ent
  rw [Finset.sum_image up_inj.injOn, Finset.sum_filter, Finset.sum_filter, Finset.sum_image up_inj.injOn]
  simp only [e0]
  have e3 : ∀ x : ℕ × B, ⟪rt cs χ (t + 2, j), lv cs χ ω (up x)⟫ = ⟪rt cs χ (t, j), lv cs χ ω x⟫ := fun x => by
    rw [lv_up, show ((t + 2, j) : ℕ × B) = up (t, j) from rfl, rt_up, F16.Glue.geometricForm_geometricRepresentation]
  simp only [e3]
  rfl

/-- each finite set of places at times `≥ 2` is a shift -/
theorem exists_down (X : Finset (ℕ × B)) (h : ∀ x ∈ X, 2 ≤ x.1) : ∃ X₀ : Finset (ℕ × B), X = X₀.image up := by
  refine ⟨X.image fun x => (x.1 - 2, x.2), ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := X)]
  refine Finset.image_congr fun x hx => ?_
  have := h x hx
  exact Prod.ext (by show x.1 = x.1 - 2 + 2; omega) rfl

variable (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
/-- the carrier exists and is unique at each time, and it gives the same row -/
theorem carrier_all {i : B} {s : ℕ} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) {X₀ : Finset (ℕ × B)} {b₀ : ℕ × B → ℝ} (C₀ : CarrierAt cs χ ω (s + 1) i X₀ b₀) (m : ℕ) :
    ∃ X b, CarrierAt cs χ ω (s + 1 + 2 * m) i X b ∧ (∀ x ∈ X, s + 1 + 2 * m + 1 ≤ x.1 + χ.order ∧ x.1 + 1 ≤ s + 1 + 2 * m) ∧ (∀ X' b', CarrierAt cs χ ω (s + 1 + 2 * m) i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧
      ∀ j, ent cs χ ω (s + 1) X₀ b₀ i j = ent cs χ ω (s + 1 + 2 * m) X b i j := by
  induction m with
  | zero =>
    refine ⟨X₀, b₀, C₀, fun x hx => ?_, fun X' b' C' => ?_, fun j => rfl⟩
    · have := C₀.times hω hM hi hs hs' x hx
      omega
    obtain ⟨h1, h2⟩ := carrier_unique hω hM hi hs C₀ C'
    exact ⟨h1.symm, fun x hx => (h2 x hx).symm⟩
  | succ m ih =>
    obtain ⟨X, b, C, ht, hu, he⟩ := ih
    have hb : (fun x : ℕ × B => (fun y : ℕ × B => b (y.1 - 2, y.2)) (up x)) = b := by
      funext x; show b (x.1 + 2 - 2, x.2) = b x; rw [Nat.add_sub_cancel]
    rw [show s + 1 + 2 * (m + 1) = s + 1 + 2 * m + 2 by ring]
    refine ⟨X.image up, fun y => b (y.1 - 2, y.2), (carrier_up (by omega) _ _).2 (by rw [hb]; exact C), fun x' hx' => ?_, fun X' b' C' => ?_, fun j => by rw [ent_up, hb]; exact he j⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have h1 := ht x hx
      have h2 : (up x).1 = x.1 + 2 := rfl
      omega
    obtain ⟨X₁, rfl⟩ := exists_down X' fun x hx => by have := C'.win x hx; omega
    obtain ⟨h1, h2⟩ := hu _ _ ((carrier_up (by omega) _ _).1 C')
    subst h1
    refine ⟨rfl, fun x' hx' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have := h2 x hx
    show b' (up x) = b (x.1 + 2 - 2, x.2)
    rw [Nat.add_sub_cancel]; exact this

theorem ent_congr {t : ℕ} {X : Finset (ℕ × B)} {b b' : ℕ × B → ℝ} (h : ∀ x ∈ X, b x = b' x) (i j : B) : ent cs χ ω t X b i j = ent cs χ ω t X b' i j := by
  unfold ent
  rw [Finset.sum_congr rfl fun x hx => by rw [h x hx], Finset.sum_congr (s₁ := X.filter fun x => x.2 = j) rfl fun x hx => by rw [h x (Finset.mem_filter.1 hx).1]]

variable (cs χ) in
/-- the first time of the parity that the node `i` asks for -/
theorem first (hM : IsIrreducible M) (i : B) : ∃ s, bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 := by
  have h1 := ord_pos cs χ
  have h2 := bit_le χ i
  by_cases h : bit χ i = χ.order % 2
  · exact ⟨χ.order, h, le_rfl, by omega⟩
  · exact ⟨χ.order - 1, by omega, by omega, by omega⟩

/-- the shift of a place by one time -/
def up1 (x : ℕ × B) : ℕ × B := (x.1 + 1, x.2)

theorem up1_inj : Function.Injective (up1 : ℕ × B → ℕ × B) := fun x y h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Nat.add_right_cancel h1) h2

theorem exists_down1 (X : Finset (ℕ × B)) (h : ∀ x ∈ X, 1 ≤ x.1) : ∃ X₀ : Finset (ℕ × B), X = X₀.image up1 := by
  refine ⟨X.image fun x => (x.1 - 1, x.2), ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := X)]
  refine Finset.image_congr fun x hx => ?_
  have := h x hx
  exact Prod.ext (by show x.1 = x.1 - 1 + 1; omega) rfl

section Opp
variable {χ' : Bicolouring cs} (ho : χ'.colour = fun i => !χ.colour i)

include ho

theorem opp_prod (e : Bool) : χ'.prod e = χ.prod (!e) := by
  have h : (Finset.univ.filter fun i => χ'.colour i = e) = Finset.univ.filter fun i => χ.colour i = !e :=
    Finset.filter_congr fun i _ => by
      have hi : χ'.colour i = !χ.colour i := congrFun ho i
      rw [hi]; cases χ.colour i <;> cases e <;> simp
  unfold Bicolouring.prod
  exact Finset.noncommProd_congr h (fun _ _ => rfl) _

theorem opp_order : χ'.order = χ.order := by
  unfold Bicolouring.order
  rw [opp_prod ho, opp_prod ho, Bool.not_true, Bool.not_false]
  have hb : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ true)
  have hw : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)
  rw [← orderOf_inv (χ.prod true * χ.prod false), mul_inv_rev, hb, hw]

theorem opp_bit (i : B) : bit χ' i + bit χ i = 1 := by
  have hi : χ'.colour i = !χ.colour i := congrFun ho i
  unfold bit; rw [hi]; cases χ.colour i <;> simp

theorem opp_xw (l : ℕ) : xw cs χ (l + 1) = χ.prod true * xw cs χ' l := by
  induction l with
  | zero =>
    rw [xw_one]
    show 1 = χ.prod true * χ'.prod false
    rw [opp_prod ho, Bool.not_false, F44.Bridge.prod_mul_self]
  | succ l ih =>
    show xw cs χ (l + 1) * cl cs χ (l + 1) = χ.prod true * (xw cs χ' l * cl cs χ' l)
    rw [ih, mul_assoc]
    congr 2
    unfold cl
    rw [opp_prod ho]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · rw [show (l + 1) % 2 = 1 by omega, h]; rfl
    · rw [show (l + 1) % 2 = 0 by omega, h]; rfl

theorem opp_lv (x : ℕ × B) : lv cs χ ω (up1 x) = ϱ (χ.prod true) (lv cs χ' ω x) := by
  unfold lv up1; rw [opp_xw ho, F16.Glue.geometricRepresentation_mul_apply]

theorem opp_rt (x : ℕ × B) : rt cs χ (up1 x) = ϱ (χ.prod true) (rt cs χ' x) := by
  unfold rt up1; rw [opp_xw ho, F16.Glue.geometricRepresentation_mul_apply]

theorem opp_carrier {t : ℕ} (ht : 1 ≤ t) {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (t + 1) i (X.image up1) b) :
    CarrierAt cs χ' ω t i X (fun x => b (up1 x)) := by
  have hL := opp_order ho
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne hle => ?_, fun x hx => C.pos _ (Finset.mem_image_of_mem _ hx), ?_⟩
  · have := C.win _ (Finset.mem_image_of_mem up1 hx)
    have h : (up1 x).1 = x.1 + 1 := rfl
    omega
  · have := C.plc _ (Finset.mem_image_of_mem up1 hx)
    have h : (up1 x).1 = x.1 + 1 := rfl
    have h' : (up1 x).2 = x.2 := rfl
    have h2 := opp_bit ho x.2
    rw [h, h'] at this; omega
  · have := C.cmp _ (Finset.mem_image_of_mem up1 hx) _ (Finset.mem_image_of_mem up1 hy) (fun h => hne (up1_inj h)) (Nat.add_le_add_right hle 1)
    rwa [opp_rt ho, opp_lv ho, F16.Glue.geometricForm_geometricRepresentation] at this
  · have := C.eq
    have e1 : lv cs χ ω (t + 1 - 1, i) - lv cs χ ω (t + 1 + 1, i) = ϱ (χ.prod true) (lv cs χ' ω (t - 1, i) - lv cs χ' ω (t + 1, i)) := by
      rw [map_sub, ← opp_lv ho, ← opp_lv ho]; unfold up1; rw [show t + 1 - 1 = t - 1 + 1 by omega]
    rw [e1, Finset.sum_image up1_inj.injOn] at this
    refine F16.Glue.geometricRepresentation_apply_injective cs (χ.prod true) (this.trans ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [opp_lv ho, map_smul]

theorem opp_ent (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ent cs χ ω (t + 1) (X.image up1) b i j = ent cs χ' ω t X (fun x => b (up1 x)) i j := by
  have ea : ang χ' = ang χ := by unfold ang; rw [opp_order ho]
  have e0 : ∀ x : ℕ × B, ta χ (t + 1) (up1 x) = ta χ' t x := fun x => by unfold ta up1; rw [ea]; push_cast; ring
  unfold ent
  rw [Finset.sum_image up1_inj.injOn, Finset.sum_filter, Finset.sum_filter, Finset.sum_image up1_inj.injOn, ea]
  simp only [e0]
  have e3 : ∀ x : ℕ × B, ⟪rt cs χ (t + 1, j), lv cs χ ω (up1 x)⟫ = ⟪rt cs χ' (t, j), lv cs χ' ω x⟫ := fun x => by
    rw [opp_lv ho, show ((t + 1, j) : ℕ × B) = up1 (t, j) from rfl, opp_rt ho, F16.Glue.geometricForm_geometricRepresentation]
  simp only [e3]
  rfl

end Opp

include hω hM in
/-- **the matrix does not depend on the colouring** -/
theorem col_indep {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (χ' : Bicolouring cs) {ω' : B → B →₀ ℝ} (hω' : IsFundamentalWeights M ω') : IsFanMatrix cs χ' ω' N := by
  have hw : ω' = ω := by
    funext j
    rw [expand cs hω (ω' j), Finset.sum_eq_single j]
    · rw [hω' j j, ite_eq_left rfl, one_smul]
    · intro i _ h; rw [hω' j i, ite_eq_right h, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  subst hw
  obtain ⟨χ₀, h₀⟩ := F16.Opt.bicolouring_two cs hM
  have key : χ'.colour = χ.colour ∨ χ'.colour = fun i => !χ.colour i := by
    rcases h₀ χ' with h1 | h1 <;> rcases h₀ χ with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · right; funext i; rw [h1, h2, Bool.not_not]
    · right; funext i; rw [h1, h2]
    · exact Or.inl (h1.trans h2.symm)
  rcases key with h | h
  · have : χ' = χ := by cases χ; cases χ'; cases h; rfl
    rw [this]; exact hN
  · intro i t ht hp
    have h1 := opp_bit h i
    have h2 := opp_order h
    have h3 := bit_le χ i
    have h4 := ord_pos cs χ
    obtain ⟨X, b, C, he⟩ := hN i (t + 1) (by omega) (by omega)
    obtain ⟨X₀, rfl⟩ := exists_down1 X fun x hx => by have := C.win x hx; omega
    exact ⟨X₀, _, opp_carrier h (by omega) C, fun j => by rw [he j, opp_ent h]⟩

end Shift

theorem unitProof_FANRHO : UNIT_FANRHO := by
  intro B W _ _ M _ _ cs hM χ ω hω
  classical
  choose s s1 s2 s3 using first cs χ hM
  choose X₀ b₀ C₀ using fun i => carrier_ex hω hM (s1 i) (s2 i) (s3 i)
  have all : ∀ (i : B) (t : ℕ), χ.order ≤ t → bit χ i ≠ t % 2 → ∃ X b, CarrierAt cs χ ω t i X b ∧ (∀ x ∈ X, t + 1 ≤ x.1 + χ.order ∧ x.1 + 1 ≤ t) ∧
      (∀ X' b', CarrierAt cs χ ω t i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧ ∀ j, ent cs χ ω (s i + 1) (X₀ i) (b₀ i) i j = ent cs χ ω t X b i j := by
    intro i t ht hp
    have h1 := s1 i; have h2 := s2 i; have h3 := s3 i; have h4 := bit_le χ i
    obtain ⟨m, rfl⟩ : ∃ m, t = s i + 1 + 2 * m := ⟨(t - (s i + 1)) / 2, by omega⟩
    exact carrier_all hω hM h1 h2 h3 (C₀ i) m
  have uni : ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N → N = fun i j => ent cs χ ω (s i + 1) (X₀ i) (b₀ i) i j := by
    intro N hN
    funext i j
    have h1 := s1 i; have h2 := s2 i; have h3 := s3 i
    obtain ⟨X, b, C, he⟩ := hN i (s i + 1) (by omega) (by omega)
    obtain ⟨h4, h5⟩ := carrier_unique hω hM h1 h2 C (C₀ i)
    rw [he j, ← h4]
    exact ent_congr h5 i j
  refine ⟨fun i t ht hp => ?_, ⟨_, fun i t ht hp => ?_, uni⟩, fun N hN => ?_⟩
  · obtain ⟨X, b, C, ht', hu, -⟩ := all i t ht hp
    exact ⟨X, b, C, ht', hu⟩
  · obtain ⟨X, b, C, -, -, he⟩ := all i t ht hp
    exact ⟨X, b, C, he⟩
  have hNe := uni N hN
  have p0 : ∀ i j, 0 ≤ N i j := fun i j => by rw [hNe]; exact ((C₀ i).ent_nonneg hω hM (s1 i) (s2 i) (s3 i) j).1
  have p1 : ∀ i j, i ≠ j → M i j ≠ 2 → 0 < N i j := fun i j h h' => by rw [hNe]; exact ((C₀ i).ent_nonneg hω hM (s1 i) (s2 i) (s3 i) j).2 h h'
  refine ⟨fun χ' ω' hω' => col_indep hω hM hN χ' hω', p0, p1, fun hρ k hk => ?_⟩
  have edge : ∀ i j, (coxeterGraph M).Adj i j → 0 < N i j := fun i j h => by
    obtain ⟨h1, h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    refine p1 i j h1 ?_
    rcases h2 with h2 | h2
    · exact h2
    · rw [M.symmetric]; exact h2
  have zero : ∀ F, Good cs χ ω k F → ∀ i, F (ω i, 0) = 0 := fun F hF =>
    heights_zero p0 hM.2 edge (h := fun i => F (ω i, 0)) (fun i => nonneg cs χ hM hω hk hF _)
      (fun i => by rw [hNe]; exact (C₀ i).ineq hω hM hk hF (s1 i) (s2 i) (s3 i)) hρ
  have H' : ∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z := fun f hf hs =>
    rigid_of cs χ hM hω hk (fun F hF => zero_of cs χ hM hω hk hF (zero F hF)) hf hs
  exact ⟨fun f hf hc => H' f hf (subadd_of_convex cs χ hM hω hk hf hc), corollaries cs χ hM hω hk H'⟩

/-- the data of the statement exist for every finite irreducible Coxeter group -/
theorem data_exist (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) :
    ∃ (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (N : Matrix B B ℝ), IsFundamentalWeights M ω ∧ IsDecoration cs χ k ∧ IsFanMatrix cs χ ω N := by
  obtain ⟨χ, -⟩ := F16.Opt.bicolouring_two cs hM
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨-, ⟨N, hN, -⟩, -⟩ := unitProof_FANRHO B W M cs hM χ ω hω
  exact ⟨χ, ω, k, N, hω, hk, hN⟩

end FANRHO
