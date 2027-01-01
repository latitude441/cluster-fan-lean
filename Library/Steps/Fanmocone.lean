/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fancuts
public import Library.Base048.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedVariables false

namespace FANMOCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT FANCONE FANCUTS

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The cone `K` in the space `cutSeq` (the direct sum of the cut spaces modulo the shift): the sequences `w` such that, for each time `s`, the component `w_s` is in the cone `K_s`.
The cone `K_s` (`Ks`) is a cone in `V`; the map `ϱ` (`rhoV`) identifies the cut space at `s` with a subspace of `V`. -/
def KK (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (w : cutSeq χ a a' G) : Prop :=
  ∀ s : ℤ, Ks χ ω a a' s (rhoV χ a (w.1 s))

/-- The weight on `K`: the sum of the weights `W_s(w_s)` over the `h + 2` times `s = t + 1, …, t + h + 2`. -/
noncomputable def Ph (χ : Bicolouring cs) (p : B → ℝ) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (t : ℤ) (w : cutSeq χ a a' G) : ℝ :=
  ∑ s ∈ Finset.Icc (t + 1) (t + ((χ.order : ℤ) + 2)), Wt χ p s (rhoV χ a (w.1 s))

/-- `κ = 2 cos(π/(h + 1))` -/
noncomputable def kap (χ : Bicolouring cs) : ℝ := 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))

end Defs

/--
(1) `K` is a convex cone, and it spans the space of `Mo`;
(2) the weight does not depend on the period of `h + 2` times; it is `> 0` on `K` without `0`, positively homogeneous and subadditive on `K`;
(3) `Mo K ⊆ K`, and the weight of `Mo w` is at most `2 cos(π/(h + 1))` times the weight of `w`. -/
def CONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p : B → ℝ, (∀ i, 0 < p i) → (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
      ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
        (KK χ ω a a' G 0 ∧ (∀ v w, KK χ ω a a' G v → KK χ ω a a' G w → KK χ ω a a' G (v + w)) ∧ (∀ (r : ℝ) (w), 0 ≤ r → KK χ ω a a' G w → KK χ ω a a' G (r • w)) ∧
          Submodule.span ℝ {w | KK χ ω a a' G w} = ⊤) ∧
        ((∀ t w, Ph χ p a a' G t w = Ph χ p a a' G 0 w) ∧ (∀ w, KK χ ω a a' G w → w ≠ 0 → 0 < Ph χ p a a' G 0 w) ∧
          (∀ (r : ℝ) (w), 0 ≤ r → KK χ ω a a' G w → Ph χ p a a' G 0 (r • w) = r * Ph χ p a a' G 0 w) ∧
          ∀ v w, KK χ ω a a' G v → KK χ ω a a' G w → Ph χ p a a' G 0 (v + w) ≤ Ph χ p a a' G 0 v + Ph χ p a a' G 0 w) ∧
        ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → ∀ w, KK χ ω a a' G w →
          KK χ ω a a' G ((U + D) w) ∧ Ph χ p a a' G 0 ((U + D) w) ≤ kap χ * Ph χ p a a' G 0 w

/--
(1) `Mo^N K ⊆ K`, and the weight of `Mo^N w` is at most `κ^N` times the weight of `w`, for `w ∈ K` and all `N ≥ 0`;
(2) for each vector `w` of the space and each linear form `f` on it there is a constant `C` with `|f(Mo^N w)| ≤ C κ^N` for all `N ≥ 0`. So each entry of the matrix of `Mo^N`, in any basis, is at most
a constant times `κ^N`. -/
def POWERS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
        (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p : B → ℝ, (∀ i, 0 < p i) → (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
          ∀ w, KK χ ω a a' G w → ∀ N : ℕ, KK χ ω a a' G (((U + D) ^ N) w) ∧ Ph χ p a a' G 0 (((U + D) ^ N) w) ≤ kap χ ^ N * Ph χ p a a' G 0 w) ∧
        ∀ (f : cutSeq χ a a' G →ₗ[ℝ] ℝ) (w : cutSeq χ a a' G), ∃ C : ℝ, ∀ N : ℕ, |f (((U + D) ^ N) w)| ≤ C * kap χ ^ N

/-- and each eigenvector `ρ'` of `Γ` with positive entries, for any eigenvalue `μ`, has
`μ = 2 cos(π/h)` and `ρ' = c ρ` with a number `c > 0`. -/
def PERRON : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∃ ρ : B → ℝ, (∀ i, 0 < ρ i) ∧ (FANPERRON.Gam M).mulVec ρ = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • ρ ∧
      ∀ (ρ' : B → ℝ) (μ : ℝ), (∀ i, 0 < ρ' i) → (FANPERRON.Gam M).mulVec ρ' = μ • ρ' → μ = 2 * Real.cos (Real.pi / (χ.order : ℝ)) ∧ ∃ c : ℝ, 0 < c ∧ ρ' = c • ρ

/-- the vertices of `y` and `x` are joined by an edge in the complex of Brady and Watt, that is, `d_y ≠ -d_x` and
`R(d_y) R(d_x) ≤ γ⁻¹` in the absolute order (`R(d)` is the reflection in the root `d`, `γ = c_0 c_1`), if and only if `⟨d_y, l_x⟩ = 0`. -/
def EDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ x y : ℤ × B, Pl χ x → Pl χ y → x ≠ y → -1 ≤ y.1 → y.1 ≤ x.1 → x.1 ≤ χ.order →
      ((dd χ y ≠ -dd χ x ∧ F48.absLe cs (rootRefl cs (dd χ y) * rootRefl cs (dd χ x)) (gam χ)⁻¹) ↔ ip M (dd χ y) (ll χ ω x) = 0)

def UNIT_FANMOCONE : Prop := CONE ∧ POWERS ∧ PERRON ∧ EDGE

end FANMOCONE

namespace FANMOCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT FANCONE FANCUTS

theorem perron : PERRON := by
  intro B W _ _ M _ _ cs hM χ
  have hne : Nonempty B := hM.1
  have hM9 := (F16.Glue.isIrreducible_iff_F9 M).mp hM
  obtain ⟨-, -, -, ⟨v, hv, hv2⟩, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have hcos : ∀ i j, i ≠ j → F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / (M i j : ℝ)) :=
    fun i j _ => F8.Bridge.geometricForm_simpleRoot_simpleRoot i j
  have hG : FANPERRON.Gam M = (2 : ℝ) • F9.cosMatrix M := by
    ext i j
    unfold FANPERRON.Gam F9.cosMatrix
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, smul_zero]
    · rw [ite_eq_right h, ite_eq_right h, hcos i j h, smul_eq_mul]; ring
  have hsym : ∀ i j, FANPERRON.Gam M i j = FANPERRON.Gam M j i := fun i j => by
    unfold FANPERRON.Gam
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), F16.Glue.geometricForm_comm]
  -- two positive eigenvectors of a symmetric matrix have the same eigenvalue
  have hpair : ∀ (x y : B → ℝ) (l m : ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) → (FANPERRON.Gam M).mulVec x = l • x → (FANPERRON.Gam M).mulVec y = m • y → l = m := by
    intro x y l m h0 h1 hx hy
    have e1 : ∑ i, (FANPERRON.Gam M).mulVec x i * y i = ∑ i, x i * (FANPERRON.Gam M).mulVec y i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]; ring
    rw [hx, hy] at e1
    simp only [Pi.smul_apply, smul_eq_mul] at e1
    have e2 : l * ∑ i, x i * y i = m * ∑ i, x i * y i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc _ = ∑ i, l * x i * y i := Finset.sum_congr rfl fun i _ => by ring
        _ = _ := e1.trans (Finset.sum_congr rfl fun i _ => by ring)
    exact mul_right_cancel₀ (Finset.sum_pos (fun i _ => mul_pos (h0 i) (h1 i)) Finset.univ_nonempty).ne' e2
  have hsy : (F9.cosMatrix M).IsSymm := by
    ext i j
    have := hsym j i
    rw [hG, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
    rw [Matrix.transpose_apply]; linarith
  have hnn : ∀ i j, 0 ≤ F9.cosMatrix M i j := by
    intro i j
    unfold F9.cosMatrix
    rw [Matrix.of_apply]
    by_cases hij : i = j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij]
      rcases Nat.eq_zero_or_pos (M i j) with h0 | h0
      · rw [h0]; simp
      · have h1 : M i j ≠ 1 := M.off_diagonal i j hij
        have h2 : (2 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (show 2 ≤ M i j by omega)
        refine Real.cos_nonneg_of_mem_Icc ⟨by have : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
                                              linarith [Real.pi_pos], ?_⟩
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  have hconn : (F9.supportGraph (F9.cosMatrix M)).Connected := by
    rw [F9.Plane.supportGraph_cosMatrix cs]; exact hM9.2
  obtain ⟨μ₀, u, hu, hue, -, hline⟩ := F9.Glue.perronFrobenius_symm (F9.cosMatrix M) hsy hnn hconn
  have hue2 : (FANPERRON.Gam M).mulVec u = (2 * μ₀) • u := by rw [hG, Matrix.smul_mulVec, hue, smul_smul]
  have hall : ∀ (x : B → ℝ) (l : ℝ), (∀ i, 0 < x i) → (FANPERRON.Gam M).mulVec x = l • x → ∃ c : ℝ, 0 < c ∧ x = c • u := by
    intro x l h0 hx
    obtain rfl := hpair x u l _ h0 hu hx hue2
    obtain ⟨c, hc⟩ := hline x (by
      rw [hG, Matrix.smul_mulVec, ← smul_smul] at hx
      exact smul_right_injective _ (two_ne_zero (α := ℝ)) hx)
    refine ⟨c, ?_, hc⟩
    obtain ⟨i⟩ := hne
    have h1 := h0 i
    rw [hc, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (hu i).le
  refine ⟨v, hv, hv2, fun ρ' μ h0 h => ⟨hpair ρ' v _ _ h0 hv h hv2, ?_⟩⟩
  obtain ⟨c, hc, e⟩ := hall ρ' μ h0 h
  obtain ⟨c', hc', e'⟩ := hall v _ hv hv2
  refine ⟨c * c'⁻¹, mul_pos hc (inv_pos.2 hc'), ?_⟩
  rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ hc'.ne', mul_one]

theorem edge : EDGE := by
  intro B W _ _ M _ _ cs hM χ ω hω x y hx hy hxy h0 h1 h2
  have h2h : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hrx : dd χ x ∈ roots cs := ⟨Fs χ x.1, x.2, rfl⟩
  have hry : dd χ y ∈ roots cs := ⟨Fs χ y.1, y.2, rfl⟩
  have hg : (gam χ)⁻¹ = χ.prod true * χ.prod false := by
    unfold gam; rw [mul_inv_rev, F48.EdgeAux.prod_inv16, F48.EdgeAux.prod_inv16]
  by_cases hneg : dd χ y = -dd χ x
  · refine ⟨fun h => absurd hneg h.1, fun h => ?_⟩
    rw [hneg, ip_neg, n1e cs χ hM hω hx hx rfl, ite_eq_left rfl] at h
    norm_num at h
  · have hne : dd χ x ≠ dd χ y := fun e => hxy (dd_inj cs χ hM hx hy (by omega) (by omega) e)
    have hneg' : dd χ x ≠ -dd χ y := fun e => hneg (by rw [e, neg_neg])
    rw [hg, F48.ec cs χ (dd χ x) (dd χ y) hrx hry hne hneg']
    have hxv : xv χ (dd χ y) = -F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω y) := by
      rw [F48.XApi.xv_eq_iff, ← hg, map_neg, ← mulA, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, n4a cs χ hM hω hy]
      abel
    have h4 := n4b cs χ hM hω hx hy
    rw [ll_2] at h4
    rw [hxv]
    have h5 : F16.CoxeterMatrix.geometricForm M (-F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω y)) (dd χ x) = (1 / 2) * ip M (dd χ y) (ll χ ω x) := by
      rw [← neg_neg (ip M (dd χ y) (ll χ ω x)), ← h4, F16.Glue.geometricForm_comm]
      unfold ip; rw [map_neg]; ring
    rw [h5]
    constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact ⟨hneg, by rw [h, mul_zero]⟩

end FANMOCONE

namespace FANMOCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT FANCONE FANCUTS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

/-! ### The shift of places and the map `v ↦ -γ v` -/

/-- the map `-γ` of `V` -/
noncomputable def ng : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := -(ρ (gam χ))

theorem ng_apply (v : B →₀ ℝ) : ng cs χ v = -ρ (gam χ) v := rfl

theorem ng_inj {u v : B →₀ ℝ} (h : ng cs χ u = ng cs χ v) : u = v := by
  rw [ng_apply, ng_apply, neg_inj] at h
  exact F16.Glue.geometricRepresentation_apply_injective cs _ h

variable {st : B → B} (hst : ∀ i : B, (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs (Set.univ : Set B)) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (simpleRoot i : B →₀ ℝ) = (-simpleRoot (st i) : B →₀ ℝ))

/-- the shift of a place, and its inverse -/
noncomputable def sh (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 + LL, st x.2)
noncomputable def ush (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 - LL, st x.2)

include hst in
theorem ush_sh (x : ℤ × B) : ush cs χ st (sh cs χ st x) = x := by
  unfold ush sh; simp only [add_sub_cancel_right, st_inv cs hst x.2]
include hst in
theorem sh_ush (x : ℤ × B) : sh cs χ st (ush cs χ st x) = x := by
  unfold ush sh; simp only [sub_add_cancel, st_inv cs hst x.2]

include hM hst in
theorem pl_sh {x : ℤ × B} (h : Pl χ x) : Pl χ (sh cs χ st x) := by
  have := pl_2 cs χ (pl_h cs χ hM hst (t := x.1) (i := x.2) h)
  unfold sh; rwa [← add_assoc]
include hM hst in
theorem pl_ush {x : ℤ × B} (h : Pl χ x) : Pl χ (ush cs χ st x) := by
  have h1 := pl_hb cs χ hM hst (t := x.1) (i := x.2) h
  unfold Pl at h1 ⊢
  unfold ush
  simp only at h1 ⊢
  rw [h1]; congr 2; omega

include hM hst in
theorem dd_sh (x : ℤ × B) : dd χ (sh cs χ st x) = ng cs χ (dd χ x) := by
  have h1 := dd_2 cs χ (x.1 + χ.order, st x.2)
  rw [dd_h cs χ hM hst, map_neg] at h1
  unfold sh; rw [← add_assoc]; exact h1
include hM hω hst in
theorem ll_sh (x : ℤ × B) : ll χ ω (sh cs χ st x) = ng cs χ (ll χ ω x) := by
  have h1 := ll_2 cs χ (ω := ω) (x.1 + χ.order, st x.2)
  rw [ll_h cs χ hM hω hst, map_neg] at h1
  unfold sh; rw [← add_assoc]; exact h1

theorem ip_ng (u v : B →₀ ℝ) : ip M (ng cs χ u) (ng cs χ v) = ip M u v := by
  rw [ng_apply, ng_apply, ip_neg, ip_neg', neg_neg, ip_rep]

/-! ### The lifts, the sets `X_s`, the cones and the weights under the shift -/

theorem lft_succ (m : ℤ) (v : B →₀ ℝ) : ρ (χ.prod false) (lft χ (m + 1) v) = ng cs χ (ρ (χ.prod false) (lft χ m v)) := by
  rw [ng_apply, gam_c0]
  unfold lft
  rw [map_smul, map_smul, map_smul, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), ← mul_self_zpow, mulA cs (χ.prod true * χ.prod false), mul_neg_one, neg_smul]

include hM hst in
theorem lif_sh {a : B → B →₀ ℝ} (x : ℤ × B) : Lif χ a (sh cs χ st x) ↔ Lif χ a x := by
  constructor
  · rintro ⟨h1, i, m, h2, h3⟩
    refine ⟨by have := pl_ush cs χ hM hst h1; rwa [ush_sh cs χ hst] at this, i, m - 1, ?_, ?_⟩
    · unfold sh at h2; unfold time at h2 ⊢; simp only at h2; linear_combination h2
    · rw [dd_sh cs χ hM hst] at h3
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by ring⟩
      rw [lft_succ] at h3
      rw [add_sub_cancel_right]; exact ng_inj cs χ h3
  · rintro ⟨h1, i, m, h2, h3⟩
    refine ⟨pl_sh cs χ hM hst h1, i, m + 1, ?_, ?_⟩
    · unfold sh; unfold time at h2 ⊢; simp only; linear_combination h2
    · rw [dd_sh cs χ hM hst, lft_succ, h3]

include hM hω hst in
theorem xs_sh {a a' : B → B →₀ ℝ} (s : ℤ) (x : ℤ × B) : Xs χ ω a a' (s + LL) (sh cs χ st x) ↔ Xs χ ω a a' s x := by
  have key : ∀ (b : B → B →₀ ℝ) (P : ℝ → Prop), (∀ y, Lif χ b y → s + LL ≤ y.1 → y.1 ≤ s + LL + χ.order + 1 → P (ip M (dd χ (sh cs χ st x)) (ll χ ω y))) ↔
      ∀ y, Lif χ b y → s ≤ y.1 → y.1 ≤ s + χ.order + 1 → P (ip M (dd χ x) (ll χ ω y)) := by
    intro b P
    have e : ∀ y, ip M (dd χ (sh cs χ st x)) (ll χ ω (sh cs χ st y)) = ip M (dd χ x) (ll χ ω y) := fun y => by
      rw [dd_sh cs χ hM hst, ll_sh cs χ hM hω hst, ip_ng]
    constructor
    · intro h y hy h1 h2
      rw [← e]
      exact h _ ((lif_sh cs χ hM hst y).2 hy) (by unfold sh; simp only; linarith) (by unfold sh; simp only; linarith)
    · intro h y hy h1 h2
      rw [← sh_ush cs χ hst y] at hy ⊢
      rw [e]
      exact h _ ((lif_sh cs χ hM hst _).1 hy) (by unfold ush; simp only; linarith) (by unfold ush; simp only; linarith)
  unfold Xs
  rw [key a (fun r => r ≤ 0), key a' (fun r => 0 ≤ r)]
  have h1 : Pl χ (sh cs χ st x) ↔ Pl χ x := ⟨fun h => by have := pl_ush cs χ hM hst h; rwa [ush_sh cs χ hst] at this, pl_sh cs χ hM hst⟩
  have h2 : (sh cs χ st x).1 = x.1 + LL := rfl
  rw [h1, h2]
  constructor
  · rintro ⟨p1, p2, p3, p4⟩; exact ⟨p1, by linarith, by linarith, p4⟩
  · rintro ⟨p1, p2, p3, p4⟩; exact ⟨p1, by linarith, by linarith, p4⟩

include hM hst in
theorem sum_sh {E : Type*} [AddCommMonoid E] (s : ℤ) (f : ℤ × B → E) : ∑ y ∈ Win χ (s + LL), f y = ∑ x ∈ Win χ s, f (sh cs χ st x) := by
  refine Finset.sum_nbij' (ush cs χ st) (sh cs χ st) ?_ ?_ (fun y _ => sh_ush cs χ hst y) (fun x _ => ush_sh cs χ hst x) (fun y _ => by rw [sh_ush cs χ hst])
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := (mem_Win cs χ).1 hy
    exact (mem_Win cs χ).2 ⟨pl_ush cs χ hM hst h1, by unfold ush; simp only; linarith, by unfold ush; simp only; linarith⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_Win cs χ).1 hx
    exact (mem_Win cs χ).2 ⟨pl_sh cs χ hM hst h1, by unfold sh; simp only; linarith, by unfold sh; simp only; linarith⟩

include hM hst in
theorem comb_sh (s : ℤ) (c : ℤ × B → ℝ) : ∑ y ∈ Win χ (s + LL), c y • dd χ y = ng cs χ (∑ x ∈ Win χ s, c (sh cs χ st x) • dd χ x) := by
  rw [sum_sh cs χ hM hst, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [dd_sh cs χ hM hst, map_smul]

include hM hω in
theorem ks_sh {a a' : B → B →₀ ℝ} (s : ℤ) (v : B →₀ ℝ) : Ks χ ω a a' (s + LL) (ng cs χ v) ↔ Ks χ ω a a' s v := by
  obtain ⟨st, hst⟩ := ex_st cs
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    rw [comb_sh cs χ hM hst] at h3
    exact ⟨fun x => c (sh cs χ st x), fun x => h1 _, fun x hx => (xs_sh cs χ hM hω hst s x).1 (h2 _ hx), ng_inj cs χ h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    refine ⟨fun y => c (ush cs χ st y), fun y => h1 _, fun y hy => ?_, ?_⟩
    · have := (xs_sh cs χ hM hω hst s _).2 (h2 _ hy)
      rwa [sh_ush cs χ hst] at this
    · rw [comb_sh cs χ hM hst, h3]
      simp only [ush_sh cs χ hst]

include hM in
theorem wt_sh {p : B → ℝ} (hp : ∀ i, 0 < p i) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) (s : ℤ) (v : B →₀ ℝ) :
    Wt χ p (s + LL) (ng cs χ v) = Wt χ p s v := by
  obtain ⟨st, hst, -, -, hu⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have h2h : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hh : (1 : ℝ) ≤ χ.order := by exact_mod_cast (by omega : 1 ≤ χ.order)
  have hpst := (hu p (Real.pi / χ.order) hp (by positivity) (div_le_self Real.pi_pos.le hh) hP).2
  have hw : ∀ x : ℤ × B, p (sh cs χ st x).2 * ph χ.order (((sh cs χ st x).1 : ℝ) - ((s + LL : ℤ) : ℝ)) = p x.2 * ph χ.order ((x.1 : ℝ) - s) := fun x => by
    unfold sh; simp only; rw [hpst]; congr 2; push_cast; ring
  unfold Wt
  congr 1
  ext r
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    rw [comb_sh cs χ hM hst] at h2
    refine ⟨fun x => c (sh cs χ st x), fun x => h1 _, ng_inj cs χ h2, ?_⟩
    rw [h3, sum_sh cs χ hM hst]
    exact Finset.sum_congr rfl fun x _ => by rw [hw]
  · rintro ⟨c, h1, h2, h3⟩
    refine ⟨fun y => c (ush cs χ st y), fun y => h1 _, ?_, ?_⟩
    · rw [comb_sh cs χ hM hst, h2]; simp only [ush_sh cs χ hst]
    · rw [h3, sum_sh cs χ hM hst]
      exact Finset.sum_congr rfl fun x _ => by rw [hw]; simp only [ush_sh cs χ hst]

/-! ### The periodic sequences -/

variable {a a' : B → B →₀ ℝ} {G : Matrix B B ℝ}

theorem rhoV_shft (w : HH B) : rhoV χ a (shft B w) = ng cs χ (rhoV χ a w) := by
  have : (rhoV χ a).comp (shft B) = (ng cs χ).comp (rhoV χ a) := by
    refine Finsupp.lhom_ext fun q r => ?_
    obtain ⟨i, m⟩ := q
    have e1 : (Finsupp.single (i, m) r : (B × ℤ) →₀ ℝ) = r • (Finsupp.single (i, m) 1 : (B × ℤ) →₀ ℝ) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have e2 : shft B (eA (i, m)) = eA (i, m + 1) := Finsupp.mapDomain_single
    rw [e1]
    change (rhoV χ a) (shft B (r • eA (i, m))) = ng cs χ (rhoV χ a (r • eA (i, m)))
    rw [map_smul, map_smul, map_smul, map_smul, e2, rhoV_eA, rhoV_eA, lft_succ]
  exact LinearMap.congr_fun this w

theorem per (w : cutSeq χ a a' G) (s : ℤ) : rhoV χ a (w.1 (s + LL)) = ng cs χ (rhoV χ a (w.1 s)) := by
  rw [w.2.2, rhoV_shft]

include hM hω in
theorem ks_per (w : cutSeq χ a a' G) (s : ℤ) : Ks χ ω a a' (s + LL) (rhoV χ a (w.1 (s + LL))) ↔ Ks χ ω a a' s (rhoV χ a (w.1 s)) := by
  rw [per, ks_sh cs χ hM hω]

include hM in
theorem wt_per {p : B → ℝ} (hp : ∀ i, 0 < p i) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) (w : cutSeq χ a a' G) (s : ℤ) :
    Wt χ p (s + LL) (rhoV χ a (w.1 (s + LL))) = Wt χ p s (rhoV χ a (w.1 s)) := by
  rw [per, wt_sh cs χ hM hp hP]

/-- a sum over one period does not depend on the period -/
theorem sum_period (n : ℕ) (F : ℤ → ℝ) (hF : ∀ s, F (s + n) = F s) (t : ℤ) : ∑ s ∈ Finset.Icc (t + 1) (t + n), F s = ∑ s ∈ Finset.Icc (0 + 1) (0 + (n : ℤ)), F s := by
  have h1 : ∀ t : ℤ, ∑ s ∈ Finset.Icc (t + 1) (t + n), F s = ∑ i ∈ Finset.range n, F (t + 1 + i) := by
    intro t
    refine Finset.sum_nbij' (fun s => (s - t - 1).toNat) (fun i => t + 1 + i) ?_ ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro s hs; rw [Finset.mem_Icc] at hs; omega
    · intro i hi; omega
    · intro s hs; rw [Finset.mem_Icc] at hs; congr 1; omega
  have h2 : ∀ t : ℤ, ∑ i ∈ Finset.range n, F (t + 1 + 1 + i) = ∑ i ∈ Finset.range n, F (t + 1 + i) := by
    intro t
    have e1 := Finset.sum_range_succ (fun i : ℕ => F (t + 1 + i)) n
    have e2 := Finset.sum_range_succ' (fun i : ℕ => F (t + 1 + i)) n
    rw [e1] at e2
    have e3 : F (t + 1 + (n : ℤ)) = F (t + 1 + ((0 : ℕ) : ℤ)) := by rw [hF]; simp
    rw [e3] at e2
    have e4 := add_right_cancel e2
    rw [e4]
    exact Finset.sum_congr rfl fun i _ => by congr 1; push_cast; ring
  rw [h1, h1]
  induction t using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [h2]; exact ih
  | pred k ih => rw [← h2, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]; exact ih

include hM in
theorem ph_period {p : B → ℝ} (hp : ∀ i, 0 < p i) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) (t : ℤ) (w : cutSeq χ a a' G) :
    Ph χ p a a' G t w = Ph χ p a a' G 0 w := by
  have h := sum_period (χ.order + 2) (fun s => Wt χ p s (rhoV χ a (w.1 s))) (fun s => by
    have := wt_per cs χ hM hp hP w s
    push_cast; exact this) t
  push_cast at h
  exact h

end FANMOCONE

namespace FANMOCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT FANCONE FANCUTS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "LL" => ((χ.order : ℤ) + 2)

/-! ### The cut spaces under the shift, and the periodic sequence of one vector -/

/-- the `k`-th power of the shift, `k ∈ ℤ` -/
noncomputable def shk (B : Type) (k : ℤ) : HH B →ₗ[ℝ] HH B := (Finsupp.lmapDomain ℝ ℝ fun p => (p.1, p.2 + k) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ((B × ℤ) →₀ ℝ))

theorem shk_eA (k : ℤ) (i : B) (m : ℤ) : shk B k (eA (i, m)) = eA (i, m + k) := Finsupp.mapDomain_single

theorem shft_shk (k : ℤ) (w : HH B) : shft B (shk B k w) = shk B (k + 1) w := by
  refine (Finsupp.mapDomain_comp (f := fun p : B × ℤ => (p.1, p.2 + k)) (g := fun p : B × ℤ => (p.1, p.2 + 1)) (v := w)).symm.trans ?_
  unfold shk
  congr 1
  funext p; simp only [Function.comp, add_assoc]

theorem shk_zero (w : HH B) : shk B 0 w = w := by
  have e : (fun p : B × ℤ => (p.1, p.2 + 0)) = id := by funext p; simp only [add_zero, id]
  change Finsupp.mapDomain (fun p : B × ℤ => (p.1, p.2 + 0)) (w : (B × ℤ) →₀ ℝ) = w
  rw [e]; exact Finsupp.mapDomain_id

variable {a a' : B → B →₀ ℝ} {G : Matrix B B ℝ}

theorem shk_eB (k : ℤ) (j : B) (m : ℤ) : shk B k (eB χ a a' G (j, m)) = eB χ a a' G (j, m + k) := by
  unfold eB
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, shk_eA]; congr 2
  simp only [Prod.mk.injEq, true_and]; ring

theorem time_add (v : B →₀ ℝ) (m k : ℤ) : time χ v (m + k) = time χ v m + k * LL := by unfold time; ring

theorem shk_cut (k s : ℤ) {w : HH B} (hw : w ∈ cut χ a a' G s) : shk B k w ∈ cut χ a a' G (s + k * LL) := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hw
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · have h3 : spA χ a (Set.Iio s) ≤ (spA χ a (Set.Iio (s + k * LL))).comap (shk B k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨i, m⟩, hm, rfl⟩
      change shk B k (eA (i, m)) ∈ spA χ a (Set.Iio (s + k * LL))
      rw [shk_eA]
      refine Submodule.subset_span ⟨(i, m + k), ?_, rfl⟩
      change time χ (a i) (m + k) < s + k * LL
      rw [time_add]
      have : time χ (a i) m < s := hm
      linarith
    exact h3 h1
  · have h3 : spB χ a a' G (Set.Ici s) ≤ (spB χ a a' G (Set.Ici (s + k * LL))).comap (shk B k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨j, m⟩, hm, rfl⟩
      change shk B k (eB χ a a' G (j, m)) ∈ spB χ a a' G (Set.Ici (s + k * LL))
      rw [shk_eB]
      refine Submodule.subset_span ⟨(j, m + k), ?_, rfl⟩
      change s + k * LL ≤ time χ (a' j) (m + k)
      rw [time_add]
      have : s ≤ time χ (a' j) m := hm
      linarith
    exact h3 h2

theorem LLpos : (0 : ℤ) < LL := by positivity

open Classical in
/-- the periodic sequence with the value `u` at `t`, and `0` at the times that are not `t` modulo `h + 2` -/
noncomputable def ins (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (t : ℤ) : cut χ a a' G t →ₗ[ℝ] cutSeq χ a a' G where
  toFun u := ⟨fun s => if LL ∣ s - t then shk B ((s - t) / LL) u.1 else 0, by
    refine ⟨fun s => ?_, fun s => ?_⟩ <;> beta_reduce
    · split_ifs with h
      · obtain ⟨k, hk⟩ := h
        have := shk_cut cs χ k t u.2
        rw [hk, Int.mul_ediv_cancel_left _ (LLpos cs χ).ne']
        rwa [show s = t + k * LL by linear_combination hk]
      · exact zero_mem _
    · by_cases h : LL ∣ s - t
      · obtain ⟨k, hk⟩ := h
        have e : s + LL - t = LL * (k + 1) := by linear_combination hk
        rw [e, hk, ite_eq_left (dvd_mul_right _ _), ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (LLpos cs χ).ne', Int.mul_ediv_cancel_left _ (LLpos cs χ).ne', shft_shk]
      · have h' : ¬ LL ∣ s + LL - t := fun h1 => h (by have := dvd_sub h1 (dvd_refl LL); rwa [show s + LL - t - LL = s - t by ring] at this)
        rw [ite_eq_right h, ite_eq_right h', map_zero]⟩
  map_add' u v := by
    refine Subtype.ext (funext fun s => ?_)
    change (if _ then shk B _ (u.1 + v.1) else 0) = (if _ then shk B _ u.1 else 0) + (if _ then shk B _ v.1 else 0)
    split_ifs
    · rw [map_add]
    · rw [add_zero]
  map_smul' r u := by
    refine Subtype.ext (funext fun s => ?_)
    change (if _ then shk B _ (r • u.1) else 0) = r • (if _ then shk B _ u.1 else 0)
    split_ifs
    · rw [map_smul]
    · rw [smul_zero]

theorem ins_self (t : ℤ) (u : cut χ a a' G t) : (ins cs χ a a' G t u).1 t = u.1 := by
  change (if LL ∣ t - t then shk B ((t - t) / LL) u.1 else 0) = _
  rw [sub_self, ite_eq_left (dvd_zero _), Int.zero_ediv, shk_zero]

theorem ins_off (t : ℤ) (u : cut χ a a' G t) {s : ℤ} (h : ¬ LL ∣ s - t) : (ins cs χ a a' G t u).1 s = 0 := ite_eq_right h

/-- a property with the period `h + 2` holds at all times if it holds in one period -/
theorem per_all {P : ℤ → Prop} (hP : ∀ s, P (s + LL) ↔ P s) (h : ∀ s ∈ Finset.Icc (0 + 1) (0 + LL), P s) (s : ℤ) : P s := by
  have h1 : ∀ (k s : ℤ), P (s + k * LL) ↔ P s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; rw [zero_mul, add_zero]
    | succ k ih => intro s; rw [show s + ((k : ℤ) + 1) * LL = s + k * LL + LL by ring, hP, ih]
    | pred k ih => intro s; rw [← ih s, ← hP (s + (-(k : ℤ) - 1) * LL), show s + (-(k : ℤ) - 1) * LL + LL = s + -(k : ℤ) * LL by ring]
  have hL := LLpos cs χ
  have h2 := Int.emod_add_mul_ediv (s - 1) LL
  have h3 := Int.emod_nonneg (s - 1) hL.ne'
  have h4 := Int.emod_lt_of_pos (s - 1) hL
  have h5 := h ((s - 1) % LL + 1) (Finset.mem_Icc.2 ⟨by linarith, by linarith⟩)
  rw [← h1 ((s - 1) / LL)] at h5
  rwa [show (s - 1) % LL + 1 + (s - 1) / LL * LL = s by linear_combination h2] at h5

include hM hω in
theorem kk_iff (w : cutSeq χ a a' G) (t : ℤ) (h0 : ∀ s, ¬ LL ∣ s - t → w.1 s = 0) (h : Ks χ ω a a' t (rhoV χ a (w.1 t))) : KK χ ω a a' G w := by
  have h1 : ∀ k : ℤ, Ks χ ω a a' (t + k * LL) (rhoV χ a (w.1 (t + k * LL))) := by
    intro k
    induction k using Int.induction_on with
    | zero => rwa [zero_mul, add_zero]
    | succ k ih =>
      have := (ks_per cs χ hM hω w _).2 ih
      rwa [show t + (k : ℤ) * LL + LL = t + ((k : ℤ) + 1) * LL by ring] at this
    | pred k ih =>
      refine (ks_per cs χ hM hω w _).1 ?_
      rwa [show t + (-(k : ℤ) - 1) * LL + LL = t + -(k : ℤ) * LL by ring]
  intro s
  by_cases hs : LL ∣ s - t
  · obtain ⟨k, hk⟩ := hs
    rw [show s = t + k * LL by linear_combination hk]; exact h1 k
  · rw [h0 s hs, map_zero]; exact K_zero cs χ s

variable (ha : Lists χ a) (ha' : Lists χ a') (hG : IsWindow χ a a' G)

include hM ha ha' hG in
theorem w_zero (w : cutSeq χ a a' G) (h : ∀ s ∈ Finset.Icc (0 + 1) (0 + LL), rhoV χ a (w.1 s) = 0) : w = 0 := by
  have h1 := per_all cs χ (P := fun s => rhoV χ a (w.1 s) = 0) (fun s => by
    rw [per]
    constructor
    · intro e; exact ng_inj cs χ (by rw [e, map_zero])
    · intro e; rw [e, map_zero]) h
  exact Subtype.ext (funext fun s => (rho B W M cs hM χ a a' ha ha' G hG).2 s _ (w.2.1 s) (h1 s))

include hM hω ha ha' hG in
theorem span_top : Submodule.span ℝ {w | KK χ ω a a' G w} = ⊤ := by
  classical
  have key : ∀ (t : ℤ) (u : cut χ a a' G t), ins cs χ a a' G t u ∈ Submodule.span ℝ {w | KK χ ω a a' G w} := by
    intro t u
    let P : Submodule ℝ (B →₀ ℝ) := ((Submodule.span ℝ {w | KK χ ω a a' G w}).comap (ins cs χ a a' G t)).map ((rhoV χ a).comp (cut χ a a' G t).subtype)
    have h1 : Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' t x}) ≤ P := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, h2, -⟩ := xinv B W M cs hM χ ω hω a a' ha ha' G hG t x hx
      refine ⟨⟨w, hw⟩, Submodule.subset_span ?_, h2⟩
      refine kk_iff cs χ hM hω _ t (fun s hs => ins_off cs χ t _ hs) ?_
      rw [ins_self]; change Ks χ ω a a' t (rhoV χ a w)
      rw [h2]; exact K_root cs χ hx
    have h3 : rhoV χ a u.1 ∈ P := h1 (by
      rw [← spanned B W M cs hM χ ω hω a a' ha ha' G hG t]; exact ⟨u.1, u.2, rfl⟩)
    obtain ⟨u', hu', e⟩ := h3
    have h4 : u' = u := by
      refine sub_eq_zero.1 (Subtype.ext ((rho B W M cs hM χ a a' ha ha' G hG).2 t _ (u' - u).2 ?_))
      change rhoV χ a (u'.1 - u.1) = 0
      rw [map_sub, sub_eq_zero]; exact e
    rw [← h4]; exact hu'
  refine Submodule.eq_top_iff'.2 fun w => ?_
  have h5 : w = ∑ t ∈ Finset.Icc (0 + 1) (0 + LL), ins cs χ a a' G t ⟨w.1 t, w.2.1 t⟩ := by
    refine sub_eq_zero.1 (w_zero cs χ hM ha ha' hG _ fun s hs => ?_)
    have h6 : (∑ t ∈ Finset.Icc (0 + 1) (0 + LL), ins cs χ a a' G t ⟨w.1 t, w.2.1 t⟩).1 s = w.1 s := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single s]
      · exact ins_self cs χ s _
      · intro t ht hts
        refine ins_off cs χ t _ fun ⟨k, hk⟩ => hts ?_
        rw [Finset.mem_Icc] at hs ht
        have hL := LLpos cs χ
        have c1 : k < 1 := by nlinarith [hs.2, ht.1]
        have c2 : -1 < k := by nlinarith [hs.1, ht.2]
        obtain rfl : k = 0 := by omega
        rw [mul_zero] at hk; linarith
      · intro h; exact absurd hs h
    change rhoV χ a (w.1 s - _) = 0
    rw [h6, sub_self, map_zero]
  rw [h5]
  exact Submodule.sum_mem _ fun t _ => key t _

end FANMOCONE

namespace FANMOCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT FANCONE FANCUTS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "LL" => ((χ.order : ℤ) + 2)

variable {a a' : B → B →₀ ℝ} {G : Matrix B B ℝ}

/-! ### The cone and the weight -/

theorem kk_add {v w : cutSeq χ a a' G} (hv : KK χ ω a a' G v) (hw : KK χ ω a a' G w) : KK χ ω a a' G (v + w) := fun s => by
  change Ks χ ω a a' s (rhoV χ a (v.1 s + w.1 s))
  rw [map_add]; exact K_add cs χ (hv s) (hw s)

theorem kk_smul {w : cutSeq χ a a' G} {r : ℝ} (hr : 0 ≤ r) (hw : KK χ ω a a' G w) : KK χ ω a a' G (r • w) := fun s => by
  change Ks χ ω a a' s (rhoV χ a (r • w.1 s))
  rw [map_smul]; exact K_smul cs χ (hw s) hr

theorem kk_zero : KK χ ω a a' G 0 := fun s => by
  change Ks χ ω a a' s (rhoV χ a 0)
  rw [map_zero]; exact K_zero cs χ s

variable {p : B → ℝ} (hp : ∀ i, 0 < p i)

include hM hω hp in
theorem wt_nonneg {s : ℤ} {v : B →₀ ℝ} (hv : Ks χ ω a a' s v) : 0 ≤ Wt χ p s v :=
  exp_nonneg cs χ hp ((minimum B W M cs hM χ ω hω p hp s).1 v (nn_K cs χ hM hω hv)).1.1

include hM hω hp in
theorem ph_smul {w : cutSeq χ a a' G} {r : ℝ} (hr : 0 ≤ r) (hw : KK χ ω a a' G w) : Ph χ p a a' G 0 (r • w) = r * Ph χ p a a' G 0 w := by
  unfold Ph
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change Wt χ p s (rhoV χ a (r • w.1 s)) = _
  rw [map_smul]
  exact ((minimum B W M cs hM χ ω hω p hp s).1 _ (nn_K cs χ hM hω (hw s))).2.2 r hr

include hM hω hp in
theorem ph_add {v w : cutSeq χ a a' G} (hv : KK χ ω a a' G v) (hw : KK χ ω a a' G w) : Ph χ p a a' G 0 (v + w) ≤ Ph χ p a a' G 0 v + Ph χ p a a' G 0 w := by
  unfold Ph
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  change Wt χ p s (rhoV χ a (v.1 s + w.1 s)) ≤ _
  rw [map_add]
  exact (minimum B W M cs hM χ ω hω p hp s).2 _ _ (nn_K cs χ hM hω (hv s)) (nn_K cs χ hM hω (hw s))

include hM hω hp in
theorem ph_nonneg {w : cutSeq χ a a' G} (hw : KK χ ω a a' G w) : 0 ≤ Ph χ p a a' G 0 w := Finset.sum_nonneg fun s _ => wt_nonneg cs χ hM hω hp (hw s)

variable (ha : Lists χ a) (ha' : Lists χ a') (hG : IsWindow χ a a' G)

include hM hω hp ha ha' hG in
theorem ph_pos {w : cutSeq χ a a' G} (hw : KK χ ω a a' G w) (hne : w ≠ 0) : 0 < Ph χ p a a' G 0 w := by
  by_contra h0
  refine hne (w_zero cs χ hM ha ha' hG w fun s hs => ?_)
  by_contra hs0
  have h1 := ((minimum B W M cs hM χ ω hω p hp s).1 _ (nn_K cs χ hM hω (hw s))).2.1 hs0
  exact h0 (Finset.sum_pos' (fun s _ => wt_nonneg cs χ hM hω hp (hw s)) ⟨s, hs, h1⟩)

/-! ### The operator -/

variable {U D : Module.End ℝ (cutSeq χ a a' G)} (hU : IsUp χ a a' G U) (hD : IsDn χ a a' G D)

include hM hω ha ha' hG hU in
theorem up_at (w : cutSeq χ a a' G) (s : ℤ) : rhoV χ a ((U w).1 (s + 1)) = upV χ ω a' s (rhoV χ a (w.1 s)) := (ops B W M cs hM χ ω hω a a' ha ha' G hG).1 U hU w s
include hM hω ha ha' hG hD in
theorem dn_at (w : cutSeq χ a a' G) (s : ℤ) : rhoV χ a ((D w).1 (s - 1)) = dnV χ ω a s (rhoV χ a (w.1 s)) := (ops B W M cs hM χ ω hω a a' ha ha' G hG).2 D hD w s

include hM hω ha ha' hG hU in
theorem kk_up {w : cutSeq χ a a' G} (hw : KK χ ω a a' G w) : KK χ ω a a' G (U w) := fun s => by
  have h := (cones B W M cs hM χ ω hω a a' ha ha' (s - 1) _ (hw (s - 1))).1
  rw [← up_at cs χ hM hω ha ha' hG hU, sub_add_cancel] at h
  exact h
include hM hω ha ha' hG hD in
theorem kk_dn {w : cutSeq χ a a' G} (hw : KK χ ω a a' G w) : KK χ ω a a' G (D w) := fun s => by
  have h := (cones B W M cs hM χ ω hω a a' ha ha' (s + 1) _ (hw (s + 1))).2
  rw [← dn_at cs χ hM hω ha ha' hG hD, add_sub_cancel_right] at h
  exact h

theorem sum_move (t : ℤ) (F : ℤ → ℝ) : ∑ s ∈ Finset.Icc (0 + 1) (0 + LL), F (s + t) = ∑ s ∈ Finset.Icc (t + 1) (t + LL), F s := by
  refine Finset.sum_nbij' (fun s => s + t) (fun s => s - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_Icc] at hs ⊢; constructor <;> linarith
  · intro s hs; rw [Finset.mem_Icc] at hs ⊢; constructor <;> linarith
  · intro s _; exact add_sub_cancel_right _ _
  · intro s _; exact sub_add_cancel _ _
  · intro s _; rfl

variable (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p)

include hM hω hp hP ha ha' hG hU hD in
theorem ph_step {w : cutSeq χ a a' G} (hw : KK χ ω a a' G w) : Ph χ p a a' G 0 ((U + D) w) ≤ kap χ * Ph χ p a a' G 0 w := by
  have h1 : Ph χ p a a' G 0 ((U + D) w) ≤ Ph χ p a a' G 0 (U w) + Ph χ p a a' G 0 (D w) :=
    ph_add cs χ hM hω hp (kk_up cs χ hM hω ha ha' hG hU hw) (kk_dn cs χ hM hω ha ha' hG hD hw)
  have h2 : Ph χ p a a' G 0 (U w) = ∑ s ∈ Finset.Icc (0 + 1) (0 + LL), Wt χ p (s + 1) (upV χ ω a' s (rhoV χ a (w.1 s))) := by
    rw [← ph_period cs χ hM hp hP 1 (U w)]
    unfold Ph
    rw [← sum_move cs χ 1 fun s => Wt χ p s (rhoV χ a ((U w).1 s))]
    exact Finset.sum_congr rfl fun s _ => by rw [up_at cs χ hM hω ha ha' hG hU]
  have h3 : Ph χ p a a' G 0 (D w) = ∑ s ∈ Finset.Icc (0 + 1) (0 + LL), Wt χ p (s - 1) (dnV χ ω a s (rhoV χ a (w.1 s))) := by
    rw [← ph_period cs χ hM hp hP (-1) (D w)]
    unfold Ph
    rw [← sum_move cs χ (-1) fun s => Wt χ p s (rhoV χ a ((D w).1 s))]
    exact Finset.sum_congr rfl fun s _ => by rw [← sub_eq_add_neg, dn_at cs χ hM hω ha ha' hG hD]
  refine h1.trans ?_
  rw [h2, h3, ← Finset.sum_add_distrib]
  unfold Ph kap
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => FANCONE.contract B W M cs hM χ ω hω p hp hP a a' ha ha' s _ (hw s)

include hM in
theorem kap_pos : 0 < kap χ := by
  have h2h : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2 : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2h
  refine mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have : 0 < Real.pi / ((χ.order : ℝ) + 1) := by positivity
    linarith [Real.pi_pos]
  · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)

theorem cone : CONE := by
  intro B W _ _ M _ _ cs hM χ ω hω p hp hP a a' ha ha' G hG
  refine ⟨⟨kk_zero cs χ, fun v w hv hw => kk_add cs χ hv hw, fun r w hr hw => kk_smul cs χ hr hw, span_top cs χ hM hω ha ha' hG⟩,
    ⟨fun t w => ph_period cs χ hM hp hP t w, fun w hw h => ph_pos cs χ hM hω hp ha ha' hG hw h, fun r w hr hw => ph_smul cs χ hM hω hp hr hw, fun v w hv hw => ph_add cs χ hM hω hp hv hw⟩,
    fun U D hU hD w hw => ⟨kk_add cs χ (kk_up cs χ hM hω ha ha' hG hU hw) (kk_dn cs χ hM hω ha ha' hG hD hw), ph_step cs χ hM hω hp ha ha' hG hU hD hP hw⟩⟩

/-! ### The powers -/

include hM hω hp hP ha ha' hG hU hD in
theorem pow_step {w : cutSeq χ a a' G} (hw : KK χ ω a a' G w) (N : ℕ) :
    KK χ ω a a' G (((U + D) ^ N) w) ∧ Ph χ p a a' G 0 (((U + D) ^ N) w) ≤ kap χ ^ N * Ph χ p a a' G 0 w := by
  induction N with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact ⟨hw, le_rfl⟩
  | succ N ih =>
    have e : ((U + D) ^ (N + 1)) w = (U + D) (((U + D) ^ N) w) := by rw [pow_succ']; rfl
    rw [e]
    refine ⟨kk_add cs χ (kk_up cs χ hM hω ha ha' hG hU ih.1) (kk_dn cs χ hM hω ha ha' hG hD ih.1), ?_⟩
    refine (ph_step cs χ hM hω hp ha ha' hG hU hD hP ih.1).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (kap_pos cs χ hM).le

include hM hω hp in
/-- a linear form is bounded by the weight `W_s` on the cone `K_s` -/
theorem form_wt (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) (s : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, Ks χ ω a a' s v → |g v| ≤ C * Wt χ p s v := by
  refine ⟨∑ x ∈ Win χ s, |g (dd χ x)| / (p x.2 * ph χ.order ((x.1 : ℝ) - s)), Finset.sum_nonneg fun x hx => div_nonneg (abs_nonneg _) (wt_pos cs χ hp hx).le, fun v hv => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ((minimum B W M cs hM χ ω hω p hp s).1 v (nn_K cs χ hM hω hv)).1.1
  rw [h3]
  conv_lhs => rw [h2, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx0 := wt_pos cs χ hp hx
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (h1 x)]
  have h4 : |g (dd χ x)| / (p x.2 * ph χ.order ((x.1 : ℝ) - s)) ≤ ∑ x ∈ Win χ s, |g (dd χ x)| / (p x.2 * ph χ.order ((x.1 : ℝ) - s)) :=
    Finset.single_le_sum (f := fun x => |g (dd χ x)| / (p x.2 * ph χ.order ((x.1 : ℝ) - s))) (fun x hx => div_nonneg (abs_nonneg _) (wt_pos cs χ hp hx).le) hx
  calc c x * |g (dd χ x)| = |g (dd χ x)| / (p x.2 * ph χ.order ((x.1 : ℝ) - s)) * (c x * (p x.2 * ph χ.order ((x.1 : ℝ) - s))) := by
          rw [mul_comm (c x) (p x.2 * _), ← mul_assoc, div_mul_cancel₀ _ hx0.ne', mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (mul_nonneg (h1 x) hx0.le)

include hM hω hp ha ha' hG in
/-- a linear form on the space of `Mo` is bounded by the weight on the cone `K` -/
theorem form_ph (f : cutSeq χ a a' G →ₗ[ℝ] ℝ) : ∃ C : ℝ, ∀ w, KK χ ω a a' G w → |f w| ≤ C * Ph χ p a a' G 0 w := by
  classical
  let I : Type := {s : ℤ // s ∈ Finset.Icc (0 + 1) (0 + LL)}
  let _ : Fintype I := Finset.fintypeCoeSort (Finset.Icc (0 + 1) (0 + LL))
  let _ : DecidableEq I := Classical.decEq I
  let R : cutSeq χ a a' G →ₗ[ℝ] (I → B →₀ ℝ) := LinearMap.pi fun s => (rhoV χ a).comp ((LinearMap.proj s.1).comp (cutSeq χ a a' G).subtype)
  have hR : LinearMap.ker R = ⊥ := (LinearMap.ker_eq_bot').2 fun w hw => w_zero cs χ hM ha ha' hG w fun s hs => congrFun hw ⟨s, hs⟩
  obtain ⟨L, hL⟩ := R.exists_leftInverse_of_injective hR
  have h1 : ∀ w, f w = ∑ s : I, (f.comp L) (Pi.single s (rhoV χ a (w.1 s.1))) := by
    intro w
    have e : R w = ∑ s : I, Pi.single s (R w s) := (Finset.univ_sum_single _).symm
    have e2 : L (R w) = w := LinearMap.congr_fun hL w
    conv_lhs => rw [← e2, e, map_sum, map_sum]
    rfl
  choose C hC0 hC using fun s : I => form_wt cs χ hM hω (a := a) (a' := a') hp ((f.comp L).comp (LinearMap.single ℝ (fun _ : I => B →₀ ℝ) s)) s.1
  refine ⟨∑ s : I, C s, fun w hw => ?_⟩
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  refine (hC s _ (hw s.1)).trans (mul_le_mul_of_nonneg_left ?_ (hC0 s))
  exact Finset.single_le_sum (f := fun t => Wt χ p t (rhoV χ a (w.1 t))) (fun t _ => wt_nonneg cs χ hM hω hp (hw t)) s.2

theorem powers : POWERS := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG U D hU hD
  refine ⟨fun ω hω p hp hP w hw N => pow_step cs χ hM hω hp ha ha' hG hU hD hP hw N, fun f w => ?_⟩
  obtain ⟨-, -, -, ⟨p, hp, hP⟩, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  obtain ⟨ω, hω⟩ : ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := F24.Glue.exists_isFundamentalWeights cs
  obtain ⟨C, hC⟩ := form_ph cs χ hM hω hp ha ha' hG f
  have h1 : w ∈ Submodule.span ℝ {w | KK χ ω a a' G w} := by rw [span_top cs χ hM hω ha ha' hG]; trivial
  have hk := kap_pos cs χ hM
  induction h1 using Submodule.span_induction with
  | mem w hw =>
    refine ⟨|C| * Ph χ p a a' G 0 w, fun N => ?_⟩
    obtain ⟨h2, h3⟩ := pow_step cs χ hM hω hp ha ha' hG hU hD hP hw N
    refine (hC _ h2).trans ?_
    calc C * Ph χ p a a' G 0 (((U + D) ^ N) w) ≤ |C| * Ph χ p a a' G 0 (((U + D) ^ N) w) := mul_le_mul_of_nonneg_right (le_abs_self C) (ph_nonneg cs χ hM hω hp h2)
      _ ≤ |C| * (kap χ ^ N * Ph χ p a a' G 0 w) := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
      _ = _ := by ring
  | zero => exact ⟨0, fun N => by rw [map_zero, map_zero, abs_zero, zero_mul]⟩
  | add v w _ _ hv hw =>
    obtain ⟨C1, h1⟩ := hv
    obtain ⟨C2, h2⟩ := hw
    refine ⟨C1 + C2, fun N => ?_⟩
    rw [map_add, map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 N) (h2 N))
  | smul r w _ hw =>
    obtain ⟨C1, h1⟩ := hw
    refine ⟨|r| * C1, fun N => ?_⟩
    rw [map_smul, map_smul, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 N) (abs_nonneg r)

end FANMOCONE

namespace FANMOCONE

theorem unitProof_FANMOCONE : UNIT_FANMOCONE := ⟨cone, powers, perron, edge⟩

end FANMOCONE
