/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base009.Plane
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANPERRON

open F16

/-- The matrix `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j` and `Γ_ii = 0`, for simple roots with `⟨α, α⟩ = 2` (twice the canonical form, in which the roots have
the length 1). -/
noncomputable def Gam {B : Type} [DecidableEq B] (M : CoxeterMatrix B) : Matrix B B ℝ :=
  Matrix.of fun i j => if i = j then 0 else -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))

/-- For every finite irreducible Coxeter system and every colouring, with the order `h` of the Coxeter element:
(1) the longest element `w₀` maps each simple root `α_i` to the negative `-α_{i*}` of exactly one simple root, and `i ↦ i*` is an involution;
(2) `Γ` has an eigenvector `ρ` with positive entries for the eigenvalue `2 cos(π/h)`;
(3) for every vector `ρ` with positive entries and every number `φ` in `[0, π]` with `Γ ρ = 2 cos φ · ρ`: `φ = π/h`, and `ρ_{i*} = ρ_i` for all `i`. -/
def UNIT_FANPERRON : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) ∧ (∀ i, st (st i) = i) ∧
      (∃ ρ : B → ℝ, (∀ i, 0 < ρ i) ∧ (Gam M).mulVec ρ = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • ρ) ∧
      ∀ (ρ : B → ℝ) (φ : ℝ), (∀ i, 0 < ρ i) → 0 ≤ φ → φ ≤ Real.pi → (Gam M).mulVec ρ = (2 * Real.cos φ) • ρ →
        φ = Real.pi / (χ.order : ℝ) ∧ ∀ i, ρ (st i) = ρ i

end FANPERRON

namespace FANPERRON

open F16

/-- Source: Lemma 4.9 of the paper on the doubled fan and Lemma 2.21 of the paper on the geometry.

Hand proof: The longest element w_0 maps the simple roots to the negatives of the simple roots, w_0
alpha_i = -alpha_i*, and i -> i* is an involution that keeps the numbers m_ij. The theorem on the
Coxeter plane gives a vector v > 0 with Gamma v = 2 cos(pi/h) v. Let rho > 0 and Gamma rho = 2
cos(phi) rho with 0 <= phi <= pi. As Gamma is symmetric, 2 cos(phi) <rho,v> = 2 cos(pi/h) <rho,v>,
and <rho,v> > 0. So the cosines are equal, and phi = pi/h because the cosine is injective on [0,pi].
By the theorem of Perron and Frobenius for the symmetric matrix Gamma >= 0 with a connected graph,
the eigenspace is a line spanned by a vector u > 0. So rho = c u. The vector with the entries rho_i*
is an eigenvector for the same eigenvalue, because Gamma is invariant under i -> i*; so it is c' u.
Both vectors have the same sum of the entries, so c = c' and rho_i* = rho_i.

Fidelity: The statement contains the printed one. It adds the existence of rho and the property of
w_0. The formal route uses the uniqueness of the positive eigenvector; the printed proof uses the
vector of the Coxeter plane and the action of w_0 on it. -/
theorem unitProof_FANPERRON : UNIT_FANPERRON := by
  intro B W _ _ M _ _ cs hM χ
  have hne : Nonempty B := hM.1
  have hM9 := (F16.Glue.isIrreducible_iff_F9 M).mp hM
  have hsr : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot (F9.opp cs Set.univ i) :=
    fun i => F9.longest_simpleRoot cs i
  have hst : ∀ i, F9.opp cs Set.univ (F9.opp cs Set.univ i) = i := fun i => (F9.opp_univ_involutive cs).1 i
  have hMst : ∀ i j, M (F9.opp cs Set.univ i) (F9.opp cs Set.univ j) = M i j := (F9.opp_univ_involutive cs).2
  set st := F9.opp cs Set.univ with hstd
  obtain ⟨v, hv, he, -⟩ := F9.lemmaAW_perron cs hM9 (F16.Glue.toF9 χ)
  have hcos : ∀ i j, i ≠ j → F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / (M i j : ℝ)) :=
    fun i j _ => F8.Bridge.geometricForm_simpleRoot_simpleRoot i j
  have hG : Gam M = (2 : ℝ) • F9.cosMatrix M := by
    ext i j
    unfold Gam F9.cosMatrix
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, smul_zero]
    · rw [ite_eq_right h, ite_eq_right h, hcos i j h, smul_eq_mul]; ring
  have hv2 : (Gam M).mulVec v = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • v := by
    rw [hG, Matrix.smul_mulVec, he, smul_smul]; rfl
  have hsym : ∀ i j, Gam M i j = Gam M j i := fun i j => by
    unfold Gam
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hcos i j h, hcos j i (Ne.symm h), M.symmetric i j]
  refine ⟨st, hsr, hst, ⟨v, hv, hv2⟩, fun ρ φ hρ h0 hπ h => ?_⟩
  -- two positive eigenvectors of a symmetric matrix have the same eigenvalue
  have hpair : ∀ (x y : B → ℝ) (l m : ℝ), (Gam M).mulVec x = l • x → (Gam M).mulVec y = m • y → l * ∑ i, x i * y i = m * ∑ i, x i * y i := by
    intro x y l m hx hy
    have e1 : ∑ i, (Gam M).mulVec x i * y i = ∑ i, x i * (Gam M).mulVec y i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]; ring
    rw [hx, hy] at e1
    simp only [Pi.smul_apply, smul_eq_mul] at e1
    rw [Finset.mul_sum, Finset.mul_sum]
    calc _ = ∑ i, l * x i * y i := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := e1.trans (Finset.sum_congr rfl fun i _ => by ring)
  have hspos : ∀ x y : B → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) → 0 < ∑ i, x i * y i := fun x y hx hy =>
    Finset.sum_pos (fun i _ => mul_pos (hx i) (hy i)) Finset.univ_nonempty
  have hval : 2 * Real.cos φ = 2 * Real.cos (Real.pi / (χ.order : ℝ)) := mul_right_cancel₀ (hspos ρ v hρ hv).ne' (hpair ρ v _ _ h hv2)
  have hord : (1 : ℝ) ≤ χ.order := by
    have : 0 < χ.order := orderOf_pos _
    exact_mod_cast this
  have hφ : φ = Real.pi / (χ.order : ℝ) := by
    refine Real.injOn_cos ⟨h0, hπ⟩ ⟨by positivity, div_le_self Real.pi_pos.le hord⟩ (by linarith)
  refine ⟨hφ, ?_⟩
  -- the eigenspace is a line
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
      · have h1 : M i j ≠ 1 := fun h' => hij (M.off_diagonal i j |> fun f => by by_contra hc; exact f hc h')
        have h2 : (2 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (show 2 ≤ M i j by omega)
        refine Real.cos_nonneg_of_mem_Icc ⟨by have : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
                                              linarith [Real.pi_pos], ?_⟩
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  have hconn : (F9.supportGraph (F9.cosMatrix M)).Connected := by
    rw [F9.Plane.supportGraph_cosMatrix cs]; exact hM9.2
  obtain ⟨μ, u, hu, hue, -, hline⟩ := F9.Glue.perronFrobenius_symm (F9.cosMatrix M) hsy hnn hconn
  have hue2 : (Gam M).mulVec u = (2 * μ) • u := by rw [hG, Matrix.smul_mulVec, hue, smul_smul]
  have hμ : 2 * Real.cos φ = 2 * μ := mul_right_cancel₀ (hspos ρ u hρ hu).ne' (hpair ρ u _ _ h hue2)
  have hall : ∀ x : B → ℝ, (Gam M).mulVec x = (2 * Real.cos φ) • x → ∃ c : ℝ, x = c • u := fun x hx => hline x (by
    rw [hG, Matrix.smul_mulVec, hμ, ← smul_smul] at hx
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) hx)
  -- the permuted vector is an eigenvector too
  have hGst : ∀ i j, Gam M (st i) (st j) = Gam M i j := by
    intro i j
    rw [hG, Matrix.smul_apply, Matrix.smul_apply]
    unfold F9.cosMatrix
    rw [Matrix.of_apply, Matrix.of_apply, hstd, hMst i j]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (by rw [hij])]
    · rw [ite_eq_right hij, ite_eq_right (fun h' => hij (by rw [← hst i, ← hst j, hstd, h']))]
  have hperm : (Gam M).mulVec (fun i => ρ (st i)) = (2 * Real.cos φ) • fun i => ρ (st i) := by
    funext i
    have := congrFun h (st i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← this]
    let e : B ≃ B := ⟨st, st, hst, hst⟩
    rw [← Equiv.sum_comp e fun j => Gam M (st i) j * ρ j]
    exact Finset.sum_congr rfl fun j _ => by rw [show e j = st j from rfl, hGst]
  obtain ⟨c, hc⟩ := hall ρ h
  obtain ⟨c', hc'⟩ := hall _ hperm
  have hsum : ∑ i, ρ (st i) = ∑ i, ρ i := Equiv.sum_comp (⟨st, st, hst, hst⟩ : B ≃ B) ρ
  have hcc : c' = c := by
    have e1 : ∑ i, ρ (st i) = c' * ∑ i, u i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => congrFun hc' i
    have e2 : ∑ i, ρ i = c * ∑ i, u i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => congrFun hc i
    rw [e1, e2] at hsum
    exact mul_right_cancel₀ (Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty).ne' hsum
  intro i
  have h1 := congrFun hc' i
  have h2 := congrFun hc i
  rw [h1, h2, hcc]

end FANPERRON
