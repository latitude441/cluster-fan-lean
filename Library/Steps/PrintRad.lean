/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 4.10 along the printed proof

Source: "Cluster parking functions and the doubled cluster fan", proof of Theorems 4.10 and 4.11, "Matrices for Up and Dn", "Two row vectors" and "The case q ≥ 0" for `q = 0`.
-/

namespace PRINTROWS

open Finset Real

section
variable {X V : Type} [Fintype X] [AddCommGroup V] [Module ℝ V] {h : ℕ} {Up Dn : Module.End ℝ V} (S : Data X V h Up Dn)

/-- `w₁ N̂ ≤ 2 cos η w₁` for `q = 0` -/
theorem row_all {η : ℝ} (hη : 0 < η) (hη' : η < π / h) (hq : sin (((h : ℝ) + 1) * η) = 0) (x : X) :
    ∑ z, w1 S η z * (S.U z x + S.D z x) ≤ 2 * cos η * w1 S η x := by
  have h1 := row_U S hη hη' x
  have h2 := row_D S (q := 0) hη hη' (by rw [hq]; ring) x
  have h3 := f_rec (q := 0) η (S.k x)
  have e : w2 S η 0 = w1 S η := by funext z; unfold w2 w1 f2 f1; ring
  rw [e] at h2
  have e1 : ∑ z, w1 S η z * (S.U z x + S.D z x) = row S.U (w1 S η) x + row S.D (w1 S η) x := by
    unfold row; rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
  rw [e1]
  calc _ ≤ S.wt x * (f1 η (S.k x) + f2 η 0 (S.k x + 2)) := by rw [mul_add]; exact add_le_add h1 h2
    _ = _ := by rw [h3]; unfold w1; ring

include S in
/-- every complex eigenvalue of `Up + Dn` has an absolute value `≤ 2 cos (π / (h + 1))` -/
theorem eig_C (h1 : 1 ≤ h) (z : ℂ) (hz : Module.End.HasEigenvalue ((Up + Dn).baseChange ℂ) z) : ‖z‖ ≤ 2 * cos (π / ((h : ℝ) + 1)) := by
  classical
  let A : Matrix X X ℝ := Matrix.of fun z x => S.U z x + S.D z x
  -- `p N̂ = N p`
  have a1 : ∀ y : X → ℝ, P S (A.mulVec y) = (Up + Dn) (P S y) := fun y => by
    rw [LinearMap.add_apply, ← P_U, ← P_D, ← map_add]
    congr 1; funext i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, mv_apply, add_mul, sum_add_distrib]
  have a2 : ∀ (n : ℕ) (y : X → ℝ), P S ((A ^ n).mulVec y) = ((Up + Dn) ^ n) (P S y) := fun n => by
    induction n with
    | zero => intro y; simp
    | succ n ih => intro y; rw [pow_succ, ← Matrix.mulVec_mulVec, ih, a1, pow_succ]; rfl
  have a3 : ∀ (q : Polynomial ℝ) (y : X → ℝ), P S ((Polynomial.aeval A q).mulVec y) = (Polynomial.aeval (Up + Dn) q) (P S y) := fun q y => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, map_add, hp, hq]; rfl
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.smul_mulVec, map_smul, a2]; rfl
  -- the characteristic polynomial of the matrix is zero at `N`
  have a4 : Polynomial.aeval (Up + Dn) A.charpoly = 0 := LinearMap.ext fun v => by
    obtain ⟨y, rfl⟩ := P_surj S v
    rw [← a3, Matrix.aeval_self_charpoly, Matrix.zero_mulVec, map_zero]; rfl
  have a5 : Polynomial.aeval ((Up + Dn).baseChange ℂ) A.charpoly = 0 := by
    have := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V) (Up + Dn) A.charpoly
    rw [a4, map_zero] at this
    exact this
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have a6 := Module.End.aeval_apply_of_hasEigenvector (p := A.charpoly.map (algebraMap ℝ ℂ)) hv
  rw [Polynomial.aeval_map_algebraMap, a5, LinearMap.zero_apply] at a6
  have a7 : (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 := (smul_eq_zero.1 a6.symm).resolve_right hv.2
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly] at a7
  obtain ⟨y, hy, hy'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 a7
  have a8 : ∀ i, z * y i = ∑ j, ((A i j : ℝ) : ℂ) * y j := fun i => by
    have := congrFun hy' i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [show (Matrix.scalar X z).mulVec y i = z * y i by rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]] at this
    rw [this]; rfl
  -- the row vector
  have hh : (0 : ℝ) < h := by exact_mod_cast h1
  set η := π / ((h : ℝ) + 1) with he
  have hη : 0 < η := by positivity
  have hη' : η < π / h := div_lt_div_of_pos_left pi_pos hh (by linarith)
  have hq : sin (((h : ℝ) + 1) * η) = 0 := by rw [he, mul_div_cancel₀ _ (by positivity : (h : ℝ) + 1 ≠ 0), sin_pi]
  have hw := w1_pos S hη hη'
  have hs : 0 < ∑ x, w1 S η x * ‖y x‖ := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hy
    exact sum_pos' (fun x _ => mul_nonneg (hw x).le (norm_nonneg _)) ⟨x, mem_univ x, mul_pos (hw x) (norm_pos_iff.2 hx)⟩
  refine le_of_mul_le_mul_right ?_ hs
  calc ‖z‖ * ∑ x, w1 S η x * ‖y x‖ = ∑ i, w1 S η i * ‖z * y i‖ := by rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [norm_mul]; ring
    _ ≤ ∑ i, w1 S η i * ∑ j, A i j * ‖y j‖ := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
        rw [a8 i]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        have h5 : 0 ≤ A i j := add_nonneg (S.U_nn i j) (S.D_nn i j)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h5]
    _ = ∑ j, (∑ i, w1 S η i * (S.U i j + S.D i j)) * ‖y j‖ := by
        simp only [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [A, Matrix.of_apply]; ring
    _ ≤ ∑ j, 2 * cos η * w1 S η j * ‖y j‖ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (row_all S hη hη' hq j) (norm_nonneg _)
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

end

end PRINTROWS

namespace PRINTRAD

open F1 F16 F74 FANCHAR FANTRUNC FANTWO

/-- **Theorem 4.10 of the print, for every `m ≥ 1`.**

Statement. Let `W` be a finite irreducible Coxeter group and `m ≥ 1`. Let `C` and `D` be `m`-clusters with condition (3.6) (for `m = 1`: any two clusters), let `𝒱` be the direct sum
of the cut spaces modulo the shift, and let `Up` and `Dn` be the operators on `𝒱`. Every complex eigenvalue `λ` of `Mo = Up + Dn` satisfies `|λ| ≤ 2 cos (π / (h + 1))`.

Hand proof (the printed one). The finite set `𝒳`, the union of the sets `X_s` modulo the shift, spans `𝒱` by Lemma 4.8. By Proposition 4.7 the operators `Up` and `Dn` have matrices
`Û`, `D̂` with entries `≥ 0` on `ℝ^𝒳`, `Û` lowers the height `k_x = t_x - s` and `D̂` raises it. So each eigenvalue of `Mo` is one of `N̂ = Û + D̂`. The row vector
`w₁(x) = ρ_x sin((k_x + 1) η)` with `η = π / (h + 1)` is positive, and `w₁ N̂ ≤ 2 cos η w₁`: the two inequalities (4.10) come from the two linear forms and from the increasing
function `sin(u η) / sin(u π / h)`. If `N̂ y = λ y`, then `|λ| Σ w₁(x) |y_x| ≤ Σ (w₁ N̂)(x) |y_x| ≤ 2 cos η Σ w₁(x) |y_x|`.

Fidelity. The print states the theorem for `m = 1`; the statement here has every `m ≥ 1`, and its case `m = 1` has no condition on `C` and `D` (the last line). An eigenvalue on
`𝒱 ⊗ ℂ` is an eigenvalue of the base change to `ℂ`. That the bound is reached is Remark 4.12, which is not in this statement (release: `FCJOINE`, `FANCHAR`). -/
def UNIT_PRINTRAD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ m : ℕ, 1 ≤ m →
      ∀ C D : Set (ℤ × B), VIII11M.IsCl χ st m C → VIII11M.IsCl χ st m D → (m = 1 ∨ VIII11M.Ml1 χ m C D) →
        ∀ G, VIII11M.IsG χ m C D G → (∃ U, VIII11M.IsUpp χ st m C D G U) ∧ (∃ D', VIII11M.IsDnn χ st m C D G D') ∧
          ∀ U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G), VIII11M.IsUpp χ st m C D G U → VIII11M.IsDnn χ st m C D G D' →
            ∀ z : ℂ, Module.End.HasEigenvalue ((U + D').baseChange ℂ) z → ‖z‖ ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))

theorem unitProof_PRINTRAD : UNIT_PRINTRAD := by
  classical
  intro B W _ _ M _ _ cs hM χ st hst' m hm C D cC cD hc G hG
  have hω : IsFundamentalWeights M (MLWEAK.om M) := by
    obtain ⟨ω, h⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
    rwa [← MLWEAK.om_uniq cs h]
  have hst := PRINTSTEPS.st_u hM χ hst'
  have h1 : VIII11M.Ml1 χ m C D := hc.elim (fun e => by subst e; exact PRINTSTEPS.ml1_one hM χ hω cC.1 cD.1) id
  obtain ⟨θ', κ, H⟩ := PRINTPHASE.lk1_all cs χ hM hst hm hst' cC cD h1 hω
  obtain ⟨x, hx⟩ := VIII11M.enu_ex hM χ hm hst' cC
  obtain ⟨z, hz⟩ := VIII11M.enu_ex hM χ hm hst' cD
  obtain ⟨K, hK⟩ := VIII11M.K_ex hM χ hm hst' cD C
  obtain ⟨kI, gI⟩ := PRINTLAW.inv_of cs χ hM hω H hG hK
  obtain ⟨-, fin, U, D', hU, hD', -⟩ := PRINTCHAR.mchar χ hM hm hst' cC.1 cD.1 h1 kI gI hG hK hx hz
  refine ⟨⟨U, hU⟩, ⟨D', hD'⟩, fun U D' hU hD' l hl => ?_⟩
  have o2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have o2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast o2
  have hpi := Real.pi_pos
  obtain ⟨st0, hst0, -, ⟨p, hpos, hp⟩, hu⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have est : st = st0 := funext fun i => FANPLACE.sinj (neg_injective ((hst i).symm.trans (hst0 i)))
  have hps := (hu p (Real.pi / χ.order) hpos (by positivity) (div_le_self hpi.le (by linarith)) hp).2
  rw [← est] at hps
  obtain ⟨S⟩ := PRINTLAW.data cs χ hM hω hst hm hp H hG hpos hps hU hD'
  exact PRINTROWS.eig_C S (by omega) l hl

end PRINTRAD
