/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Line

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

open Topology Filter
namespace LOC6Z
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP LINEZ

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The `W`-invariant Hermitian norm on `V_ℂ`: `|x|² = (Re x, Re x) + (Im x, Im x)`, in the coordinates of the simple roots. -/
noncomputable def nrm (M : CoxeterMatrix B) (x : B → ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) * ((x i).re * (x j).re + (x i).im * (x j).im))

/-- The complex bilinear extension of the reflection form: `bil M x η = (x, η)`. -/
noncomputable def bil (M : CoxeterMatrix B) (x : B → ℂ) : (B → ℂ) →L[ℂ] ℂ := ∑ i, x i • pr M (simpleRoot i)

/-- The sector `s = { x : Re (e (b, x)) > 0 for the roots b that are positive on the chamber w C }`; these roots are the `w u`, `u` a positive root. -/
def Sec (cs : CoxeterSystem M W) (w : W) (e : ℂ) : Set (B → ℂ) :=
  {x | ∀ u : Lbl cs, IsNonneg u.1 → 0 < (e * pr M (F16.CoxeterSystem.geometricRepresentation cs w u.1) x).re}

/-- `g` solves `dg = Om g - dρ` on `s`. -/
def SolSrc (cs : CoxeterSystem M W) (ρ g : (B → ℂ) → B → ℂ) (s : Set (B → ℂ)) : Prop :=
  ∀ x ∈ s, DifferentiableAt ℂ g x ∧ ∀ ξ, fderiv ℂ g x ξ = Om cs x ξ (g x) - fderiv ℂ ρ x ξ

end Defs

/-- `W` is a finite Coxeter group, not necessarily irreducible, `x₀` a real vector on no mirror, `0 < δ ≤ |(b, x₀)|` for all roots `b` (length 1), `s` a sector, `|e| = 1`.
(a), (b) For each `x ∈ s` there is a `v` with `|v|² = 2 |x₀|²` such that for all real `t ≥ 0` the point `x + tv` is in `s` and `|(b, x + tv)| ≥ max(|(b, x)|, tδ)` for all roots `b`; and for this `v` and each solution `g` of `dg = Om g - dρ` on `s`, `ρ` a holomorphic map on `V_ℂ`,
`|g(x)| ≤ |g(x + v)| + ∫₀¹ |(D_v ρ)(x + tv)| dt`.
(c) For each radius `r` there is a compact set `K ⊆ s` such that for each `ρ` there is a constant `D` with: `|g| ≤ A` on `K` gives `|g| ≤ A + D` on `s ∩ {‖x‖ ≤ r}`, for each solution `g`. So each solution is bounded on `s ∩ {‖x‖ ≤ r}`.
(d) A function `G` with `dG = (g, dx)` on `s` is Lipschitz on `s ∩ {‖x‖ ≤ r}` for each `r`, and it has a continuous extension to the closure of `s`. -/
def UNIT_LOC6 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (x₀ : B →₀ ℝ) (δ : ℝ), 0 < δ →
    (∀ b ∈ roots cs, δ ≤ |F16.CoxeterMatrix.geometricForm M b x₀|) → ∀ (w : W) (e : ℂ), ‖e‖ = 1 →
    (∀ x ∈ Sec cs w e, ∃ v : B → ℂ, nrm M v ^ 2 = 2 * F16.CoxeterMatrix.geometricForm M x₀ x₀ ∧
      (∀ t : ℝ, 0 ≤ t → x + (t : ℂ) • v ∈ Sec cs w e ∧ ∀ b ∈ roots cs, max ‖pr M b x‖ (t * δ) ≤ ‖pr M b (x + (t : ℂ) • v)‖) ∧
      ∀ ρ g : (B → ℂ) → B → ℂ, ContDiff ℂ 1 ρ → SolSrc cs ρ g (Sec cs w e) →
        nrm M (g x) ≤ nrm M (g (x + v)) + ∫ t in (0 : ℝ)..1, nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v)) ∧
    (∀ r : ℝ, ∃ K : Set (B → ℂ), IsCompact K ∧ K ⊆ Sec cs w e ∧ ∀ ρ : (B → ℂ) → B → ℂ, ContDiff ℂ 1 ρ → ∃ D : ℝ, ∀ g : (B → ℂ) → B → ℂ, SolSrc cs ρ g (Sec cs w e) →
      ∀ A : ℝ, (∀ y ∈ K, nrm M (g y) ≤ A) → ∀ x ∈ Sec cs w e, ‖x‖ ≤ r → nrm M (g x) ≤ A + D) ∧
    ∀ ρ g : (B → ℂ) → B → ℂ, ContDiff ℂ 1 ρ → SolSrc cs ρ g (Sec cs w e) →
      (∀ r : ℝ, ∃ C : ℝ, ∀ x ∈ Sec cs w e, ‖x‖ ≤ r → nrm M (g x) ≤ C) ∧
      ∀ G : (B → ℂ) → ℂ, (∀ x ∈ Sec cs w e, HasFDerivAt G (bil M (g x)) x) →
        (∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L G (Sec cs w e ∩ Metric.closedBall 0 r)) ∧
        ∃ G' : (B → ℂ) → ℂ, ContinuousOn G' (closure (Sec cs w e)) ∧ Set.EqOn G' G (Sec cs w e)

end LOC6Z

namespace LOC6Z
section Alg
set_option linter.unusedSectionVars false
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP LINEZ
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-! ### the Hermitian norm -/

/-- the real inner product `(Re x, Re y) + (Im x, Im y)` -/
noncomputable def hr (M : CoxeterMatrix B) (x y : B → ℂ) : ℝ :=
  ∑ i, ∑ j, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) * ((x i).re * (y j).re + (x i).im * (y j).im)

theorem hr_vc (p q : (B →₀ ℝ) × (B →₀ ℝ)) : hr M (vc cs (toVC cs p)) (vc cs (toVC cs q)) = bf p.1 q.1 + bf p.2 q.2 := by
  have h1 : ∀ u v : B →₀ ℝ, bf u v = ∑ i, ∑ j, bf (simpleRoot i) (simpleRoot j) * (u i * v j) := fun u v => by
    rw [form_sum u v]
    have h2 : ∀ j, bf u (simpleRoot j) = ∑ i, bf (simpleRoot i) (simpleRoot j) * u i := fun j => by
      rw [F16.Glue.geometricForm_comm, form_sum (simpleRoot j) u]
      exact Finset.sum_congr rfl fun i _ => by rw [F16.Glue.geometricForm_comm]
    simp only [h2, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ (p : (B →₀ ℝ) × (B →₀ ℝ)) i, (vc cs (toVC cs p) i).re = p.1 i ∧ (vc cs (toVC cs p) i).im = p.2 i := fun p i => by
    have : vc cs (toVC cs p) i = (p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I := rfl
    rw [this]; simp
  rw [hr, h1, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h3 p i).1, (h3 p i).2, (h3 q j).1, (h3 q j).2]; ring

theorem hr_add (x y z : B → ℂ) : hr M (x + y) z = hr M x z + hr M y z := by
  simp only [hr, Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hr_smul (c : ℝ) (x z : B → ℂ) : hr M ((c : ℂ) • x) z = c * hr M x z := by
  simp only [hr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp; ring

theorem hr_sum {ι : Type} (s : Finset ι) (f : ι → B → ℂ) (z : B → ℂ) : hr M (∑ i ∈ s, f i) z = ∑ i ∈ s, hr M (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hr_add, ih]

theorem hr_comm (x y : B → ℂ) : hr M x y = hr M y x := by
  rw [hr, Finset.sum_comm, hr]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [F16.Glue.geometricForm_comm]; ring

include cs in
theorem hr_nonneg (x : B → ℂ) : 0 ≤ hr M x x := by
  obtain ⟨p, rfl⟩ := vc_surj cs x
  rw [hr_vc]
  have h : ∀ v : B →₀ ℝ, 0 ≤ bf v v := fun v => by
    by_cases hv : v = 0
    · rw [hv]; simp
    · exact (F16.Glue.geometricForm_pos cs v hv).le
  exact add_nonneg (h _) (h _)

theorem nrm_eq (x : B → ℂ) : nrm M x = Real.sqrt (hr M x x) := rfl

include cs in
theorem nrm_sq (x : B → ℂ) : nrm M x ^ 2 = hr M x x := Real.sq_sqrt (hr_nonneg cs x)

theorem nrm_nonneg (x : B → ℂ) : 0 ≤ nrm M x := Real.sqrt_nonneg _

include cs in
theorem hr_cs (x y : B → ℂ) : |hr M x y| ≤ nrm M x * nrm M y := by
  have h1 : ∀ t : ℝ, 0 ≤ hr M y y * (t * t) + 2 * hr M x y * t + hr M x x := fun t => by
    have h2 := hr_nonneg cs (x + (t : ℂ) • y)
    have h3 : hr M (x + (t : ℂ) • y) (x + (t : ℂ) • y) = hr M y y * (t * t) + 2 * hr M x y * t + hr M x x := by
      rw [hr_add, hr_smul, hr_comm x, hr_comm y, hr_add, hr_add, hr_smul, hr_smul, hr_comm y x]; ring
    rwa [h3] at h2
  have h4 := discrim_le_zero h1
  rw [discrim, ← nrm_sq cs x, ← nrm_sq cs y] at h4
  refine abs_le_of_sq_le_sq (by nlinarith) (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))

include cs in
/-- the term of a root -/
theorem hr_cv (c : ℂ) (u : B →₀ ℝ) (y : B → ℂ) : hr M (c • cv u) y = (c * (starRingEnd ℂ) (pr M u y)).re := by
  obtain ⟨q, rfl⟩ := vc_surj cs y
  have h : c • (cv u : B → ℂ) = vc cs (toVC cs (c.re • u, c.im • u)) := by
    funext i
    show c * (u i : ℂ) = ((c.re * u i : ℝ) : ℂ) + ((c.im * u i : ℝ) : ℂ) * Complex.I
    conv_lhs => rw [← Complex.re_add_im c]
    push_cast; ring
  rw [h, hr_vc, pr_vc]
  simp [Complex.mul_re]

theorem bil_cv (x η : B → ℂ) : bil M x η = ∑ i, x i * pr M (simpleRoot i) η := by simp [bil]

/-- `Re (x, η) = ⟨x, conj η⟩` -/
theorem bil_re (x η : B → ℂ) : (bil M x η).re = hr M x (fun i => (starRingEnd ℂ) (η i)) := by
  rw [bil_cv, hr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pr_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]; ring

theorem nrm_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : B → ℂ, nrm M x ≤ c * ‖x‖ := by
  refine ⟨Real.sqrt (∑ i, ∑ j, |bf (simpleRoot i) (simpleRoot j)| * 2), Real.sqrt_nonneg _, fun x => ?_⟩
  have h0 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h0, ← Real.sqrt_mul (by positivity), nrm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [hr, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  have h1 : |(x i).re * (x j).re + (x i).im * (x j).im| ≤ 2 * ‖x‖ ^ 2 := by
    have a := (Complex.abs_re_le_norm (x i)).trans (norm_le_pi_norm x i)
    have b := (Complex.abs_re_le_norm (x j)).trans (norm_le_pi_norm x j)
    have c := (Complex.abs_im_le_norm (x i)).trans (norm_le_pi_norm x i)
    have d := (Complex.abs_im_le_norm (x j)).trans (norm_le_pi_norm x j)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul a b (abs_nonneg _) (norm_nonneg _), mul_le_mul c d (abs_nonneg _) (norm_nonneg _)]
  calc _ ≤ |bf (simpleRoot i) (simpleRoot j) * ((x i).re * (x j).re + (x i).im * (x j).im)| := le_abs_self _
    _ = |bf (simpleRoot i) (simpleRoot j)| * |(x i).re * (x j).re + (x i).im * (x j).im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem nrm_smul (c : ℂ) (x : B → ℂ) : nrm M (c • x) = ‖c‖ * nrm M x := by
  have h : hr M (c • x) (c • x) = ‖c‖ ^ 2 * hr M x x := by
    simp only [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  rw [nrm_eq, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), nrm_eq]

include cs in
theorem bil_bound (x η : B → ℂ) : ‖bil M x η‖ ≤ 2 * nrm M x * nrm M (fun i => (starRingEnd ℂ) (η i)) := by
  have h1 : |(bil M x η).re| ≤ nrm M x * nrm M (fun i => (starRingEnd ℂ) (η i)) := by rw [bil_re]; exact hr_cs cs _ _
  have h2 : |(bil M x η).im| ≤ nrm M x * nrm M (fun i => (starRingEnd ℂ) (η i)) := by
    have h3 : (bil M x η).im = (bil M x ((-Complex.I) • η)).re := by rw [map_smul]; simp
    have h4 : (fun i => (starRingEnd ℂ) (((-Complex.I) • η) i)) = Complex.I • fun i => (starRingEnd ℂ) (η i) := by funext i; simp
    rw [h3, bil_re]
    refine (hr_cs cs _ _).trans ?_
    rw [h4, nrm_smul]; simp
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-! ### the direction -/

/-- for each real vector `y` some `w x₀` lies with `y` in one closed chamber -/
theorem chamber (x₀ y : B →₀ ℝ) : ∃ w : W, ∀ b ∈ roots cs, 0 ≤ bf b y * bf b (σ w x₀) := by
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : W => bf (σ w x₀) y
  refine ⟨w, fun b hb => ?_⟩
  obtain ⟨t, -, ht⟩ := refl_ex cs hb
  have h1 := hw (t * w)
  rw [F16.Glue.geometricRepresentation_mul_apply, ht] at h1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  nlinarith

/-- the directions of the segments: a finite set -/
noncomputable def dir (x₀ : B →₀ ℝ) (e : ℂ) (q : W × W) : B → ℂ := e⁻¹ • vc cs (toVC cs (σ q.1 x₀, σ q.2 x₀))

theorem act_adj (w : W) (b y : B →₀ ℝ) : bf b (σ w y) = bf (σ w⁻¹ b) y := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ b) y]
  have := sg_inv cs w⁻¹ b
  rw [inv_inv] at this
  rw [this]

theorem dir_nrm (x₀ : B →₀ ℝ) {e : ℂ} (he : ‖e‖ = 1) (q : W × W) : nrm M (dir cs x₀ e q) ^ 2 = 2 * bf x₀ x₀ := by
  rw [dir, nrm_smul, norm_inv, he, inv_one, one_mul, nrm_sq cs, hr_vc, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]
  ring

/-- the direction for a point `x` of the sector -/
theorem dir_ex {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) (w : W) {e : ℂ} (he : ‖e‖ = 1) {x : B → ℂ} (hx : x ∈ Sec cs w e) :
    ∃ q : W × W, ∀ t : ℝ, 0 ≤ t → x + (t : ℂ) • dir cs x₀ e q ∈ Sec cs w e ∧
      (∀ u : Lbl cs, IsNonneg u.1 → t * δ ≤ (e * pr M (σ w u.1) (x + (t : ℂ) • dir cs x₀ e q)).re) ∧
      ∀ b ∈ roots cs, max ‖pr M b x‖ (t * δ) ≤ ‖pr M b (x + (t : ℂ) • dir cs x₀ e q)‖ ∧
        0 ≤ (pr M b (dir cs x₀ e q) * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • dir cs x₀ e q))).re := by
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
  obtain ⟨y, hy⟩ := vc_surj cs (e • x)
  obtain ⟨w1, h1⟩ := chamber cs x₀ y.1
  obtain ⟨w2, h2⟩ := chamber cs x₀ y.2
  refine ⟨(w1, w2), fun t ht => ?_⟩
  set v := dir cs x₀ e (w1, w2) with hv
  have p1 : ∀ b, e * pr M b x = (bf b y.1 : ℂ) + (bf b y.2 : ℂ) * Complex.I := fun b => by
    rw [← smul_eq_mul, ← map_smul, ← hy, pr_vc]
  have p2 : ∀ b, e * pr M b v = (bf b (σ w1 x₀) : ℂ) + (bf b (σ w2 x₀) : ℂ) * Complex.I := fun b => by
    rw [hv, dir, map_smul, smul_eq_mul, mul_inv_cancel_left₀ he0, pr_vc]
  have p3 : ∀ b, e * pr M b (x + (t : ℂ) • v) = ((bf b y.1 + t * bf b (σ w1 x₀) : ℝ) : ℂ) + ((bf b y.2 + t * bf b (σ w2 x₀) : ℝ) : ℂ) * Complex.I := fun b => by
    rw [map_add, map_smul, mul_add, p1, smul_eq_mul, mul_left_comm, p2]; push_cast; ring
  have hre : ∀ a c : ℝ, ((a : ℂ) + (c : ℂ) * Complex.I).re = a := fun a c => by simp
  have hnn : ∀ a c : ℝ, ‖(a : ℂ) + (c : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + c ^ 2 := fun a c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hee : ∀ z : ℂ, ‖e * z‖ = ‖z‖ := fun z => by rw [norm_mul, he, one_mul]
  have hge : ∀ (w' : W), ∀ b ∈ roots cs, δ ≤ |bf b (σ w' x₀)| := fun w' b hb => by
    rw [act_adj]; exact h0 _ (F16.Glue.geometricRepresentation_mem_roots cs _ hb)
  have hpos : ∀ u : Lbl cs, IsNonneg u.1 → 0 < bf (σ w u.1) y.1 ∧ t * δ ≤ t * bf (σ w u.1) (σ w1 x₀) := fun u hu => by
    have hb := F16.Glue.geometricRepresentation_mem_roots cs w (pos_root cs hu)
    have h3 := hx u hu
    rw [p1, hre] at h3
    have h4 := h1 _ hb
    have h5 : 0 ≤ bf (σ w u.1) (σ w1 x₀) := nonneg_of_mul_nonneg_right h4 h3
    have h6 := hge w1 _ hb
    rw [abs_of_nonneg h5] at h6
    exact ⟨h3, mul_le_mul_of_nonneg_left h6 ht⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun b hb => ⟨max_le ?_ ?_, ?_⟩⟩
  · rw [p3, hre]
    have := hpos u hu
    have h7 := mul_nonneg ht hδ.le
    linarith [this.1, this.2]
  · rw [p3, hre]
    have := hpos u hu
    linarith [this.1, this.2]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← hee, ← hee (pr M b (x + _)), p3, p1, hnn, hnn]
    have a1 := mul_nonneg ht (h1 b hb)
    have a2 := mul_nonneg ht (h2 b hb)
    nlinarith [sq_nonneg (t * bf b (σ w1 x₀)), sq_nonneg (t * bf b (σ w2 x₀))]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← hee (pr M b (x + _)), p3, hnn]
    have a1 := mul_nonneg ht (h1 b hb)
    have a3 : (t * δ) ^ 2 ≤ (t * bf b (σ w1 x₀)) ^ 2 := by
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hge w1 b hb
      rw [← sq_abs (bf b (σ w1 x₀))]
      exact pow_le_pow_left₀ hδ.le this 2
    nlinarith [sq_nonneg (bf b y.1), sq_nonneg (bf b y.2 + t * bf b (σ w2 x₀))]
  · have a1 : pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v)) = (e * pr M b v) * (starRingEnd ℂ) (e * pr M b (x + (t : ℂ) • v)) := by
      have : e * (starRingEnd ℂ) e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
      rw [map_mul]
      linear_combination -(pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v))) * this
    rw [a1, p2, p3]
    have b1 := h1 b hb
    have b2 := h2 b hb
    simp [Complex.mul_re]
    nlinarith [mul_nonneg ht (sq_nonneg (bf b (σ w1 x₀))), mul_nonneg ht (sq_nonneg (bf b (σ w2 x₀)))]

/-- `Re ⟨Om_z(v) y, y⟩ ≥ 0` if `Re ((b, v) conj (b, z)) ≥ 0` for all roots -/
theorem Om_nonneg {z v : B → ℂ} (h : ∀ b ∈ roots cs, 0 ≤ (pr M b v * (starRingEnd ℂ) (pr M b z)).re) (y : B → ℂ) : 0 ≤ hr M (Om cs z v y) y := by
  classical
  rw [Om_apply, hr_sum]
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs with hu
  · rw [hr_cv cs]
    have h1 := h _ (pos_root cs hu)
    have h2 : (pr M u.1 z)⁻¹ * pr M u.1 v * pr M u.1 y * (starRingEnd ℂ) (pr M u.1 y)
        = ((Complex.normSq (pr M u.1 z))⁻¹ * Complex.normSq (pr M u.1 y) : ℝ) * (pr M u.1 v * (starRingEnd ℂ) (pr M u.1 z)) := by
      rw [mul_assoc, Complex.mul_conj, Complex.inv_def]; push_cast; ring
    rw [h2, Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) h1
  · simp [hr]

end Alg
end LOC6Z

namespace LOC6Z
section Ana
set_option linter.unusedSectionVars false
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP LINEZ
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem nrm_cont : Continuous (nrm M : (B → ℂ) → ℝ) := by
  unfold nrm
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
  exact ((Complex.continuous_re.comp (continuous_apply i)).mul (Complex.continuous_re.comp (continuous_apply j))).add
    ((Complex.continuous_im.comp (continuous_apply i)).mul (Complex.continuous_im.comp (continuous_apply j)))

theorem hr_deriv {γ : ℝ → B → ℂ} {γ' : B → ℂ} {t : ℝ} (h : HasDerivAt γ γ' t) : HasDerivAt (fun t => hr M (γ t) (γ t)) (2 * hr M γ' (γ t)) t := by
  have h1 : ∀ i, HasDerivAt (fun t => γ t i) (γ' i) t := hasDerivAt_pi.1 h
  have hre : ∀ i, HasDerivAt (fun t => (γ t i).re) (γ' i).re t := fun i => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1 i))
  have him : ∀ i, HasDerivAt (fun t => (γ t i).im) (γ' i).im t := fun i => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h1 i))
  have h2 : HasDerivAt (fun t => hr M (γ t) (γ t)) (hr M γ' (γ t) + hr M (γ t) γ') t := by
    unfold hr
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h3 := (((hre i).mul (hre j)).add ((him i).mul (him j))).const_mul (bf (simpleRoot i) (simpleRoot j))
    convert h3 using 1
    ring
  rw [hr_comm (γ t) γ'] at h2
  convert h2 using 1
  ring

theorem sec_open (w : W) (e : ℂ) : IsOpen (Sec cs w e) := by
  have : Sec cs w e = ⋂ u : Lbl cs, {x | IsNonneg u.1 → 0 < (e * pr M (σ w u.1) x).re} := by ext; simp [Sec]
  rw [this]
  refine isOpen_iInter_of_finite fun u => ?_
  by_cases h : IsNonneg u.1
  · simp only [h, true_implies]
    exact isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul (pr M _).continuous))
  · simp [h]

theorem sec_convex (w : W) (e : ℂ) : Convex ℝ (Sec cs w e) := by
  intro x hx y hy a b ha hb hab u hu
  have h1 := hx u hu
  have h2 := hy u hu
  have h3 : (e * pr M (σ w u.1) (a • x + b • y)).re = a * (e * pr M (σ w u.1) x).re + b * (e * pr M (σ w u.1) y).re := by
    have : a • x + b • y = (a : ℂ) • x + (b : ℂ) • y := by ext i; simp
    rw [this, map_add, map_smul, map_smul, mul_add, smul_eq_mul, smul_eq_mul, Complex.add_re, mul_left_comm, mul_left_comm e, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [h3]
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    rw [← h, this]; linarith
  · have := mul_pos h h1
    have := mul_nonneg hb h2.le
    linarith

/-- the integrand of the source is continuous -/
theorem src_cont {ρ : (B → ℂ) → B → ℂ} (hρ : ContDiff ℂ 1 ρ) (x v : B → ℂ) : Continuous fun t : ℝ => nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v) := by
  have h1 : Continuous (fderiv ℂ ρ) := hρ.continuous_fderiv (by norm_num)
  have h2 : Continuous fun t : ℝ => x + (t : ℂ) • v := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact nrm_cont.comp ((h1.comp h2).clm_apply continuous_const)

/-- the inequality along one segment -/
theorem segment {ρ g : (B → ℂ) → B → ℂ} (hρ : ContDiff ℂ 1 ρ) {w : W} {e : ℂ} (hg : SolSrc cs ρ g (Sec cs w e)) {x v : B → ℂ}
    (hs : ∀ t : ℝ, 0 ≤ t → x + (t : ℂ) • v ∈ Sec cs w e)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ b ∈ roots cs, 0 ≤ (pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v))).re) :
    nrm M (g x) ≤ nrm M (g (x + v)) + ∫ t in (0 : ℝ)..1, nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v) := by
  let γ : ℝ → B → ℂ := fun t => g (x + (t : ℂ) • v)
  let n : ℝ → ℝ := fun t => nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v)
  have hγ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (Om cs (x + (t : ℂ) • v) v (γ t) - fderiv ℂ ρ (x + (t : ℂ) • v) v) t := fun t ht => by
    obtain ⟨h1, h2⟩ := hg _ (hs t ht)
    rw [← h2 v]
    have h3 : HasDerivAt (fun t : ℝ => x + (t : ℂ) • v) v t := by
      have h4 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simpa using (h4.smul_const v).const_add x
    exact (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let ψ : ℝ → ℝ := fun t => Real.sqrt (hr M (γ t) (γ t) + ε ^ 2)
  have hpos : ∀ t, 0 < hr M (γ t) (γ t) + ε ^ 2 := fun t => add_pos_of_nonneg_of_pos (hr_nonneg cs _) (by positivity)
  have hψ : ∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (2 * hr M (Om cs (x + (t : ℂ) • v) v (γ t) - fderiv ℂ ρ (x + (t : ℂ) • v) v) (γ t) / (2 * ψ t)) t := fun t ht =>
    ((hr_deriv (hγ t ht)).add_const _).sqrt (hpos t).ne'
  have hle : ∀ t : ℝ, 0 ≤ t → -(2 * hr M (Om cs (x + (t : ℂ) • v) v (γ t) - fderiv ℂ ρ (x + (t : ℂ) • v) v) (γ t) / (2 * ψ t)) ≤ n t := fun t ht => by
    have h1 : 0 < ψ t := Real.sqrt_pos.2 (hpos t)
    have h2 := Om_nonneg cs (hv t ht) (γ t)
    have h3 := hr_cs cs (fderiv ℂ ρ (x + (t : ℂ) • v) v) (γ t)
    have h4 : nrm M (γ t) ≤ ψ t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : hr M (γ t) (γ t) ≤ hr M (γ t) (γ t) + ε ^ 2)
    have h5 : hr M (Om cs (x + (t : ℂ) • v) v (γ t) - fderiv ℂ ρ (x + (t : ℂ) • v) v) (γ t)
        = hr M (Om cs (x + (t : ℂ) • v) v (γ t)) (γ t) - hr M (fderiv ℂ ρ (x + (t : ℂ) • v) v) (γ t) := by
      have h6 : Om cs (x + (t : ℂ) • v) v (γ t) - fderiv ℂ ρ (x + (t : ℂ) • v) v = Om cs (x + (t : ℂ) • v) v (γ t) + ((-1 : ℝ) : ℂ) • fderiv ℂ ρ (x + (t : ℂ) • v) v := by
        push_cast; module
      rw [h6, hr_add, hr_smul]; ring
    rw [h5, mul_div_mul_left _ _ two_ne_zero, ← neg_div, div_le_iff₀ h1]
    have h7 : nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v) * nrm M (γ t) ≤ n t * ψ t := mul_le_mul_of_nonneg_left h4 (nrm_nonneg _)
    have h8 := (abs_le.1 h3).2
    linarith
  have hint := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := 0) (b := 1) (g := fun t => -ψ t) (φ := n) zero_le_one
    (fun t ht => (hψ t ht.1).neg.continuousAt.continuousWithinAt) (fun t ht => (hψ t ht.1.le).neg.hasDerivWithinAt)
    ((src_cont hρ x v).continuousOn.integrableOn_Icc) (fun t ht => hle t ht.1.le)
  have h0 : nrm M (g x) ≤ ψ 0 := by
    have : γ 0 = g x := by simp [γ]
    rw [← this]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : hr M (γ 0) (γ 0) ≤ hr M (γ 0) (γ 0) + ε ^ 2)
  have h1 : ψ 1 ≤ nrm M (g (x + v)) + ε := by
    have : γ 1 = g (x + v) := by simp [γ]
    rw [← this]
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (nrm_nonneg _) hε.le, ?_⟩
    have h2 := nrm_sq cs (γ 1)
    nlinarith [mul_nonneg (nrm_nonneg (M := M) (γ 1)) hε.le]
  have h2 : ∫ t in (0 : ℝ)..1, n t = ∫ t in (0 : ℝ)..1, nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v) := rfl
  have h3 : -ψ 1 - -ψ 0 ≤ ∫ t in (0 : ℝ)..1, n t := hint
  rw [← h2]
  linarith

/-- clause (c) -/
theorem bound {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) (w : W) {e : ℂ} (he : ‖e‖ = 1) (r : ℝ) :
    ∃ K : Set (B → ℂ), IsCompact K ∧ K ⊆ Sec cs w e ∧ ∀ ρ : (B → ℂ) → B → ℂ, ContDiff ℂ 1 ρ → ∃ D : ℝ, ∀ g : (B → ℂ) → B → ℂ, SolSrc cs ρ g (Sec cs w e) →
      ∀ A : ℝ, (∀ y ∈ K, nrm M (g y) ≤ A) → ∀ x ∈ Sec cs w e, ‖x‖ ≤ r → nrm M (g x) ≤ A + D := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ q, ‖dir cs x₀ e q‖ ≤ c := by
    obtain ⟨q, hq⟩ := Finite.exists_max fun q => ‖dir cs x₀ e q‖
    exact ⟨_, hq⟩
  let K : Set (B → ℂ) := (⋂ u : Lbl cs, {y | IsNonneg u.1 → δ ≤ (e * pr M (σ w u.1) y).re}) ∩ Metric.closedBall 0 (r + c)
  refine ⟨K, ?_, fun y hy u hu => hδ.trans_le (Set.mem_iInter.1 hy.1 u hu), fun ρ hρ => ?_⟩
  · refine (isCompact_closedBall _ _).inter_left (isClosed_iInter fun u => ?_)
    by_cases h : IsNonneg u.1
    · simp only [h, true_implies]
      exact isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.mul (pr M _).continuous))
    · simp [h]
  · have h1 : Continuous fun p : (B → ℂ) × (B → ℂ) => nrm M (fderiv ℂ ρ p.1 p.2) :=
      nrm_cont.comp (((hρ.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd)
    obtain ⟨D, hD⟩ := ((isCompact_closedBall (0 : B → ℂ) (r + c)).prod (isCompact_closedBall (0 : B → ℂ) c)).exists_bound_of_continuousOn h1.continuousOn
    refine ⟨D, fun g hg A hA x hx hxr => ?_⟩
    obtain ⟨q, hq⟩ := dir_ex cs hδ h0 w he hx
    set v := dir cs x₀ e q with hv
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc q)
    have hball : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + (t : ℂ) • v ∈ Metric.closedBall (0 : B → ℂ) (r + c) := fun t ht ht1 => by
      rw [mem_closedBall_zero_iff]
      refine norm_add_le_of_le hxr ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hc q)
    have h2 := segment cs hρ hg (fun t ht => (hq t ht).1) (fun t ht b hb => ((hq t ht).2.2 b hb).2)
    have h3 : x + v ∈ K := by
      have h4 := hq 1 zero_le_one
      have h5 : x + ((1 : ℝ) : ℂ) • v = x + v := by simp
      have h6 := hball 1 zero_le_one le_rfl
      rw [h5] at h4 h6
      exact ⟨Set.mem_iInter.2 fun u hu => by have := h4.2.1 u hu; rwa [one_mul] at this, h6⟩
    have h7 : ∫ t in (0 : ℝ)..1, nrm M (fderiv ℂ ρ (x + (t : ℂ) • v) v) ≤ D := by
      have h8 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one ((src_cont (M := M) hρ x v).intervalIntegrable 0 1) ((continuous_const (y := D)).intervalIntegrable 0 1) fun t ht =>
        (le_abs_self _).trans (hD (x + (t : ℂ) • v, v) ⟨hball t ht.1 ht.2, mem_closedBall_zero_iff.2 (hc q)⟩)
      simpa using h8
    linarith [hA _ h3]

theorem sol_cont {ρ g : (B → ℂ) → B → ℂ} {s : Set (B → ℂ)} (hg : SolSrc cs ρ g s) : ContinuousOn g s := fun x hx => (hg x hx).1.continuousAt.continuousWithinAt

theorem bound' {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) (w : W) {e : ℂ} (he : ‖e‖ = 1) {ρ g : (B → ℂ) → B → ℂ} (hρ : ContDiff ℂ 1 ρ)
    (hg : SolSrc cs ρ g (Sec cs w e)) (r : ℝ) : ∃ C : ℝ, ∀ x ∈ Sec cs w e, ‖x‖ ≤ r → nrm M (g x) ≤ C := by
  obtain ⟨K, h1, h2, h3⟩ := bound cs hδ h0 w he r
  obtain ⟨D, hD⟩ := h3 ρ hρ
  obtain ⟨A, hA⟩ := h1.exists_bound_of_continuousOn (nrm_cont (M := M) |>.comp_continuousOn ((sol_cont cs hg).mono h2))
  exact ⟨A + D, hD g hg A fun y hy => (le_abs_self _).trans (hA y hy)⟩

theorem lip {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) (w : W) {e : ℂ} (he : ‖e‖ = 1) {ρ g : (B → ℂ) → B → ℂ} (hρ : ContDiff ℂ 1 ρ)
    (hg : SolSrc cs ρ g (Sec cs w e)) {G : (B → ℂ) → ℂ} (hG : ∀ x ∈ Sec cs w e, HasFDerivAt G (bil M (g x)) x) (r : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L G (Sec cs w e ∩ Metric.closedBall 0 r) := by
  obtain ⟨C, hC⟩ := bound' cs hδ h0 w he hρ hg r
  obtain ⟨c, hc0, hc⟩ := nrm_le (M := M)
  have hC' : ∀ x ∈ Sec cs w e, ‖x‖ ≤ r → nrm M (g x) ≤ max C 0 := fun x hx hr => (hC x hx hr).trans (le_max_left _ _)
  refine ⟨(2 * max C 0 * c).toNNReal, Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℂ) (fun x hx => (hG x hx.1).hasFDerivWithinAt) (fun x hx => ?_)
    ((sec_convex cs w e).inter (convex_closedBall _ _))⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => (bil_bound cs _ _).trans ?_
  have h1 := hC' x hx.1 (mem_closedBall_zero_iff.1 hx.2)
  have h2 := hc fun i => (starRingEnd ℂ) (η i)
  have h3 : ‖fun i => (starRingEnd ℂ) (η i)‖ = ‖η‖ := by simp [Pi.norm_def]
  rw [h3] at h2
  calc _ ≤ 2 * max C 0 * (c * ‖η‖) := mul_le_mul (by linarith) h2 (nrm_nonneg _) (by positivity)
    _ = _ := by ring

theorem extends_cl {s : Set (B → ℂ)} {G : (B → ℂ) → ℂ} (h : ∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L G (s ∩ Metric.closedBall 0 r)) (hG : ContinuousOn G s) :
    ∃ G' : (B → ℂ) → ℂ, ContinuousOn G' (closure s) ∧ Set.EqOn G' G s := by
  refine ⟨extendFrom s G, continuousOn_extendFrom subset_rfl fun x hx => ?_, fun x hx => (extendFrom_eq (subset_closure hx) (hG x hx))⟩
  obtain ⟨L, hL⟩ := h (‖x‖ + 1)
  have h0 : Metric.closedBall (0 : B → ℂ) (‖x‖ + 1) ∈ 𝓝 x := Metric.closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; exact lt_add_one _)
  have h1 : 𝓝[s ∩ Metric.closedBall 0 (‖x‖ + 1)] x = 𝓝[s] x := by
    refine nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h0)
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h2 : Cauchy (map G (𝓝[s] x)) := by
    rw [← h1]
    have : (𝓝[s ∩ Metric.closedBall 0 (‖x‖ + 1)] x).NeBot := by rw [h1]; infer_instance
    exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hL.uniformContinuousOn (le_principal_iff.2 self_mem_nhdsWithin)
  exact CompleteSpace.complete h2

end Ana

theorem unitProof_LOC6 : UNIT_LOC6 := by
  intro B W _ _ M _ _ cs x₀ δ hδ h0 w e he
  refine ⟨fun x hx => ?_, bound cs hδ h0 w he, fun ρ g hρ hg => ⟨bound' cs hδ h0 w he hρ hg, fun G hG => ?_⟩⟩
  · obtain ⟨q, hq⟩ := dir_ex cs hδ h0 w he hx
    exact ⟨dir cs x₀ e q, dir_nrm cs x₀ he q, fun t ht => ⟨(hq t ht).1, fun b hb => ((hq t ht).2.2 b hb).1⟩, fun ρ g hρ hg =>
      segment cs hρ hg (fun t ht => (hq t ht).1) fun t ht b hb => ((hq t ht).2.2 b hb).2⟩
  · have h1 := lip cs hδ h0 w he hρ hg hG
    exact ⟨h1, extends_cl h1 fun x hx => (hG x hx).continuousAt.continuousWithinAt⟩

end LOC6Z
