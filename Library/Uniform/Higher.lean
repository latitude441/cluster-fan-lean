/-
Source. The paper on doubled cluster fans, Proposition 4.10 and Theorem 4.1. Adapted from the supplied Apache 2.0
sources Fanrad, Fussnp, Fussarm and Fanmone, copyright (c) 2026 W. J. Cahill.
Proof in words. Use the carrier row bound on the Perron vector. On a simple
path use the positive sine solution with strictly positive residual. Else
keep the Perron vector at big nodes and labelled terminals. Interpolate
on each simple arm by the inhomogeneous sine solution, taking the maximum
over descriptions of the same node. The discrete Wronskian is increasing.
Its first value bounds both endpoint gains. Its second increment gives a
factor of four thirds on longer arms. At a big node add the contributions
of all the simple edges when necessary. Connectedness and the squared row
bound exclude a lone short arm in the remaining terminal estimate.
Fidelity. No decrease at labelled terminals, diagram classification or
exceptional estimates. The row and positivity conclusions use the original
matrix definitions and normalizations. The reflection bound is used only
at level one. For rigidity we use the uniform symmetry and averaging argument of
Fussnp. Strict spectral growth forces the invariant ray values to vanish.
Oddness and subadditivity then give linearity. Both levels include rigidity
and both exclusions. The declarations live in UniformBC for compatibility
with the original statement modules. All fan and matrix predicates used
by the final statements have their original definitions.
-/
/-
Source. The paper on doubled cluster fans, Section 5, Theorem 5.3.
Adapted from the supplied Apache 2.0 sources Fussnp (fan definitions and
completeness only), A3polypair, A3polygen, A3polytable, A3polycomb,
A3polymain and A3poly. Copyright (c) 2026 W. J. Cahill.
Proof in words. Reduce phases by half turns, complementing the second set.
For incomparable tight sets their symmetric difference has at least two
letters. The union and intersection bound on the sinusoidal functional
forces exactly two, at the extremal phase distance. Nested sets obey
the phase bound for their difference. After the parity correction these
inequalities give the letter rule within each copy and equality of the
model and assigned intersection sizes across copies. Lift circular arcs
to half-open integer intervals for the latter comparison. Use the laminar
letter model in one copy and the four regions of two sets across copies.
Spanning tight sets therefore give cones, so the support function of the
polar realizes the fan and its normalized rays are extreme.
Fidelity. The full open height interval and the original ray normalization
are retained, including the explicit hull, polar and strict convexity.
The angle estimates for unequal heights extend the sine-height argument.
No enumeration of subsets or residues, and no diagram classification.

Source for transport. The general linear
transport in Fusscltool, reindexing from Fussclren, M094 and M102,
the polytope predicate of Fanatypea, the complete fan predicate and
relabelling from Fanone, and fan comparison adapted from Fussclass.
Only the colouring definition of M094 is needed here.
Proof in words. At rank at least three and order at most four, the
squared eigenvalue bounds every squared row sum by two. Thus there is
no big node. The full path has at most three nodes, so the rank bound
makes its numbering a bijection. Pull both polytopes back along it.
At greater order apply the strict spectral bound and rigidity.
Fidelity. The higher-level criterion uses arbitrary node names and
the original complete fan, with a finite hull on each side of duality.
-/
module

public import Library.Steps.Fanrho
public import Library.Base013.Eps
public import Library.Base026.MainOpt
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed
public import Library.Steps.Fussfan
public import Library.Steps.Fussfanab
public import Library.Steps.Fanuniq
public import Library.Steps.Fussi2
public import Library.Steps.Fantrunc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false
set_option maxHeartbeats 2500000

namespace UniformBC

namespace FANRAD

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
section Num
variable {h : ℕ} {θ ψ : ℝ} (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi)
include hψ in
theorem sψ_pos {j : ℕ} (h1 : 1 ≤ j) (hj : j < h) : 0 < Real.sin ((j : ℝ) * ψ) := by
  have h2 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have ψ0 : 0 < ψ := (mul_pos_iff_of_pos_left h2).1 (by rw [hψ]; exact Real.pi_pos)
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hj' : (j : ℝ) < h := by exact_mod_cast hj
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hψ]; exact mul_lt_mul_of_pos_right hj' ψ0)
/-- the loss -/
noncomputable def lam (θ ψ : ℝ) : ℝ := 2 - 2 * Real.cos θ * Real.cos ψ - 2 * Real.sin θ * Real.sin ψ
theorem lam_eq (θ ψ : ℝ) : lam θ ψ = 2 * (1 - Real.cos (ψ - θ)) := by unfold lam; rw [Real.cos_sub]; ring

theorem lam_nonneg (θ ψ : ℝ) : 0 ≤ lam θ ψ := by rw [lam_eq]; linarith [Real.cos_le_one (ψ - θ)]

theorem lam_le (θ ψ : ℝ) : lam θ ψ ≤ (ψ - θ) ^ 2 := by rw [lam_eq]; linarith [Real.one_sub_sq_div_two_le_cos (x := ψ - θ)]

end Num
end FANRAD
namespace FUSSNP
/-- the two angles of a matrix for the Coxeter number `h`: `h μ + 2 φ = π` -/
structure Par (h : ℕ) (μ φ : ℝ) : Prop where
  mu : 0 < μ
  ph : 0 < φ
  sum : (h : ℝ) * μ + 2 * φ = Real.pi

section Part2
open FANRAD (lam lam_eq lam_nonneg lam_le sψ_pos)

/-! ## Real numbers: the test vectors on an arm and on a path -/

section Num

/-- the general form of a solution of the rows of an arm -/
noncomputable def gs (μ φ A c : ℝ) (j : ℕ) : ℝ := A * Real.sin ((j : ℝ) * μ) + j * c * Real.cos ((j : ℝ) * μ + φ)

theorem gs_zero (μ φ A c : ℝ) : gs μ φ A c 0 = 0 := by unfold gs; simp

theorem gs_lin (μ φ A c : ℝ) (j : ℕ) : gs μ φ A c (j + 2) + gs μ φ A c j = 2 * Real.cos μ * gs μ φ A c (j + 1) - 2 * Real.sin μ * c * Real.sin (((j : ℝ) + 1) * μ + φ) := by
  unfold gs
  push_cast
  rw [show ((j : ℝ) + 2) * μ + φ = (((j : ℝ) + 1) * μ + φ) + μ by ring, show (j : ℝ) * μ + φ = (((j : ℝ) + 1) * μ + φ) - μ by ring,
    show ((j : ℝ) + 2) * μ = ((j : ℝ) + 1) * μ + μ by ring, show (j : ℝ) * μ = ((j : ℝ) + 1) * μ - μ by ring, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
  ring

/-- the row of a node of an arm for the vector `gs` -/
theorem gs_rec (μ φ A c : ℝ) (k : ℕ) :
    Real.sin ((k : ℝ) * μ + φ) * gs μ φ A c (k + 2) + Real.sin (((k : ℝ) + 2) * μ + φ) * gs μ φ A c k + 2 * Real.sin μ * gs μ φ A c 1 =
      2 * Real.sin (((k : ℝ) + 1) * μ + φ) * gs μ φ A c (k + 1) + 2 * Real.sin μ * (A * Real.sin μ * (1 - Real.cos φ) - c * (Real.cos μ - Real.cos (μ + φ))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ((k : ℝ) + 1) * μ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x + φ := ⟨_, rfl⟩
  unfold gs
  push_cast
  rw [show ((k : ℝ) + 2) * μ + φ = y + μ by rw [hy, hx]; ring, show (k : ℝ) * μ + φ = y - μ by rw [hy, hx]; ring, show ((k : ℝ) + 1) * μ + φ = y by rw [hy, hx],
    show ((k : ℝ) + 2) * μ = x + μ by rw [hx]; ring, show (k : ℝ) * μ = x - μ by rw [hx]; ring, ← hx, one_mul]
  have p := Real.sin_sq_add_cos_sq μ
  have p' := Real.sin_sq_add_cos_sq y
  have e : Real.cos φ = Real.cos y * Real.cos x + Real.sin y * Real.sin x := by rw [← Real.cos_sub, hy]; congr 1; ring
  rw [e, Real.sin_add y μ, Real.sin_sub y μ, Real.cos_add y μ, Real.cos_sub y μ, Real.sin_add x μ, Real.sin_sub x μ]
  linear_combination (2 * A * Real.sin y * Real.sin x + 2 * (k + 1) * c * Real.sin y * Real.cos y) * p - 2 * c * Real.sin μ * Real.cos μ * p'

theorem x_cos_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 2) : x * Real.cos x ≤ Real.sin x := by
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have := Real.le_tan h0 h1
  rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this

theorem sin_scale {t x : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ Real.pi) : t * Real.sin x ≤ Real.sin (t * x) := by
  have := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) (show x ∈ Set.Icc 0 Real.pi from ⟨hx, hx'⟩)
    (show 0 ≤ 1 - t by linarith) h0 (by ring)
  simpa using this

variable {h : ℕ} {μ φ ψ : ℝ} (P : Par h μ φ) (hψ : (h : ℝ) * ψ = Real.pi)

/-- the vector on an arm that ends at a big node -/
noncomputable def ar (μ φ : ℝ) (j : ℕ) : ℝ := gs μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) j

theorem cos_dbl (φ : ℝ) : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 ∧ Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
  have h1 := Real.sin_two_mul (φ / 2)
  have h2 := Real.cos_two_mul (φ / 2)
  have p := Real.sin_sq_add_cos_sq (φ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at h1 h2
  exact ⟨by linarith, h1⟩

theorem ar_rec (μ φ : ℝ) (k : ℕ) :
    Real.sin ((k : ℝ) * μ + φ) * ar μ φ (k + 2) + Real.sin (((k : ℝ) + 2) * μ + φ) * ar μ φ k + 2 * Real.sin μ * ar μ φ 1 = 2 * Real.sin (((k : ℝ) + 1) * μ + φ) * ar μ φ (k + 1) := by
  unfold ar
  rw [gs_rec, add_eq_left]
  obtain ⟨c1, c2⟩ := cos_dbl φ
  rw [Real.cos_add μ φ, c1, c2, Real.sin_add]
  ring

theorem ar_one (μ φ : ℝ) : ar μ φ 1 = Real.sin μ * Real.cos (φ / 2) * Real.sin (μ + φ) := by
  unfold ar gs
  obtain ⟨c1, c2⟩ := cos_dbl φ
  have p := Real.sin_sq_add_cos_sq (φ / 2)
  push_cast
  rw [one_mul, Real.cos_add μ φ, Real.sin_add μ φ, c1, c2, Real.sin_add]
  linear_combination (-2 * Real.sin μ * Real.cos μ * Real.sin (φ / 2)) * p

theorem ar_two (μ φ : ℝ) : ar μ φ 2 = 2 * Real.sin μ * Real.cos (μ + φ / 2) * Real.sin (μ + φ) := by
  have h1 := gs_lin μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) 0
  rw [gs_zero, zero_add, zero_add] at h1
  have h2 := ar_one μ φ
  unfold ar at h2 ⊢
  rw [h2] at h1
  push_cast at h1
  rw [add_zero, zero_add, one_mul] at h1
  rw [h1, Real.cos_add μ (φ / 2)]
  ring

include P in
theorem Par.half {j : ℕ} (hj : 2 * j ≤ h) : (j : ℝ) * μ + φ ≤ Real.pi / 2 := by
  have h1 : 2 * (j : ℝ) ≤ h := by exact_mod_cast hj
  have := mul_le_mul_of_nonneg_right h1 P.mu.le
  have := P.sum
  linarith

include P in
theorem Par.sinE {j : ℕ} (hj : j ≤ h) : 0 < Real.sin ((j : ℝ) * μ + φ) := by
  have h1 : (j : ℝ) ≤ h := by exact_mod_cast hj
  have h2 := mul_le_mul_of_nonneg_right h1 P.mu.le
  have := P.sum; have := P.ph; have := P.mu
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

include P in
theorem gs_pos {A c : ℝ} (hA : 0 < A) (hc : 0 ≤ c) {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j ≤ h) : 0 < gs μ φ A c j := by
  have a1 := P.half hj
  have m0 := P.mu; have p0 := P.ph
  have hπ := Real.pi_pos
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have xj : 0 < (j : ℝ) * μ := by positivity
  have sj : 0 < Real.sin ((j : ℝ) * μ) := Real.sin_pos_of_pos_of_lt_pi xj (by linarith)
  have cj : 0 ≤ Real.cos ((j : ℝ) * μ + φ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
  unfold gs
  have : 0 < A * Real.sin ((j : ℝ) * μ) := mul_pos hA sj
  have : 0 ≤ (j : ℝ) * c * Real.cos ((j : ℝ) * μ + φ) := by positivity
  linarith

variable (h6 : 6 ≤ h) (hle : φ ≤ μ)

/-- the elementary facts on the angles: `d = ψ - μ` is small -/
structure AF (h : ℕ) (μ φ ψ : ℝ) : Prop where
  h6 : (6 : ℝ) ≤ h
  ψ0 : 0 < ψ
  ψ6 : ψ ≤ Real.pi / 6
  μ0 : 0 < μ
  φ0 : 0 < φ
  d0 : 0 < ψ - μ
  φd : 2 * φ = h * (ψ - μ)
  d1 : (h + 2) * (ψ - μ) ≤ 2 * ψ
  sμ : 0 < Real.sin μ
  cμ : 0 < Real.cos μ
  sψ : 0 < Real.sin ψ
  cψ : 0 < Real.cos ψ
  sq : 0 < Real.sin (φ / 2)
  sE : 0 < Real.sin (μ + φ)
  cq : 0 < Real.cos (μ + φ / 2)
  h3 : 3 ≤ h * Real.sin ψ
  rat : h * Real.sin ψ ≤ (h + 2) * Real.sin μ
  hψ : (h : ℝ) * ψ = Real.pi

include P hψ h6 hle in
theorem mkAF : AF h μ φ ψ := by
  have h6' : (6 : ℝ) ≤ h := by exact_mod_cast h6
  have hπ := Real.pi_pos
  have m0 := P.mu; have p0 := P.ph; have hs := P.sum
  have ψ0 : 0 < ψ := (mul_pos_iff_of_pos_left (show (0 : ℝ) < h by linarith)).1 (by rw [hψ]; exact hπ)
  have ψ6 : ψ ≤ Real.pi / 6 := by nlinarith
  have φd : 2 * φ = h * (ψ - μ) := by rw [mul_sub, hψ]; linarith
  have d0 : 0 < ψ - μ := by
    by_contra hn
    have := mul_nonneg (show (0 : ℝ) ≤ h by linarith) (neg_nonneg.2 (not_lt.1 hn))
    linarith
  have d1 : (h + 2) * (ψ - μ) ≤ 2 * ψ := by linarith
  have sμ : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
  have sψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by linarith)
  refine ⟨h6', ψ0, ψ6, m0, p0, d0, φd, d1, sμ, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, sψ, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_, hψ⟩
  · have := sin_scale (t := 6 / h) (x := Real.pi / 6) (by positivity) (by rw [div_le_one (by linarith)]; exact h6') (by linarith) (by linarith)
    rw [Real.sin_pi_div_six, show 6 / (h : ℝ) * (Real.pi / 6) = ψ by rw [← hψ]; field_simp] at this
    have h2 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)
    have h3 : (h : ℝ) * (6 / h * (1 / 2)) = 3 := by field_simp; norm_num
    linarith
  · have t1 : μ / ψ ≤ 1 := by rw [div_le_one ψ0]; linarith
    have := sin_scale (t := μ / ψ) (x := ψ) (by positivity) t1 ψ0.le (by linarith)
    rw [div_mul_cancel₀ _ ψ0.ne', div_mul_eq_mul_div, div_le_iff₀ ψ0] at this
    have h4 : h * ψ ≤ (h + 2) * μ := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 sψ.le
    have h7 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h + 2 by linarith)
    refine le_of_mul_le_mul_right ?_ ψ0
    linarith

/-- the difference `cos ψ cos (φ/2) - cos (μ + φ/2)` -/
noncomputable def DD (μ φ ψ : ℝ) : ℝ := Real.cos ψ * Real.cos (φ / 2) - Real.cos (μ + φ / 2)

theorem AF.lam_pos (F : AF h μ φ ψ) : 0 < lam μ ψ := by
  rw [lam_eq]
  have h1 := F.d0; have h2 := F.μ0; have h3 := F.ψ6
  have hπ := Real.pi_pos
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := ψ - μ) le_rfl (by linarith) h1
  rw [Real.cos_zero] at this; linarith

/-- The first relative gain and its contribution at the big end. -/
noncomputable def firstGain (μ φ ψ : ℝ) := DD μ φ ψ / Real.cos (μ + φ / 2)
noncomputable def credit (μ φ ψ : ℝ) := 2 * Real.sin ψ ^ 2 * firstGain μ φ ψ

/-- Uniform bound in terms of any lower bound a on the level. -/
theorem AF.scale (F : AF h μ φ ψ) {a : ℝ} (ha : 1 ≤ a) (haμ : a * φ ≤ μ) :
    lam μ ψ * (a * h * (h - 4) / 4 - 1) ≤ 2 * firstGain μ φ ψ := by
  let d := ψ - μ
  let q := φ / 2
  let R := a * h * (h - 4) / 4
  have h6 := F.h6
  have hd : 0 < d := F.d0
  have hdq : (h : ℝ) * d = 4 * q := by dsimp [d, q]; linarith [F.φd]
  have hq : 0 < q := half_pos F.φ0
  have hm := F.μ0
  have hψ := F.ψ6
  have hqμ : q ≤ μ / 2 := by dsimp [q]; nlinarith [F.φ0]
  have hqπ : q < Real.pi / 2 := by dsimp [d] at hd; linarith
  have hμ := F.cμ
  have sq := F.sq
  have sμ := F.sμ
  have cq : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hqπ⟩
  have diff : 0 ≤ q - d := by nlinarith
  have r1 : 1 ≤ R := by
    have t : 12 ≤ (h : ℝ) * (h - 4) := by nlinarith
    unfold R; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (h : ℝ) * (h - 4) by linarith)]
  have dt : lam μ ψ * R ≤ 2 * μ * (q - d) := by
    calc lam μ ψ * R ≤ d ^ 2 * R := mul_le_mul_of_nonneg_right (lam_le _ _) (by linarith)
      _ = 2 * (a * φ) * (q - d) := by
        have e : φ = h * d / 2 := by dsimp [d]; linarith [F.φd]
        unfold R; rw [e, show q = h * d / 4 by linarith]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) diff
  have mc : μ * Real.cos μ ≤ Real.sin μ := x_cos_le hm.le (by dsimp [d] at hd; linarith)
  have tc : q * Real.cos q ≤ Real.sin q := x_cos_le hq.le hqπ
  have sinD := Real.sin_le hd.le
  have A : lam μ ψ * R * (Real.cos μ * Real.cos q) ≤
      2 * Real.sin μ * (Real.sin q - Real.sin d * Real.cos q) := by
    have b1 := mul_le_mul_of_nonneg_right dt (mul_pos hμ cq).le
    have b2 := mul_le_mul_of_nonneg_right mc (mul_nonneg diff cq.le)
    have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sinD cq.le) sμ.le
    have b4 := mul_le_mul_of_nonneg_left tc sμ.le
    linarith only [b1,b2,b3,b4]
  have eq : DD μ φ ψ = Real.sin μ * (Real.sin q - Real.sin d * Real.cos q) -
      lam μ ψ / 2 * (Real.cos μ * Real.cos q) := by
    have c : Real.cos ψ = Real.cos μ * Real.cos d - Real.sin μ * Real.sin d := by
      rw [← Real.cos_add, show μ + d = ψ by unfold d; ring]
    unfold DD
    rw [lam_eq, c, Real.cos_add]
    change _ = Real.sin μ * (Real.sin q - Real.sin d * Real.cos q) -
      2 * (1 - Real.cos d) / 2 * (Real.cos μ * Real.cos q)
    unfold q; ring
  have C : Real.cos (μ + φ / 2) ≤ Real.cos μ * Real.cos q := by
    rw [Real.cos_add]; unfold q; linarith [mul_pos sμ sq]
  have D := mul_le_mul_of_nonneg_left C (mul_nonneg F.lam_pos.le (sub_nonneg.2 r1))
  unfold firstGain
  rw [← mul_div_assoc, le_div_iff₀ F.cq, eq]
  change lam μ ψ * (R - 1) * _ ≤ _
  linarith only [A,D]

theorem AF.lower (F : AF h μ φ ψ) {a t : ℝ} (ha : 1 ≤ a) (haμ : a * φ ≤ μ)
    (ht : 0 ≤ t) (ht' : t ≤ h * Real.sin ψ) {r : ℝ}
    (hr : r * h ^ 2 ≤ (a * h * (h - 4) / 4 - 1) * t ^ 2) :
    r * lam μ ψ ≤ credit μ φ ψ := by
  have h6 := F.h6
  have h0 : (0 : ℝ) < h := by linarith
  have b : 0 ≤ a * h * (h - 4) / 4 - 1 := by
    have h1 : 12 ≤ (h : ℝ) * (h - 4) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (h : ℝ) * (h - 4) by linarith)]
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) b
  have u' : r ≤ (a * h * (h - 4) / 4 - 1) * Real.sin ψ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos h0 2)
    linarith only [hr,u]
  have v := mul_le_mul_of_nonneg_right (F.scale ha haμ) (sq_nonneg (Real.sin ψ))
  unfold credit
  linarith only [v,mul_le_mul_of_nonneg_left u' F.lam_pos.le]

theorem AF.large (F : AF h μ φ ψ) (hh : 8 ≤ h) : 3.04 ≤ h * Real.sin ψ := by
  have hr : (8 : ℝ) ≤ h := by exact_mod_cast hh
  have hp := Real.pi_pos
  have lo : 0.38 ≤ Real.sin (Real.pi / 8) := by
    have w := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at w
    have sn := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi / 8) (by linarith) (by linarith)
    have rt : √2 ≤ (1.42 : ℝ) := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  have u := sin_scale (t := 8 / h) (x := Real.pi / 8) (by positivity) (by rw [div_le_one (by linarith)]; exact hr) (by linarith) (by linarith)
  rw [show 8 / (h : ℝ) * (Real.pi / 8) = ψ by rw [← F.hψ]; field_simp, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at u
  linarith

include hle in
theorem AF.halfCredit (F : AF h μ φ ψ) : (1/2) * lam μ ψ ≤ credit μ φ ψ := by
  have h6 := F.h6
  exact F.lower (a := 1) le_rfl (by simpa) (by norm_num) F.h3 (by nlinarith)

include hle in
theorem AF.fullCredit (F : AF h μ φ ψ) (hh : 8 ≤ h) : lam μ ψ ≤ credit μ φ ψ := by
  have h8 : (8 : ℝ) ≤ h := by exact_mod_cast hh
  simpa only [one_mul] using F.lower (a := 1) le_rfl (by simpa) (by norm_num) (F.large hh) (r := 1) (by nlinarith)

theorem AF.extra (F : AF h μ φ ψ) (hh : 2 * φ ≤ μ ∨ 10 ≤ h) (hφ : φ ≤ μ) :
    (5/4) * lam μ ψ ≤ credit μ φ ψ := by
  rcases hh with hl | hl
  · have h6 := F.h6
    exact F.lower (a := 2) (by norm_num) hl (by norm_num) F.h3 (by nlinarith)
  · have h10 : (10 : ℝ) ≤ h := by exact_mod_cast hl
    exact F.lower (a := 1) le_rfl (by simpa) (by norm_num) (F.large (by omega)) (by nlinarith)

include hle in
theorem AF.gpos (F : AF h μ φ ψ) : 0 < firstGain μ φ ψ := by
  have u := F.halfCredit hle
  have v := F.lam_pos
  have w := F.sψ
  exact (mul_pos_iff_of_pos_left (show 0 < 2 * Real.sin ψ ^ 2 by positivity)).1
    (show 0 < credit μ φ ψ by linarith)

include hle in
theorem AF.DD_pos (F : AF h μ φ ψ) : 0 < DD μ φ ψ := by
  exact (div_pos_iff_of_pos_right F.cq).1 (F.gpos hle)

theorem AF.ratio (F : AF h μ φ ψ) (hh : 2 * φ ≤ μ ∨ 8 ≤ h) :
    4 * Real.sin ψ ≤ 5 * Real.sin μ := by
  have hp := F.ψ0
  have hπ := Real.pi_pos
  have h6 := F.h6
  have hψ : 4 * ψ ≤ 5 * μ := by
    have h4 := F.φd
    have h5 := F.d0
    rcases hh with hl | hl
    · nlinarith
    · have h8 : (8 : ℝ) ≤ h := by exact_mod_cast hl
      have := F.d1; nlinarith
  have u := sin_scale (t := μ / ψ) (x := ψ) (div_nonneg F.μ0.le hp.le)
    (by rw [div_le_one hp]; linarith [F.d0]) hp.le (by linarith [F.ψ6])
  rw [div_mul_cancel₀ _ hp.ne', div_mul_eq_mul_div, div_le_iff₀ hp] at u
  refine le_of_mul_le_mul_right ?_ hp
  linarith only [u,mul_le_mul_of_nonneg_right hψ F.sψ.le]
/-- the defect of two successive quotients -/
noncomputable def Zm (μ φ ψ : ℝ) (j : ℕ) : ℝ := ar μ φ j * Real.sin (((j : ℝ) + 1) * ψ) - ar μ φ (j + 1) * Real.sin ((j : ℝ) * ψ)

theorem Zm_step (μ φ ψ : ℝ) (j : ℕ) : Zm μ φ ψ (j + 1) = Zm μ φ ψ j + 2 * Real.sin (((j : ℝ) + 1) * ψ) *
    (Real.sin μ * (Real.sin μ * Real.sin (φ / 2)) * Real.sin (((j : ℝ) + 1) * μ + φ) - (Real.cos μ - Real.cos ψ) * ar μ φ (j + 1)) := by
  have h1 := gs_lin μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) j
  have h2 : Real.sin (((j : ℝ) + 2) * ψ) + Real.sin ((j : ℝ) * ψ) = 2 * Real.cos ψ * Real.sin (((j : ℝ) + 1) * ψ) := by
    rw [show ((j : ℝ) + 2) * ψ = ((j : ℝ) + 1) * ψ + ψ by ring, show (j : ℝ) * ψ = ((j : ℝ) + 1) * ψ - ψ by ring, Real.sin_add, Real.sin_sub]; ring
  unfold Zm ar
  push_cast
  rw [show (j : ℝ) + 1 + 1 = j + 2 by ring, show j + 1 + 1 = j + 2 by ring]
  linear_combination gs μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) (j + 1) * h2 - Real.sin (((j : ℝ) + 1) * ψ) * h1

theorem Zm_one (μ φ ψ : ℝ) : Zm μ φ ψ 1 = 2 * Real.sin ψ * Real.sin μ * Real.sin (μ + φ) * DD μ φ ψ := by
  unfold Zm DD
  rw [show 1 + 1 = 2 from rfl, ar_one, ar_two]
  push_cast
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Real.sin_two_mul]; ring

include P in
theorem ar_pos (F : AF h μ φ ψ) {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j ≤ h) : 0 < ar μ φ j := by
  have hπ := Real.pi_pos
  have := P.sum; have := F.μ0; have := F.φ0; have h6 := F.h6
  have h7 := mul_le_mul_of_nonneg_right h6 F.μ0.le
  exact gs_pos P (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (mul_pos F.sμ F.sq).le h1 hj

include P hle in
/-- the terms of the defect are not negative, for `h ≥ 8` -/
theorem term_nonneg (F : AF h μ φ ψ) (h8 : 8 ≤ h) {j : ℕ} (hj : 2 * j + 4 ≤ h) (hj2 : 2 ≤ j) :
    (Real.cos μ - Real.cos ψ) * ar μ φ j ≤ Real.sin μ * (Real.sin μ * Real.sin (φ / 2)) * Real.sin ((j : ℝ) * μ + φ) := by
  obtain ⟨q, hq⟩ : ∃ q, q = φ / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ψ - μ := ⟨_, rfl⟩
  have h8' : (8 : ℝ) ≤ h := by exact_mod_cast h8
  have hπ := Real.pi_pos
  have μ0 := F.μ0; have φ0 := F.φ0; have ψ6 := F.ψ6; have ψ0 := F.ψ0; have d0 := F.d0; have φd := F.φd; have sμ := F.sμ; have sψ := F.sψ; have sq := F.sq; have cμ := F.cμ
  rw [← hd] at d0 φd
  rw [← hq] at sq ⊢
  have q0 : 0 < q := by linarith
  have dq : h * d = 4 * q := by linarith
  have a1 := P.half (j := j) (by omega)
  have jm : 0 ≤ (j : ℝ) * μ := by positivity
  have E0 : 0 < Real.sin ((j : ℝ) * μ + φ) := P.sinE (by omega)
  have c1 : Real.cos μ - Real.cos ψ ≤ d * Real.sin ψ := by
    rw [Real.cos_sub_cos, show (μ - ψ) / 2 = -(d / 2) by rw [hd]; ring, Real.sin_neg]
    have b1 : Real.sin ((μ + ψ) / 2) ≤ Real.sin ψ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have b2 := Real.sin_le (show 0 ≤ d / 2 by linarith)
    have b3 : 0 ≤ Real.sin ((μ + ψ) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have := mul_le_mul b1 b2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) sψ.le
    linarith
  have A0 : 0 < Real.sin (μ + q) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the size of the vector
  have c2 : μ * ar μ φ j ≤ (μ * Real.sin (μ + q) + Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ) := by
    have b1 : Real.sin ((j : ℝ) * μ) ≤ Real.sin ((j : ℝ) * μ + φ) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a1 (by linarith)
    have b2 : (j : ℝ) * μ * Real.cos ((j : ℝ) * μ + φ) ≤ Real.sin ((j : ℝ) * μ + φ) := by
      have cj : 0 ≤ Real.cos ((j : ℝ) * μ + φ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
      have b3 : (j : ℝ) * μ * Real.cos ((j : ℝ) * μ + φ) ≤ ((j : ℝ) * μ + φ) * Real.cos ((j : ℝ) * μ + φ) := mul_le_mul_of_nonneg_right (by linarith) cj
      rcases a1.lt_or_eq with h9 | h9
      · exact b3.trans (x_cos_le (by linarith) h9)
      · rw [h9, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
    have b4 := mul_le_mul_of_nonneg_left b1 (mul_pos μ0 A0).le
    have b5 := mul_le_mul_of_nonneg_left b2 (mul_pos sμ sq).le
    unfold ar gs
    rw [← hq]
    linarith
  -- For the second step the coefficient of cos(2μ+φ) is nonpositive.
  obtain ⟨A,K,vec,coef,size⟩ : ∃ A K : ℝ,
      μ * ar μ φ j ≤ A * Real.sin ((j : ℝ) * μ + φ) ∧
      h * d * A ≤ K * μ * (Real.sin μ * Real.sin q) ∧ K * (h + 2) ≤ h * h := by
    have b1 := x_cos_le q0.le (by linarith)
    have b2 := x_cos_le μ0.le (by linarith)
    have b3 := mul_le_mul_of_nonneg_left b1 (mul_pos μ0 sμ).le
    have b4 := mul_le_mul_of_nonneg_left b2 (mul_pos q0 sq).le
    have b5 : 4 * q * (Real.sin μ * Real.sin q) ≤ 2 * μ * (Real.sin μ * Real.sin q) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos sμ sq).le
    by_cases hj' : j = 2
    · refine ⟨μ * Real.sin (μ + q), 6, ?_, ?_, by nlinarith⟩
      · have trig : Real.sin μ * Real.sin (μ + φ) ≤ Real.sin (μ + q) ^ 2 := by
          have eq : Real.sin μ * Real.sin (μ + φ) = Real.sin (μ + q) ^ 2 - Real.sin q ^ 2 := by
            conv_lhs => rw [show μ + φ = (μ + q) + q by linarith, show Real.sin μ = Real.sin ((μ + q) - q) by rw [add_sub_cancel_right]]
            rw [Real.sin_add (μ + q), Real.sin_sub (μ + q)]
            linear_combination Real.sin (μ + q) ^ 2 * Real.sin_sq_add_cos_sq q - Real.sin q ^ 2 * Real.sin_sq_add_cos_sq (μ + q)
          linarith [sq_nonneg (Real.sin q)]
        rw [hj', ar_two, Nat.cast_ofNat, ← hq, show 2 * μ + φ = 2 * (μ + q) by linarith, Real.sin_two_mul]
        have cp : 0 < Real.cos (μ + q) := by rw [hq]; exact F.cq
        linarith only [mul_le_mul_of_nonneg_left trig (mul_pos μ0 cp).le]
      · rw [dq, Real.sin_add]; linarith
    · have h10 : (10 : ℝ) ≤ h := by exact_mod_cast (by omega : 10 ≤ h)
      refine ⟨_, 8, c2, ?_, by nlinarith⟩
      rw [dq, Real.sin_add]; linarith
  have c4 : K * Real.sin ψ ≤ h * Real.sin μ := by
    have b2 := mul_le_mul_of_nonneg_right size sψ.le
    have b3 := mul_le_mul_of_nonneg_left F.rat (show (0 : ℝ) ≤ h by linarith)
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < h + 2 by linarith)
    linarith
  have r0 : 0 ≤ ar μ φ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · unfold ar; rw [gs_zero]
    · exact (ar_pos P F h1 (by omega)).le
  have hμ : 0 < (h : ℝ) * μ := by positivity
  refine le_of_mul_le_mul_left ?_ hμ
  calc (h : ℝ) * μ * ((Real.cos μ - Real.cos ψ) * ar μ φ j) ≤ (h : ℝ) * μ * (d * Real.sin ψ * ar μ φ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 r0) hμ.le
    _ = (h * d) * Real.sin ψ * (μ * ar μ φ j) := by ring
    _ ≤ (h * d) * Real.sin ψ * (A * Real.sin ((j : ℝ) * μ + φ)) :=
        mul_le_mul_of_nonneg_left vec (mul_nonneg (by rw [dq]; linarith) sψ.le)
    _ = (h * d * A) * (Real.sin ψ * Real.sin ((j : ℝ) * μ + φ)) := by ring
    _ ≤ (K * μ * (Real.sin μ * Real.sin q)) * (Real.sin ψ * Real.sin ((j : ℝ) * μ + φ)) := mul_le_mul_of_nonneg_right coef (mul_pos sψ E0).le
    _ = (K * Real.sin ψ) * (μ * (Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ)) := by ring
    _ ≤ (h * Real.sin μ) * (μ * (Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ)) := mul_le_mul_of_nonneg_right c4 (by positivity)
    _ = _ := by ring

include P hle in
theorem Zm_mono (F : AF h μ φ ψ) {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j + 4 ≤ h) : Zm μ φ ψ 1 ≤ Zm μ φ ψ j := by
  induction j, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j h1 ih =>
    refine (ih (by omega)).trans ?_
    rw [Zm_step]
    have h3 := term_nonneg P hle F (by omega) (j := j + 1) (by omega) (by omega)
    have h2 := sψ_pos F.hψ (j := j + 1) (by omega) (by omega)
    push_cast at h2 h3
    have := mul_nonneg h2.le (sub_nonneg.2 h3)
    linarith

include hle in
theorem AF.Zm1 (F : AF h μ φ ψ) : 0 < Zm μ φ ψ 1 := by
  rw [Zm_one]
  exact mul_pos (mul_pos (mul_pos (mul_pos two_pos F.sψ) F.sμ) F.sE) (F.DD_pos hle)

include P hle in
/-- the quotients `ar j / sin (j ψ)` decrease -/
theorem quot_anti (F : AF h μ φ ψ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 * n + 2 ≤ h) : ar μ φ n * Real.sin ((k : ℝ) * ψ) ≤ ar μ φ k * Real.sin ((n : ℝ) * ψ) := by
  have hψ := F.hψ
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hkn ih =>
    have h1 := ih (by omega)
    have h2 := (F.Zm1 hle).le.trans (Zm_mono P hle F (j := n) (by omega) (by omega))
    unfold Zm at h2
    have s1 := sψ_pos hψ (j := n) (by omega) (by omega)
    have s2 := sψ_pos hψ (j := n + 1) (by omega) (by omega)
    have s3 := sψ_pos hψ (j := k) (by omega) (by omega)
    push_cast at s2 ⊢
    refine le_of_mul_le_mul_right ?_ s1
    have h3 := mul_le_mul_of_nonneg_right h1 s2.le
    have h4 := mul_le_mul_of_nonneg_right (sub_nonneg.1 h2) s3.le
    linarith

include P hle in
/-- **the gain at a big node** is larger than the first Wronskian bound -/
theorem gain_big (F : AF h μ φ ψ) {m : ℕ} (hm : 1 ≤ m) (hj : 2 * m + 4 ≤ h) :
    credit μ φ ψ < Real.cos μ * (ar μ φ m / ar μ φ (m + 1) - Real.sin ((m : ℝ) * ψ) / Real.sin (((m : ℝ) + 1) * ψ)) := by
  have hψ := F.hψ
  have hπ := Real.pi_pos
  have b1 := ar_pos P F (j := m + 1) (by omega) (by omega)
  have s1 := sψ_pos hψ (j := m + 1) (by omega) (by omega)
  have q := quot_anti P hle F (k := 2) (n := m + 1) (by omega) (by omega) (by omega)
  have z := Zm_mono P hle F hm hj
  have hj' : 2 * (m : ℝ) + 4 ≤ h := by exact_mod_cast hj
  have ψ0 := F.ψ0
  have a1 : ((m : ℝ) + 1) * ψ ≤ Real.pi / 2 - ψ := by
    have := mul_le_mul_of_nonneg_right hj' ψ0.le
    rw [hψ] at this; linarith
  have c1 : Real.sin (((m : ℝ) + 1) * ψ) ≤ Real.cos ψ := by
    rw [← Real.sin_pi_div_two_sub]
    have a0 : 0 ≤ ((m : ℝ) + 1) * ψ := by positivity
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
  push_cast at s1 q
  rw [Real.sin_two_mul, ar_two] at q
  rw [div_sub_div _ _ b1.ne' s1.ne', ← mul_div_assoc, lt_div_iff₀ (mul_pos b1 s1)]
  change _ < Real.cos μ * Zm μ φ ψ m
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left z F.cμ.le)
  rw [Zm_one]
  have sμ := F.sμ; have cμ := F.cμ; have sψ := F.sψ; have cψ := F.cψ; have sE := F.sE; have cq := F.cq
  have D0 := F.DD_pos hle
  have l0 : 0 < credit μ φ ψ := mul_pos (by positivity) (F.gpos hle)
  have K : credit μ φ ψ * Real.cos (μ + φ / 2) = 2 * Real.sin ψ ^ 2 * DD μ φ ψ := by
    unfold credit firstGain; rw [mul_assoc, div_mul_cancel₀ _ cq.ne']
  have s2 : 0 < 2 * Real.sin ψ * Real.cos ψ := by positivity
  refine lt_of_mul_lt_mul_right ?_ s2.le
  have t1 : Real.cos ψ < Real.cos μ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi F.μ0.le (by linarith [F.ψ6,Real.pi_pos]) (sub_pos.1 F.d0)
  calc credit μ φ ψ * (ar μ φ (m + 1) * Real.sin (((m : ℝ) + 1) * ψ)) * (2 * Real.sin ψ * Real.cos ψ)
      = (credit μ φ ψ * Real.sin (((m : ℝ) + 1) * ψ)) * (ar μ φ (m + 1) * (2 * Real.sin ψ * Real.cos ψ)) := by ring
    _ ≤ (credit μ φ ψ * Real.sin (((m : ℝ) + 1) * ψ)) * (2 * Real.sin μ * Real.cos (μ + φ / 2) * Real.sin (μ + φ) * Real.sin (((m : ℝ) + 1) * ψ)) :=
        mul_le_mul_of_nonneg_left q (mul_pos l0 s1).le
    _ = (2 * Real.sin μ * Real.sin (μ + φ)) * (credit μ φ ψ * Real.cos (μ + φ / 2)) * Real.sin (((m : ℝ) + 1) * ψ) ^ 2 := by ring
    _ ≤ (2 * Real.sin μ * Real.sin (μ + φ)) * (credit μ φ ψ * Real.cos (μ + φ / 2)) * Real.cos ψ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s1.le c1 2) (mul_pos (mul_pos (mul_pos two_pos sμ) sE) (mul_pos l0 cq)).le
    _ = (4 * Real.sin μ * Real.sin (μ + φ) * Real.sin ψ ^ 2 * DD μ φ ψ * Real.cos ψ) * Real.cos ψ := by rw [K]; ring
    _ < (4 * Real.sin μ * Real.sin (μ + φ) * Real.sin ψ ^ 2 * DD μ φ ψ * Real.cos ψ) * Real.cos μ := mul_lt_mul_of_pos_left t1 (by positivity)
    _ = _ := by ring
include P hle in
/-- **the gain at the end of an arm** -/
theorem gain_end (F : AF h μ φ ψ) {m : ℕ} (hm : 1 ≤ m) (hj : 2 * m + 4 ≤ h) :
    (1 + DD μ φ ψ / Real.cos (μ + φ / 2)) * (Real.sin ψ * ar μ φ (m + 1)) ≤ ar μ φ 1 * Real.sin (((m : ℝ) + 1) * ψ) := by
  have q := quot_anti P hle F (k := 2) (n := m + 1) (by omega) (by omega) (by omega)
  push_cast at q
  rw [Real.sin_two_mul, ar_two] at q
  have cq := F.cq
  have hφ := F.φ0; have h1 := F.φd; have h2 := F.d1; have h3 := F.ψ6; have h5 := F.ψ0
  have cp : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by have := F.d0; linarith [Real.pi_pos]⟩
  have e : 1 + DD μ φ ψ / Real.cos (μ + φ / 2) = Real.cos ψ * Real.cos (φ / 2) / Real.cos (μ + φ / 2) := by
    unfold DD; rw [eq_div_iff cq.ne', add_mul, div_mul_cancel₀ _ cq.ne']; ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ cq, ar_one]
  have := mul_le_mul_of_nonneg_left q cp.le
  linarith


/-- The second Wronskian increment contributes at least another third. -/
theorem second_increment {B₁ B₂ B₃ U₁ U₂ U₃ g : ℝ}
    (u1 : 0 < U₁) (u2 : 0 < U₂) (u3 : 0 < U₃) (b2 : 0 < B₂) (b3 : 0 < B₃)
    (gp : 0 < g) (su : U₃ ≤ 3 * U₁)
    (first : (1 + g) * (U₁ * B₂) ≤ B₁ * U₂)
    (mono : B₁ * U₂ - B₂ * U₁ ≤ B₂ * U₃ - B₃ * U₂) :
    (1 + 4/3 * g) * (U₁ * B₃) ≤ B₁ * U₃ := by
  have z : g * (U₁ * B₂) ≤ B₂ * U₃ - B₃ * U₂ := by linarith
  have r : B₃ * U₂ ≤ 3 * (U₁ * B₂) := by
    linarith [mul_le_mul_of_nonneg_left su b2.le, mul_pos gp (mul_pos u1 b2)]
  have s : (1 + g / 3) * (U₂ * B₃) ≤ B₂ * U₃ := by
    linarith [mul_le_mul_of_nonneg_left r gp.le]
  refine le_of_mul_le_mul_right ?_ u2
  have v := mul_le_mul_of_nonneg_right first u3.le
  have w := mul_le_mul_of_nonneg_left s (mul_pos (show 0 < 1 + g by linarith) u1).le
  linarith only [v,w,mul_nonneg (sq_nonneg g) (mul_pos (mul_pos u1 u2) b3).le]

include P hle in
theorem long_gain (F : AF h μ φ ψ) {m : ℕ} (hm : 2 ≤ m) (hj : 2 * m + 4 ≤ h) :
    (1 + 4/3 * firstGain μ φ ψ) * (Real.sin ψ * ar μ φ (m + 1)) ≤ ar μ φ 1 * Real.sin (((m : ℝ) + 1) * ψ) := by
  have s1 := F.sψ
  have s2 := sψ_pos F.hψ (j := 2) (by omega) (by omega)
  have s3 := sψ_pos F.hψ (j := 3) (by omega) (by omega)
  have sm := sψ_pos F.hψ (j := m+1) (by omega) (by omega)
  have b2 := ar_pos P F (j := 2) (by omega) (by omega)
  have b3 := ar_pos P F (j := 3) (by omega) (by omega)
  have g := F.gpos hle
  have z := Zm_mono P hle F (j := 2) (by omega) (by omega)
  have f := gain_end P hle F (m := 1) (by omega) (by omega)
  have q := quot_anti P hle F (k := 3) (n := m+1) (by omega) (by omega) (by omega)
  unfold Zm at z
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num, Nat.cast_add] at s2 s3 sm z f q
  have su : Real.sin (3 * ψ) ≤ 3 * Real.sin ψ := by
    rw [Real.sin_three_mul]; linarith [pow_pos s1 3]
  have inc := second_increment s1 s2 s3 b2 b3 g su f z
  refine le_of_mul_le_mul_right ?_ s3
  have w := mul_le_mul_of_nonneg_left q (show 0 ≤ (1 + 4/3 * firstGain μ φ ψ) * Real.sin ψ by positivity)
  linarith only [w, mul_le_mul_of_nonneg_right inc sm.le]

include P hle in
theorem terminal_gain (F : AF h μ φ ψ) {m : ℕ} (hm : 1 ≤ m) (hj : 2 * m + 4 ≤ h)
    (large : 2 * φ ≤ μ ∨ 10 ≤ h ∨ 2 ≤ m) :
    ∃ G : ℝ, 0 ≤ G ∧ lam μ ψ ≤ 2 * Real.sin μ * Real.sin ψ * G ∧
    (1 + G) * (Real.sin ψ * ar μ φ (m + 1)) ≤ ar μ φ 1 * Real.sin (((m : ℝ) + 1) * ψ) := by
  have g := F.gpos hle
  have hp := F.sψ
  have a := F.ratio (large.imp_right (fun h => by omega))
  have b := mul_le_mul_of_nonneg_right a (mul_pos hp g).le
  by_cases long : 2 ≤ m
  · refine ⟨4/3 * firstGain μ φ ψ, by exact (mul_pos (by norm_num) g).le, ?_, long_gain P hle F long hj⟩
    have u := F.fullCredit hle (by omega)
    unfold credit at u
    linarith only [b,u,F.lam_pos]
  · refine ⟨firstGain μ φ ψ, g.le, ?_, gain_end P hle F hm hj⟩
    have u := F.extra (large.imp_right (fun h => by omega)) hle
    unfold credit at u
    linarith only [b,u]

/-! ### the vector on a path -/

/-- the vector on a path -/
noncomputable def pk (h : ℕ) (μ φ : ℝ) (j : ℕ) : ℝ := gs μ φ ((h : ℝ) / 2) (Real.sin φ) j

theorem pk_zero (h : ℕ) (μ φ : ℝ) : pk h μ φ 0 = 0 := gs_zero _ _ _ _

theorem pk_rec (h : ℕ) (μ φ : ℝ) (k : ℕ) :
    Real.sin ((k : ℝ) * μ + φ) * pk h μ φ (k + 2) + Real.sin (((k : ℝ) + 2) * μ + φ) * pk h μ φ k + 2 * Real.sin μ * pk h μ φ 1 =
      2 * Real.sin (((k : ℝ) + 1) * μ + φ) * pk h μ φ (k + 1) + 4 * Real.sin μ * Real.sin (φ / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin μ - Real.sin (μ + φ)) := by
  unfold pk
  rw [gs_rec]
  congr 1
  obtain ⟨c1, c2⟩ := cos_dbl φ
  have p := Real.sin_sq_add_cos_sq (φ / 2)
  rw [Real.cos_add, Real.sin_add, c1, c2]
  linear_combination (-8 * Real.sin μ ^ 2 * Real.sin (φ / 2) ^ 2) * p

include P in
theorem pk_symm {k : ℕ} (hk : k ≤ h) : pk h μ φ (h - k) = pk h μ φ k := by
  have h1 : (h : ℝ) * μ = Real.pi - 2 * φ := by linarith [P.sum]
  unfold pk gs
  rw [Nat.cast_sub hk, show ((h : ℝ) - k) * μ = Real.pi - ((k : ℝ) * μ + φ + φ) by rw [sub_mul, h1]; ring,
    show Real.pi - ((k : ℝ) * μ + φ + φ) + φ = Real.pi - ((k : ℝ) * μ + φ) by ring, Real.sin_pi_sub, Real.cos_pi_sub]
  have e : Real.sin ((k : ℝ) * μ) = Real.sin ((k : ℝ) * μ + φ) * Real.cos φ - Real.cos ((k : ℝ) * μ + φ) * Real.sin φ := by rw [← Real.sin_sub]; congr 1; ring
  rw [e, Real.sin_add ((k : ℝ) * μ + φ) φ]; ring

include P in
theorem pk_pos (h2 : 2 ≤ h) {k : ℕ} (h1 : 1 ≤ k) (hk : k < h) : 0 < pk h μ φ k := by
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have m0 := P.mu; have p0 := P.ph; have := P.sum
  have sφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi p0.le (by nlinarith)
  rcases Nat.lt_or_ge h (2 * k) with h9 | h9
  · rw [← pk_symm P hk.le]; exact gs_pos P (by linarith) sφ (by omega) (by omega)
  · exact gs_pos P (by linarith) sφ h1 h9

include P hle in
/-- the surplus on a path is positive for `h ≥ 5` -/
theorem pk_gain (h5 : 5 ≤ h) (hr : 2 * φ ≤ μ ∨ 6 ≤ h) : 0 < 4 * Real.sin μ * Real.sin (φ / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin μ - Real.sin (μ + φ)) := by
  have h5' : (5 : ℝ) ≤ h := by exact_mod_cast h5
  have m0 := P.mu; have p0 := P.ph; have hs := P.sum
  have hπ := Real.pi_pos
  have hm := mul_le_mul_of_nonneg_right h5' m0.le
  have sμ : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
  have cμ : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b1 := x_cos_le m0.le (by linarith)
  have b2 := Real.sin_lt p0
  have q : φ ≤ ((h : ℝ) / 2 - 2) * μ := by
    rcases hr with hl | hl
    · nlinarith
    · have h6 : (6 : ℝ) ≤ h := by exact_mod_cast hl
      nlinarith
  have b3 := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) sμ.le
  have b4 := mul_lt_mul_of_pos_left b2 cμ
  have b5 := mul_le_mul_of_nonneg_left q cμ.le
  have b6 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ (h : ℝ) / 2 - 2 by linarith)
  rw [Real.sin_add]
  exact mul_pos (by positivity) (by linarith)
end Num
end Part2
end FUSSNP
namespace FANRAD
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **the fan of a finite irreducible Coxeter group of rank `≥ 3` with more than `10` reflections is not polytopal**: for each colouring there is exactly one matrix `N(W)`; its spectral radius is
greater than `2`; each convex function on `V ⊕ iV` that is linear on each cone of the doubled cluster fan is linear; so no strictly convex function is linear on the cones, and the fan is neither the
fan of the faces nor the normal fan of a convex polytope. -/
def UNIT_FANRAD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    3 ≤ Fintype.card B → 10 < Nat.card {t : W // cs.IsReflection t} →
      ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω →
        (∃! N : Matrix B B ℝ, IsFanMatrix cs χ ω N) ∧
        ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →
          2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) ∧
          ∀ k, IsDecoration cs χ k →
            (∀ f, LinearOnCones cs χ ω k f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
            (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P

/-! ## Part 1. The test for the spectral radius -/

section Test
open Matrix Filter Topology

/-- **the lower bound of the spectral radius**: a nonnegative matrix with `N y ≥ c y` for one vector `y ≥ 0`, `y ≠ 0`, has a spectral radius `≥ c` (Gelfand's formula) -/
theorem le_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) {a : ι} (ha : 0 < y a) {c : ℝ} (hc : 0 < c)
    (hN : ∀ i, c * y i ≤ ∑ j, N i j * y j) : ENNReal.ofReal c ≤ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  set A : Matrix ι ι ℂ := N.map (algebraMap ℝ ℂ) with hA
  -- the powers
  have pw : ∀ k : ℕ, ∀ i, c ^ k * y i ≤ (N ^ k *ᵥ y) i := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    | succ k ih =>
      intro i
      rw [pow_succ' N k, ← Matrix.mulVec_mulVec]
      calc c ^ (k + 1) * y i = c ^ k * (c * y i) := by ring
        _ ≤ c ^ k * ∑ j, N i j * y j := mul_le_mul_of_nonneg_left (hN i) (pow_pos hc k).le
        _ = ∑ j, N i j * (c ^ k * y j) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, N i j * (N ^ k *ᵥ y) j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (h0 i j)
        _ = (N *ᵥ (N ^ k *ᵥ y)) i := rfl
  set y' : ι → ℂ := fun i => (y i : ℂ) with hy'
  have hy0 : 0 < ‖y'‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrFun h a
    simp only [hy', Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact ha.ne' this
  have Ak : ∀ k : ℕ, (A ^ k *ᵥ y') a = (((N ^ k *ᵥ y) a : ℝ) : ℂ) := by
    intro k
    have h1 : A ^ k = (N ^ k).map (algebraMap ℝ ℂ) := (Matrix.map_pow N (algebraMap ℝ ℂ) k).symm
    rw [h1]
    simp [Matrix.mulVec, dotProduct, hy']
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = y a / ‖y'‖ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact div_pos ha hy0
  have low : ∀ k : ℕ, c ^ k * δ ≤ ‖A ^ k‖ := by
    intro k
    have h1 : ‖(A ^ k *ᵥ y') a‖ ≤ ‖A ^ k‖ * ‖y'‖ := (norm_le_pi_norm _ a).trans (Matrix.linfty_opNorm_mulVec _ _)
    rw [Ak, Complex.norm_real] at h1
    have h2 := (pw k a).trans ((le_abs_self _).trans h1)
    rw [hδ, ← mul_div_assoc, div_le_iff₀ hy0]; exact h2
  by_contra hlt
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hlt)
  have hrc : (r : ℝ) < c := by
    have h3 : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal c := by rwa [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hc).1 h3
  have ev1 := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const h1
  have hr0 : (0 : ℝ) ≤ r := r.2
  have ev2 : ∀ᶠ n : ℕ in atTop, ((r : ℝ) / c) ^ n < δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hc.le) ((div_lt_one hc).2 hrc)).eventually_lt_const δ0
  obtain ⟨n, ⟨h3, h4⟩, h5⟩ := ((ev1.and ev2).and (eventually_ge_atTop 1)).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 := ENNReal.rpow_lt_rpow h3 hn
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h6
  have h7 : ‖A ^ n‖ < (r : ℝ) ^ n := by exact_mod_cast h6
  have h8 := (low n).trans_lt h7
  rw [div_pow, div_lt_iff₀ (pow_pos hc n)] at h4
  linarith

/-- **the test**: `N ≥ 0`, `N_ij > 0` on the edges of a connected graph, `y ≥ 0`, `N y ≥ 2 y`, and `(N y)_b > 2 y_b` at one node `b`; then the spectral radius of `N` is greater than `2` -/
theorem rho_gt {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {G : SimpleGraph ι} (hG : G.Connected) (hE : ∀ i j, G.Adj i j → 0 < N i j)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hN : ∀ i, 2 * y i ≤ ∑ j, N i j * y j) {b : ι} (hb : 2 * y b < ∑ j, N b j * y j) : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix ι ι ℝ, T = 1 + N := ⟨_, rfl⟩
  have Tmul : ∀ (w : ι → ℝ) i, (T *ᵥ w) i = w i + ∑ j, N i j * w j := by
    intro w i; rw [hT, Matrix.add_mulVec, Matrix.one_mulVec]; rfl
  have pw : ∀ (k : ℕ) (w : ι → ℝ), (T ^ (k + 1)) *ᵥ w = T *ᵥ (T ^ k *ᵥ w) := by intro k w; rw [pow_succ', Matrix.mulVec_mulVec]
  have nn : ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ (k : ℕ) i, 0 ≤ (T ^ k *ᵥ w) i := by
    intro w hw k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]; exact hw i
    | succ k ih => intro i; rw [pw, Tmul]; exact add_nonneg (ih i) (Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (ih j))
  have mono : ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ (k : ℕ) i, w i ≤ (T ^ k *ᵥ w) i := by
    intro w hw k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      intro i; rw [pw, Tmul]
      have := Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (h0 i j) (nn w hw k j)
      linarith [ih i]
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, z = N *ᵥ y - (2 : ℝ) • y := ⟨_, rfl⟩
  have zi : ∀ i, z i = ∑ j, N i j * y j - 2 * y i := fun i => by rw [hz]; rfl
  have z0 : ∀ i, 0 ≤ z i := fun i => by rw [zi]; linarith [hN i]
  have zb : 0 < z b := by rw [zi]; linarith
  have spread : ∀ {i c : ι} (p : G.Walk i c), 0 < z c → ∀ k : ℕ, p.length ≤ k → 0 < (T ^ k *ᵥ z) i := by
    intro i c p
    induction p with
    | nil => intro h k _; exact h.trans_le (mono z z0 k _)
    | @cons u v w huv p ih =>
      intro h k hk
      rw [SimpleGraph.Walk.length_cons] at hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 := ih h k' (by omega)
      rw [pw, Tmul]
      have h2 : N u v * (T ^ k' *ᵥ z) v ≤ ∑ j, N u j * (T ^ k' *ᵥ z) j :=
        Finset.single_le_sum (f := fun j => N u j * (T ^ k' *ᵥ z) j) (fun j _ => mul_nonneg (h0 u j) (nn z z0 k' j)) (Finset.mem_univ v)
      have h3 := mul_pos (hE u v huv) h1
      have h4 := nn z z0 k' u
      linarith
  have hK : ∀ i, ∃ K : ℕ, ∀ k, K ≤ k → 0 < (T ^ k *ᵥ z) i := fun i => by
    obtain ⟨p⟩ := hG.preconnected i b
    exact ⟨p.length, fun k hk => spread p zb k hk⟩
  choose K hK using hK
  obtain ⟨m, hm⟩ : ∃ m, m = Finset.univ.sup K := ⟨_, rfl⟩
  have zp : ∀ i, 0 < (T ^ m *ᵥ z) i := fun i => hK i m (by rw [hm]; exact Finset.le_sup (Finset.mem_univ i))
  have comm : N *ᵥ (T ^ m *ᵥ y) = T ^ m *ᵥ (N *ᵥ y) := by
    have h1 : Commute N (T ^ m) := by rw [hT]; exact ((Commute.one_right N).add_right (Commute.refl N)).pow_right m
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1.eq]
  have key : ∀ i, ∑ j, N i j * (T ^ m *ᵥ y) j = 2 * (T ^ m *ᵥ y) i + (T ^ m *ᵥ z) i := fun i => by
    have h1 : T ^ m *ᵥ z = N *ᵥ (T ^ m *ᵥ y) - (2 : ℝ) • (T ^ m *ᵥ y) := by rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul, comm]
    rw [h1]
    show _ = 2 * (T ^ m *ᵥ y) i + ((N *ᵥ (T ^ m *ᵥ y)) i - 2 * (T ^ m *ᵥ y) i)
    rw [add_sub_cancel]; rfl
  have yp := nn y hy m
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset ι) (fun i => (T ^ m *ᵥ z) i / ((T ^ m *ᵥ y) i + 1)) ⟨b, Finset.mem_univ b⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (T ^ m *ᵥ z) i₀ / ((T ^ m *ᵥ y) i₀ + 1) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact div_pos (zp i₀) (by linarith [yp i₀])
  have hεi : ∀ i, ε * (T ^ m *ᵥ y) i ≤ (T ^ m *ᵥ z) i := fun i => by
    have h1 := hi₀ i (Finset.mem_univ i)
    rw [← hε] at h1
    have h2 := (le_div_iff₀ (by linarith [yp i])).1 h1
    linarith
  obtain ⟨a, ha⟩ : ∃ a, 0 < y a := by
    by_contra h
    push Not at h
    have h1 : ∀ i, y i = 0 := fun i => le_antisymm (h i) (hy i)
    simp [h1] at hb
  have h3 := le_rho h0 yp (ha.trans_le (mono y hy m a)) (show 0 < 2 + ε by linarith) fun i => by rw [key i]; linarith [hεi i]
  refine lt_of_lt_of_le ?_ h3
  rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  simpa using ε0

end Test
section Row
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- the matrix `Γ` of the diagram: `Γ_ij = 2 cos (π / m_ij)` for `i ≠ j`, `Γ_ii = 0` -/
noncomputable def Gm (M : CoxeterMatrix B) (i j : B) : ℝ := 2 * F9.cosMatrix M i j

theorem Gm_form (i j : B) : (if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫)) = Gm M i j := by
  unfold Gm
  rw [F9.Plane.cosMatrix_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring

theorem Gm_symm (i j : B) : Gm M i j = Gm M j i := by
  unfold Gm; rw [F9.Plane.cosMatrix_apply, F9.Plane.cosMatrix_apply, M.symmetric i j]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem Gm_nonneg (cs : CoxeterSystem M W) (i j : B) : 0 ≤ Gm M i j := mul_nonneg zero_le_two (F9.Plane.cosMatrix_nonneg cs i j)

include hω in
/-- the wave equation of the vectors of the places -/
theorem wave {s : ℕ} {i : B} (hi : bit χ i = s % 2) : lv cs χ ω (s, i) + lv cs χ ω (s + 2, i) = ∑ j, Gm M i j • lv cs χ ω (s + 1, j) := by
  conv_lhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i))]
  exact Finset.sum_congr rfl fun j _ => by rw [up_eq hω hi, Gm_form]

include hω in
theorem lv_skip {q : ℕ} {i : B} (h : bit χ i ≠ q % 2) : lv cs χ ω (q + 1, i) = lv cs χ ω (q, i) := by
  unfold lv; rw [xw_succ, cl_ne cs χ hω h]

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

theorem trig_rec (f : ℝ → ℝ) (ψ : ℝ) (hf : ∀ x, f (x + ψ) + f (x - ψ) = 2 * Real.cos ψ * f x) (r : ℝ) (t : ℕ) :
    f (((t + 2 : ℕ) : ℝ) * ψ - r) = 2 * Real.cos ψ * f (((t + 1 : ℕ) : ℝ) * ψ - r) - f ((t : ℝ) * ψ - r) := by
  have := hf (((t + 1 : ℕ) : ℝ) * ψ - r)
  push_cast at this ⊢
  rw [show ((t : ℝ) + 1) * ψ - r + ψ = (t + 2) * ψ - r by ring, show ((t : ℝ) + 1) * ψ - r - ψ = t * ψ - r by ring] at this
  linarith

include hω he in
/-- the two Perron functions with a phase `r` -/
theorem per_fun (r : ℝ) : ∃ P Q : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ (q : ℕ) (i : B), bit χ i = q % 2 →
    P (lv cs χ ω (q, i)) = v i * Real.cos ((q : ℝ) * (Real.pi / χ.order) - r) ∧ Q (lv cs χ ω (q, i)) = v i * Real.sin ((q : ℝ) * (Real.pi / χ.order) - r) := by
  have h1 := fn_seq (cs := cs) (χ := χ) (a := fun t : ℕ => Real.cos ((t : ℝ) * (Real.pi / χ.order) - r)) hω he
    (fun t => trig_rec Real.cos (Real.pi / χ.order) (fun x => by rw [Real.cos_add, Real.cos_sub]; ring) r t)
  have h2 := fn_seq (cs := cs) (χ := χ) (a := fun t : ℕ => Real.sin ((t : ℝ) * (Real.pi / χ.order) - r)) hω he
    (fun t => trig_rec Real.sin (Real.pi / χ.order) (fun x => by rw [Real.sin_add, Real.sin_sub]; ring) r t)
  refine ⟨fn M fun j => v j * Real.cos (((2 - bit χ j : ℕ) : ℝ) * (Real.pi / χ.order) - r), fn M fun j => v j * Real.sin (((2 - bit χ j : ℕ) : ℝ) * (Real.pi / χ.order) - r), fun q i hq => ⟨?_, ?_⟩⟩
  · have := h1 q i; rw [ite_eq_left hq] at this; exact this
  · have := h2 q i; rw [ite_eq_left hq] at this; exact this

/-! ### dominant nodes -/

include hω hM hv he in
/-- **dominant nodes** (Lemma 4): if `v_j ≤ v_i` for all nodes `j` whose simple root is in the orbit of `± α_i`, then the places of the carrier of `i` are near half a turn -/
theorem dom_times {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    (hdom : ∀ j, (∃ g : W, ϱ g (simpleRoot i) = simpleRoot j ∨ ϱ g (simpleRoot i) = -simpleRoot j) → v j ≤ v i) :
    ∀ x ∈ X, χ.order < 2 * (s + 2 - x.1) ∧ 2 * s < 2 * x.1 + χ.order := by
  classical
  have hT := C.times hω hM hi hs hs'
  have h2 := ord_two cs χ hω hM
  -- the latest place
  have hne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := C.eq
    rw [h0, Finset.sum_empty, Nat.add_sub_cancel, show s + 1 + 1 = s + 2 from rfl, ← two_rt cs χ hω hi] at h1
    have h3 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    have h4 := rt_same cs χ s i i
    rw [h3, F16.Glue.geometricForm_simpleRoot_self] at h4
    simp at h4
  obtain ⟨a, haX, hamax⟩ := Finset.exists_max_image X (fun x => x.1) hne
  have pa : bit χ a.2 = a.1 % 2 := C.plc a haX
  have ba := C.pos a haX
  suffices main : χ.order < 2 * (s + 2 - a.1) by
    have all : ∀ x ∈ X, χ.order < 2 * (s + 2 - x.1) := fun x hx => by have := hamax x hx; omega
    obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
    obtain ⟨m1, -, -, -, -⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
    intro x hx
    refine ⟨all x hx, ?_⟩
    have h3 := all _ (m1 x hx)
    have h4 : (mir χ st s x).1 = 2 * (s + 1) - χ.order - x.1 := rfl
    have h5 := hT x hx
    omega
  -- the coefficient of the latest place is a product of two roots
  have key : b a = -(2 * ⟪rt cs χ a, rt cs χ (s + 2, i)⟫) := by
    have E := C.eq
    rw [Nat.add_sub_cancel, show s + 1 + 1 = s + 2 from rfl] at E
    have E2 : ∑ x ∈ X, b x • ((2 : ℝ) • rt cs χ x) = (2 : ℝ) • rt cs χ (s, i) - (2 : ℝ) • rt cs χ (s + 2, i) := by
      have h3 : ∀ x ∈ X, b x • ((2 : ℝ) • rt cs χ x) = b x • lv cs χ ω x - ϱ (χ.prod true * χ.prod false) (b x • lv cs χ ω x) := fun x hx => by
        rw [show rt cs χ x = rt cs χ (x.1, x.2) from rfl, two_rt cs χ hω (C.plc x hx), lv_two, map_smul, smul_sub]
      rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← map_sum, ← E, two_rt cs χ hω hi, two_rt cs χ hω (q := s + 2) (j := i) (by omega), map_sub, ← lv_two, ← lv_two]
    have E3 := congrArg (fun w => ⟪w, lv cs χ ω a⟫) E2
    simp only [map_sum, map_sub, map_smul, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at E3
    rw [Finset.sum_eq_single a] at E3
    · have h4 : ⟪rt cs χ a, lv cs χ ω a⟫ = 1 := by
        have := pr_same cs χ hω a.1 a.2 a.2
        rwa [ite_eq_left rfl] at this
      have h5 := congrArg (fun w => ⟪rt cs χ (s + 2, i), w⟫) (two_rt cs χ hω (q := a.1) (j := a.2) pa)
      simp only [map_sub, map_smul, smul_eq_mul] at h5
      have h6 : ⟪rt cs χ (s + 2, i), lv cs χ ω (a.1 + 2, a.2)⟫ = ⟪rt cs χ (s, i), lv cs χ ω (a.1, a.2)⟫ := by
        rw [rt_two, lv_two, F16.Glue.geometricForm_geometricRepresentation]
      rw [h6] at h5
      rw [h4] at E3
      have h7 := F16.Glue.geometricForm_comm (M := M) (rt cs χ (s + 2, i)) (rt cs χ a)
      have h8 : ⟪rt cs χ (s + 2, i), rt cs χ (a.1, a.2)⟫ = ⟪rt cs χ (s + 2, i), rt cs χ a⟫ := rfl
      have h9 : ⟪rt cs χ (s, i), lv cs χ ω (a.1, a.2)⟫ = ⟪rt cs χ (s, i), lv cs χ ω a⟫ := rfl
      have h10 : ⟪rt cs χ (s + 2, i), lv cs χ ω (a.1, a.2)⟫ = ⟪rt cs χ (s + 2, i), lv cs χ ω a⟫ := rfl
      rw [h8, h9, h10] at h5
      linarith
    · intro x hx hxa
      rw [C.cmp x hx a haX hxa (hamax x hx)]; ring
    · intro h; exact absurd haX h
  -- the reflected root
  obtain ⟨g, hg⟩ : ∃ g, g = xw cs χ a.1 * cs.simple a.2 * (xw cs χ a.1)⁻¹ * xw cs χ (s + 2) := ⟨_, rfl⟩
  have hd : ϱ g (simpleRoot i) = rt cs χ (s + 2, i) + b a • rt cs χ a := by
    rw [hg, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_conj_apply]
    show rt cs χ (s + 2, i) - (2 * ⟪rt cs χ a, rt cs χ (s + 2, i)⟫) • rt cs χ a = _
    rw [key, neg_smul, sub_eq_add_neg]
  obtain ⟨t, -, j, hj, hdj⟩ := root_level (cs := cs) (χ := χ) hM hω g i
  have hvj : v j ≤ v i := by
    refine hdom j ⟨(xw cs χ t)⁻¹ * g, ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply]
    rcases hdj with h | h
    · left; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
    · right; rw [h, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
  -- the projection to the Perron plane
  have hh' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hπ := Real.pi_pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  have hψh : (χ.order : ℝ) * ψ = Real.pi := by rw [hψ]; field_simp
  have ψ0 : 0 < ψ := by rw [hψ]; positivity
  have S0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by nlinarith)
  obtain ⟨P, Q, hPQ⟩ := per_fun hω he 0
  rw [← hψ] at hPQ
  have rP : ∀ (q : ℕ) (l : B), bit χ l = q % 2 → P (rt cs χ (q, l)) = v l * Real.sin ψ * Real.sin (((q : ℝ) + 1) * ψ) ∧ Q (rt cs χ (q, l)) = -(v l * Real.sin ψ * Real.cos (((q : ℝ) + 1) * ψ)) := by
    intro q l hl
    have h3 := two_rt cs χ hω hl
    have h4 := congrArg P h3
    have h5 := congrArg Q h3
    have h6 := hPQ q l hl
    have h7 := hPQ (q + 2) l (by omega)
    rw [map_smul, map_sub, h6.1, h7.1, smul_eq_mul] at h4
    rw [map_smul, map_sub, h6.2, h7.2, smul_eq_mul] at h5
    push_cast at h4 h5
    rw [sub_zero, sub_zero, show (q : ℝ) * ψ = ((q : ℝ) + 1) * ψ - ψ by ring, show ((q : ℝ) + 2) * ψ = ((q : ℝ) + 1) * ψ + ψ by ring] at h4 h5
    rw [Real.cos_sub, Real.cos_add] at h4
    rw [Real.sin_sub, Real.sin_add] at h5
    constructor <;> linarith
  have n1 := rP (s + 2) i (by omega)
  have n2 := rP a.1 a.2 pa
  have n3 := rP t j hj
  have eP := congrArg P hd
  have eQ := congrArg Q hd
  rw [map_add, map_smul, smul_eq_mul, n1.1, show rt cs χ a = rt cs χ (a.1, a.2) from rfl, n2.1] at eP
  rw [map_add, map_smul, smul_eq_mul, n1.2, show rt cs χ a = rt cs χ (a.1, a.2) from rfl, n2.2] at eQ
  have norm : P (ϱ g (simpleRoot i)) ^ 2 + Q (ϱ g (simpleRoot i)) ^ 2 = (v j * Real.sin ψ) ^ 2 := by
    have p := Real.sin_sq_add_cos_sq (((t : ℝ) + 1) * ψ)
    have h3 : (P (rt cs χ (t, j))) ^ 2 + (Q (rt cs χ (t, j))) ^ 2 = (v j * Real.sin ψ) ^ 2 := by
      rw [n3.1, n3.2]; linear_combination (v j * Real.sin ψ) ^ 2 * p
    rcases hdj with h | h
    · rw [h]; exact h3
    · rw [h, map_neg, map_neg, neg_sq, neg_sq]; exact h3
  rw [eP, eQ] at norm
  by_contra hlt
  have hta := hT a haX
  have hcos : 0 ≤ Real.cos ((((s + 2 : ℕ) : ℝ) + 1) * ψ - ((a.1 : ℝ) + 1) * ψ) := by
    have h3 : 2 * (((s + 2 - a.1 : ℕ) : ℝ)) ≤ χ.order := by exact_mod_cast (not_lt.1 hlt)
    rw [Nat.cast_sub (by omega)] at h3
    have h4 : (((s + 2 : ℕ) : ℝ) + 1) * ψ - ((a.1 : ℝ) + 1) * ψ = (((s + 2 : ℕ) : ℝ) - a.1) * ψ := by ring
    have h5 : (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) - a.1 := by
      have : (a.1 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : a.1 ≤ s + 2)
      linarith
    rw [h4]
    refine Real.cos_nonneg_of_mem_Icc ⟨by have := mul_nonneg h5 ψ0.le; linarith, ?_⟩
    have := mul_le_mul_of_nonneg_right h3 ψ0.le
    rw [hψh] at this; linarith
  rw [Real.cos_sub] at hcos
  have p1 := Real.sin_sq_add_cos_sq ((((s + 2 : ℕ) : ℝ) + 1) * ψ)
  have p2 := Real.sin_sq_add_cos_sq (((a.1 : ℝ) + 1) * ψ)
  have expand : (v j * Real.sin ψ) ^ 2 = (v i * Real.sin ψ) ^ 2 + 2 * b a * (v i * v a.2 * Real.sin ψ ^ 2) *
      (Real.cos ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.cos (((a.1 : ℝ) + 1) * ψ) + Real.sin ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.sin (((a.1 : ℝ) + 1) * ψ)) + (b a * v a.2 * Real.sin ψ) ^ 2 := by
    rw [← norm]; linear_combination (v i * Real.sin ψ) ^ 2 * p1 + (b a * v a.2 * Real.sin ψ) ^ 2 * p2
  have q1 : 0 < (b a * v a.2 * Real.sin ψ) ^ 2 := by have := hv a.2; positivity
  have q2 : 0 ≤ 2 * b a * (v i * v a.2 * Real.sin ψ ^ 2) * (Real.cos ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.cos (((a.1 : ℝ) + 1) * ψ) + Real.sin ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.sin (((a.1 : ℝ) + 1) * ψ)) := by
    have := hv a.2; have := hv i; exact mul_nonneg (by positivity) hcos
  have q3 : (v j * Real.sin ψ) ^ 2 ≤ (v i * Real.sin ψ) ^ 2 :=
    pow_le_pow_left₀ (mul_pos (hv j) S0).le (mul_le_mul_of_nonneg_right hvj S0.le) 2
  linarith

end Row

/-! ## Part 4. The rows of an arm -/

/-! ## The rows of a simple arm -/

section Arms
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- **a simple arm**: the nodes `e 1, …, e m`, each one joined by a simple edge to the next one (`e (m + 1)` is the last next one) and to the one before, and to no other node -/
def Arm (M : CoxeterMatrix B) (e : ℕ → B) (m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → ∀ j, Gm M (e k) j = (if j = e (k + 1) then 1 else 0) + (if 2 ≤ k ∧ j = e (k - 1) then 1 else 0)

theorem adj_of_Gm {i j : B} (h : Gm M i j ≠ 0) : i ≠ j ∧ M i j ≠ 2 := by
  constructor
  · intro e; apply h; unfold Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_left e, mul_zero]
  · intro e; apply h; unfold Gm; rw [F9.Plane.cosMatrix_apply, e]
    by_cases h' : i = j
    · rw [ite_eq_left h', mul_zero]
    · rw [ite_eq_right h', Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]

variable {e : ℕ → B} {m : ℕ}

theorem Arm.next (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : Gm M (e k) (e (k + 1)) ≠ 0 := by
  rw [A k h1 hk, ite_eq_left rfl]
  split_ifs <;> norm_num

theorem Arm.bits (A : Arm M e m) (χ : Bicolouring cs) : ∀ k, 1 ≤ k → k ≤ m + 1 → bit χ (e k) = (bit χ (e 1) + k + 1) % 2 := by
  intro k h1
  induction k, h1 using Nat.le_induction with
  | base => intro _; have := bit_le χ (e 1); omega
  | succ k h1 ih =>
    intro hk
    have h2 := adj_of_Gm (A.next h1 (by omega))
    have h3 := bit_adj χ h2.1 h2.2
    have h4 := ih (by omega)
    omega

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- the vectors of an arm, `0` at the place `0` -/
noncomputable def Lk (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (e : ℕ → B) (k q : ℕ) : B →₀ ℝ := if k = 0 then 0 else lv cs χ ω (q, e k)

theorem Lk_pos {k : ℕ} (hk : 1 ≤ k) (q : ℕ) : Lk χ ω e k q = lv cs χ ω (q, e k) := by unfold Lk; rw [ite_eq_right (by omega)]

include hω in
theorem Arm.wave (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) {s : ℕ} (hi : bit χ (e k) = s % 2) :
    Lk χ ω e k s + Lk χ ω e k (s + 2) = Lk χ ω e (k + 1) (s + 1) + Lk χ ω e (k - 1) (s + 1) := by
  rw [Lk_pos h1, Lk_pos h1, Lk_pos (by omega), FANRAD.wave hω hi]
  have h2 : ∀ j, Gm M (e k) j • lv cs χ ω (s + 1, j) = (if j = e (k + 1) then lv cs χ ω (s + 1, j) else 0) + (if j = e (k - 1) then (if 2 ≤ k then lv cs χ ω (s + 1, j) else 0) else 0) := fun j => by
    rw [A k h1 hk, add_smul, ite_smul, ite_smul, one_smul, zero_smul]
    congr 1
    by_cases a : 2 ≤ k <;> by_cases b : j = e (k - 1) <;> simp [a, b]
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  congr 1
  unfold Lk
  by_cases a : 2 ≤ k
  · rw [ite_eq_left a, ite_eq_right (by omega)]
  · rw [ite_eq_right a, ite_eq_left (by omega)]

include hω in
theorem Arm.I (A : Arm M e m) : ∀ k, k ≤ m → ∀ q, bit χ (e 1) = q % 2 → Lk χ ω e (k + 1) (q + k) - Lk χ ω e k (q + k + 1) = lv cs χ ω (q, e 1) := by
  intro k
  induction k with
  | zero => intro _ q _; simp [Lk]
  | succ k ih =>
    intro hk q hq
    have hb := A.bits χ (k + 1) (by omega) (by omega)
    have w := A.wave (χ := χ) hω (k := k + 1) (by omega) hk (s := q + k) (by omega)
    rw [Nat.add_sub_cancel] at w
    rw [← ih (by omega) q hq, sub_eq_sub_iff_add_eq_add]
    exact w.symm

include hω in
theorem Arm.II (A : Arm M e m) : ∀ k, k ≤ m → ∀ q, bit χ (e 1) = (q + 1 + k) % 2 → Lk χ ω e (k + 1) (q + 1) - Lk χ ω e k q = lv cs χ ω (q + 1 + k, e 1) := by
  intro k
  induction k with
  | zero => intro _ q _; simp [Lk]
  | succ k ih =>
    intro hk q hq
    have hb := A.bits χ (k + 1) (by omega) (by omega)
    have w := A.wave (χ := χ) hω (k := k + 1) (by omega) hk (s := q) (by omega)
    rw [Nat.add_sub_cancel] at w
    rw [show q + 1 + (k + 1) = q + 1 + 1 + k by omega, ← ih (by omega) (q + 1) (by omega), sub_eq_sub_iff_add_eq_add, add_comm (Lk χ ω e (k + 1) (q + 1 + 1))]
    exact w.symm

theorem two_sum {V α : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq α] (x y : α) (f : α → V) :
    ∑ z ∈ ({x, y} : Finset α), ((if z = x then (1 : ℝ) else 0) + (if z = y then 1 else 0)) • f z = f x + f y := by
  simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hs1 hs2 in
/-- the carrier of an arm node -/
theorem Arm.carrier (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) (hkh : 2 * k ≤ χ.order) {s : ℕ} (hi : bit χ (e k) = s % 2) (hs' : χ.order ≤ s + 1) :
    CarrierAt cs χ ω (s + 1) (e k) {(s + 1 - k, e 1), (s + 1 + k - χ.order, st (e 1))}
      (fun z => (if z = (s + 1 - k, e 1) then 1 else 0) + (if z = (s + 1 + k - χ.order, st (e 1)) then 1 else 0)) := by
  have hb := A.bits χ k h1 (by omega)
  have hb' := A.bits χ (k + 1) (by omega) (by omega)
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have hle' := bit_le χ (st (e 1))
  have I1 := A.I (χ := χ) hω k hk (s + 1 - k) (by omega)
  rw [show s + 1 - k + k = s + 1 by omega] at I1
  have I2 := A.II (χ := χ) hω k hk s (by omega)
  have I3 := A.II (χ := χ) hω k hk (s + 2) (by omega)
  have ne : e (k + 1) ≠ e k := (adj_of_Gm (A.next h1 hk)).1.symm
  rw [Lk_pos (by omega), Lk_pos h1] at I1 I2 I3
  have hx' : lv cs χ ω (s + 1 + k, e 1) = -lv cs χ ω (s + 1 + k - χ.order, st (e 1)) := by
    have := hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rwa [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
  have hr' : rt cs χ (s + 1 + k, e 1) = -rt cs χ (s + 1 + k - χ.order, st (e 1)) := by
    have := rt_star cs χ hω hs1 hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rwa [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
  have r1 : rt cs χ (s + 1 + k, e 1) = rt cs χ (s + 1, e (k + 1)) - rt cs χ (s, e k) := by
    have a1 := two_rt cs χ hω (q := s + 1 + k) (j := e 1) (by omega)
    have a2 := two_rt cs χ hω (q := s + 1) (j := e (k + 1)) (by omega)
    have a3 := two_rt cs χ hω (q := s) (j := e k) hi
    rw [show s + 1 + k + 2 = s + 2 + 1 + k by omega, ← I2, ← I3] at a1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    show (2 : ℝ) • rt cs χ (s + 1 + k, e 1) = (2 : ℝ) • (rt cs χ (s + 1, e (k + 1)) - rt cs χ (s, e k))
    rw [smul_sub, a1, a2, a3, show s + 1 + 2 = s + 2 + 1 by omega]
    abel
  have z0 : ⟪rt cs χ (s + 1 + k - χ.order, st (e 1)), lv cs χ ω (s + 1 - k, e 1)⟫ = 0 := by
    have b1 : ⟪rt cs χ (s + 1, e (k + 1)), lv cs χ ω (s + 1, e (k + 1))⟫ = 1 := by rw [pr_same cs χ hω, ite_eq_left rfl]
    have b2 : ⟪rt cs χ (s + 1, e (k + 1)), lv cs χ ω (s + 1 + 1, e k)⟫ = 0 := by
      rw [lv_skip hω (q := s + 1) (i := e k) (by omega), pr_same cs χ hω, ite_eq_right ne]
    have b3 : ⟪rt cs χ (s, e k), lv cs χ ω (s + 1, e (k + 1))⟫ = 0 := by
      rw [lv_skip hω (q := s) (i := e (k + 1)) (by omega), pr_same cs χ hω, ite_eq_right ne.symm]
    have b4 : ⟪rt cs χ (s, e k), lv cs χ ω (s + 1 + 1, e k)⟫ = -1 := by
      rw [show s + 1 + 1 = s + 2 from rfl, antisym cs χ hω hi (q := s + 2) (j := e k) (by omega), pr_same cs χ hω, ite_eq_left rfl]
    have b5 : ⟪rt cs χ (s + 1 + k, e 1), lv cs χ ω (s + 1 - k, e 1)⟫ = 0 := by
      rw [r1, ← I1]
      simp only [map_sub, LinearMap.sub_apply]
      rw [b1, b2, b3, b4]; norm_num
    rw [hr', map_neg, LinearMap.neg_apply, neg_eq_zero] at b5
    exact b5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨by show s + 1 ≤ s + 1 - k + χ.order; omega, by show s + 1 - k ≤ s + 1 + 1; omega⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨by show s + 1 ≤ s + 1 + k - χ.order + χ.order; omega, by show s + 1 + k - χ.order ≤ s + 1 + 1; omega⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show bit χ (e 1) = (s + 1 - k) % 2; omega
    · rw [Finset.mem_singleton.1 hx]; show bit χ (st (e 1)) = (s + 1 + k - χ.order) % 2; omega
  · intro x hx y hy hxy hle2
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [Finset.mem_singleton.1 hy] at hxy hle2 ⊢
      have h5 : s + 1 - k ≤ s + 1 + k - χ.order := hle2
      have h6 : s + 1 + k - χ.order = s + 1 - k := by omega
      rw [h6, pr_same cs χ hω, ite_eq_right]
      intro h7; exact hxy (by rw [h6, ← h7])
    · rw [Finset.mem_singleton.1 hx]; exact z0
    · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
  · intro x hx
    show (0 : ℝ) < _
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [ite_eq_left rfl]; split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hx, ite_eq_left (rfl : (s + 1 + k - χ.order, st (e 1)) = _)]; split_ifs <;> norm_num
  · rw [two_sum, Nat.add_sub_cancel]
    have h8 : lv cs χ ω (s + 1 + k - χ.order, st (e 1)) = -lv cs χ ω (s + 1 + k, e 1) := by rw [hx', neg_neg]
    rw [h8, ← I1, ← I2]
    abel

include hω hs1 hs2 in
theorem Gm_star (i j : B) : Gm M (st i) (st j) = Gm M i j := by
  obtain ⟨s, hs⟩ : ∃ s, bit χ i = (s + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
  have hst := hs1 i
  have hle := bit_le χ (st i)
  have w1 := FANRAD.wave hω hs
  have w2 := FANRAD.wave hω (χ := χ) (s := s) (i := st i) (by omega)
  have e1 : ∑ l, Gm M i l • lv cs χ ω (s + χ.order + 1, l) = -∑ l, Gm M i l • lv cs χ ω (s + 1, st l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : Gm M i l = 0
    · rw [h, zero_smul, zero_smul, neg_zero]
    · have h2 := adj_of_Gm h
      have h3 := bit_adj χ h2.1 h2.2
      rw [show s + χ.order + 1 = s + 1 + χ.order by omega, hs2 l (s + 1) (by omega), smul_neg]
  rw [e1, hs2 i s hs, show s + χ.order + 2 = s + 2 + χ.order by omega, hs2 i (s + 2) (by omega), ← neg_add, neg_inj, w2] at w1
  have w3 := congrArg (fun p => ⟪rt cs χ (s + 1, st j), p⟫) w1
  simp only [map_sum, map_smul, smul_eq_mul, pr_same cs χ hω] at w3
  have inj : ∀ l, (st j = st l) ↔ j = l := fun l => ⟨fun h => st_inj cs χ hω hs1 hs2 h, fun h => by rw [h]⟩
  simp only [inj] at w3
  simpa using w3

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include hω hs1 hs2 he in
theorem v_star (hh : 1 ≤ χ.order) (j : B) : v (st j) = v j := by
  obtain ⟨q, hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 := ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
  obtain ⟨P, Q, hP⟩ := per_fun (cs := cs) (χ := χ) hω he ((q : ℝ) * (Real.pi / χ.order))
  have h1 := congrArg P (hs2 j q hq)
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  rw [(hP (q + χ.order) j hq).1, map_neg] at h1
  have h2 : (((q + χ.order : ℕ) : ℝ)) * (Real.pi / χ.order) - q * (Real.pi / χ.order) = Real.pi := by push_cast; field_simp; ring
  rw [h2, Real.cos_pi] at h1
  have h3 : P (lv cs χ ω (q, st j)) = v (st j) := by
    have h4 := hs1 j
    have h5 := bit_le χ (st j)
    rw [(hP q (st j) (by omega)).1, sub_self, Real.cos_zero, mul_one]
  linarith

end Arms
section Diagram
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- the facts on the diagram that the proof uses: `Γ v = κ v`, `v > 0`, `0 < κ < 2`, at least three nodes, connected -/
structure Dg (M : CoxeterMatrix B) (v : B → ℝ) (κ : ℝ) : Prop where
  symm : ∀ i j, Gm M i j = Gm M j i
  nn : ∀ i j, 0 ≤ Gm M i j
  val0 : ∀ i j, (Gm M i j = 0 ∧ (i = j ∨ M i j = 2)) ∨ (Gm M i j = 1 ∧ M i j = 3) ∨ (Gm M i j ^ 2 = 2 ∧ M i j = 4) ∨ (Gm M i j ^ 2 = Gm M i j + 1 ∧ M i j = 5) ∨ 3 ≤ Gm M i j ^ 2
  pos : ∀ i, 0 < v i
  eig : ∀ i, ∑ j, Gm M i j * v j = κ * v i
  k0 : 0 < κ
  k2 : κ < 2
  conn : ∀ S : Set B, S.Nonempty → (∀ i ∈ S, ∀ j, Gm M i j ≠ 0 → j ∈ S) → ∀ j, j ∈ S
  card : 3 ≤ Fintype.card B

/-- the sum of the squares of a row of `Γ` -/
noncomputable def Dq (M : CoxeterMatrix B) (i : B) : ℝ := ∑ j, Gm M i j ^ 2

/-- the big nodes: `∑_j Γ_ij² ≥ 3` -/
def Big (M : CoxeterMatrix B) (i : B) : Prop := 3 ≤ Dq M i

variable {v : B → ℝ} {κ : ℝ} (G : Dg M v κ)

include G in
theorem Dg.one_le {i j : B} (h : Gm M i j ≠ 0) : 1 ≤ Gm M i j := by
  have h0 := G.nn i j
  rcases G.val0 i j with h1 | h1 | h1 | h1 | h1
  · exact absurd h1.1 h
  · exact h1.1.ge
  · nlinarith [h1.1]
  · nlinarith [h1.1]
  · nlinarith

include G in
theorem Dg.cases {i j : B} (h : Gm M i j ≠ 0) : Gm M i j = 1 ∨ 2 ≤ Gm M i j ^ 2 := by
  have h2 := G.one_le h
  rcases G.val0 i j with h1 | h1 | h1 | h1 | h1
  · exact absurd h1.1 h
  · exact Or.inl h1.1
  · exact Or.inr h1.1.ge
  · right; rw [h1.1]; linarith
  · right; linarith

theorem D1 (i a : B) : Gm M i a ^ 2 ≤ Dq M i := Finset.single_le_sum (f := fun j => Gm M i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)

theorem D2 (i : B) {a b : B} (h : a ≠ b) : Gm M i a ^ 2 + Gm M i b ^ 2 ≤ Dq M i := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset B)) (fun j _ _ => sq_nonneg (Gm M i j))
  rwa [Finset.sum_pair h] at this

theorem D3 (i : B) {a b c : B} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) : Gm M i a ^ 2 + Gm M i b ^ 2 + Gm M i c ^ 2 ≤ Dq M i := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b, c} : Finset B)) (fun j _ _ => sq_nonneg (Gm M i j))
  rw [Finset.sum_insert (by simp [h, h']), Finset.sum_pair h''] at this
  unfold Dq
  linarith

include G in
theorem Dg.cap (T : Finset B) (i : B) : κ * ∑ j ∈ T, Gm M i j * v j + (∑ j ∈ Finset.univ \ T, Gm M i j ^ 2) * v i ≤ κ ^ 2 * v i := by
  have h1 : κ ^ 2 * v i = κ * (∑ j ∈ Finset.univ \ T, Gm M i j * v j) + κ * ∑ j ∈ T, Gm M i j * v j := by
    rw [← mul_add, Finset.sum_sdiff (Finset.subset_univ T), G.eig]; ring
  have h2 : (∑ j ∈ Finset.univ \ T, Gm M i j ^ 2) * v i ≤ κ * ∑ j ∈ Finset.univ \ T, Gm M i j * v j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : Gm M j i * v i ≤ κ * v j := by
      rw [← G.eig j]; exact Finset.single_le_sum (f := fun l => Gm M j l * v l) (fun l _ => mul_nonneg (G.nn j l) (G.pos l).le) (Finset.mem_univ i)
    rw [G.symm j i] at h3
    have := mul_le_mul_of_nonneg_left h3 (G.nn i j)
    linarith
  linarith

include G in
theorem Dg.cap1 (i a : B) : κ * (Gm M i a * v a) + (Dq M i - Gm M i a ^ 2) * v i ≤ κ ^ 2 * v i := by
  have h := G.cap {a} i
  have h1 := Finset.sum_sdiff (f := fun j => Gm M i j ^ 2) (Finset.subset_univ ({a} : Finset B))
  rw [Finset.sum_singleton] at h h1
  have h2 : Dq M i - Gm M i a ^ 2 = ∑ j ∈ Finset.univ \ {a}, Gm M i j ^ 2 := by unfold Dq; linarith
  rw [h2]; exact h

include G in
theorem Dg.D_le (i : B) : Dq M i ≤ κ ^ 2 := by
  have h := G.cap ∅ i
  rw [Finset.sum_empty, mul_zero, zero_add, Finset.sdiff_empty] at h
  exact le_of_mul_le_mul_right h (G.pos i)

include G in
theorem Dg.D_lt (i : B) : Dq M i < 4 := (G.D_le i).trans_lt (by have := G.k0; have := G.k2; nlinarith)

include G in
/-- an edge has a further node at one of its ends -/
theorem Dg.third (i j : B) : ∃ k, k ≠ i ∧ k ≠ j ∧ (Gm M i k ≠ 0 ∨ Gm M j k ≠ 0) := by
  by_contra h
  push Not at h
  have h1 := G.conn {i, j} ⟨i, by simp⟩ (by
    intro a ha b hb
    by_contra hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb' ha
    obtain ⟨h2, h3⟩ := h b hb'.1 hb'.2
    rcases ha with rfl | rfl
    · exact hb h2
    · exact hb h3)
  have h2 : Fintype.card B ≤ ({i, j} : Finset B).card := by
    rw [← Finset.card_univ]; exact Finset.card_le_card fun x _ => by have := h1 x; simpa using this
  have h3 : ({i, j} : Finset B).card ≤ 2 := Finset.card_le_two
  have := G.card
  omega

include G in
theorem Dg.sq_lt (i j : B) : Gm M i j ^ 2 + 1 ≤ κ ^ 2 := by
  obtain ⟨k, h1, h2, h3⟩ := G.third i j
  rcases h3 with h3 | h3
  · have := G.one_le h3; have := D2 (M := M) i (Ne.symm h2); have := G.D_le i; nlinarith
  · have := G.one_le h3; have := D2 (M := M) j (Ne.symm h1); have := G.D_le j; rw [G.symm i j]; nlinarith

include G in
/-- no label is `≥ 6` -/
theorem Dg.val (i j : B) : (Gm M i j = 0 ∧ (i = j ∨ M i j = 2)) ∨ (Gm M i j = 1 ∧ M i j = 3) ∨ (Gm M i j ^ 2 = 2 ∧ M i j = 4) ∨ (Gm M i j ^ 2 = Gm M i j + 1 ∧ M i j = 5) := by
  have h1 := G.sq_lt i j
  have k0 := G.k0; have k2 := G.k2
  rcases G.val0 i j with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · nlinarith

include G in
theorem Dg.k1 : 1 < κ := by
  obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  have h1 := G.sq_lt i i
  obtain ⟨k, h2, -, h3⟩ := G.third i i
  have h4 := G.one_le (i := i) (j := k) (by tauto)
  have h5 := G.sq_lt i k
  have := G.k0
  nlinarith

include G in
/-- the simple neighbours of a big node, and its neighbours along a label `5`, have smaller entries -/
theorem Dg.big_lt {b a : B} (hb : Big M b) (h : Gm M b a = 1 ∨ Gm M b a ^ 2 = Gm M b a + 1) : v a < v b := by
  have h1 := G.cap1 b a
  have pa := G.pos a; have pb := G.pos b
  have k0 := G.k0; have k2 := G.k2; have k1 := G.k1
  unfold Big at hb
  rcases h with h | h
  · rw [h] at h1
    have h2 : κ * v a ≤ (κ ^ 2 - 2) * v b := by nlinarith
    have h3 : (κ ^ 2 - 2) * v b < κ * v b := mul_lt_mul_of_pos_right (by nlinarith) pb
    exact lt_of_mul_lt_mul_left (h2.trans_lt h3) k0.le
  · have g0 := G.nn b a
    have g1 : 1.6 < Gm M b a := by nlinarith
    have g2 := G.sq_lt b a
    -- another neighbour
    have h4 : 1 ≤ Dq M b - Gm M b a ^ 2 := by
      by_contra hlt
      have h5 : ∀ c, c ≠ a → Gm M b c = 0 := fun c hc => by
        by_contra h6
        have h7 := G.one_le h6
        have h8 := D2 (M := M) b hc
        nlinarith
      have h9 : Dq M b = Gm M b a ^ 2 := Finset.sum_eq_single a (fun c _ hc => by rw [h5 c hc]; norm_num) (fun h => absurd (Finset.mem_univ a) h)
      nlinarith
    have h2 : κ * Gm M b a * v a ≤ (κ ^ 2 - 1) * v b := by nlinarith
    have h3 : (κ ^ 2 - 1) * v b < κ * Gm M b a * v b := mul_lt_mul_of_pos_right (by nlinarith) pb
    exact lt_of_mul_lt_mul_left (h2.trans_lt h3) (mul_nonneg k0.le g0)

include G in
/-- the entries decrease away from a node with a greater neighbour -/
theorem Dg.step {x p y : B} (h : v x < v p) (hp : Gm M x p ≠ 0) (hy : Gm M x y ≠ 0) (hyp : y ≠ p) : v y < v x := by
  have h1 := G.one_le hp
  have h2 := G.one_le hy
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, y} : Finset B)) (fun j _ _ => mul_nonneg (G.nn x j) (G.pos j).le)
  rw [Finset.sum_pair (Ne.symm hyp), G.eig] at h3
  have pp := G.pos p; have py := G.pos y; have px := G.pos x
  have k2 := G.k2
  nlinarith [mul_le_mul_of_nonneg_right h1 pp.le, mul_le_mul_of_nonneg_right h2 py.le]

include G in
theorem Dg.odd {x y : B} (hxy : x ≠ y) (h : Odd (M x y)) : Gm M x y = 1 ∨ Gm M x y ^ 2 = Gm M x y + 1 := by
  rcases G.val x y with h1 | h1 | h1 | h1
  · rcases h1.2 with h2 | h2
    · exact absurd h2 hxy
    · rw [h2] at h; exact absurd h (by decide)
  · exact Or.inl h1.1
  · rw [h1.2] at h; exact absurd h (by decide)
  · exact Or.inr h1.1

/-- the nodes that go down from `b` -/
inductive Desc (M : CoxeterMatrix B) (v : B → ℝ) (b : B) : B → Prop
  | base : Desc M v b b
  | down {p x : B} (hp : Desc M v b p) (hx : Gm M x p ≠ 0) (h : v x < v p) : Desc M v b x

include G in
theorem Desc.lt {b x : B} (h : Desc M v b x) : x = b ∨ v x < v b := by
  induction h with
  | base => exact Or.inl rfl
  | down _ _ h ih =>
    rcases ih with rfl | ih
    · exact Or.inr h
    · exact Or.inr (h.trans ih)

include G in
/-- **a big node is the strict maximum of its class of odd-joined nodes** -/
theorem Dg.big_max {b x : B} (hb : Big M b) (h : F13.OddJoined M b x) : x = b ∨ v x < v b := by
  suffices h' : Desc M v b x from h'.lt G
  unfold F13.OddJoined at h
  induction h with
  | refl => exact Desc.base
  | @tail x y _ hxy ih =>
    by_cases e : x = y
    · rw [← e]; exact ih
    have h1 := G.odd e hxy
    have h2 : Gm M x y ≠ 0 := by intro h3; rw [h3] at h1; norm_num at h1
    have h2' : Gm M y x ≠ 0 := by rwa [G.symm]
    cases ih with
    | base => exact Desc.down Desc.base h2' (G.big_lt hb h1)
    | @down p _ hp hx h =>
      by_cases e2 : y = p
      · rw [e2]; exact hp
      · exact Desc.down (Desc.down hp hx h) h2' (G.step h hx h2 e2)

include G in
theorem Dg.big_simple {b a : B} (hb : Big M b) (h : Gm M b a = 1) : ¬ Big M a := fun ha =>
  absurd (G.big_lt hb (Or.inl h)) (not_lt.2 (G.big_lt ha (Or.inl (by rw [G.symm]; exact h))).le)

/-- a simple node: all its edges are simple -/
def Simp (M : CoxeterMatrix B) (i : B) : Prop := ∀ j, Gm M i j = 0 ∨ Gm M i j = 1

include G in
/-- a node that is not big and has a simple edge has only simple edges -/
theorem Dg.simp_of {i a : B} (hi : ¬ Big M i) (h : Gm M i a = 1) : Simp M i := fun j => by
  by_contra h1
  push Not at h1
  rcases G.cases h1.1 with h2 | h2
  · exact h1.2 h2
  · refine hi ?_
    have h3 : j ≠ a := by intro e; rw [e] at h1; exact h1.2 h
    have := D2 (M := M) i h3
    unfold Big; rw [h] at this; linarith

include G in
/-- a node that is not big and not simple is a leaf at a big node -/
theorem Dg.leaf {i : B} (hi : ¬ Big M i) (hs : ¬ Simp M i) : ∃ p, 2 ≤ Gm M i p ^ 2 ∧ (∀ j, j ≠ p → Gm M i j = 0) ∧ Big M p := by
  unfold Simp at hs
  push Not at hs
  obtain ⟨p, h1, h2⟩ := hs
  have h3 : 2 ≤ Gm M i p ^ 2 := (G.cases h1).resolve_left h2
  have h4 : ∀ j, j ≠ p → Gm M i j = 0 := fun j hj => by
    by_contra h5
    have h6 := G.one_le h5
    have h7 := D2 (M := M) i hj
    exact hi (by unfold Big; nlinarith)
  refine ⟨p, h3, h4, ?_⟩
  obtain ⟨k, k1, k2, k3⟩ := G.third i p
  have k4 := G.one_le (k3.resolve_left fun h => h (h4 k k2))
  have h7 := D2 (M := M) p k1
  unfold Big
  rw [G.symm p i] at h7; nlinarith

variable {e : ℕ → B} {m : ℕ}

include G in
theorem Arm.eig (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : (if 2 ≤ k then v (e (k - 1)) else 0) + v (e (k + 1)) = κ * v (e k) := by
  rw [← G.eig, Finset.sum_congr rfl fun j _ => by rw [A k h1 hk]]
  by_cases h : 2 ≤ k <;> simp [h, add_mul, Finset.sum_add_distrib, add_comm]

include G in
theorem Arm.one (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : Gm M (e k) (e (k + 1)) = 1 := by
  have h2 := A k h1 hk (e (k + 1))
  have h3 := G.D_lt (e k)
  have h4 := D1 (M := M) (e k) (e (k + 1))
  rw [ite_eq_left rfl] at h2
  split_ifs at h2 with h5
  · rw [h2] at h4; norm_num at h4; linarith
  · linarith

include G in
theorem Arm.ne2 (A : Arm M e m) {k : ℕ} (h1 : 2 ≤ k) (hk : k ≤ m) : e (k + 1) ≠ e (k - 1) := fun h => by
  have h2 := A k (by omega) hk (e (k + 1))
  rw [ite_eq_left rfl, ite_eq_left ⟨h1, h⟩, A.one G (by omega) hk] at h2
  norm_num at h2

include G in
theorem Arm.Dle (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : ¬ Big M (e k) := by
  have h2 : ∀ j, Gm M (e k) j ^ 2 = Gm M (e k) j := fun j => by
    have h4 := A k h1 hk j
    have h5 := G.D_lt (e k)
    have h6 := D1 (M := M) (e k) j
    split_ifs at h4
    · exfalso; rw [h4] at h6; norm_num at h6; linarith
    · rw [h4]; norm_num
    · rw [h4]; norm_num
    · rw [h4]; norm_num
  unfold Big Dq
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_congr rfl fun j _ => A k h1 hk j, Finset.sum_add_distrib]
  have h3 : ∑ j, (if 2 ≤ k ∧ j = e (k - 1) then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : 2 ≤ k <;> simp [h]
  have h4 : ∑ j, (if j = e (k + 1) then (1 : ℝ) else 0) = 1 := by simp
  rw [h4]; intro h5; linarith

include G in
/-- **arms from below**: a node that is not big and simple is the last node of an increasing arm -/
theorem Dg.arm {i : B} (hi : ¬ Big M i) (hs : Simp M i) : ∃ e m, 1 ≤ m ∧ Arm M e m ∧ e m = i ∧ ∀ k, 1 ≤ k → k < m → v (e k) < v (e (k + 1)) := by
  have wf : WellFounded fun a b : B => v a < v b := Finite.wellFounded_of_trans_of_irrefl _
  induction i using wf.induction with
  | _ i ih =>
    obtain ⟨p, hp0, -, hp⟩ := G.third i i
    have hp : Gm M i p = 1 := (hs p).resolve_left (by tauto)
    by_cases h : ∃ a, a ≠ p ∧ Gm M i a = 1
    · obtain ⟨a, hap, ha⟩ := h
      have only : ∀ j, j ≠ a → j ≠ p → Gm M i j = 0 := fun j h1 h2 => by
        refine (hs j).resolve_right fun h3 => hi ?_
        have := D3 (M := M) i h1 h2 hap
        unfold Big; rw [h3, ha, hp] at this; linarith
      have E : κ * v i = v a + v p := by
        rw [← G.eig, Finset.sum_eq_add a p hap (fun j _ hj => by rw [only j hj.1 hj.2, zero_mul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ha, hp]; ring
      -- the smaller one of the two neighbours
      have key : ∀ a p, a ≠ p → Gm M i a = 1 → Gm M i p = 1 → (∀ j, j ≠ a → j ≠ p → Gm M i j = 0) → v a < v i →
          ∃ e m, 1 ≤ m ∧ Arm M e m ∧ e m = i ∧ ∀ k, 1 ≤ k → k < m → v (e k) < v (e (k + 1)) := by
        intro a p hap ha hp only hlt
        have ha' : Gm M a i = 1 := by rw [G.symm]; exact ha
        have h1 : ¬ Big M a := fun h2 => absurd (G.big_lt h2 (Or.inl ha')) (not_lt.2 hlt.le)
        obtain ⟨e, m, hm, A, hem, mono⟩ := ih a hlt h1 (G.simp_of h1 ha')
        have h2 : i = e (m + 1) := by
          have h3 := A m hm le_rfl i
          rw [hem, ha'] at h3
          by_contra h4
          rw [ite_eq_right h4, zero_add] at h3
          split_ifs at h3 with h5
          · have h6 := mono (m - 1) (by omega) (by omega)
            rw [show m - 1 + 1 = m by omega, hem, ← h5.2] at h6
            exact absurd h6 (not_lt.2 hlt.le)
          · norm_num at h3
        refine ⟨Function.update e (m + 2) p, m + 1, by omega, ?_, ?_, ?_⟩
        · intro k h3 hk j
          rcases Nat.lt_or_ge m k with h4 | h4
          · obtain rfl : k = m + 1 := by omega
            rw [Function.update_of_ne (by omega), show m + 1 + 1 = m + 2 from rfl, Function.update_self, Nat.add_sub_cancel, Function.update_of_ne (by omega), ← h2, hem]
            by_cases h5 : j = p
            · rw [ite_eq_left h5, h5, hp, ite_eq_right (fun h => hap h.2.symm)]; norm_num
            · rw [ite_eq_right h5]
              by_cases h6 : j = a
              · rw [ite_eq_left ⟨by omega, h6⟩, h6, ha]; norm_num
              · rw [ite_eq_right (fun h => h6 h.2), only j h6 h5]; norm_num
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact A k h3 h4 j
        · rw [Function.update_of_ne (by omega), ← h2]
        · intro k h3 hk
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          rcases Nat.lt_or_ge k m with h4 | h4
          · exact mono k h3 h4
          · obtain rfl : k = m := by omega
            rw [hem, ← h2]; exact hlt
      have k2 := G.k2
      have pi := G.pos i
      rcases lt_or_ge (v a) (v i) with h1 | h1
      · exact key a p hap ha hp only h1
      · exact key p a hap.symm hp ha (fun j h2 h3 => only j h3 h2) (by nlinarith)
    · push Not at h
      refine ⟨fun k => if k = 1 then i else p, 1, le_rfl, ?_, ?_, fun k h1 h2 => by omega⟩
      · intro k h1 hk j
        obtain rfl : k = 1 := by omega
        show Gm M i j = (if j = p then 1 else 0) + (if 2 ≤ 1 ∧ j = p then 1 else 0)
        rw [ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ j = p)), add_zero]
        by_cases h5 : j = p
        · rw [ite_eq_left h5, h5, hp]
        · rw [ite_eq_right h5]; exact (hs j).resolve_right (h j h5)
      · rfl

/-- a full path: an arm whose last next node is a leaf -/
def Full (M : CoxeterMatrix B) (e : ℕ → B) (m : ℕ) : Prop := Arm M e m ∧ ∀ j, Gm M (e (m + 1)) j = if j = e m then 1 else 0

include G in
/-- the nodes of a full path are all nodes -/
theorem Full.all (F : Full M e m) (hm : 1 ≤ m) (j : B) : ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧ e k = j := by
  refine G.conn {j | ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧ e k = j} ⟨e 1, 1, le_rfl, by omega, rfl⟩ ?_ j
  rintro _ ⟨k, h1, hk, rfl⟩ j hj
  rcases Nat.lt_or_ge m k with h4 | h4
  · obtain rfl : k = m + 1 := by omega
    rw [F.2] at hj
    split_ifs at hj with h
    · exact ⟨m, hm, by omega, h.symm⟩
    · exact absurd rfl hj
  · rw [F.1 k h1 h4] at hj
    by_cases h5 : j = e (k + 1)
    · exact ⟨k + 1, by omega, by omega, h5.symm⟩
    · rw [ite_eq_right h5, zero_add] at hj
      split_ifs at hj with h
      · exact ⟨k - 1, by omega, by omega, h.2.symm⟩
      · exact absurd rfl hj

include G in
theorem Full.not_big (F : Full M e m) (hm : 1 ≤ m) (j : B) : ¬ Big M j := by
  obtain ⟨k, h1, hk, rfl⟩ := F.all G hm j
  rcases Nat.lt_or_ge m k with h4 | h4
  · obtain rfl : k = m + 1 := by omega
    unfold Big Dq
    rw [Finset.sum_congr rfl fun j _ => by rw [F.2 j]]
    simp
  · exact F.1.Dle G h1 h4

variable {h : ℕ} (hh : 2 ≤ h) (hk : κ = 2 * Real.cos (Real.pi / h))

include G hk in
/-- the entries on an arm: `v (e k) sin ψ = v (e 1) sin (k ψ)` -/
theorem Arm.sin (A : Arm M e m) : ∀ k, 1 ≤ k → k ≤ m + 1 → v (e k) * Real.sin (Real.pi / h) = v (e 1) * Real.sin ((k : ℝ) * (Real.pi / h)) := by
  intro k h1 h2
  have h3 := (arm_sin (y := fun k => if k = 0 then 0 else v (e k)) (ψ := Real.pi / h) (r := m) (by simp) (fun j h4 h5 => by
    have h6 := A.eig G h4 h5
    rw [← hk]
    by_cases h7 : 2 ≤ j
    · rw [ite_eq_left h7] at h6
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6
    · rw [ite_eq_right h7] at h6
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6) (k - 1) (by omega)).2
  rw [show k - 1 + 1 = k by omega, ite_eq_right (by omega), ite_eq_right (by omega), show ((k - 1 : ℕ) : ℝ) + 1 = k by push_cast [Nat.cast_sub h1]; ring] at h3
  exact h3

include G hh hk in
theorem Arm.lt (A : Arm M e m) : m + 1 < h := by
  by_contra hlt
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have h1 := A.sin G hk h (by omega) (by omega)
  rw [show (h : ℝ) * (Real.pi / h) = Real.pi by field_simp, Real.sin_pi, mul_zero] at h1
  have h2 : 0 < Real.sin (Real.pi / h) := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hπ := Real.pi_pos
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  exact absurd h1 (mul_pos (G.pos _) h2).ne'

include G hh hk in
/-- **arms from above**: each arm goes on to a big node or to the other end of a path -/
theorem Arm.up (n : ℕ) : ∀ (e : ℕ → B) (m : ℕ), 1 ≤ m → Arm M e m → h ≤ m + n → ∃ e' m', m ≤ m' ∧ Arm M e' m' ∧ (∀ k, k ≤ m + 1 → e' k = e k) ∧ (Big M (e' (m' + 1)) ∨ Full M e' m') := by
  induction n with
  | zero => intro e m _ A h1; have := A.lt G hh hk; omega
  | succ n ih =>
    intro e m hm A h1
    by_cases hp : Big M (e (m + 1))
    · exact ⟨e, m, le_rfl, A, fun _ _ => rfl, Or.inl hp⟩
    have h2 : Gm M (e (m + 1)) (e m) = 1 := by rw [G.symm]; exact A.one G hm le_rfl
    have hs := G.simp_of hp h2
    by_cases h : ∃ q, q ≠ e m ∧ Gm M (e (m + 1)) q = 1
    · obtain ⟨q, hq, hq1⟩ := h
      obtain ⟨e', m', h3, h4, h5, h6⟩ := ih (Function.update e (m + 2) q) (m + 1) (by omega) (by
        intro k h3 hk j
        rcases Nat.lt_or_ge m k with h4 | h4
        · obtain rfl : k = m + 1 := by omega
          rw [Function.update_of_ne (by omega), show m + 1 + 1 = m + 2 from rfl, Function.update_self, Nat.add_sub_cancel, Function.update_of_ne (by omega)]
          by_cases h5 : j = q
          · rw [ite_eq_left h5, h5, hq1, ite_eq_right (fun h => hq h.2)]; norm_num
          · rw [ite_eq_right h5]
            by_cases h6 : j = e m
            · rw [ite_eq_left ⟨by omega, h6⟩, h6, h2]; norm_num
            · rw [ite_eq_right (fun h => h6 h.2), add_zero]
              refine (hs j).resolve_right fun h7 => hp ?_
              have := D3 (M := M) (e (m + 1)) h5 h6 hq
              unfold Big; rw [h7, hq1, h2] at this; linarith
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact A k h3 h4 j) (by omega)
      exact ⟨e', m', by omega, h4, fun k hk => by rw [h5 k (by omega), Function.update_of_ne (by omega)], h6⟩
    · push Not at h
      refine ⟨e, m, le_rfl, A, fun _ _ => rfl, Or.inr ⟨A, fun j => ?_⟩⟩
      by_cases h6 : j = e m
      · rw [ite_eq_left h6, h6, h2]
      · rw [ite_eq_right h6]; exact (hs j).resolve_right (h j h6)

include G hh hk in
/-- **the arms at big nodes**: if there is a big node, then each node that is not big and simple is on an arm that ends at a big node -/
theorem Dg.arm_big {b : B} (hb : Big M b) {i : B} (hi : ¬ Big M i) (hs : Simp M i) : ∃ e m k, 1 ≤ k ∧ k ≤ m ∧ e k = i ∧ Arm M e m ∧ Big M (e (m + 1)) := by
  obtain ⟨e, m, hm, A, hem, -⟩ := G.arm hi hs
  obtain ⟨e', m', h1, h2, h3, h4⟩ := Arm.up G hh hk h e m hm A (by omega)
  refine ⟨e', m', m, hm, h1, by rw [h3 m (by omega), hem], h2, h4.resolve_right fun F => ?_⟩
  exact F.not_big G (by omega) b hb

include G hh hk in
/-- the length of an arm at a big node: `2 m + 4 ≤ h` -/
theorem Arm.len (A : Arm M e m) (hm : 1 ≤ m) (hb : Big M (e (m + 1))) : 2 * m + 4 ≤ h := by
  have h1 := G.cap1 (e (m + 1)) (e m)
  have h2 : Gm M (e (m + 1)) (e m) = 1 := by rw [G.symm]; exact A.one G hm le_rfl
  have pb := G.pos (e (m + 1)); have pa := G.pos (e m)
  have k0 := G.k0
  unfold Big at hb
  rw [h2] at h1
  have h3 : κ * v (e m) + 2 * v (e (m + 1)) ≤ κ ^ 2 * v (e (m + 1)) := by nlinarith
  have h4 : 0 < κ * v (e (m + 1)) - v (e m) := by
    by_contra h5
    have := mul_le_mul_of_nonneg_left (not_lt.1 h5) k0.le
    nlinarith
  have h5 := arm_len (y := fun k => if k = 0 then 0 else if k = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e k)) (h := h) (r := m + 1) hh (by simp) (fun j h6 h7 => by
    rw [← hk]
    rcases Nat.lt_or_ge m j with h8 | h8
    · obtain rfl : j = m + 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; ring
    · have h9 := A.eig G h6 h8
      by_cases h10 : 2 ≤ j
      · rw [ite_eq_left h10] at h9
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h9
      · rw [ite_eq_right h10] at h9
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h9)
    (fun j h6 h7 => by
      show 0 < (if j = 0 then 0 else if j = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e j))
      rw [ite_eq_right (by omega)]
      split_ifs
      · exact h4
      · exact G.pos _) (by omega) (by
    show (if m + 1 = 0 then 0 else if m + 1 = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e (m + 1))) ≤ Real.cos (Real.pi / h) * (if m + 1 + 1 = 0 then 0 else if m + 1 + 1 = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e (m + 1 + 1)))
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h6 : Real.cos (Real.pi / h) = κ / 2 := by rw [hk]; ring
    rw [h6]; nlinarith)
  omega

end Diagram

/-! ## The data of a Coxeter system -/

section Data
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem Gm_val (cs : CoxeterSystem M W) (i j : B) : (Gm M i j = 0 ∧ (i = j ∨ M i j = 2)) ∨ (Gm M i j = 1 ∧ M i j = 3) ∨ (Gm M i j ^ 2 = 2 ∧ M i j = 4) ∨ (Gm M i j ^ 2 = Gm M i j + 1 ∧ M i j = 5) ∨ 3 ≤ Gm M i j ^ 2 := by
  by_cases h : i = j
  · exact Or.inl ⟨by unfold Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_left h, mul_zero], Or.inl h⟩
  have e : Gm M i j = 2 * Real.cos (Real.pi / (M i j : ℝ)) := by unfold Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_right h]
  have h2 := F9.Plane.two_le_of_ne cs h
  rcases (by omega : M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 5 ∨ 6 ≤ M i j) with h3 | h3 | h3 | h3 | h3
  · left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]; exact ⟨rfl, Or.inr rfl⟩
  · right; left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num
  · right; right; left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_four]
    exact ⟨by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sq_sqrt zero_le_two], rfl⟩
  · right; right; right; left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_five]
    exact ⟨by have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); ring_nf; rw [this]; ring, rfl⟩
  · right; right; right; right
    have h6 : (6 : ℝ) ≤ M i j := by exact_mod_cast h3
    have hπ := Real.pi_pos
    have h7 : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (div_le_div_of_nonneg_left hπ.le (by norm_num) h6)
    rw [Real.cos_pi_div_six] at h7
    have h8 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h9 := Real.sqrt_nonneg 3
    rw [e]; nlinarith

/-- the diagram data of a finite irreducible Coxeter group of rank `≥ 3` -/
theorem mkDg (cs : CoxeterSystem M W) (hM : IsIrreducible M) (hc : 3 ≤ Fintype.card B) {h : ℕ} (hh : 2 ≤ h) {v : B → ℝ} (hv : ∀ i, 0 < v i)
    (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / h) * v i) : Dg M v (2 * Real.cos (Real.pi / h)) := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hπ := Real.pi_pos
  have eig : ∀ i, ∑ j, Gm M i j * v j = 2 * Real.cos (Real.pi / h) * v i := fun i => by
    rw [mul_assoc, ← he i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by unfold Gm; ring
  have adj : ∀ i j, (coxeterGraph M).Adj i j → 0 < Gm M i j := fun i j h => mul_pos two_pos (F9.Plane.cosMatrix_pos_of_adj cs h)
  obtain ⟨i₀, j₀, hne⟩ : ∃ i j : B, i ≠ j := Fintype.one_lt_card_iff.1 (by omega)
  obtain ⟨p⟩ := hM.2.preconnected i₀ j₀
  refine ⟨Gm_symm, Gm_nonneg cs, Gm_val cs, hv, eig, ?_, ?_, ?_, hc⟩
  · cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ h1 _ =>
      have h2 : Gm M i₀ w * v w ≤ 2 * Real.cos (Real.pi / h) * v i₀ := by
        rw [← eig]; exact Finset.single_le_sum (f := fun l => Gm M i₀ l * v l) (fun l _ => mul_nonneg (Gm_nonneg cs i₀ l) (hv l).le) (Finset.mem_univ w)
      exact (mul_pos_iff_of_pos_right (hv i₀)).1 ((mul_pos (adj _ _ h1) (hv w)).trans_le h2)
  · have h1 : 0 < Real.pi / h := by positivity
    have h2 : Real.pi / h ≤ Real.pi := div_le_self hπ.le (by linarith)
    have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
    rw [Real.cos_zero] at h3; linarith
  · intro S hS hcl j
    obtain ⟨i, hi⟩ := hS
    obtain ⟨p⟩ := hM.2.preconnected i j
    induction p with
    | nil => exact hi
    | cons h1 _ ih => exact ih (hcl _ hi _ (adj _ _ h1).ne')

/-- simple roots of one orbit up to sign belong to odd-joined nodes -/
theorem orbit_odd {i j : B} (h : ∃ g : W, ϱ g (simpleRoot i) = simpleRoot j ∨ ϱ g (simpleRoot i) = -simpleRoot j) : F13.OddJoined M i j := by
  obtain ⟨g, h⟩ := h
  refine F13.Eps.lemmaEpsRes cs (isConj_iff.2 ⟨g, ?_⟩)
  rcases h with h | h
  · have h1 := F16.Glue.conj_eq_of_root_eq cs (w := g) (w' := 1) (i := i) (j := j) (by rw [h, map_one]; rfl)
    rwa [one_mul, inv_one, mul_one] at h1
  · have h2 := F16.Glue.geometricRepresentation_mul_simple_simpleRoot cs 1 j
    rw [one_mul, map_one] at h2
    have h1 := F16.Glue.conj_eq_of_root_eq cs (w := g) (w' := cs.simple j) (i := i) (j := j) (by rw [h, h2]; rfl)
    rwa [mul_assoc (cs.simple j), mul_inv_cancel, mul_one] at h1

end Data

/-! ## Part 7. The case of a path -/

/-! ## The test vector -/

section Test2
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

variable {e : ℕ → B} {m : ℕ} {st : B → B}

theorem Arm.star (A : Arm M e m) (h1 : ∀ i j, Gm M (st i) (st j) = Gm M i j) (h2 : ∀ i, st (st i) = i) : Arm M (fun k => st (e k)) m := fun k a1 hk j => by
  have h3 : ∀ i, (st j = i) ↔ (j = st i) := fun i => ⟨fun h => by rw [← h, h2], fun h => by rw [h, h2]⟩
  have h4 := h1 (e k) (st j)
  rw [h2] at h4
  show Gm M (st (e k)) j = _
  rw [h4, A k a1 hk (st j)]
  simp only [h3]

theorem Full.star (F : Full M e m) (h1 : ∀ i j, Gm M (st i) (st j) = Gm M i j) (h2 : ∀ i, st (st i) = i) : Full M (fun k => st (e k)) m := by
  refine ⟨F.1.star h1 h2, fun j => ?_⟩
  have h3 : ∀ i, (st j = i) ↔ (j = st i) := fun i => ⟨fun h => by rw [← h, h2], fun h => by rw [h, h2]⟩
  have h4 := h1 (e (m + 1)) (st j)
  rw [h2] at h4
  show Gm M (st (e (m + 1))) j = _
  rw [h4, F.2 (st j)]
  simp only [h3]

/-- the reversed path -/
theorem Full.rev (F : Full M e m) (hm : 1 ≤ m) : Full M (fun k => e (m + 2 - k)) m := by
  constructor
  · intro k h1 hk j
    show Gm M (e (m + 2 - k)) j = (if j = e (m + 2 - (k + 1)) then 1 else 0) + (if 2 ≤ k ∧ j = e (m + 2 - (k - 1)) then 1 else 0)
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
    · rw [show m + 2 - 1 = m + 1 by omega, F.2, show m + 2 - (1 + 1) = m by omega, ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero]
    · rw [F.1 (m + 2 - k) (by omega) (by omega) j, show m + 2 - k + 1 = m + 2 - (k - 1) by omega, show m + 2 - k - 1 = m + 2 - (k + 1) by omega, add_comm]
      congr 1
      · by_cases h : j = e (m + 2 - (k + 1))
        · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
      · by_cases h : j = e (m + 2 - (k - 1))
        · rw [ite_eq_left h, ite_eq_left ⟨h2, h⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
  · intro j
    show Gm M (e (m + 2 - (m + 1))) j = if j = e (m + 2 - m) then 1 else 0
    rw [show m + 2 - (m + 1) = 1 by omega, show m + 2 - m = 2 by omega, F.1 1 le_rfl hm j, ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero]

variable {v : B → ℝ} {h : ℕ} {θ ψ : ℝ}

theorem Full.order (G : Dg M v (2 * Real.cos ψ)) (h2 : 2 ≤ h) (hψ : (h : ℝ) * ψ = Real.pi) (F : Full M e m) (hm : 1 ≤ m) : m + 2 = h := by
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have hπ := Real.pi_pos
  have ψ0 : 0 < ψ := by rw [ψe]; positivity
  have lt := F.1.lt G h2 (by rw [ψe])
  have h3 := (arm_sin (y := fun k => if k = 0 then 0 else if k = m + 2 then 0 else v (e k)) (ψ := ψ) (r := m + 1) (by simp) (fun j h4 h5 => by
    rcases Nat.lt_or_ge m j with h8 | h8
    · obtain rfl : j = m + 1 := by omega
      have h9 : v (e m) = 2 * Real.cos ψ * v (e (m + 1)) := by rw [← G.eig, Finset.sum_congr rfl fun j _ => by rw [F.2 j]]; simp
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, add_zero]; exact h9
    · have h6 := F.1.eig G h4 h8
      by_cases h7 : 2 ≤ j
      · rw [ite_eq_left h7] at h6
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6
      · rw [ite_eq_right h7] at h6
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6) (m + 1) le_rfl).2
  rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_mul, ite_eq_right (by omega), ite_eq_right (by omega)] at h3
  have h4 : Real.sin (((m + 1 : ℕ) + 1 : ℝ) * ψ) = 0 := by
    rcases mul_eq_zero.1 h3.symm with h5 | h5
    · exact absurd h5 (G.pos _).ne'
    · exact h5
  by_contra hne
  have h5 : ((m : ℝ) + 3) ≤ h := by exact_mod_cast (by omega : m + 3 ≤ h)
  refine absurd h4 (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [← hψ]
  push_cast
  exact mul_lt_mul_of_pos_right (by linarith) ψ0

theorem Dg.big_nbr {κ : ℝ} (G : Dg M v κ) {b : B} (hb : Big M b) : ∃ a, Gm M b a = 1 := by
  by_contra h
  push Not at h
  obtain ⟨a, -, -, ha⟩ := G.third b b
  have ha : Gm M b a ≠ 0 := by tauto
  have h1 := (G.cases ha).resolve_left (h a)
  have h2 := G.sq_lt b a
  have k0 := G.k0; have k2 := G.k2
  have h3 : ∀ c, c ≠ a → Gm M b c = 0 := fun c hc => by
    by_contra h4
    have h5 := (G.cases h4).resolve_left (h c)
    have h6 := D2 (M := M) b hc
    have h7 := G.D_lt b
    linarith
  have h9 : Dq M b = Gm M b a ^ 2 := Finset.sum_eq_single a (fun c _ hc => by rw [h3 c hc]; norm_num) (fun h => absurd (Finset.mem_univ a) h)
  unfold Big at hb
  nlinarith

end Test2
section Rows
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
/-- twice the number of the reflections is `n h` -/
theorem refl_count (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) : 2 * Nat.card {t : W // cs.IsReflection t} = Fintype.card B * χ.order := by
  have h1 := F26.coxnum cs ((F26.Glue.isIrreducible_iff_F16 M).2 hM) ⟨χ.colour, χ.comm⟩
  have h2 := F26.Opt.ncard_roots cs
  have h3 := F26.Opt.length_longest_eq_ncard cs
  have h4 := (F9.Glue.longest_univ_spec cs).2.1
  have h5 : cs.length (F26.longest cs Set.univ) = cs.length (F9.longest cs Set.univ) := rfl
  have h6 : (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs).order = χ.order := rfl
  rw [h6] at h1
  omega

end Rows
end FANRAD
namespace FUSSNP

section Statement
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder
/-! ### The matrix `N(μ, φ)` -/

section Mat
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- The angle `τ_x = (t - time of x) μ + φ`. -/
noncomputable def tu (μ φ : ℝ) (t : ℕ) (x : ℕ × B) : ℝ := ((t : ℝ) - x.1) * μ + φ

/-- The entry `N_ij` for the angles `μ`, `φ`, from the carrier `X`, `b` of the node `i` at the time `t`:
`[j joined to i] (cos μ Γ_ij - sin μ ∑_(x in X) b_x cot(τ_x) ⟨d_(t,j), l_x⟩) + ∑_(x in X, x = (., j)) sin μ b_x / sin(τ_x)`, with `Γ_ij = -2 ⟪simpleRoot i, simpleRoot j⟫`. -/
noncomputable def entM (μ φ : ℝ) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  (if i ≠ j ∧ M i j ≠ 2 then
      Real.cos μ * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin μ * ∑ x ∈ X, b x * Real.cot (tu μ φ t x) * ⟪rt cs χ (t, j), lv cs χ ω x⟫
    else 0) +
    ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ t x)

/-- **`N` is the matrix `N(μ, φ)`**: -/
def IsAngleMatrix (μ φ : ℝ) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) : Prop :=
  ∀ (i : B) (t : ℕ), χ.order ≤ t → bit χ i ≠ t % 2 → ∃ X b, CarrierAt cs χ ω t i X b ∧ ∀ j, N i j = entM cs χ μ φ ω t X b i j

end Mat
end Statement
/-! ## Part 1. The rows of the matrix -/

section Part1
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (Gm Gm_form Gm_symm Gm_nonneg lv_skip per_fun Arm Lk Lk_pos adj_of_Gm two_sum)

/-! ## The rows of the matrix `N(μ, φ)` -/

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- the vector `∑ b_x cot (τ_x) l_x` -/
noncomputable def wvM (μ φ : ℝ) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) : B →₀ ℝ := ∑ x ∈ X, (b x * Real.cot (tu μ φ t x)) • lv cs χ ω x

/-- the coefficient of `l_(t,j)` in the relation of a row -/
noncomputable def pcM (μ φ : ℝ) (ω : B → B →₀ ℝ) (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  ⟪rt cs χ (s + 1, j), Real.cos μ • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b⟫

/-- the part of the frame of a row -/
noncomputable def zvM (μ φ : ℝ) (ω : B → B →₀ ℝ) (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i : B) : B →₀ ℝ :=
  Real.cos μ • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b
end Defs

section Row
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {μ φ : ℝ} (P0 : Par χ.order μ φ) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem tu_succ (s : ℕ) (x : ℕ × B) : tu μ φ (s + 1) x = ((s : ℝ) + 1 - x.1) * μ + φ := by unfold tu; push_cast; ring

include P0 in
theorem sin_tu {s : ℕ} {x : ℕ × B} (h1 : s + 2 ≤ x.1 + χ.order) (h2 : x.1 ≤ s) : 0 < Real.sin (tu μ φ (s + 1) x) ∧ 0 < Real.sin (tu μ φ (s + 1) x - μ) := by
  have h1' : ((s : ℝ) + 2) ≤ x.1 + χ.order := by exact_mod_cast h1
  have h2' : (x.1 : ℝ) ≤ s := by exact_mod_cast h2
  have ha := P0.mu; have hb := P0.ph; have hL := P0.sum
  rw [tu_succ]
  have a1 : 0 ≤ ((s : ℝ) - x.1) * μ := mul_nonneg (by linarith) ha.le
  have a2 : 0 ≤ ((x.1 : ℝ) + χ.order - s - 2) * μ := mul_nonneg (by linarith) ha.le
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

include P0 in
theorem Par.sin_mu (h2 : 2 ≤ χ.order) : 0 < Real.sin μ ∧ 0 < Real.cos μ := by
  have ha := P0.mu; have hb := P0.ph; have hL := P0.sum
  have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have h3 := mul_le_mul_of_nonneg_right h2' ha.le
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ha (by linarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

include P0 in
theorem cot_mirror (t : ℕ) (x : ℕ × B) (y : ℕ × B) (h : (y.1 : ℝ) = 2 * t - χ.order - x.1) : Real.cot (tu μ φ t y) = -Real.cot (tu μ φ t x) := by
  have e : tu μ φ t y = Real.pi - tu μ φ t x := by
    unfold tu; rw [h, ← P0.sum]; ring
  rw [e, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

include P0 hω hM in
/-- the vector `sum b_x cot (τ_x θ) l_x` is orthogonal to the roots of the colour of `i` -/
theorem wv_perp {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    {j : B} (hj : bit χ j = s % 2) : ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ = 0 := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨m1, m2, m3, l1, -⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
  have hT := C.times hω hM hi hs hs'
  have fixed : ϱ (mr cs χ s) (wvM cs χ μ φ ω (s + 1) X b) = wvM cs χ μ φ ω (s + 1) X b := by
    unfold wvM
    rw [map_sum]
    refine Finset.sum_nbij' (mir χ st s) (mir χ st s) m1 m1 m3 m3 fun x hx => ?_
    have h1 := hT x hx
    have h2 : (((mir χ st s x).1 : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) - χ.order - x.1 := by
      show ((2 * (s + 1) - χ.order - x.1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [cot_mirror P0 (s + 1) x _ h2, m2 x hx, l1 x hx, map_smul, mul_neg, neg_smul, smul_neg, neg_neg]
  have h3 := F16.Glue.geometricForm_geometricRepresentation cs (mr cs χ s) (rt cs χ (s + 1, j)) (wvM cs χ μ φ ω (s + 1) X b)
  rw [fixed, mr_rt cs χ hω s hj, map_neg, LinearMap.neg_apply] at h3
  linarith

include P0 hω hM in
/-- the coefficients of the relation of a row -/
theorem pc_eq {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    (bit χ j = s % 2 → pcM cs χ μ φ ω s X b i j = 0) ∧ 0 ≤ pcM cs χ μ φ ω s X b i j ∧ (i ≠ j ∧ M i j ≠ 2 → 0 < pcM cs χ μ φ ω s X b i j) ∧
      pcM cs χ μ φ ω s X b i j = if i ≠ j ∧ M i j ≠ 2 then
        Real.cos μ * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin μ * ∑ x ∈ X, b x * Real.cot (tu μ φ (s + 1) x) * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ else 0 := by
  have hT := C.times hω hM hi hs hs'
  have e0 : pcM cs χ μ φ ω s X b i j = Real.cos μ * (if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫)) - Real.sin μ * ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ := by
    unfold pcM; rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul]
  have e1 : ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ = ∑ x ∈ X, b x * Real.cot (tu μ φ (s + 1) x) * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := by
    unfold wvM; rw [map_sum]; simp only [map_smul, smul_eq_mul]
  have same : bit χ j = s % 2 → pcM cs χ μ φ ω s X b i j = 0 ∧ ¬ (i ≠ j ∧ M i j ≠ 2) := by
    intro hj
    have hc : χ.colour i = χ.colour j := by
      rw [(col_iff cs χ i s).2 hi, (col_iff cs χ j s).2 hj]
    refine ⟨?_, fun h => h.2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h.1 hc)⟩
    rw [e0, wv_perp P0 hω hM C hi hs hs' hj]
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
    have e2 : pcM cs χ μ φ ω s X b i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ * (Real.sin (tu μ φ (s + 1) x - μ) / Real.sin (tu μ φ (s + 1) x)) := by
      rw [e0, e1, ite_eq_right hij, ← P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 := (sin_tu P0 (hT x hx).1 (hT x hx).2).1
      rw [Real.sin_sub, Real.cot_eq_cos_div_sin]
      field_simp
    have pos : ∀ x ∈ X, 0 ≤ b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => mul_nonneg (C.pos x hx).le (g0 x hx)
    have rat : ∀ x ∈ X, 0 < Real.sin (tu μ φ (s + 1) x - μ) / Real.sin (tu μ φ (s + 1) x) := fun x hx => by
      have h1 := sin_tu P0 (hT x hx).1 (hT x hx).2
      exact div_pos h1.2 h1.1
    have nn : 0 ≤ pcM cs χ μ φ ω s X b i j := by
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

include P0 hω hM in
/-- the row as a sum over the frame and the carrier -/
theorem row_sum {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (y : B → ℝ) :
    ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j = ∑ j, pcM cs χ μ φ ω s X b i j * y j + ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 := by
  classical
  rw [← Finset.sum_fiberwise X (fun x : ℕ × B => x.2) fun x => Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold entM
  rw [← (pc_eq P0 hω hM C hi hs hs' j).2.2.2, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include P0 hω hM hv he in
/-- **the row of the Perron vector** -/
theorem row_perron {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    ∑ j, entM cs χ μ φ ω (s + 1) X b i j * v j =
      (2 * Real.cos μ * Real.cos (Real.pi / χ.order) + 2 * Real.sin μ * Real.sin (Real.pi / χ.order)) * v i +
        ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * v x.2 * (1 - Real.cos (tu μ φ (s + 1) x - ((s : ℝ) + 1 - x.1) * (Real.pi / χ.order))) := by
  rw [row_sum P0 hω hM C hi hs hs']
  have hT := C.times hω hM hi hs hs'
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, Q, hPQ⟩ := per_fun hω he (((s : ℝ) + 1) * ψ)
  rw [← hψ] at hPQ ⊢
  have P1 := (hPQ s i hi).1
  have P2 := (hPQ (s + 2) i (by omega)).1
  have Q1 := (hPQ s i hi).2
  have Q2 := (hPQ (s + 2) i (by omega)).2
  push_cast at P1 P2 Q1 Q2
  rw [show (s : ℝ) * ψ - (s + 1) * ψ = -ψ by ring] at P1 Q1
  rw [show ((s : ℝ) + 2) * ψ - (s + 1) * ψ = ψ by ring] at P2 Q2
  rw [Real.cos_neg] at P1
  rw [Real.sin_neg] at Q1
  -- the part of the frame
  have e1 : ∑ j, pcM cs χ μ φ ω s X b i j * v j = P (zvM cs χ μ φ ω s X b i) := by
    conv_rhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (zvM cs χ μ φ ω s X b i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    show pcM cs χ μ φ ω s X b i j * v j = pcM cs χ μ φ ω s X b i j * P (lv cs χ ω (s + 1, j))
    have hb := bit_le χ j
    by_cases hj : bit χ j = s % 2
    · rw [(pc_eq P0 hω hM C hi hs hs' j).1 hj, zero_mul, zero_mul]
    · rw [(hPQ (s + 1) j (by omega)).1]
      push_cast
      rw [sub_self, Real.cos_zero, mul_one]
  have e2 : P (zvM cs χ μ φ ω s X b i) = 2 * Real.cos μ * Real.cos ψ * v i - Real.sin μ * ∑ x ∈ X, b x * Real.cot (tu μ φ (s + 1) x) * (v x.2 * Real.cos (((s : ℝ) + 1 - x.1) * ψ)) := by
    unfold zvM wvM
    rw [map_sub, map_smul, map_smul, map_add, P1, P2, map_sum, smul_eq_mul, smul_eq_mul]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).1, ← Real.cos_neg]
      congr 3; ring
  have e3 : 2 * Real.sin ψ * v i = ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
    have h1 := congrArg Q C.eq
    rw [Nat.add_sub_cancel, map_sub, Q1, show s + 1 + 1 = s + 2 from rfl, Q2, map_sum] at h1
    have h2 : ∑ x ∈ X, Q (b x • lv cs χ ω x) = -∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).2,
        show (x.1 : ℝ) * ψ - (s + 1) * ψ = -(((s : ℝ) + 1 - x.1) * ψ) by ring, Real.sin_neg]; ring
    rw [h2] at h1
    linarith
  rw [e1, e2]
  have e4 : (2 * Real.cos μ * Real.cos ψ + 2 * Real.sin μ * Real.sin ψ) * v i =
      2 * Real.cos μ * Real.cos ψ * v i + Real.sin μ * ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by rw [← e3]; ring
  rw [e4, Finset.mul_sum, Finset.mul_sum, sub_add, add_assoc, sub_eq_add_neg, neg_sub]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h2 := (sin_tu P0 (hT x hx).1 (hT x hx).2).1
  rw [Real.cos_sub, Real.cot_eq_cos_div_sin]
  field_simp
  ring

include P0 hω hM in
/-- the lower bound of the entries if all places of the carrier are half a turn away: `N_ij ≥ cos μ Γ_ij` -/
theorem ent_low {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    (h : ∀ x ∈ X, tu μ φ (s + 1) x = Real.pi / 2) (j : B) : Real.cos μ * Gm M i j ≤ entM cs χ μ φ ω (s + 1) X b i j := by
  have hT := C.times hω hM hi hs hs'
  have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
  have r0 : 0 ≤ ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := Finset.sum_nonneg fun x hx => by
    have hx := (Finset.mem_filter.1 hx).1
    exact div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_tu P0 (hT x hx).1 (hT x hx).2).1.le
  have e : entM cs χ μ φ ω (s + 1) X b i j = pcM cs χ μ φ ω s X b i j + ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := by
    unfold entM; rw [← (pc_eq P0 hω hM C hi hs hs' j).2.2.2]
  suffices h' : Real.cos μ * Gm M i j ≤ pcM cs χ μ φ ω s X b i j by rw [e]; linarith
  have w0 : ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ = 0 := by
    unfold wvM
    rw [map_sum]
    exact Finset.sum_eq_zero fun x hx => by rw [h x hx, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_smul, map_zero]
  unfold pcM
  rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul, Gm_form, w0]
  linarith

include P0 hω hM in
theorem ent_nonneg {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    0 ≤ entM cs χ μ φ ω (s + 1) X b i j ∧ (i ≠ j → M i j ≠ 2 → 0 < entM cs χ μ φ ω (s + 1) X b i j) := by
  have hT := C.times hω hM hi hs hs'
  have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
  have h3 : 0 ≤ ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := Finset.sum_nonneg fun x hx => by
    have hx := (Finset.mem_filter.1 hx).1
    exact div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_tu P0 (hT x hx).1 (hT x hx).2).1.le
  obtain ⟨-, h4, h5, h6⟩ := pc_eq P0 hω hM C hi hs hs' j
  unfold entM
  rw [← h6]
  exact ⟨by linarith, fun h7 h8 => by have := h5 ⟨h7, h8⟩; linarith⟩

include P0 hω hM in
/-- **the row of an arm node** -/
theorem arm_row {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
    (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j)) {e : ℕ → B} {m : ℕ} (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) (hkh : 2 * k ≤ χ.order) {s : ℕ} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ}
    (C : CarrierAt cs χ ω (s + 1) (e k) X b) (hi : bit χ (e k) = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (y : B → ℝ) :
    Real.sin ((k : ℝ) * μ + φ) * ∑ j, entM cs χ μ φ ω (s + 1) X b (e k) j * y j =
      Real.sin (((k : ℝ) - 1) * μ + φ) * y (e (k + 1)) + (if 2 ≤ k then Real.sin (((k : ℝ) + 1) * μ + φ) * y (e (k - 1)) else 0) + Real.sin μ * (y (e 1) + y (st (e 1))) := by
  classical
  have hb := A.bits χ k h1 (by omega)
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have C0 := A.carrier hω hs1 hs2 h1 hk hkh hi hs'
  obtain ⟨hX, hb0⟩ := carrier_unique hω hM hi hs C C0
  have ha := P0.mu; have hph := P0.ph
  have hL := P0.sum
  have hkr : 2 * (k : ℝ) ≤ χ.order := by exact_mod_cast hkh
  have h1r : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hs'r : (χ.order : ℝ) ≤ s + 1 := by exact_mod_cast hs'
  have S1 : 0 < Real.sin ((k : ℝ) * μ + φ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hkr ha.le])
  -- the sums over the carrier
  have sumV : ∀ f : ℕ × B → (B →₀ ℝ), ∑ x ∈ X, b x • f x = f (s + 1 - k, e 1) + f (s + 1 + k - χ.order, st (e 1)) := fun f => by
    rw [← two_sum, ← hX]
    exact Finset.sum_congr rfl fun x hx => by rw [hb0 x hx]
  have sumR : ∀ f : ℕ × B → ℝ, ∑ x ∈ X, b x * f x = f (s + 1 - k, e 1) + f (s + 1 + k - χ.order, st (e 1)) := fun f => by
    rw [← two_sum, ← hX]
    exact Finset.sum_congr rfl fun x hx => by rw [hb0 x hx]; rfl
  have t1 : tu μ φ (s + 1) (s + 1 - k, e 1) = (k : ℝ) * μ + φ := by
    unfold tu
    show ((((s + 1 : ℕ) : ℝ)) - ((s + 1 - k : ℕ) : ℝ)) * μ + φ = _
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have t2 : tu μ φ (s + 1) (s + 1 + k - χ.order, st (e 1)) = Real.pi - ((k : ℝ) * μ + φ) := by
    unfold tu
    show ((((s + 1 : ℕ) : ℝ)) - ((s + 1 + k - χ.order : ℕ) : ℝ)) * μ + φ = _
    rw [Nat.cast_sub (by omega), ← hL]; push_cast; ring
  rw [row_sum P0 hω hM C hi hs hs' y]
  -- the part of the carrier
  have e2 : ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 = Real.sin μ / Real.sin ((k : ℝ) * μ + φ) * (y (e 1) + y (st (e 1))) := by
    rw [show ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 = ∑ x ∈ X, b x * (Real.sin μ / Real.sin (tu μ φ (s + 1) x) * y x.2) from
      Finset.sum_congr rfl fun x _ => by ring, sumR, t1, t2, Real.sin_pi_sub]
    ring
  -- the part of the frame
  obtain ⟨Y, hY⟩ : ∃ Y : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ p, Y p = ∑ j, ⟪rt cs χ (s + 1, j), p⟫ * y j :=
    ⟨∑ j, y j • F16.CoxeterMatrix.geometricForm M (rt cs χ (s + 1, j)), fun p => by
      rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]⟩
  have Yl : ∀ l, Y (lv cs χ ω (s + 1, l)) = y l := fun l => by
    rw [hY, Finset.sum_congr rfl fun j _ => by rw [pr_same cs χ hω]]; simp
  have e1 : ∑ j, pcM cs χ μ φ ω s X b (e k) j * y j = Y (zvM cs χ μ φ ω s X b (e k)) := by rw [hY]; rfl
  have I1 := A.I (χ := χ) hω k hk (s + 1 - k) (by omega)
  rw [show s + 1 - k + k = s + 1 by omega] at I1
  have I2 := A.II (χ := χ) hω k hk s (by omega)
  have w := A.wave (χ := χ) hω h1 hk hi
  have hx' : lv cs χ ω (s + 1 + k - χ.order, st (e 1)) = -lv cs χ ω (s + 1 + k, e 1) := by
    have := hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rw [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
    rw [this, neg_neg]
  have e3 : Real.sin ((k : ℝ) * μ + φ) • zvM cs χ μ φ ω s X b (e k) = Real.sin (((k : ℝ) - 1) * μ + φ) • Lk χ ω e (k + 1) (s + 1) + Real.sin (((k : ℝ) + 1) * μ + φ) • Lk χ ω e (k - 1) (s + 1) := by
    have u1 : wvM cs χ μ φ ω (s + 1) X b = Real.cot ((k : ℝ) * μ + φ) • (Lk χ ω e (k + 1) (s + 1) - Lk χ ω e (k - 1) (s + 1)) := by
      unfold wvM
      rw [show ∑ x ∈ X, (b x * Real.cot (tu μ φ (s + 1) x)) • lv cs χ ω x = ∑ x ∈ X, b x • (Real.cot (tu μ φ (s + 1) x) • lv cs χ ω x) from Finset.sum_congr rfl fun x _ => mul_smul _ _ _,
        sumV, t1, t2, hx', Real.cot_eq_cos_div_sin (Real.pi - _), Real.sin_pi_sub, Real.cos_pi_sub, neg_div, ← Real.cot_eq_cos_div_sin, neg_smul, smul_neg, neg_neg, ← smul_add, ← I1, ← I2]
      congr 1
      have : Lk χ ω e (k + 1) (s + 1) - Lk χ ω e k (s + 1 + 1) + (Lk χ ω e (k + 1) (s + 1) - Lk χ ω e k s) =
        Lk χ ω e (k + 1) (s + 1) + Lk χ ω e (k + 1) (s + 1) - (Lk χ ω e k s + Lk χ ω e k (s + 2)) := by abel
      rw [this, w]; abel
    unfold zvM
    rw [← Lk_pos h1, ← Lk_pos h1, w, u1]
    have c1 : Real.sin (((k : ℝ) - 1) * μ + φ) = Real.sin ((k : ℝ) * μ + φ) * (Real.cos μ - Real.sin μ * Real.cot ((k : ℝ) * μ + φ)) := by
      rw [show ((k : ℝ) - 1) * μ + φ = ((k : ℝ) * μ + φ) - μ by ring, Real.sin_sub, Real.cot_eq_cos_div_sin]
      field_simp
    have c2 : Real.sin (((k : ℝ) + 1) * μ + φ) = Real.sin ((k : ℝ) * μ + φ) * (Real.cos μ + Real.sin μ * Real.cot ((k : ℝ) * μ + φ)) := by
      rw [show ((k : ℝ) + 1) * μ + φ = (k : ℝ) * μ + φ + μ by ring, Real.sin_add, Real.cot_eq_cos_div_sin]
      field_simp
    rw [c1, c2]
    module
  have e4 := congrArg Y e3
  rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Lk_pos (by omega), Yl] at e4
  have e5 : Real.sin (((k : ℝ) + 1) * μ + φ) * Y (Lk χ ω e (k - 1) (s + 1)) = if 2 ≤ k then Real.sin (((k : ℝ) + 1) * μ + φ) * y (e (k - 1)) else 0 := by
    by_cases a : 2 ≤ k
    · rw [ite_eq_left a, Lk_pos (by omega), Yl]
    · rw [ite_eq_right a]; unfold Lk; rw [ite_eq_left (by omega), map_zero, mul_zero]
  rw [mul_add, e1, e4, e5, e2]
  congr 1
  field_simp

end Row

end Part1
/-! ## Part 3. The row of a leaf at a multiple edge -/

section Part3
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (Gm Gm_form Gm_symm Gm_nonneg lv_skip per_fun Arm Lk Lk_pos adj_of_Gm two_sum)

/-! ## The row of a leaf at a multiple edge -/

section Leaf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
variable {e : ℕ → B} {a : ℕ}

include hω hM in
/-- the product of the root of a place and the vector of a later place is not positive -/
theorem sgn_le {p q : ℕ} {i j : B} (hi : bit χ i = p % 2) (hj : bit χ j = q % 2) (h1 : p < q) (h2 : q ≤ p + χ.order) : ⟪rt cs χ (p, i), lv cs χ ω (q, j)⟫ ≤ 0 := by
  rw [antisym cs χ hω hi hj, neg_nonpos]
  rcases (by omega : q = p + 1 ∨ q = p + 2 ∨ p + 2 < q) with rfl | rfl | h3
  · rw [show p + 2 = p + 1 + 1 from rfl, lv_skip hω (q := p + 1) (i := i) (by omega), pr_same cs χ hω]; split_ifs <;> norm_num
  · rw [pr_same cs χ hω]; split_ifs <;> norm_num
  · exact sgn cs χ hω hM (x := (q, j)) (y := (p + 2, i)) hj (by show bit χ i = (p + 2) % 2; omega) h3 (by show q + 1 ≤ p + 2 + χ.order; omega)

include hω hM hs1 hs2 in
/-- **the carrier of a leaf**: `q` is a leaf, joined with `Γ = g` to the end `p = e_(a+1)` of the arm `e_1, …, e_a`, and `p` has no further neighbours -/
theorem leaf_carrier (A : Arm M e a) (ha : 1 ≤ a) {q : B} {g : ℝ} (g0 : 0 < g) (hg : Gm M q (e (a + 1)) = g) (hq : ∀ j, j ≠ e (a + 1) → Gm M q j = 0)
    (hpa : Gm M (e (a + 1)) (e a) = 1) (hp : ∀ j, j ≠ e a → j ≠ q → Gm M (e (a + 1)) j = 0) (hval : g ^ 2 = 2 ∨ g ^ 2 = g + 1) (hlen : 2 * a + 4 ≤ χ.order)
    {s : ℕ} (hi : bit χ q = s % 2) (hs' : χ.order ≤ s + 1) :
    ∃ X b, CarrierAt cs χ ω (s + 1) q X b ∧ ∀ x ∈ X, x.2 = e 1 ∨ x.2 = st (e 1) := by
  obtain ⟨p, hpe⟩ : ∃ p, p = e (a + 1) := ⟨_, rfl⟩
  have hbit := A.bits χ (a + 1) (by omega) (by omega)
  rw [← hpe] at hg hq hpa hp hbit
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have hle' := bit_le χ (st (e 1))
  have hgqp : Gm M p q = g := by rw [Gm_symm]; exact hg
  have nqp : q ≠ p := (adj_of_Gm (by rw [hg]; exact g0.ne')).1
  have hbp : bit χ q + bit χ p = 1 := bit_adj χ nqp (adj_of_Gm (by rw [hg]; exact g0.ne')).2
  have neq : e a ≠ q := fun h => by
    rw [h, hgqp] at hpa
    rw [hpa] at hval; norm_num at hval
  -- the waves
  have wq : ∀ σ, bit χ q = σ % 2 → lv cs χ ω (σ, q) + lv cs χ ω (σ + 2, q) = g • lv cs χ ω (σ + 1, p) := fun σ h => by
    rw [FANRAD.wave hω h, Finset.sum_eq_single p (fun j _ hj => by rw [hq j hj, zero_smul]) (fun h => absurd (Finset.mem_univ p) h), hg]
  have wp : ∀ σ, bit χ p = σ % 2 → lv cs χ ω (σ, p) + lv cs χ ω (σ + 2, p) = lv cs χ ω (σ + 1, e a) + g • lv cs χ ω (σ + 1, q) := fun σ h => by
    rw [FANRAD.wave hω h, Finset.sum_eq_add (e a) q neq (fun j _ hj => by rw [hp j hj.1 hj.2, zero_smul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      hpa, hgqp, one_smul]
  have E1 : g • lv cs χ ω (s, q) = lv cs χ ω (s + 1, p) + lv cs χ ω (s + 1 - (a + 2), e 1) := by
    have I1 := A.I (χ := χ) hω a le_rfl (s + 1 - (a + 2)) (by omega)
    rw [Lk_pos (by omega), Lk_pos ha, ← hpe, show s + 1 - (a + 2) + a + 1 = s by omega] at I1
    have w := wp (s + 1 - (a + 2) + a) (by omega)
    rw [show s + 1 - (a + 2) + a + 2 = s + 1 by omega, show s + 1 - (a + 2) + a + 1 = s by omega] at w
    rw [← I1]
    have : g • lv cs χ ω (s, q) = lv cs χ ω (s + 1 - (a + 2) + a, p) + lv cs χ ω (s + 1, p) - lv cs χ ω (s, e a) := by rw [w]; abel
    rw [this]; abel
  have E2 : ∀ σ, bit χ q = σ % 2 → g • lv cs χ ω (σ + 2, q) = lv cs χ ω (σ + 1, p) + lv cs χ ω (σ + 3 + a, e 1) := fun σ h => by
    have I2 := A.II (χ := χ) hω a le_rfl (σ + 2) (by omega)
    rw [Lk_pos (by omega), Lk_pos ha, ← hpe] at I2
    have w := wp (σ + 1) (by omega)
    rw [show σ + 3 + a = σ + 2 + 1 + a by omega, ← I2]
    have : g • lv cs χ ω (σ + 2, q) = lv cs χ ω (σ + 1, p) + lv cs χ ω (σ + 1 + 2, p) - lv cs χ ω (σ + 1 + 1, e a) := by rw [w]; abel
    rw [this]; abel
  have hx' : lv cs χ ω (s + 3 + a, e 1) = -lv cs χ ω (s + 1 + (a + 2) - χ.order, st (e 1)) := by
    have := hs2 (e 1) (s + 1 + (a + 2) - χ.order) (by omega)
    rwa [show s + 1 + (a + 2) - χ.order + χ.order = s + 3 + a by omega] at this
  have hr' : rt cs χ (s + 3 + a, e 1) = -rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)) := by
    have := rt_star cs χ hω hs1 hs2 (e 1) (s + 1 + (a + 2) - χ.order) (by omega)
    rwa [show s + 1 + (a + 2) - χ.order + χ.order = s + 3 + a by omega] at this
  -- the product of the two places
  have r1 : rt cs χ (s + 3 + a, e 1) = g • rt cs χ (s + 2, q) - rt cs χ (s + 1, p) := by
    have a1 := two_rt cs χ hω (q := s + 3 + a) (j := e 1) (by omega)
    have a2 := two_rt cs χ hω (q := s + 2) (j := q) (by omega)
    have a3 := two_rt cs χ hω (q := s + 1) (j := p) (by omega)
    have b1 := E2 s hi
    have b2 := E2 (s + 2) (by omega)
    rw [show s + 2 + 3 + a = s + 3 + a + 2 by omega] at b2
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    show (2 : ℝ) • rt cs χ (s + 3 + a, e 1) = (2 : ℝ) • (g • rt cs χ (s + 2, q) - rt cs χ (s + 1, p))
    rw [smul_sub, smul_comm, a1, a2, a3, smul_sub, b1, b2]
    rw [show s + 2 + 1 = s + 1 + 2 by omega]; abel
  have v1 : ⟪rt cs χ (s + 1, p), lv cs χ ω (s + 1, p)⟫ = 1 := by rw [pr_same cs χ hω, ite_eq_left rfl]
  have v2 : ⟪rt cs χ (s + 1, p), lv cs χ ω (s, q)⟫ = g := by
    have h1 := up_eq (cs := cs) (χ := χ) hω (j := p) hi
    rw [Gm_form, hg, map_add, show s + 2 = s + 1 + 1 from rfl, lv_skip hω (q := s + 1) (i := q) (by omega), pr_same cs χ hω, ite_eq_right nqp.symm, add_zero] at h1
    exact h1
  have v3 : ⟪rt cs χ (s + 2, q), lv cs χ ω (s + 1, p)⟫ = g := by
    have h1 := up_eq (cs := cs) (χ := χ) hω (s := s + 1) (i := p) (j := q) (by omega)
    rw [Gm_form, hgqp, map_add, show s + 1 + 2 = s + 1 + 1 + 1 from rfl, lv_skip hω (q := s + 1 + 1) (i := p) (by omega), pr_same cs χ hω, ite_eq_right nqp, add_zero] at h1
    exact h1
  have v4 : ⟪rt cs χ (s + 2, q), lv cs χ ω (s, q)⟫ = g ^ 2 - 1 := by
    have h1 : lv cs χ ω (s, q) = g • lv cs χ ω (s + 1, p) - lv cs χ ω (s + 2, q) := by rw [← wq s hi]; abel
    rw [h1, map_sub, map_smul, v3, pr_same cs χ hω, ite_eq_left rfl, smul_eq_mul]; ring
  have cc : ⟪rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = -(g ^ 4 - 3 * g ^ 2 + 1) := by
    have h1 : lv cs χ ω (s + 1 - (a + 2), e 1) = g • lv cs χ ω (s, q) - lv cs χ ω (s + 1, p) := by rw [E1]; abel
    have h2 : ⟪rt cs χ (s + 3 + a, e 1), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = g ^ 4 - 3 * g ^ 2 + 1 := by
      rw [r1, h1]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [v1, v2, v3, v4]; ring
    rw [hr', map_neg, LinearMap.neg_apply] at h2
    linarith
  have cmpBA : (s + 1 + (a + 2) - χ.order, st (e 1)) ≠ (s + 1 - (a + 2), e 1) → ⟪rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = 0 := by
    intro hne
    rcases hval with h2 | h2
    · exfalso
      have c1 : ⟪rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = 1 := by
        rw [cc, show g ^ 4 = (g ^ 2) ^ 2 by ring, h2]; norm_num
      rcases Nat.lt_or_ge (s + 1 + (a + 2) - χ.order) (s + 1 - (a + 2)) with h3 | h3
      · have := sgn_le hω hM (p := s + 1 + (a + 2) - χ.order) (q := s + 1 - (a + 2)) (i := st (e 1)) (j := e 1) (χ := χ) (by omega) (by omega) h3 (by omega)
        linarith
      · have h4 : s + 1 + (a + 2) - χ.order = s + 1 - (a + 2) := by omega
        rw [h4, pr_same cs χ hω] at c1
        by_cases h5 : st (e 1) = e 1
        · exact hne (by rw [h4, h5])
        · rw [ite_eq_right h5] at c1; norm_num at c1
    · rw [cc, show g ^ 4 = (g ^ 2) ^ 2 by ring, h2]; linear_combination -h2
  refine ⟨{(s + 1 - (a + 2), e 1), (s + 1 + (a + 2) - χ.order, st (e 1))},
    fun z => g⁻¹ * ((if z = (s + 1 - (a + 2), e 1) then 1 else 0) + (if z = (s + 1 + (a + 2) - χ.order, st (e 1)) then 1 else 0)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨by show s + 1 ≤ s + 1 - (a + 2) + χ.order; omega, by show s + 1 - (a + 2) ≤ s + 1 + 1; omega⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨by show s + 1 ≤ s + 1 + (a + 2) - χ.order + χ.order; omega, by show s + 1 + (a + 2) - χ.order ≤ s + 1 + 1; omega⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show bit χ (e 1) = (s + 1 - (a + 2)) % 2; omega
    · rw [Finset.mem_singleton.1 hx]; show bit χ (st (e 1)) = (s + 1 + (a + 2) - χ.order) % 2; omega
  · intro x hx y hy hxy hle2
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [Finset.mem_singleton.1 hy] at hxy hle2 ⊢
      have h5 : s + 1 - (a + 2) ≤ s + 1 + (a + 2) - χ.order := hle2
      have h6 : s + 1 + (a + 2) - χ.order = s + 1 - (a + 2) := by omega
      rw [h6, pr_same cs χ hω, ite_eq_right]
      intro h7; exact hxy (by rw [h6, ← h7])
    · rw [Finset.mem_singleton.1 hx] at hxy ⊢; exact cmpBA hxy
    · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
  · intro x hx
    refine mul_pos (inv_pos.2 g0) ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [ite_eq_left rfl]; split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hx, ite_eq_left (rfl : (s + 1 + (a + 2) - χ.order, st (e 1)) = _)]; split_ifs <;> norm_num
  · simp only [mul_smul]
    rw [← Finset.smul_sum, two_sum, Nat.add_sub_cancel]
    have h8 : lv cs χ ω (s + 1 + (a + 2) - χ.order, st (e 1)) = -lv cs χ ω (s + 3 + a, e 1) := by rw [hx', neg_neg]
    rw [h8, eq_inv_smul_iff₀ g0.ne', smul_sub, E1, show s + 1 + 1 = s + 2 from rfl, E2 s hi]
    abel
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.1 hx]; exact Or.inr rfl

variable {μ φ : ℝ} (P0 : Par χ.order μ φ)
variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include hω he in
/-- the sine part of the Perron function on a carrier -/
theorem perron_sin {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) :
    2 * Real.sin (Real.pi / χ.order) * v i = ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * (Real.pi / χ.order))) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, Q, hPQ⟩ := per_fun (cs := cs) (χ := χ) hω he (((s : ℝ) + 1) * ψ)
  rw [← hψ] at hPQ ⊢
  have Q1 := (hPQ s i hi).2
  have Q2 := (hPQ (s + 2) i (by omega)).2
  push_cast at Q1 Q2
  rw [show (s : ℝ) * ψ - (s + 1) * ψ = -ψ by ring, Real.sin_neg] at Q1
  rw [show ((s : ℝ) + 2) * ψ - (s + 1) * ψ = ψ by ring] at Q2
  have h1 := congrArg Q C.eq
  rw [Nat.add_sub_cancel, map_sub, Q1, show s + 1 + 1 = s + 2 from rfl, Q2, map_sum] at h1
  have h2 : ∑ x ∈ X, Q (b x • lv cs χ ω x) = -∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).2,
      show (x.1 : ℝ) * ψ - (s + 1) * ψ = -(((s : ℝ) + 1 - x.1) * ψ) by ring, Real.sin_neg]; ring
  rw [h2] at h1
  linarith

include P0 hω hM hv he in
/-- **the row of a node whose carrier lies on nodes with a gain** -/
theorem gain_row {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    {y : B → ℝ} (hy : ∀ j, v j ≤ y j) {G : ℝ} (G0 : 0 ≤ G) (hG : ∀ x ∈ X, (1 + G) * v x.2 ≤ y x.2) :
    (2 - FANRAD.lam μ (Real.pi / χ.order) + 2 * Real.sin μ * Real.sin (Real.pi / χ.order) * G) * v i ≤ ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j := by
  have hT := C.times hω hM hi hs hs'
  have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
  have R1 := row_perron P0 hω hM hv he C hi hs hs'
  have R2 := row_sum P0 hω hM C hi hs hs' v
  rw [row_sum P0 hω hM C hi hs hs' y]
  have S := perron_sin hω he C hi
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  rw [← hψ] at R1 S ⊢
  have r0 : ∀ x ∈ X, 0 ≤ Real.sin μ * b x := fun x hx => mul_nonneg s0.le (C.pos x hx).le
  have r1 : ∀ x ∈ X, 0 ≤ Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := fun x hx => div_nonneg (r0 x hx) (sin_tu P0 (hT x hx).1 (hT x hx).2).1.le
  have r2 : ∀ x ∈ X, Real.sin μ * b x ≤ Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := fun x hx => by
    rw [le_div_iff₀ (sin_tu P0 (hT x hx).1 (hT x hx).2).1]
    exact mul_le_of_le_one_right (r0 x hx) (Real.sin_le_one _)
  have a1 : ∑ j, pcM cs χ μ φ ω s X b i j * v j ≤ ∑ j, pcM cs χ μ φ ω s X b i j * y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (pc_eq P0 hω hM C hi hs hs' j).2.1
  have a2 : ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * v x.2 + G * ∑ x ∈ X, Real.sin μ * b x * v x.2 ≤ ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have b1 := mul_le_mul_of_nonneg_left (hG x hx) (r1 x hx)
    have b2 := mul_le_mul_of_nonneg_right (r2 x hx) (mul_nonneg G0 (hv x.2).le)
    linarith
  have a3 : 2 * Real.sin μ * Real.sin ψ * v i ≤ ∑ x ∈ X, Real.sin μ * b x * v x.2 := by
    have : 2 * Real.sin μ * Real.sin ψ * v i = Real.sin μ * (2 * Real.sin ψ * v i) := by ring
    rw [this, S, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_left (Real.sin_le_one (((s : ℝ) + 1 - x.1) * ψ)) (mul_nonneg (r0 x hx) (hv x.2).le)
    linarith
  have a4 : 0 ≤ ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * v x.2 * (1 - Real.cos (tu μ φ (s + 1) x - ((s : ℝ) + 1 - x.1) * ψ)) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (mul_nonneg (r1 x hx) (hv x.2).le) (sub_nonneg.2 (Real.cos_le_one _))
  have a5 := mul_le_mul_of_nonneg_left a3 G0
  rw [R2] at R1
  have a6 : 2 - FANRAD.lam μ ψ = 2 * Real.cos μ * Real.cos ψ + 2 * Real.sin μ * Real.sin ψ := by unfold FANRAD.lam; ring
  rw [a6]
  linarith

end Leaf

end Part3

/-! ## Part 4. The test vectors and the spectral radius -/

section Part4
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (Gm Gm_form Gm_symm Gm_nonneg Arm adj_of_Gm sψ_pos Dg Dq Big Simp D1 D2 D3 Full)

/-! ## The test vector -/

section Test
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- the facts on the matrix `N` that the test vector uses; `st` is the opposite node, `v` is the Perron vector -/
structure NfM (M : CoxeterMatrix B) (h : ℕ) (μ φ ψ : ℝ) (v : B → ℝ) (st : B → B) (N : Matrix B B ℝ) : Prop where
  per : ∀ i, (2 - FANRAD.lam μ ψ) * v i ≤ ∑ j, N i j * v j
  dom : h % 2 = 0 → ∀ i, (∀ j, F13.OddJoined M i j → v j ≤ v i) → ∀ j, Real.cos μ * Gm M i j ≤ N i j
  arm : ∀ (e : ℕ → B) (m : ℕ), Arm M e m → ∀ k, 1 ≤ k → k ≤ m → 2 * k ≤ h → ∀ y : B → ℝ,
    Real.sin ((k : ℝ) * μ + φ) * ∑ j, N (e k) j * y j =
      Real.sin (((k : ℝ) - 1) * μ + φ) * y (e (k + 1)) + (if 2 ≤ k then Real.sin (((k : ℝ) + 1) * μ + φ) * y (e (k - 1)) else 0) + Real.sin μ * (y (e 1) + y (st (e 1)))
  leaf : ∀ (e : ℕ → B) (a : ℕ) (q : B) (g : ℝ), Arm M e a → 1 ≤ a → 2 * a + 4 ≤ h → 0 < g → Gm M q (e (a + 1)) = g → (∀ j, j ≠ e (a + 1) → Gm M q j = 0) →
    Gm M (e (a + 1)) (e a) = 1 → (∀ j, j ≠ e a → j ≠ q → Gm M (e (a + 1)) j = 0) → (g ^ 2 = 2 ∨ g ^ 2 = g + 1) →
    ∀ y : B → ℝ, (∀ j, v j ≤ y j) → ∀ G : ℝ, 0 ≤ G → (1 + G) * v (e 1) ≤ y (e 1) → (1 + G) * v (st (e 1)) ≤ y (st (e 1)) →
      (2 - FANRAD.lam μ ψ + 2 * Real.sin μ * Real.sin ψ * G) * v q ≤ ∑ j, N q j * y j
  nn : ∀ i j, 0 ≤ N i j
  star : ∀ i j, Gm M (st i) (st j) = Gm M i j
  stst : ∀ i, st (st i) = i
  vst : ∀ i, v (st i) = v i
  cnj : ∀ i, F13.OddJoined M i (st i)
  par : ∀ i, st i = i → h % 2 = 0

variable {e : ℕ → B} {m : ℕ} {st : B → B} {v : B → ℝ} {h : ℕ} {μ φ ψ : ℝ}

/-- The shared geometric reduction on the two sides of the threshold. -/
theorem full_path (G : Dg M v (2 * Real.cos ψ)) (h2 : 2 ≤ h)
    (hψ : (h : ℝ) * ψ = Real.pi) (hB : ∀ b, ¬ Big M b) :
    ∃ (e : ℕ → B) (a : ℕ), 1 ≤ a ∧ Full M e a ∧ a + 2 = h ∧ Fintype.card B ≤ a + 1 := by
  classical
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [ψe]
  have hs : ∀ i, Simp M i := fun i => by
    by_contra h
    obtain ⟨p, -, -, hp⟩ := G.leaf (hB i) h
    exact hB p hp
  obtain ⟨i₀⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  obtain ⟨e₀, m₀, hm₀, A₀, -, -⟩ := G.arm (hB i₀) (hs i₀)
  obtain ⟨e₁, m₁, h1, -, -, h3⟩ := FANRAD.Arm.up G h2 kap h e₀ m₀ hm₀ A₀ (by omega)
  have F₁ : Full M e₁ m₁ := h3.resolve_left (hB _)
  have ord₁ := F₁.order G h2 hψ (by omega)
  have card₁ : Fintype.card B ≤ m₁ + 1 := by
    have h4 : (Finset.univ : Finset B) ⊆ (Finset.Icc 1 (m₁ + 1)).image e₁ := fun j _ => by
      obtain ⟨k, h5, h6, h7⟩ := F₁.all G (by omega) j
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h5, h6⟩, h7⟩
    have h5 := (Finset.card_le_card h4).trans Finset.card_image_le
    rw [Finset.card_univ, Nat.card_Icc] at h5; omega
  exact ⟨e₁, m₁, by omega, F₁, ord₁, card₁⟩

/-- **the case of a path**: no big node -/
theorem path_case {N : Matrix B B ℝ} (G : Dg M v (2 * Real.cos ψ)) (F : NfM M h μ φ ψ v st N) (h2 : 2 ≤ h) (P : Par h μ φ) (hle : φ ≤ μ) (hr : (2 * φ ≤ μ ∧ 4 < h) ∨ 20 < Fintype.card B * h) (hψ : (h : ℝ) * ψ = Real.pi)
    (hB : ∀ b, ¬ Big M b) : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
  classical
  obtain ⟨i₀⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  obtain ⟨e₁, m₁, h1, F₁, ord₁, card₁⟩ := full_path G h2 hψ hB
  have range : 5 ≤ h ∧ (2 * φ ≤ μ ∨ 6 ≤ h) := by
    rcases hr with ⟨hφ, hh⟩ | h20
    · exact ⟨hh, Or.inl hφ⟩
    have h6 : 6 ≤ h := by
      by_contra hlt
      have h7 : Fintype.card B ≤ 4 := by omega
      have := Nat.mul_le_mul h7 (by omega : h ≤ 5)
      omega
    exact ⟨by omega, Or.inr h6⟩
  have h5' : (5 : ℝ) ≤ h := by exact_mod_cast range.1
  have s0 : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi P.mu (by
    have := mul_le_mul_of_nonneg_right h5' P.mu.le; have := P.sum; have := P.ph; have := P.mu; linarith)
  have pp : ∀ k, 1 ≤ k → k < h → 0 < pk h μ φ k := fun k h7 h8 => pk_pos P h2 h7 h8
  -- the largest value over all full paths
  have fin : ∀ i, {r : ℝ | ∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ e k = i ∧ r = pk h μ φ k}.Finite := fun i => by
    refine ((Finset.range h).image fun k => pk h μ φ k).finite_toSet.subset ?_
    rintro r ⟨e, m, k, hm, F', h7, h8, -, rfl⟩
    have := F'.order G h2 hψ hm
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have ex : ∀ i, ∃ r : ℝ, (∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ e k = i ∧ r = pk h μ φ k) ∧ ∀ e m k, 1 ≤ m → Full M e m → 1 ≤ k → k ≤ m + 1 → e k = i → pk h μ φ k ≤ r := fun i => by
    obtain ⟨k, h7, h8, h9⟩ := F₁.all G (by omega) i
    obtain ⟨r, hr, hmax⟩ := Set.exists_max_image _ id (fin i) ⟨_, e₁, m₁, k, by omega, F₁, h7, h8, h9, rfl⟩
    exact ⟨r, hr, fun e m k a1 a2 a3 a4 a5 => hmax _ ⟨e, m, k, a1, a2, a3, a4, a5, rfl⟩⟩
  choose y yr ym using ex
  have strict : ∀ i, 2 * y i < ∑ j, N i j * y j := fun i => by
    obtain ⟨e, m, k, hm, F', h7, h8, h9, hy⟩ : ∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ 2 * k ≤ h ∧ e k = i ∧ y i = pk h μ φ k := by
      obtain ⟨e, m, k, hm, F', h7, h8, h9, hy⟩ := yr i
      have o := F'.order G h2 hψ hm
      rcases Nat.lt_or_ge h (2 * k) with h10 | h10
      · refine ⟨fun k => e (m + 2 - k), m, h - k, hm, F'.rev hm, by omega, by omega, ?_, ?_⟩
        · show e (m + 2 - (h - k)) = i
          rw [show m + 2 - (h - k) = k by omega]; exact h9
        · rw [hy, pk_symm P (by omega)]
      · exact ⟨e, m, k, hm, F', h7, h10, h9, hy⟩
    have o := F'.order G h2 hψ hm
    have row := F.arm e m F'.1 k h7 (by omega) h8 y
    rw [h9] at row
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have t1 := ym _ e m (k + 1 + 1) hm F' (by omega) (by omega) rfl
    have t3 := ym _ e m 1 hm F' le_rfl (by omega) rfl
    have t4 := ym _ (fun k => st (e k)) m 1 hm (F'.star F.star F.stst) le_rfl (by omega) rfl
    have p1 := P.sinE (j := k) (by omega)
    have p2 := P.sinE (j := k + 1) (by omega)
    have p3 := P.sinE (j := k + 2) (by omega)
    have hrec := pk_rec h μ φ k
    have hone := pk_gain P hle range.1 range.2
    push_cast at p2 p3 row
    rw [show (k : ℝ) + 1 - 1 = k by ring, show (k : ℝ) + 1 + 1 = k + 2 by ring] at row
    have t2 : Real.sin (((k : ℝ) + 2) * μ + φ) * pk h μ φ k ≤ if 1 ≤ k then Real.sin (((k : ℝ) + 2) * μ + φ) * y (e k) else 0 := by
      by_cases h10 : 1 ≤ k
      · rw [ite_eq_left h10]
        exact mul_le_mul_of_nonneg_left (ym _ e m k hm F' (by omega) (by omega) rfl) p3.le
      · rw [ite_eq_right h10, show k = 0 by omega, pk_zero, mul_zero]
    have u1 := mul_le_mul_of_nonneg_left t1 p1.le
    have u3 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) s0.le
    refine lt_of_mul_lt_mul_left ?_ p2.le
    rw [row, hy]
    rw [show k + 1 + 1 = k + 2 from rfl] at u1 ⊢
    linarith
  refine ⟨y, i₀, fun i => ?_, fun i => (strict i).le, strict i₀⟩
  obtain ⟨e, m, k, hm, F', h7, h8, -, hy⟩ := yr i
  have o := F'.order G h2 hψ hm
  rw [hy]; exact (pp k h7 (by omega)).le

/-- A labelled edge and a simple edge exhaust the squared row budget. -/
theorem only_two (G : Dg M v (2 * Real.cos ψ)) {b a q : B}
    (ha : Gm M b a = 1) (hq : 2 ≤ Gm M b q ^ 2)
    (j : B) (ja : j ≠ a) (jq : j ≠ q) : Gm M b j = 0 := by
  have aq : a ≠ q := by intro e; rw [← e, ha] at hq; norm_num at hq
  by_contra bad
  have cap := D3 (M := M) b aq ja.symm jq.symm
  rw [ha] at cap
  linarith only [hq, cap, G.D_lt b, pow_le_pow_left₀ zero_le_one (G.one_le bad) 2]

/-- At equality in the squared row bound each adjacent node is terminal. -/
theorem saturated (G : Dg M v (2 * Real.cos ψ)) {b : B}
    (eq : (2 * Real.cos ψ) ^ 2 ≤ Dq M b) (i : B) (hi : Gm M b i ≠ 0)
    (j : B) (ne : j ≠ b) : Gm M i j = 0 := by
  have gi := G.one_le hi
  have u := G.cap1 b i
  have w : 2 * Real.cos ψ * v i ≤ Gm M i b * v b := by
    rw [G.symm i b]
    refine le_of_mul_le_mul_left ?_ (show 0 < Gm M b i by linarith)
    linarith only [u, mul_le_mul_of_nonneg_right eq (G.pos b).le]
  have s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j,b} : Finset B))
    (fun k _ _ => mul_nonneg (G.nn i k) (G.pos k).le)
  rw [Finset.sum_pair ne, G.eig] at s
  by_contra bad
  have pos := mul_pos (lt_of_le_of_ne (G.nn i j) (Ne.symm bad)) (G.pos j)
  linarith only [s,w,pos]

/-- The two terminal eigenvector equations determine the squared
eigenvalue. Together with the reflection bound this forces h ≥ 10. -/
theorem short_terminal (G : Dg M v (2 * Real.cos ψ)) (F : AF h μ φ ψ)
    (h20 : 20 < Fintype.card B * h) {b a q : B}
    (ha : Gm M b a = 1) (hq : 2 ≤ Gm M b q ^ 2)
    (ta : ∀ j, j ≠ b → Gm M a j = 0)
    (tq : ∀ j, j ≠ b → Gm M q j = 0) : 10 ≤ h := by
  have aq : a ≠ q := by intro e; rw [← e, ha] at hq; norm_num at hq
  have only := only_two G ha hq
  have all := G.conn {a, b, q} ⟨a, by simp⟩ (by
    intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    rcases hi with rfl | rfl | rfl
    · right; left; by_contra n; exact hj (ta j n)
    · by_contra n; push Not at n; exact hj (only j n.1 n.2.2)
    · right; left; by_contra n; exact hj (tq j n))
  have count : Fintype.card B ≤ 3 := by
    have u : Fintype.card B ≤ ({a, b, q} : Finset B).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card fun x _ => by have := all x; simpa using this
    exact u.trans Finset.card_le_three
  have l : 6 < h := by have := Nat.mul_le_mul_right h count; omega
  have E : 2 * Real.cos ψ * v q = Gm M b q * v b := by
    rw [← G.eig, G.symm b q]
    exact Finset.sum_eq_single b (fun j _ hj => by rw [tq j hj, zero_mul]) (fun ht => absurd (Finset.mem_univ b) ht)
  have A : 2 * Real.cos ψ * v a = v b := by
    rw [← G.eig, Finset.sum_eq_single b (fun j _ hj => by rw [ta j hj, zero_mul])
        (fun ht => absurd (Finset.mem_univ b) ht), G.symm a b, ha, one_mul]
  have C : 2 * Real.cos ψ * v b = v a + Gm M b q * v q := by
    rw [← G.eig, Finset.sum_eq_add a q aq (fun j _ hj => by rw [only j hj.1 hj.2, zero_mul])
        (fun ht => absurd (Finset.mem_univ _) ht) (fun ht => absurd (Finset.mem_univ _) ht), ha, one_mul]
  have eig : (2 * Real.cos ψ) ^ 2 = 1 + Gm M b q ^ 2 := by
    refine mul_right_cancel₀ (G.pos b).ne' ?_
    linear_combination (2 * Real.cos ψ) * C + A + Gm M b q * E
  have hp := Real.pi_pos
  have ps := F.ψ0
  have he := F.hψ
  have h6 : (6 : ℝ) < h := by exact_mod_cast l
  have lower : 3 < (2 * Real.cos ψ) ^ 2 := by
    have c := Real.cos_lt_cos_of_nonneg_of_le_pi ps.le (show Real.pi / 6 ≤ Real.pi by linarith)
      (by nlinarith : ψ < Real.pi / 6)
    rw [Real.cos_pi_div_six] at c
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have sq : Gm M b q ^ 2 = Gm M b q + 1 := by
    rcases G.val b q with w | w | w | w
    · rw [w.1] at hq; norm_num at hq
    · rw [w.1] at hq; norm_num at hq
    · linarith [w.1]
    · exact w.1
  by_contra bad
  have hh : (h : ℝ) < 10 := by exact_mod_cast (by omega : h < 10)
  have u := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi / 5 by linarith)
    (show 2 * ψ ≤ Real.pi by linarith [F.ψ6]) (by nlinarith)
  rw [Real.cos_pi_div_five] at u
  rw [mul_pow, Real.cos_sq] at eig
  have g := G.nn b q
  have z : 0 < ((1 + √5) / 2 - Gm M b q) * (Gm M b q + (√5 - 1) / 2) :=
    mul_pos (by linarith) (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5])
  linarith only [z, sq, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem small_simple (G : Dg M v (2 * Real.cos ψ)) (F : AF h μ φ ψ)
    (h20 : 20 < Fintype.card B * h) (hev : h % 2 = 0) (small : h < 8)
    {b : B} (hb : Big M b) (j : B) : Gm M b j = 0 ∨ Gm M b j = 1 := by
  have h6 : (6 : ℝ) ≤ h := F.h6
  have hn : 6 ≤ h := by exact_mod_cast h6
  have k : (2 * Real.cos ψ) ^ 2 ≤ Dq M b := by
    have hp := F.hψ
    rw [show h = 6 by omega] at hp
    push_cast at hp
    rw [show ψ = Real.pi / 6 by linarith, Real.cos_pi_div_six]
    unfold Big at hb
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  by_contra bad
  push Not at bad
  obtain ⟨a, ha⟩ := G.big_nbr hb
  have u := short_terminal G F h20 ha ((G.cases bad.1).resolve_left bad.2)
    (saturated G k a (by rw [ha]; norm_num)) (saturated G k j bad.1)
  omega
set_option maxHeartbeats 5000000 in
/-- **the case with a big node** -/
theorem arm_vector {N : Matrix B B ℝ} (G : Dg M v (2 * Real.cos ψ)) (F : NfM M h μ φ ψ v st N) (h2 : 2 ≤ h) (P : Par h μ φ) (hle : φ ≤ μ) (hr : 2 * φ ≤ μ ∨ 20 < Fintype.card B * h) (hψ : (h : ℝ) * ψ = Real.pi)
    (hb0 : ∃ b, Big M b) : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
  classical
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [ψe]
  obtain ⟨b₀, hb₀⟩ := hb0
  have bdom : ∀ b, Big M b → ∀ j, F13.OddJoined M b j → v j ≤ v b := fun b hb j hj => by
    rcases G.big_max hb hj with h | h
    · exact (congrArg v h).le
    · exact h.le
  have bst : ∀ b, Big M b → st b = b := fun b hb => by
    rcases G.big_max hb (F.cnj b) with h | h
    · exact h
    · rw [F.vst] at h; exact absurd h (lt_irrefl _)
  have hev : h % 2 = 0 := F.par b₀ (bst b₀ hb₀)
  -- the simple neighbours of a big node are ends of arms
  have nbr : ∀ b a, Big M b → Gm M b a = 1 → ∃ (e : ℕ → B) (m : ℕ), 1 ≤ m ∧ Arm M e m ∧ e m = a ∧ e (m + 1) = b ∧ 2 * m + 4 ≤ h := by
    intro b a hb hab
    have hab' : Gm M a b = 1 := by rw [G.symm]; exact hab
    have ha := G.big_simple hb hab
    obtain ⟨e, m, k, h1, hk, hek, A, hB⟩ := G.arm_big h2 kap hb₀ ha (G.simp_of ha hab')
    have row := A k h1 hk b
    rw [hek, hab'] at row
    have h3 : b = e (k + 1) := by
      by_contra h4
      rw [ite_eq_right h4, zero_add] at row
      by_cases h5 : 2 ≤ k ∧ b = e (k - 1)
      · exact A.Dle G (k := k - 1) (by omega) (by omega) (h5.2 ▸ hb)
      · rw [ite_eq_right h5] at row; norm_num at row
    have h4 : k = m := by
      by_contra h5
      exact A.Dle G (k := k + 1) (by omega) (by omega) (h3 ▸ hb)
    subst h4
    exact ⟨e, k, h1, A, hek, h3.symm, A.len G h2 kap h1 hB⟩
  have h6 : 6 ≤ h := by
    obtain ⟨a, ha⟩ := G.big_nbr hb₀
    obtain ⟨e, m, h1, -, -, -, h3⟩ := nbr b₀ a hb₀ ha
    omega
  have Q := mkAF P hψ h6 hle
  have s0 := Q.sμ; have c0 := Q.cμ; have S0 := Q.sψ
  -- the largest value over all arms
  have fin : ∀ i, {r : ℝ | ∃ e m k, 1 ≤ k ∧ k ≤ m ∧ Arm M e m ∧ Big M (e (m + 1)) ∧ e k = i ∧ r = v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1))}.Finite := fun i => by
    refine ((Finset.univ ×ˢ (Finset.range h ×ˢ Finset.range h)).image fun x : B × ℕ × ℕ => v x.1 * (ar μ φ x.2.2 / ar μ φ (x.2.1 + 1))).finite_toSet.subset ?_
    rintro r ⟨e, m, k, h1, hk, A, -, -, rfl⟩
    have := A.lt G h2 kap
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e (m + 1), m, k), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_range.2 (by show m < h; omega), Finset.mem_range.2 (by show k < h; omega)⟩⟩, rfl⟩)
  have ex : ∀ i, ∃ r : ℝ, (Big M i → r = v i) ∧
      (¬ Big M i → Simp M i → (∃ e m k, 1 ≤ k ∧ k ≤ m ∧ Arm M e m ∧ Big M (e (m + 1)) ∧ e k = i ∧ r = v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1))) ∧
        ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → Big M (e (m + 1)) → e k = i → v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1)) ≤ r) ∧
      (¬ Big M i → ¬ Simp M i → r = v i) := fun i => by
    by_cases hB : Big M i
    · exact ⟨v i, fun _ => rfl, fun h => absurd hB h, fun h => absurd hB h⟩
    by_cases hS : Simp M i
    · obtain ⟨e, m, k, h1, hk, hek, A, hB'⟩ := G.arm_big h2 kap hb₀ hB hS
      obtain ⟨r, hr, hmax⟩ := Set.exists_max_image _ id (fin i) ⟨_, e, m, k, h1, hk, A, hB', hek, rfl⟩
      exact ⟨r, fun h => absurd h hB, fun _ _ => ⟨hr, fun e m k h1 hk A hB' hek => hmax _ ⟨e, m, k, h1, hk, A, hB', hek, rfl⟩⟩, fun _ h => absurd hS h⟩
    · exact ⟨v i, fun h => absurd h hB, fun _ h => absurd h hS, fun _ _ => rfl⟩
  choose y yB yS yL using ex
  have yA : ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → Big M (e (m + 1)) → v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1)) ≤ y (e k) := fun e m k h1 hk A hB =>
    (yS _ (A.Dle G h1 hk) (G.simp_of (A.Dle G h1 hk) (A.one G h1 hk))).2 e m k h1 hk A hB rfl
  have vA : ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → v (e k) * Real.sin (((m : ℝ) + 1) * ψ) = v (e (m + 1)) * Real.sin ((k : ℝ) * ψ) := fun e m k h1 hk A => by
    have a1 := A.sin G kap k h1 (by omega)
    have a2 := A.sin G kap (m + 1) (by omega) le_rfl
    rw [← ψe] at a1 a2
    push_cast at a2
    refine mul_right_cancel₀ S0.ne' ?_
    linear_combination Real.sin (((m : ℝ) + 1) * ψ) * a1 - Real.sin ((k : ℝ) * ψ) * a2
  have Sm : ∀ m, 2 * m + 4 ≤ h → 0 < Real.sin (((m : ℝ) + 1) * ψ) := fun m hm => by
    have := sψ_pos hψ (j := m + 1) (by omega) (by omega)
    push_cast at this; exact this
  have yV : ∀ i, v i ≤ y i := fun i => by
    by_cases hi : Big M i
    · exact (yB i hi).ge
    by_cases hs : Simp M i
    · obtain ⟨e, m, k, h1, hk, hek, A, hB⟩ := G.arm_big h2 kap hb₀ hi hs
      have len := A.len G h2 kap (by omega) hB
      have a1 := yA e m k h1 hk A hB
      have a2 := vA e m k h1 hk A
      have a3 := quot_anti P hle Q (k := k) (n := m + 1) h1 (by omega) (by omega)
      push_cast at a3
      have bm := ar_pos P Q (j := m + 1) (by omega) (by omega)
      rw [← hek]
      refine le_trans ?_ a1
      refine le_of_mul_le_mul_right ?_ (Sm m len)
      rw [a2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (G.pos _).le
      rw [div_mul_eq_mul_div, le_div_iff₀ bm]; linarith
    · exact (yL i hi hs).ge
  have y0 : ∀ j, 0 ≤ y j := fun j => (G.pos j).le.trans (yV j)
  -- the rows of the arm nodes
  have simple_row : ∀ i, ¬ Big M i → Simp M i → 2 * y i ≤ ∑ j, N i j * y j := by
    intro i hi hs
    obtain ⟨⟨e, m, k, h1, hk, A, hB, hek, hy⟩, -⟩ := yS i hi hs
    have len := A.len G h2 kap (by omega) hB
    have row := F.arm e m A k h1 hk (by omega) y
    rw [hek] at row
    have bm := ar_pos P Q (j := m + 1) (by omega) (by omega)
    obtain ⟨R, hR⟩ : ∃ R, R = v (e (m + 1)) / ar μ φ (m + 1) := ⟨_, rfl⟩
    have val : ∀ k, 1 ≤ k → k ≤ m + 1 → R * ar μ φ k ≤ y (e k) := fun k a1 a2 => by
      rcases (by omega : k ≤ m ∨ k = m + 1) with a3 | rfl
      · have := yA e m k a1 a3 A hB
        rw [hR, div_mul_eq_mul_div, mul_div_assoc]; exact this
      · rw [yB _ hB, hR, div_mul_cancel₀ _ bm.ne']
    have val' : R * ar μ φ 1 ≤ y (st (e 1)) := by
      have a1 : v (st (e (m + 1))) * (ar μ φ 1 / ar μ φ (m + 1)) ≤ y (st (e 1)) :=
        yA (fun k => st (e k)) m 1 le_rfl (by omega) (A.star F.star F.stst) (by show Big M (st (e (m + 1))); rw [bst _ hB]; exact hB)
      rw [F.vst] at a1
      rw [hR, div_mul_eq_mul_div, mul_div_assoc]; exact a1
    have hy' : y i = R * ar μ φ k := by rw [hy, hR, div_mul_eq_mul_div, mul_div_assoc]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have p1 := P.sinE (j := k) (by omega)
    have p2 := P.sinE (j := k + 1) (by omega)
    have p3 := P.sinE (j := k + 2) (by omega)
    have hrec := ar_rec μ φ k
    push_cast at p2 p3 row
    rw [show (k : ℝ) + 1 - 1 = k by ring, show (k : ℝ) + 1 + 1 = k + 2 by ring] at row
    have t2 : Real.sin (((k : ℝ) + 2) * μ + φ) * (R * ar μ φ k) ≤ if 1 ≤ k then Real.sin (((k : ℝ) + 2) * μ + φ) * y (e k) else 0 := by
      by_cases h10 : 1 ≤ k
      · rw [ite_eq_left h10]
        exact mul_le_mul_of_nonneg_left (val k (by omega) (by omega)) p3.le
      · rw [ite_eq_right h10, show k = 0 by omega]; unfold ar; rw [gs_zero, mul_zero, mul_zero]
    have u1 := mul_le_mul_of_nonneg_left (val (k + 1 + 1) (by omega) (by omega)) p1.le
    have u3 := mul_le_mul_of_nonneg_left (add_le_add (val 1 le_rfl (by omega)) val') s0.le
    refine le_of_mul_le_mul_left ?_ p2
    rw [row, hy']
    have rR := congrArg (fun z => R * z) hrec
    rw [show k + 1 + 1 = k + 2 from rfl] at u1 ⊢
    linarith
  -- the rows of the leaves at a multiple edge
  have leaf_row : ∀ q, ¬ Big M q → ¬ Simp M q → 2 * y q ≤ ∑ j, N q j * y j := by
    intro q hq hs
    obtain ⟨p, hp2, hp0, hpB⟩ := G.leaf hq hs
    obtain ⟨a, hpa⟩ := G.big_nbr hpB
    obtain ⟨e, m, hm, A, hem, hep, len⟩ := nbr p a hpB hpa
    have g0 : 0 < Gm M q p := lt_of_le_of_ne (G.nn q p) fun h => by rw [← h] at hp2; norm_num at hp2
    have hval : Gm M q p ^ 2 = 2 ∨ Gm M q p ^ 2 = Gm M q p + 1 := by
      rcases G.val q p with h | h | h | h
      · rw [h.1] at hp2; norm_num at hp2
      · rw [h.1] at hp2; norm_num at hp2
      · exact Or.inl h.1
      · exact Or.inr h.1
    have gp : 2 ≤ Gm M p q ^ 2 := by rwa [G.symm]
    have only : ∀ j, j ≠ e m → j ≠ q → Gm M (e (m + 1)) j = 0 := by
      rw [hem, hep]
      exact only_two G hpa gp
    have large : 2 * φ ≤ μ ∨ 10 ≤ h ∨ 2 ≤ m := by
      rcases hr with higher | count
      · exact Or.inl higher
      right
      by_cases long : 2 ≤ m
      · exact Or.inr long
      have ma : m = 1 := by omega
      have ta : ∀ j, j ≠ p → Gm M a j = 0 := by
        intro j hj
        have u := A m hm le_rfl j
        rw [hem, hep, ite_eq_right hj, ite_eq_right (by omega : ¬ (2 ≤ m ∧ j = e (m - 1))), add_zero] at u
        exact u
      exact Or.inl (short_terminal G Q count hpa gp ta hp0)
    have hB' : Big M (e (m + 1)) := by rw [hep]; exact hpB
    have bm := ar_pos P Q (j := m + 1) (by omega) (by omega)
    obtain ⟨gain, g1, g2, ge⟩ := terminal_gain P hle Q hm len large
    have v1 := vA e m 1 le_rfl hm A
    push_cast at v1
    rw [one_mul] at v1
    have gn : (1 + gain) * v (e 1) ≤ v (e (m + 1)) * (ar μ φ 1 / ar μ φ (m + 1)) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos (Sm m len) bm)
      have e1 : v (e (m + 1)) * (ar μ φ 1 / ar μ φ (m + 1)) * (Real.sin (((m : ℝ) + 1) * ψ) * ar μ φ (m + 1)) = v (e (m + 1)) * (ar μ φ 1 * Real.sin (((m : ℝ) + 1) * ψ)) := by
        field_simp
      rw [e1]
      have := mul_le_mul_of_nonneg_left ge (G.pos (e (m + 1))).le
      refine le_trans (le_of_eq ?_) this
      linear_combination (1 + gain) * ar μ φ (m + 1) * v1
    have y1 := yA e m 1 le_rfl hm A hB'
    have y2 : v (st (e (m + 1))) * (ar μ φ 1 / ar μ φ (m + 1)) ≤ y (st (e 1)) :=
      yA (fun k => st (e k)) m 1 le_rfl hm (A.star F.star F.stst) (by show Big M (st (e (m + 1))); rw [bst _ hB']; exact hB')
    rw [F.vst] at y2
    have R := F.leaf e m q (Gm M q p) A hm len g0 (by rw [hep]) (by rw [hep]; exact hp0) (by rw [hep, hem]; exact hpa) only hval y yV _ g1 (gn.trans y1) (by rw [F.vst]; exact gn.trans y2)
    rw [yL q hq hs]
    refine le_trans ?_ R
    exact mul_le_mul_of_nonneg_right (by linarith) (G.pos q).le
  -- the rows of the big nodes
  have big_row : ∀ b, Big M b → 2 * y b < ∑ j, N b j * y j := by
    intro b hb
    have pb := G.pos b
    have D' := F.dom hev b (bdom b hb)
    obtain ⟨a, ha⟩ := G.big_nbr hb
    have inc : ∀ j, Gm M b j = 1 → credit μ φ ψ * v b < N b j * (y j - v j) := by
      intro a ha
      obtain ⟨e, m, hm, A, hem, hb', len⟩ := nbr b a hb ha
      have a1 := yA e m m hm le_rfl A (by rw [hb']; exact hb)
      have a2 := vA e m m hm le_rfl A
      rw [hem, hb'] at a1 a2
      have a3 : v a = v b * (Real.sin ((m : ℝ) * ψ) / Real.sin (((m : ℝ) + 1) * ψ)) := by rw [← mul_div_assoc, eq_div_iff (Sm m len).ne']; exact a2
      have g := mul_lt_mul_of_pos_left (gain_big P hle Q hm len) pb
      have t2 := mul_le_mul_of_nonneg_right (D' a) (sub_nonneg.2 (yV a))
      rw [ha, mul_one] at t2
      have t3 := mul_le_mul_of_nonneg_left (show v b * (ar μ φ m / ar μ φ (m + 1)) - v a ≤ y a - v a by linarith) c0.le
      rw [a3] at t2 t3 ⊢
      linarith only [g,t2,t3]
    have diff : ∑ j, N b j * y j - ∑ j, N b j * v j = ∑ j, N b j * (y j - v j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have nn : ∀ j, 0 ≤ N b j * (y j - v j) := fun j =>
      mul_nonneg (F.nn b j) (sub_nonneg.2 (yV j))
    suffices loss : FANRAD.lam μ ψ * v b < ∑ j, N b j * (y j - v j) by
      rw [yB b hb]
      linarith only [F.per b, diff, loss]
    by_cases good : FANRAD.lam μ ψ ≤ credit μ φ ψ
    · have part := Finset.single_le_sum (f := fun j => N b j * (y j - v j))
        (fun j _ => nn j) (Finset.mem_univ a)
      exact (mul_le_mul_of_nonneg_right good pb.le).trans_lt ((inc a ha).trans_le part)
    have small : h < 8 := lt_of_not_ge (fun u => good (Q.fullCredit hle u))
    have h20 := hr.resolve_left fun higher => good (by
      linarith only [Q.extra (Or.inl higher) hle, Q.lam_pos])
    have simple := small_simple G Q h20 hev small hb
    have sum : Dq M b * (credit μ φ ψ * v b) < ∑ j, N b j * (y j - v j) := by
      unfold Dq
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
      · rcases simple j with z | z
        · rw [z, zero_pow (by decide : 2 ≠ 0), zero_mul]; exact nn j
        · rw [z, one_pow, one_mul]; exact (inc j z).le
      · rw [ha, one_pow, one_mul]; exact inc a ha
    have u := Q.halfCredit hle
    have cp : 0 < credit μ φ ψ := by linarith only [u,Q.lam_pos]
    have t := mul_le_mul_of_nonneg_right hb (mul_pos cp pb).le
    linarith only [t, sum, mul_le_mul_of_nonneg_right u pb.le, mul_pos cp pb]
  refine ⟨y, b₀, y0, fun i => ?_, big_row b₀ hb₀⟩
  by_cases hB : Big M i
  · exact (big_row i hB).le
  by_cases hS : Simp M i
  · exact simple_row i hB hS
  · exact leaf_row i hB hS

end Test

/-! ## The matrix `N(μ, φ)` has the facts of the test vector -/

section Rows
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {μ φ : ℝ} (P0 : Par χ.order μ φ) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ μ φ ω N)

include hM hN in
theorem N_data (i : B) : ∃ s X b, bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧ CarrierAt cs χ ω (s + 1) i X b ∧ ∀ j, N i j = entM cs χ μ φ ω (s + 1) X b i j := by
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  obtain ⟨X, b, C, hX⟩ := hN i (s + 1) h3 (by omega)
  exact ⟨s, X, b, h1, h2, h3, C, hX⟩

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include P0 hω hM hN hv he hs1 hs2 in
/-- all facts together -/
theorem mkNfM : NfM M χ.order μ φ (Real.pi / χ.order) v st N where
  per i := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have e : ∑ j, N i j * v j = ∑ j, entM cs χ μ φ ω (s + 1) X b i j * v j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    have := gain_row hω hM P0 hv he C hi hs hs' (fun j => le_rfl) le_rfl (fun x _ => by rw [add_zero, one_mul])
    rw [e]; rwa [mul_zero, add_zero] at this
  dom hev i hdom j := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have hD := FANRAD.dom_times hω hM hv he C hi hs hs' fun j hj => hdom j (FANRAD.orbit_odd (cs := cs) hj)
    obtain ⟨n, hn⟩ : ∃ n, χ.order = 2 * n := ⟨χ.order / 2, by omega⟩
    have hn' : (χ.order : ℝ) = 2 * n := by rw [hn]; push_cast; ring
    have hL := P0.sum
    rw [hn'] at hL
    rw [hX j]
    refine ent_low P0 hω hM C hi hs hs' (fun x hx => ?_) j
    have h3 := hD x hx
    have h4 : x.1 + n = s + 1 := by omega
    have h5 : (x.1 : ℝ) + n = s + 1 := by exact_mod_cast h4
    rw [tu_succ, show (s : ℝ) + 1 - x.1 = n by linarith]; linarith
  arm e m A k h1 hk hkh y := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN (e k)
    have E : ∑ j, N (e k) j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b (e k) j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [E]; exact arm_row P0 hω hM hs1 hs2 A h1 hk hkh C hi hs hs' y
  leaf e a q g A ha len g0 hg hq hpa hp hval y hy G G0 h1 h2 := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN q
    have E : ∑ j, N q j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b q j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    obtain ⟨X', b', C', hX'⟩ := leaf_carrier hω hM hs1 hs2 A ha g0 hg hq hpa hp hval len hi hs'
    obtain ⟨hXX, -⟩ := carrier_unique hω hM hi hs C' C
    rw [E]
    refine gain_row hω hM P0 hv he C hi hs hs' hy G0 fun x hx => ?_
    rcases hX' x (by rw [hXX]; exact hx) with h | h
    · rw [h]; exact h1
    · rw [h]; exact h2
  nn i j := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    rw [hX j]; exact (ent_nonneg P0 hω hM C hi hs hs' j).1
  star := FANRAD.Gm_star hω hs1 hs2
  stst := st_st hω hs1 hs2
  vst := FANRAD.v_star hω hs1 hs2 he (ord_pos cs χ)
  cnj i := by
    obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
    refine FANRAD.orbit_odd (cs := cs) ⟨(xw cs χ q)⁻¹ * xw cs χ (q + χ.order), Or.inr ?_⟩
    have h1 : ϱ (xw cs χ (q + χ.order)) (simpleRoot i) = -ϱ (xw cs χ q) (simpleRoot (st i)) := rt_star cs χ hω hs1 hs2 i q hq
    rw [F16.Glue.geometricRepresentation_mul_apply, h1, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
  par i hi := by have := hs1 i; rw [hi] at this; omega

include P0 hω hM hN in
theorem N_pos : (∀ i j, 0 ≤ N i j) ∧ ∀ i j, i ≠ j → M i j ≠ 2 → 0 < N i j := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i <;> rw [hX j]
  · exact (ent_nonneg P0 hω hM C hi hs hs' j).1
  · exact (ent_nonneg P0 hω hM C hi hs hs' j).2


end Rows
end Part4

/-! ## Part 5. The places of the carriers and the places of the fan -/

section Part5
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-! ## The places of the carriers and the places of the fan -/

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

theorem gT_xw (q : ℕ) : HXT190.gT χ (q : ℤ) = xw cs χ q := by
  induction q with
  | zero =>
    have h := HXT190.gT_succ χ 0
    have h1 : HXT190.gT χ (0 + 1) = 1 := by norm_num [HXT190.gT]
    rw [h1] at h
    have h2 : χ.prod false * χ.prod false = 1 := F44.Bridge.prod_mul_self cs χ false
    show HXT190.gT χ 0 = χ.prod false
    have h3 : HXT190.gT χ 0 * χ.prod false = 1 := by rw [h]; rfl
    calc HXT190.gT χ 0 = HXT190.gT χ 0 * (χ.prod false * χ.prod false) := by rw [h2, mul_one]
      _ = χ.prod false := by rw [← mul_assoc, h3, one_mul]
  | succ q ih =>
    rw [Nat.cast_succ, HXT190.gT_succ, ih]
    show xw cs χ q * _ = xw cs χ q * χ.prod _
    congr 2
    exact decide_eq_decide.2 (by omega)

end Bridge
end Part5
section Part8
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {μ φ : ℝ} {ω : B → B →₀ ℝ}

/-- the row does not change if all times grow by `2` -/
theorem entM_up (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : entM cs χ μ φ ω (t + 2) (X.image up) b i j = entM cs χ μ φ ω t X (fun x => b (up x)) i j := by
  have e0 : ∀ x : ℕ × B, tu μ φ (t + 2) (up x) = tu μ φ t x := fun x => by unfold tu up; push_cast; ring
  unfold entM
  rw [Finset.sum_image up_inj.injOn, Finset.sum_filter, Finset.sum_filter, Finset.sum_image up_inj.injOn]
  simp only [e0]
  have e3 : ∀ x : ℕ × B, ⟪rt cs χ (t + 2, j), lv cs χ ω (up x)⟫ = ⟪rt cs χ (t, j), lv cs χ ω x⟫ := fun x => by
    rw [lv_up, show ((t + 2, j) : ℕ × B) = up (t, j) from rfl, rt_up, F16.Glue.geometricForm_geometricRepresentation]
  simp only [e3]
  rfl

theorem entM_congr {t : ℕ} {X : Finset (ℕ × B)} {b b' : ℕ × B → ℝ} (h : ∀ x ∈ X, b x = b' x) (i j : B) : entM cs χ μ φ ω t X b i j = entM cs χ μ φ ω t X b' i j := by
  unfold entM
  rw [Finset.sum_congr rfl fun x hx => by rw [h x hx], Finset.sum_congr (s₁ := X.filter fun x => x.2 = j) rfl fun x hx => by rw [h x (Finset.mem_filter.1 hx).1]]

variable (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem rowM_all {i : B} {t : ℕ} (ht : 1 ≤ t) {X₀ : Finset (ℕ × B)} {b₀ : ℕ × B → ℝ} (C₀ : CarrierAt cs χ ω t i X₀ b₀) (k : ℕ) :
    ∃ X b, CarrierAt cs χ ω (t + 2 * k) i X b ∧ ∀ j, entM cs χ μ φ ω t X₀ b₀ i j = entM cs χ μ φ ω (t + 2 * k) X b i j := by
  induction k with
  | zero => exact ⟨X₀, b₀, C₀, fun j => rfl⟩
  | succ k ih =>
    obtain ⟨X, b, C, he⟩ := ih
    have hb : (fun x : ℕ × B => (fun y : ℕ × B => b (y.1 - 2, y.2)) (up x)) = b := by
      funext x; show b (x.1 + 2 - 2, x.2) = b x; rw [Nat.add_sub_cancel]
    rw [show t + 2 * (k + 1) = t + 2 * k + 2 by ring]
    exact ⟨X.image up, fun y => b (y.1 - 2, y.2), (carrier_up (by omega) _ _).2 (by rw [hb]; exact C), fun j => by rw [entM_up, hb]; exact he j⟩

include hω hM in
/-- **there is exactly one matrix `N(μ, φ)`** -/
theorem angle_unique (μ φ : ℝ) : ∃! N : Matrix B B ℝ, IsAngleMatrix cs χ μ φ ω N := by
  classical
  choose s s1 s2 s3 using first cs χ hM
  choose X₀ b₀ C₀ using fun i => carrier_ex hω hM (s1 i) (s2 i) (s3 i)
  refine ⟨fun i j => entM cs χ μ φ ω (s i + 1) (X₀ i) (b₀ i) i j, fun i t ht hp => ?_, fun N hN => ?_⟩
  · have h1 := s1 i; have h2 := s2 i; have h3 := s3 i; have h4 := bit_le χ i
    obtain ⟨k, rfl⟩ : ∃ k, t = s i + 1 + 2 * k := ⟨(t - (s i + 1)) / 2, by omega⟩
    exact rowM_all (by omega) (C₀ i) k
  · funext i j
    have h1 := s1 i; have h2 := s2 i; have h3 := s3 i
    obtain ⟨X, b, C, he⟩ := hN i (s i + 1) (by omega) (by omega)
    obtain ⟨h4, h5⟩ := carrier_unique hω hM h1 h2 C (C₀ i)
    rw [he j, ← h4]
    exact entM_congr h5 i j

end Main
end Part8
end FUSSNP
namespace FUSSARM

open F1 F16 FUSSPL
open FUSSRED (Cop)
open FANTRUNC (ip)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W]

/-- `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j`, and `Γ_ii = 0` -/
noncomputable def Gam (M : CoxeterMatrix B) (i j : B) : ℝ := if i = j then 0 else -ip M (simpleRoot i) (simpleRoot j)

end Defs

/-- `φ = π / (mh + 2)` (the angle of `ζ`) -/
noncomputable def ph (h m : ℕ) : ℝ := Real.pi / ((m : ℝ) * h + 2)
/-- `θ = m φ = mπ / (mh + 2)` -/
noncomputable def th (h m : ℕ) : ℝ := (m : ℝ) * Real.pi / ((m : ℝ) * h + 2)

/-! ### The set `X`, the numbers `q_x`, `p_ij`, `N_ij` -/

section Carrier
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The set `X` with the numbers `b_x`** for the time `t` and the node `i`: the elements of `X` are places at times in `[t - h, t + 1]`; they are lifts of different and pairwise
compatible labels, that is, `⟨d_x, l_y⟩ = 0` for all different `x, y ∈ X` with `t_x ≤ t_y` (two different places in a window of `h + 2` consecutive times are lifts of different labels);
`b_x > 0`; and `l_(t-1,i) - l_(t+1,i) = ∑_(x ∈ X) b_x l_x`. -/
structure Car (χ : Bicolouring cs) (t : ℤ) (i : B) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) : Prop where
  plc : ∀ x ∈ X, IsPl χ x
  win : ∀ x ∈ X, t - χ.order ≤ x.1 ∧ x.1 ≤ t + 1
  cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → ip M (dv χ x) (lv χ y) = 0
  pos : ∀ x ∈ X, 0 < b x
  eq : lv χ (t - 1, i) - lv χ (t + 1, i) = ∑ x ∈ X, b x • lv χ x

/-- `θ_x = k_x θ + φ`, `k_x = t - t_x` -/
noncomputable def tx (h m : ℕ) (t : ℤ) (x : ℤ × B) : ℝ := ((t - x.1 : ℤ) : ℝ) * th h m + ph h m

/-- `q_x = (sin θ / sin θ_x) b_x` -/
noncomputable def qx (h m : ℕ) (t : ℤ) (b : ℤ × B → ℝ) (x : ℤ × B) : ℝ := Real.sin (th h m) / Real.sin (tx h m t x) * b x

/-- `p_ij = cos θ Γ_ij - sin θ ∑_(x ∈ X) b_x cot θ_x ⟨d_(t,j), l_x⟩` (used for `j ∈ I_t`) -/
noncomputable def pij (χ : Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) : ℝ :=
  Real.cos (th χ.order m) * Gam M i j - Real.sin (th χ.order m) * ∑ x ∈ X, b x * Real.cot (tx χ.order m t x) * ip M (dv χ (t, j)) (lv χ x)

open Classical in
/-- `N_ij = p_ij + ∑ q_x`, the sum over the `x ∈ X` with the node `j`; here `p_ij` counts as `0` for `j ∉ I_t` -/
noncomputable def Nent (χ : Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) : ℝ :=
  (if IsPl χ (t, j) then pij χ m t X b i j else 0) + ∑ x ∈ X with x.2 = j, qx χ.order m t b x

/-- **`N` is the matrix `(N_ij)`**: for each node `i` and each `t` with `i ∈ I_(t-1)` the row `i` of `N` is given by the set `X` and the numbers `b_x` for `t` and `i` -/
def IsNM (χ : Bicolouring cs) (m : ℕ) (N : Matrix B B ℝ) : Prop :=
  ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → ∃ X b, Car χ t i X b ∧ ∀ j, N i j = Nent χ m t X b i j

end Carrier
end FUSSARM
namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- `2 ω_i` -/
noncomputable def om (M : CoxeterMatrix B) (i : B) : B →₀ ℝ := (2 : ℝ) • TWM.fundW M i

include cs in
theorem om_wt : IsFundamentalWeights M (om M) := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  intro i j
  have key : ∀ j : B, TWM.corootPair M (TWM.fundW M i) j = if j = i then 1 else 0 := by
    have h : ∃ x : B →₀ ℝ, ∀ j : B, TWM.corootPair M x j = if j = i then 1 else 0 := by
      refine ⟨(1 / 2 : ℝ) • ω i, fun j => ?_⟩
      unfold TWM.corootPair
      rw [F16.Glue.geometricForm_simpleRoot_self, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_comm, hω i j, smul_eq_mul]
      split_ifs <;> norm_num
    unfold TWM.fundW
    convert Classical.epsilon_spec h
  have h1 := key j
  unfold TWM.corootPair at h1
  rw [F16.Glue.geometricForm_simpleRoot_self, div_one] at h1
  unfold om
  rw [map_smul, smul_eq_mul, F16.Glue.geometricForm_comm]
  exact h1

theorem Fw_add (t k : ℤ) : FUSSPL.Fw χ (t + 2 * k) = (χ.prod false * χ.prod true) ^ k * FUSSPL.Fw χ t := by
  unfold FUSSPL.Fw
  rw [show (t + 2 * k) / 2 = k + t / 2 by omega, show (t + 2 * k) % 2 = t % 2 by omega, zpow_add, mul_assoc]

noncomputable def el (k : ℤ) : W := χ.prod false * (χ.prod false * χ.prod true) ^ k

theorem xw_el {k : ℤ} (q : ℕ) : xw cs χ q = el cs χ k * FUSSPL.Fw χ ((q : ℤ) - 2 * k) := by
  rw [← FUSSNP.gT_xw, FUSSFAN.gT_F]
  have h := Fw_add cs χ ((q : ℤ) - 2 * k) k
  rw [sub_add_cancel] at h
  rw [h]; unfold el; rw [mul_assoc]

/-- `(q, j) ↦ (q - 2k, j)` -/
def em (k : ℤ) (y : ℕ × B) : ℤ × B := ((y.1 : ℤ) - 2 * k, y.2)

omit [Fintype B] [DecidableEq B] in
theorem em_inj (k : ℤ) : Function.Injective (em k : ℕ × B → ℤ × B) := fun x y h => by
  have h1 : (x.1 : ℤ) - 2 * k = y.1 - 2 * k := congrArg Prod.fst h
  have h2 : x.2 = y.2 := (congrArg Prod.snd h : (em k x).2 = (em k y).2)
  exact Prod.ext (by omega) h2

theorem lv_em (k : ℤ) (y : ℕ × B) : FANRHO.lv cs χ (om M) y = (2 : ℝ) • ϱ (el cs χ k) (FUSSPL.lv χ (em k y)) := by
  unfold FANRHO.lv FUSSPL.lv om em
  rw [map_smul, xw_el cs χ (k := k), F16.Glue.geometricRepresentation_mul_apply]

theorem rt_em (k : ℤ) (y : ℕ × B) : FANRHO.rt cs χ y = ϱ (el cs χ k) (FUSSPL.dv χ (em k y)) := by
  unfold FANRHO.rt FUSSPL.dv em
  rw [xw_el cs χ (k := k), F16.Glue.geometricRepresentation_mul_apply]

theorem ip_em (k : ℤ) (x y : ℕ × B) : ip M (FUSSPL.dv χ (em k x)) (FUSSPL.lv χ (em k y)) = ⟪FANRHO.rt cs χ x, FANRHO.lv cs χ (om M) y⟫ := by
  rw [rt_em cs χ k, lv_em cs χ k, map_smul, F16.Glue.geometricForm_geometricRepresentation]; rfl

theorem ip_dd (k : ℤ) (x y : ℕ × B) : ip M (FUSSPL.dv χ (em k x)) (FUSSPL.dv χ (em k y)) = 2 * ⟪FANRHO.rt cs χ x, FANRHO.rt cs χ y⟫ := by
  rw [rt_em cs χ k, rt_em cs χ k, F16.Glue.geometricForm_geometricRepresentation]; rfl

omit [Finite W] [DecidableEq B] in
theorem pl_em (k : ℤ) (y : ℕ × B) : FUSSPL.IsPl χ (em k y) ↔ bit χ y.2 = y.1 % 2 := by
  unfold FUSSPL.IsPl em FANPOLY.bit
  dsimp only
  cases χ.colour y.2
  · constructor
    · intro h; have := of_decide_eq_false h.symm; simp; omega
    · intro h; exact (decide_eq_false (by simp at h; omega)).symm
  · constructor
    · intro h; have := of_decide_eq_true h.symm; simp; omega
    · intro h; exact (decide_eq_true (by simp at h; omega)).symm

theorem Gam_eq (i j : B) : Gam M i j = FANRAD.Gm M i j := by
  rw [← FANRAD.Gm_form]; unfold Gam ip; rfl

theorem le2 {v w : B →₀ ℝ} (g : W) (h : (2 : ℝ) • ϱ g v = (2 : ℝ) • ϱ g w) : v = w :=
  F16.Glue.geometricRepresentation_apply_injective cs g (smul_right_injective _ (two_ne_zero (α := ℝ)) h)

/-- **the carriers agree** -/
theorem car_em {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (hs : χ.order ≤ s + 1) {i : B} (Y : Finset (ℕ × B)) (b : ℤ × B → ℝ) :
    Car χ t i (Y.image (em k)) b ↔ FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y) := by
  have e1 : (t - 1, i) = em k (s, i) := Prod.ext (by show t - 1 = (s : ℤ) - 2 * k; omega) rfl
  have e2 : (t + 1, i) = em k (s + 1 + 1, i) := Prod.ext (by show t + 1 = ((s + 1 + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl
  have key : FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i) = ∑ x ∈ Y.image (em k), b x • FUSSPL.lv χ x ↔
      FANRHO.lv cs χ (om M) (s + 1 - 1, i) - FANRHO.lv cs χ (om M) (s + 1 + 1, i) = ∑ y ∈ Y, b (em k y) • FANRHO.lv cs χ (om M) y := by
    have a1 : FANRHO.lv cs χ (om M) (s + 1 - 1, i) - FANRHO.lv cs χ (om M) (s + 1 + 1, i) = (2 : ℝ) • ϱ (el cs χ k) (FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i)) := by
      rw [Nat.add_sub_cancel, lv_em cs χ k, lv_em cs χ k, e1, e2, map_sub, smul_sub]
    have a2 : ∑ y ∈ Y, b (em k y) • FANRHO.lv cs χ (om M) y = (2 : ℝ) • ϱ (el cs χ k) (∑ x ∈ Y.image (em k), b x • FUSSPL.lv χ x) := by
      rw [Finset.sum_image (em_inj k).injOn, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [lv_em cs χ k, map_smul, smul_comm]
    rw [a1, a2]
    exact ⟨fun h => by rw [h], fun h => le2 cs _ h⟩
  have fs : ∀ y : ℕ × B, (em k y).1 = (y.1 : ℤ) - 2 * k := fun _ => rfl
  constructor
  · intro C
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx y hy hne hle => ?_, fun y hy => C.pos _ (Finset.mem_image_of_mem _ hy), key.1 C.eq⟩
    · have := C.win _ (Finset.mem_image_of_mem (em k) hy)
      rw [fs] at this; omega
    · exact (pl_em cs χ k y).1 (C.plc _ (Finset.mem_image_of_mem (em k) hy))
    · rw [← ip_em cs χ k]
      exact C.cmp _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) (fun h => hne (em_inj k h)) (by rw [fs, fs]; omega)
  · intro C
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne hle => ?_, fun x hx => ?_, key.2 C.eq⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      exact (pl_em cs χ k x).2 (C.plc _ hx')
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      have := C.win _ hx'
      rw [fs]; omega
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      rw [ip_em cs χ k]
      exact C.cmp _ hx' _ hy' (fun h => hne (by rw [h])) (by rw [fs, fs] at hle; omega)
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      exact C.pos _ hx'

/-- each set of places of a carrier is an image -/
theorem car_down {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (hs : χ.order ≤ s + 1) {i : B} {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (C : Car χ t i X b) :
    ∃ Y : Finset (ℕ × B), X = Y.image (em k) := by
  refine ⟨X.image fun x => ((x.1 + 2 * k).toNat, x.2), ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := X)]
  refine Finset.image_congr fun x hx => ?_
  have := (C.win x hx).1
  exact Prod.ext (by show x.1 = ((x.1 + 2 * k).toNat : ℤ) - 2 * k; omega) rfl

variable (hM : IsIrreducible M)

include hM in
/-- the time `t` of a node is moved to `h` or `h + 1` -/
theorem red {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) : ∃ (k : ℤ) (s : ℕ), t + 2 * k = s + 1 ∧ bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 := by
  obtain ⟨s, h1, h2, h3⟩ := FANRHO.first cs χ hM i
  have h4 : (t - 1) % 2 = (s : ℤ) % 2 := by
    have h5 : FUSSPL.IsPl χ (em 0 (s, i)) := (pl_em cs χ 0 (s, i)).2 h1
    unfold FUSSPL.IsPl at h5 hp
    unfold em at h5
    dsimp only at h5 hp
    rw [hp] at h5
    have := decide_eq_decide.1 h5
    omega
  exact ⟨((s : ℤ) + 1 - t) / 2, s, by omega, h1, h2, h3⟩

include hM in
/-- the full transfer of one carrier -/
theorem down {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (C : Car χ t i X b) :
    ∃ (k : ℤ) (s : ℕ) (Y : Finset (ℕ × B)), t + 2 * k = s + 1 ∧ bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧ X = Y.image (em k) ∧
      FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y) := by
  obtain ⟨k, s, h1, h2, h3, h4⟩ := red cs χ hM hp
  obtain ⟨Y, rfl⟩ := car_down cs χ h1 h4 C
  exact ⟨k, s, Y, h1, h2, h3, h4, rfl, (car_em cs χ h1 h4 Y b).1 C⟩

include hM in
theorem car_ex {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) : ∃ X b, Car χ t i X b := by
  obtain ⟨k, s, h1, h2, h3, h4⟩ := red cs χ hM hp
  obtain ⟨Y, b, C⟩ := FANRHO.carrier_ex (om_wt cs) hM h2 h3 h4
  refine ⟨Y.image (em k), fun x => b ((x.1 + 2 * k).toNat, x.2), (car_em cs χ h1 h4 Y _).2 ?_⟩
  convert C using 2 with y
  exact congrArg b (Prod.ext (by show ((y.1 : ℤ) - 2 * k + 2 * k).toNat = y.1; omega) rfl)

include hM in
theorem car_un {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) {X X' : Finset (ℤ × B)} {b b' : ℤ × B → ℝ} (C : Car χ t i X b) (C' : Car χ t i X' b') :
    X' = X ∧ ∀ x ∈ X, b' x = b x := by
  obtain ⟨k, s, h1, h2, h3, h4⟩ := red cs χ hM hp
  obtain ⟨Y, rfl⟩ := car_down cs χ h1 h4 C
  obtain ⟨Y', rfl⟩ := car_down cs χ h1 h4 C'
  obtain ⟨h5, h6⟩ := FANRHO.carrier_unique (om_wt cs) hM h2 h3 ((car_em cs χ h1 h4 Y' b').1 C') ((car_em cs χ h1 h4 Y b).1 C)
  subst h5
  refine ⟨rfl, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  exact h6 y hy

end Bridge
end FUSSARM
namespace FUSSARM

open FANTRUNC (ip)

theorem th_eq (h m : ℕ) : th h m = m * ph h m := by unfold th ph; ring

theorem par {h m : ℕ} (hm : 1 ≤ m) : FUSSNP.Par h (th h m) (ph h m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold th; positivity
  · unfold ph; positivity
  · unfold th ph; field_simp

theorem two_ph {h m : ℕ} (hm : 2 ≤ m) : 2 * ph h m ≤ th h m := by
  rw [th_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (par (h := h) (show 1 ≤ m by omega)).ph.le

end FUSSARM
namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)

section Rows
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

/-! ### The entries -/

omit [Finite W] [Fintype B] [DecidableEq B] in
theorem tx_em {h m : ℕ} {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (y : ℕ × B) : tx h m t (em k y) = FUSSNP.tu (th h m) (ph h m) (s + 1) y := by
  unfold tx FUSSNP.tu em
  have : ((t - ((y.1 : ℤ) - 2 * k) : ℤ) : ℝ) = ((s + 1 : ℕ) : ℝ) - y.1 := by
    rw [show t - ((y.1 : ℤ) - 2 * k) = ((s + 1 : ℕ) : ℤ) - y.1 by push_cast; omega]; push_cast; ring
  dsimp only
  rw [this]

omit [Finite W] [Fintype B] [DecidableEq B] in
theorem qx_em {h m : ℕ} {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (b : ℤ × B → ℝ) (y : ℕ × B) :
    qx h m t b (em k y) = Real.sin (th h m) * b (em k y) / Real.sin (FUSSNP.tu (th h m) (ph h m) (s + 1) y) := by
  unfold qx; rw [tx_em ht]; ring

theorem pij_em {m : ℕ} {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) {i : B} (hi : bit χ i = s % 2) (Y : Finset (ℕ × B)) (b : ℤ × B → ℝ) (j : B) :
    pij χ m t (Y.image (em k)) b i j = FUSSNP.pcM cs χ (th χ.order m) (ph χ.order m) (om M) s Y (fun y => b (em k y)) i j := by
  have e : (t, j) = em k (s + 1, j) := Prod.ext (by show t = ((s + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl
  unfold pij FUSSNP.pcM
  rw [map_sub, map_smul, map_smul, FANRHO.up_eq (om_wt cs) hi, smul_eq_mul, smul_eq_mul, FANRAD.Gm_form, Gam_eq, Finset.sum_image (em_inj k).injOn]
  congr 2
  unfold FUSSNP.wvM
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tx_em ht, e, ip_em cs χ k, map_smul, smul_eq_mul]

theorem pl_t {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (j : B) : FUSSPL.IsPl χ (t, j) ↔ bit χ j = (s + 1) % 2 := by
  rw [show (t, j) = em k (s + 1, j) from Prod.ext (by show t = ((s + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl]
  exact pl_em cs χ k (s + 1, j)

variable (hM : IsIrreducible M)

include hM in
theorem Nent_em {m : ℕ} (hm : 1 ≤ m) {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) {i : B} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) {Y : Finset (ℕ × B)} {b : ℤ × B → ℝ}
    (D : FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y)) (j : B) :
    Nent χ m t (Y.image (em k)) b i j = FUSSNP.entM cs χ (th χ.order m) (ph χ.order m) (om M) (s + 1) Y (fun y => b (em k y)) i j := by
  classical
  have h1 := FUSSNP.pc_eq (par hm) (om_wt cs) hM D hi hs hs' j
  unfold Nent FUSSNP.entM
  rw [← h1.2.2.2, pij_em cs χ ht hi]
  congr 1
  · split_ifs with h
    · rfl
    · refine (h1.1 ?_).symm
      have := bit_le χ j
      by_contra h'
      exact h ((pl_t cs χ ht j).2 (by omega))
  · rw [Finset.sum_filter, Finset.sum_image (em_inj k).injOn, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by rw [qx_em ht]; rfl

include hM in
theorem nm_of {m : ℕ} (hm : 1 ≤ m) {N : Matrix B B ℝ} (h : FUSSNP.IsAngleMatrix cs χ (th χ.order m) (ph χ.order m) (om M) N) : IsNM χ m N := by
  intro t i hp
  obtain ⟨X, b, C⟩ := car_ex cs χ hM hp
  obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
  obtain ⟨Y', b', D', hN⟩ := h i (s + 1) h4 (by omega)
  obtain ⟨rfl, h6⟩ := FANRHO.carrier_unique (om_wt cs) hM h2 h3 D' D
  refine ⟨_, b, C, fun j => ?_⟩
  rw [hN j, Nent_em cs χ hM hm h1 h2 h3 h4 D]
  exact FUSSNP.entM_congr h6 i j

include hM in
theorem nm_un {m : ℕ} {N N' : Matrix B B ℝ} (h : IsNM χ m N) (h' : IsNM χ m N') : N = N' := by
  classical
  funext i j
  obtain ⟨t, hp⟩ : ∃ t : ℤ, FUSSPL.IsPl χ (t - 1, i) := ⟨(bit χ i : ℤ) + 1, by
    have := (pl_em cs χ 0 (bit χ i, i)).2 (by have := bit_le χ i; show bit χ i = bit χ i % 2; omega)
    rwa [show em 0 (bit χ i, i) = ((bit χ i : ℤ) + 1 - 1, i) from Prod.ext (by show (bit χ i : ℤ) - 2 * 0 = (bit χ i : ℤ) + 1 - 1; ring) rfl] at this⟩
  obtain ⟨X, b, C, e⟩ := h t i hp
  obtain ⟨X', b', C', e'⟩ := h' t i hp
  obtain ⟨rfl, hb⟩ := car_un cs χ hM hp C C'
  rw [e, e']
  have h1 : ∀ x ∈ X', qx χ.order m t b x = qx χ.order m t b' x := fun x hx => by unfold qx; rw [hb x hx]
  have h2 : pij χ m t X' b i j = pij χ m t X' b' i j := by
    have h3 : ∑ x ∈ X', b x * Real.cot (tx χ.order m t x) * ip M (FUSSPL.dv χ (t, j)) (FUSSPL.lv χ x) = ∑ x ∈ X', b' x * Real.cot (tx χ.order m t x) * ip M (FUSSPL.dv χ (t, j)) (FUSSPL.lv χ x) :=
      Finset.sum_congr rfl fun x hx => by rw [hb x hx]
    unfold pij; rw [h3]
  unfold Nent
  rw [h2, Finset.sum_congr rfl fun x hx => h1 x (Finset.mem_filter.1 hx).1]

include hM in
/-- **the two matrices agree** -/
theorem nm_iff {m : ℕ} (hm : 1 ≤ m) {N : Matrix B B ℝ} : IsNM χ m N ↔ FUSSNP.IsAngleMatrix cs χ (th χ.order m) (ph χ.order m) (om M) N := by
  refine ⟨fun h => ?_, nm_of cs χ hM hm⟩
  obtain ⟨N₀, h0, -⟩ := FUSSNP.angle_unique (χ := χ) (om_wt cs) hM (th χ.order m) (ph χ.order m)
  rw [nm_un cs χ hM h (nm_of cs χ hM hm h0)]; exact h0

end Rows
end FUSSARM
namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)
open FANRAD (Gm Dg Big)

section Mat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ}

/-- a nonnegative test vector of a matrix that is positive on the edges of a connected graph can be made positive -/
theorem make_pos (h0 : ∀ i j, 0 ≤ N i j) {G : SimpleGraph ι} (hG : G.Connected) (hE : ∀ i j, G.Adj i j → 0 < N i j) :
    ∀ (n : ℕ) (y : ι → ℝ), (Finset.univ.filter fun i => y i = 0).card ≤ n → (∀ i, 0 ≤ y i) → (∀ i, 2 * y i ≤ ∑ j, N i j * y j) → (∃ i, 2 * y i < ∑ j, N i j * y j) →
      ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j := by
  intro n
  induction n with
  | zero =>
    intro y hc y0 hy hb
    refine ⟨y, fun i => lt_of_le_of_ne (y0 i) fun h => ?_, hy, hb⟩
    have h1 : i ∈ Finset.univ.filter fun i => y i = 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h1
    exact absurd h1 (Finset.notMem_empty _)
  | succ n ih =>
    intro y hc y0 hy ⟨b, hb⟩
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i₀, hi₀⟩ := hz
      obtain ⟨j₀, hj₀⟩ : ∃ j, y j ≠ 0 := by
        by_contra h
        push Not at h
        rw [Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero], h b, mul_zero] at hb
        exact lt_irrefl _ hb
      obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, G.Adj p q ∧ y p = 0 ∧ y q ≠ 0 := by
        by_contra h
        push Not at h
        obtain ⟨w⟩ := hG.preconnected i₀ j₀
        have : ∀ {a c : ι} (w : G.Walk a c), y a = 0 → y c = 0 := fun w => by
          induction w with
          | nil => exact id
          | cons h1 _ ih => exact fun h2 => ih (h _ _ h1 h2)
        exact hj₀ (this w hi₀)
      have s0 : ∀ i, 0 ≤ ∑ j, N i j * y j := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (y0 j)
      have e : ∀ i, ∑ j, N i j * (y j + ∑ l, N j l * y l) - 2 * (y i + ∑ l, N i l * y l) =
          (∑ j, N i j * y j - 2 * y i) + ∑ j, N i j * (∑ l, N j l * y l - 2 * y j) := fun i => by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have : ∑ j, N i j * (2 * y j) = 2 * ∑ j, N i j * y j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      have p0 : ∀ i, 0 ≤ ∑ j, N i j * (∑ l, N j l * y l - 2 * y j) := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (sub_nonneg.2 (hy j))
      refine ih (fun i => y i + ∑ l, N i l * y l) ?_ (fun i => add_nonneg (y0 i) (s0 i)) (fun i => ?_) ⟨b, ?_⟩
      · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hc)
        refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, fun h => ?_⟩
        · have h1 : y i + ∑ l, N i l * y l = 0 := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [y0 i, s0 i]⟩
        · have h1 : y p + ∑ l, N p l * y l = 0 := (Finset.mem_filter.1 h).2
          have h2 := Finset.single_le_sum (f := fun l => N p l * y l) (fun l _ => mul_nonneg (h0 p l) (y0 l)) (Finset.mem_univ q)
          have h3 : 0 < N p q * y q := mul_pos (hE p q hpq) (lt_of_le_of_ne (y0 q) (Ne.symm hq))
          linarith [y0 p]
      · have := e i; have := p0 i; have := hy i; linarith
      · have := e b; have := p0 b; linarith
    · push Not at hz
      exact ⟨y, fun i => lt_of_le_of_ne (y0 i) (Ne.symm (hz i)), hy, b, hb⟩

end Mat
end FUSSARM

namespace FUSSNP
open F1 F16 F74 VIII93U FANRHO
open FANRAD (Big)
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {μ φ : ℝ} (P0 : Par χ.order μ φ) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ μ φ ω N)

include P0 hω hM hN in
/-- The row test and the strict spectral estimate for one continuous angle range. -/
theorem uniform_negative (hc : 3 ≤ Fintype.card B) (hle : φ ≤ μ)
    (hr : (2 * φ ≤ μ ∧ 4 < χ.order) ∨ 20 < Fintype.card B * χ.order) :
    (∃ y : B → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j) ∧
    2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  have h2 := ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  have F := mkNfM P0 hω hM hN hv he hs1 hs2
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  obtain ⟨h0, hE⟩ := N_pos P0 hω hM hN
  obtain ⟨y, b, y0, hy, hb⟩ : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
    by_cases hB : ∃ b, Big M b
    · exact arm_vector G F h2 P0 hle (hr.imp_left And.left) hψ hB
    · exact path_case G F h2 P0 hle hr hψ (fun b hb => hB ⟨b, hb⟩)
  have adj : ∀ i j, (coxeterGraph M).Adj i j → 0 < N i j := by
    intro i j h
    obtain ⟨h3, h4⟩ := (SimpleGraph.fromRel_adj _ i j).1 h
    exact hE i j h3 (h4.elim id fun h5 => by rwa [M.symmetric i j])
  exact ⟨FUSSARM.make_pos h0 hM.2 adj _ y le_rfl y0 hy ⟨b,hb⟩, FANRAD.rho_gt h0 hM.2 adj y0 hy hb⟩

end FUSSNP

namespace FANMONE
open F1 F16 FUSSARM

def P1144 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B →
    ∀ m : ℕ, 1 ≤ m → (m = 1 → 10 < Nat.card {t : W // cs.IsReflection t}) → (2 ≤ m → 4 < χ.order) →
      ∀ N, IsNM χ m N → ∃ y : B → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j


/-- Proposition 4.10 for every positive integral level. -/
theorem uniform_test_vector : P1144 := by
  intro B W _ _ M _ _ cs hM χ hc m hm h10 h4 N hN
  have P := par (h := χ.order) hm
  have range : (2 * ph χ.order m ≤ th χ.order m ∧ 4 < χ.order) ∨ 20 < Fintype.card B * χ.order := by
    by_cases high : 2 ≤ m
    · exact Or.inl ⟨two_ph high, h4 high⟩
    · have := FANRAD.refl_count cs χ hM
      have := h10 (by omega)
      exact Or.inr (by omega)
  have le : ph χ.order m ≤ th χ.order m := by
    rw [th_eq]
    exact le_mul_of_one_le_left P.ph.le (by exact_mod_cast hm)
  exact (FUSSNP.uniform_negative P (om_wt cs) hM ((nm_iff cs χ hM hm).1 hN) hc le range).1

end FANMONE

namespace FANRAD
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ω : B → B →₀ ℝ} {N : Matrix B B ℝ}

/-- At the first level the two matrix formulas agree entry by entry. -/
theorem first_angle (hN : IsFanMatrix cs χ ω N) : FUSSNP.IsAngleMatrix cs χ (ang χ) (ang χ) ω N := by
  intro i t h1 h2
  obtain ⟨X,b,C,E⟩ := hN i t h1 h2
  refine ⟨X,b,C,fun j => ?_⟩
  have e : ∀ x : ℕ × B, FUSSNP.tu (ang χ) (ang χ) t x = ta χ t x := fun x => by unfold FUSSNP.tu ta; ring
  rw [E]
  unfold FUSSNP.entM ent
  simp only [e]

theorem first_radius (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (h10 : 10 < Nat.card {t : W // cs.IsReflection t}) (hN : IsFanMatrix cs χ ω N) :
    2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  have p : FUSSNP.Par χ.order (ang χ) (ang χ) := ⟨ang_pos χ, ang_pos χ, by linarith [ang_mul χ]⟩
  exact (FUSSNP.uniform_negative p hω hM (first_angle hN) hc le_rfl (Or.inr (by have := refl_count cs χ hM; omega))).2

end

theorem uniform_rigidity : UNIT_FANRAD := by
  intro B W _ _ M _ _ cs hM hc h10 χ ω hω
  obtain ⟨-, h1, h2⟩ := unitProof_FANRHO B W M cs hM χ ω hω
  refine ⟨h1, fun N hN => ?_⟩
  obtain ⟨-, h3, h4, h5⟩ := h2 N hN
  have h6 := first_radius hω hM hc h10 hN
  exact ⟨h6, h5 h6⟩

/-- the data of the statement exist for every finite irreducible Coxeter group; so `Fan(W)` of a group of rank `≥ 3` with more than `10` reflections is not polytopal -/
theorem uniform_exclusion (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (h10 : 10 < Nat.card {t : W // cs.IsReflection t}) :
    ∃ (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))), IsFundamentalWeights M ω ∧ IsDecoration cs χ k ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P := by
  obtain ⟨χ, ω, k, N, hω, hk, hN⟩ := data_exist B W M cs hM
  obtain ⟨-, -, -, h1, h2⟩ := ((uniform_rigidity B W M cs hM hc h10 χ ω hω).2 N hN).imp id fun h => h k hk
  exact ⟨χ, ω, k, hω, hk, h1, h2⟩

end FANRAD


namespace FUSSNP

section Statement
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-! ### Functions and polytopes on a fan -/

section Fans
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}

/-- `f` is linear on each cone of the fan with the rays `r a` and the ray sets `c ∈ Φ`. -/
def LinearOnFan (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) : Prop :=
  ∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf r c, f z = L z

/-- `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan. -/
def StrictlyConvexOnFan (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) : Prop :=
  (∀ z z', f (z + z') ≤ f z + f z') ∧ ∀ z z', f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ coneOf r c ∧ z' ∈ coneOf r c

/-- The maximal cones of the fan are the cones over the faces of `P`: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone
consists of the nonnegative multiples of the points `p` of `P` with `L p = 1`. (For a convex polytope with `0` in its interior: the fan is the fan of the faces.) -/
def IsFaceFan [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) (P : Set U) : Prop :=
  ∀ c ∈ facets Φ, ∃ L : U →ₗ[ℝ] ℝ, (∀ p ∈ P, L p ≤ 1) ∧ coneOf r c = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}

/-- The fan is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors `z` at which some `p ∈ P` has the largest value of
all elements of `P`. (For a convex polytope `P` in the dual space: the fan is the normal fan.) -/
def IsNormalFan [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) (P : Set (U →ₗ[ℝ] ℝ)) : Prop :=
  ∀ c ∈ facets Φ, ∃ p ∈ P, coneOf r c = {z | ∀ q ∈ P, q z ≤ p z}

/-- **The fan with the rays `r a` and the ray sets `Φ` is rigid and not polytopal**: each convex function on the space that is linear on each cone of the fan is linear; no strictly convex function
is linear on the cones; the fan is not the fan of the faces of a set `P`, and it is not the normal fan of a set `P` of linear functions. -/
def NotPolytopal [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  (∀ f : U → ℝ, LinearOnFan r Φ f → ConvexOn ℝ Set.univ f → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
    (¬ ∃ f, LinearOnFan r Φ f ∧ StrictlyConvexOnFan r Φ f) ∧ (¬ ∃ P, IsFaceFan r Φ P) ∧ ¬ ∃ P, IsNormalFan r Φ P

end Fans

/-! ### The fan `X(W, m)` -/

/-- The rays of `X(W, m)` in `V ⊕ iV = V × V`: -/
noncomputable def rays {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool (FUSS.FussVtx B)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  FUSSRAY.ray χ m a.cp a.vx

/-- **`Φ` is the m-fold cluster fan `X(W, m)`**, given by its ray sets: (`Φ` does not depend on `vt`: The linking rule of the source is the theorem `link_rule`.) -/
def IsClusterFan {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (Cop Bool (FUSS.FussVtx B)))) : Prop :=
  ∃ vt, FUSSFAN.Mdl cs χ m vt ∧ Φ = FUSSFAN.Xi cs χ m vt

/-- a cone is closed under nonnegative factors -/
theorem cone_smul {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} {r : ι → U} {c : Finset ι} {t : ℝ} (ht : 0 ≤ t) {z : U} (hz : z ∈ coneOf r c) : t • z ∈ coneOf r c := by
  obtain ⟨l, hl, e⟩ := hz
  exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [e, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _⟩

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (hM : IsIrreducible M)
variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hm : 2 ≤ m)

include hM hV hm in
/-- the fan is an invariant Fuss fan -/
theorem xi_fuss : FUSSRED.IsFussFan cs χ m (FUSSFAN.Xi cs χ m vt) ∧ FUSSRED.ConjInv χ m (FUSSFAN.Xi cs χ m vt) ∧
    ∀ c ∈ FUSSFAN.Xi cs χ m vt, c.image (FUSSA1.zt χ m) ∈ FUSSFAN.Xi cs χ m vt := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hc⟩ := FUSSFAN.cert cs χ hM hV hm
  have key : ∀ (T : Cop Bool (FUSS.FussVtx B) → Cop Bool (FUSS.FussVtx B)), (∀ A A', FUSSFAN.Pr cs χ m vt A A' → ∃ C C', FUSSFAN.Pr cs χ m vt C C' ∧ (FUSSFAN.cc A A').image T = FUSSFAN.cc C C') →
      ∀ c ∈ FUSSFAN.Xi cs χ m vt, c.image T ∈ FUSSFAN.Xi cs χ m vt := fun T hT c hc => by
    obtain ⟨A, A', h, h1⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    obtain ⟨C, C', h2, h3⟩ := hT A A' h
    exact (FUSSFAN.mem_Xi cs χ).2 ⟨C, C', h2, h3 ▸ Finset.image_subset_image h1⟩
  refine ⟨⟨?_, FUSSFAN.halves cs χ hM hV hm1, fun w => key _ fun A A' h => ?_, key _ fun A A' h => ?_⟩, key _ fun A A' h => ?_, key _ fun A A' h => ?_⟩
  · exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hc
  · exact ⟨_, _, FUSSFAN.Pr_W cs χ hV hm1 h w, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_R cs χ hM hV hm1 h, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_S cs χ hM hV hm1 h, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_zt cs χ hM hV hm1 h, FUSSFAN.im_cc cs χ _ _⟩

end Statement
end FUSSNP

namespace PathRealization
open F1 F16 F74 VIII93U FANRHO FUSSNP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Gen
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type*} [LinearOrder ι]
  {r : ι → U} {Φ : Finset (Finset ι)} {VS : Finset ι} {H : ι → ℝ}

/-- the linear functions that are at most `H a` on each ray `r a`, `a ∈ VS` -/
def Low (r : ι → U) (VS : Finset ι) (H : ι → ℝ) (L : U →ₗ[ℝ] ℝ) : Prop := ∀ a ∈ VS, L (r a) ≤ H a

open Classical in
/-- the tight rays of `L` -/
noncomputable def Tt (r : ι → U) (VS : Finset ι) (H : ι → ℝ) (L : U →ₗ[ℝ] ℝ) : Finset ι := VS.filter fun a => L (r a) = H a

theorem mem_Tt {L : U →ₗ[ℝ] ℝ} {a : ι} : a ∈ Tt r VS H L ↔ a ∈ VS ∧ L (r a) = H a := by
  classical
  unfold Tt; rw [Finset.mem_filter]

/-- one step: a low function whose tight rays do not span can be moved, without loss at `z`, so that a new ray becomes tight -/
theorem step (hpos : ∀ M : U →ₗ[ℝ] ℝ, M ≠ 0 → ∃ a ∈ VS, 0 < M (r a)) {L : U →ₗ[ℝ] ℝ} (hL : Low r VS H L) (z : U)
    (hs : Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) ≠ ⊤) :
    ∃ L', Low r VS H L' ∧ L z ≤ L' z ∧ Tt r VS H L ⊂ Tt r VS H L' := by
  classical
  obtain ⟨M0, h0, h1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
  obtain ⟨M, hM, hz, hv⟩ : ∃ M : U →ₗ[ℝ] ℝ, M ≠ 0 ∧ 0 ≤ M z ∧ ∀ a ∈ Tt r VS H L, M (r a) = 0 := by
    have h2 : ∀ a ∈ Tt r VS H L, M0 (r a) = 0 := fun a ha => h1 (Submodule.subset_span ⟨a, ha, rfl⟩)
    rcases le_total 0 (M0 z) with h | h
    · exact ⟨M0, h0, h, h2⟩
    · exact ⟨-M0, neg_ne_zero.2 h0, by simpa using h, fun a ha => by simp [h2 a ha]⟩
  let P := VS.filter fun a => 0 < M (r a)
  have hP : P.Nonempty := by
    obtain ⟨a, ha, h⟩ := hpos M hM
    exact ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
  obtain ⟨b, hb, hmin⟩ := P.exists_min_image (fun a => (H a - L (r a)) / M (r a)) hP
  obtain ⟨hbV, hbM⟩ := Finset.mem_filter.1 hb
  set t := (H b - L (r b)) / M (r b) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hL b hbV)) hbM.le
  have hval : ∀ x, (L + t • M) x = L x + t * M x := fun x => by simp
  refine ⟨L + t • M, fun a ha => ?_, ?_, ?_⟩
  · rw [hval]
    by_cases h : 0 < M (r a)
    · have h2 := hmin a (Finset.mem_filter.2 ⟨ha, h⟩)
      rw [le_div_iff₀ h] at h2
      linarith
    · have : t * M (r a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.1 h)
      linarith [hL a ha]
  · rw [hval]; linarith [mul_nonneg ht0 hz]
  · refine (Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨b, ?_, fun h => ?_⟩
    · obtain ⟨h2, h3⟩ := mem_Tt.1 ha
      exact mem_Tt.2 ⟨h2, by rw [hval, hv a ha, mul_zero, add_zero, h3]⟩
    · refine mem_Tt.2 ⟨hbV, ?_⟩
      rw [hval, ht, div_mul_cancel₀ _ hbM.ne']; ring
    · exact hbM.ne' (hv b h)

/-- a low function can be moved, without loss at `z`, until its tight rays span -/
theorem climb (hpos : ∀ M : U →ₗ[ℝ] ℝ, M ≠ 0 → ∃ a ∈ VS, 0 < M (r a)) (z : U) : ∀ (n : ℕ) (L : U →ₗ[ℝ] ℝ), Low r VS H L → VS.card - (Tt r VS H L).card ≤ n →
    ∃ L', Low r VS H L' ∧ L z ≤ L' z ∧ Submodule.span ℝ (r '' (Tt r VS H L' : Set ι)) = ⊤ := by
  classical
  have hc : ∀ L, (Tt r VS H L).card ≤ VS.card := fun L => Finset.card_le_card fun a ha => (mem_Tt.1 ha).1
  intro n
  induction n with
  | zero =>
    intro L hL hn
    by_contra hcon
    push Not at hcon
    obtain ⟨L', -, -, h3⟩ := step hpos hL z (hcon L hL le_rfl)
    have := Finset.card_lt_card h3
    have := hc L'
    omega
  | succ n ih =>
    intro L hL hn
    by_cases hs : Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤
    · exact ⟨L, hL, le_rfl, hs⟩
    · obtain ⟨L', h1, h2, h3⟩ := step hpos hL z hs
      have := Finset.card_lt_card h3
      have := hc L'
      obtain ⟨L'', h4, h5, h6⟩ := ih L' h1 (by omega)
      exact ⟨L'', h4, h2.trans h5, h6⟩

theorem sum_apply_tight {L : U →ₗ[ℝ] ℝ} {c : Finset ι} (hc : ∀ a ∈ c, L (r a) = H a) (l : ι → ℝ) : L (∑ a ∈ c, l a • r a) = ∑ a ∈ c, l a * H a := by
  rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hc a ha, smul_eq_mul]

theorem low_le {L : U →ₗ[ℝ] ℝ} (hL : Low r VS H L) {c : Finset ι} (hc : c ⊆ VS) {l : ι → ℝ} (hl : ∀ a ∈ c, 0 ≤ l a) : L (∑ a ∈ c, l a • r a) ≤ ∑ a ∈ c, l a * H a := by
  rw [map_sum]; exact Finset.sum_le_sum fun a ha => by rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hL a (hc ha)) (hl a ha)

/-- if `L` is the largest low function at `z` and its tight rays are independent and span, then `z` is in their cone -/
theorem in_cone {L : U →ₗ[ℝ] ℝ} (hL : Low r VS H L) (z : U) (hmax : ∀ L', Low r VS H L' → L' z ≤ L z)
    (hs : Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤) (hi : LinearIndependent ℝ fun a : Tt r VS H L => r (a : ι)) : z ∈ coneOf r (Tt r VS H L) := by
  classical
  set T := Tt r VS H L with hT
  let b : Module.Basis T ℝ U := Module.Basis.mk hi (by rw [← hs]; exact Submodule.span_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩))
  have hb : ∀ a : T, b a = r a := fun a => by simp [b]
  refine ⟨fun a => if h : a ∈ T then b.repr z ⟨a, h⟩ else 0, fun a ha => ?_, ?_⟩
  · simp only [dif_pos ha]
    by_contra hneg
    push Not at hneg
    let M : U →ₗ[ℝ] ℝ := -(b.coord ⟨a, ha⟩)
    have hMz : 0 < M z := by simpa [M] using hneg
    have hMT : ∀ c ∈ T, M (r c) ≤ 0 := fun c hc => by
      rw [show r c = b ⟨c, hc⟩ from (hb ⟨c, hc⟩).symm]
      simp only [M, LinearMap.neg_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    obtain ⟨t, ht, hlow⟩ : ∃ t : ℝ, 0 < t ∧ ∀ c ∈ VS, c ∉ T → t * M (r c) ≤ H c - L (r c) := by
      have hgen : ∀ S : Finset ι, S ⊆ VS → ∃ t : ℝ, 0 < t ∧ ∀ c ∈ S, c ∉ T → t * M (r c) ≤ H c - L (r c) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨1, one_pos, by simp⟩
        | insert c S hcS ih =>
          intro hS
          obtain ⟨t, ht, h⟩ := ih fun x hx => hS (Finset.mem_insert_of_mem hx)
          by_cases hcT : c ∈ T
          · exact ⟨t, ht, fun d hd hdT => by
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact absurd hcT hdT
              · exact h d hd hdT⟩
          have hcV := hS (Finset.mem_insert_self _ _)
          have hg : 0 < H c - L (r c) := sub_pos.2 (lt_of_le_of_ne (hL c hcV) fun e => hcT (mem_Tt.2 ⟨hcV, e⟩))
          have hK : 0 < |M (r c)| + 1 := by positivity
          refine ⟨min t ((H c - L (r c)) / (|M (r c)| + 1)), lt_min ht (div_pos hg hK), fun d hd hdT => ?_⟩
          rcases Finset.mem_insert.1 hd with rfl | hd
          · have h1 : min t ((H d - L (r d)) / (|M (r d)| + 1)) ≤ (H d - L (r d)) / (|M (r d)| + 1) := min_le_right _ _
            have h2 : 0 < min t ((H d - L (r d)) / (|M (r d)| + 1)) := lt_min ht (div_pos hg hK)
            rw [le_div_iff₀ hK] at h1
            nlinarith [le_abs_self (M (r d))]
          · have h1 := h d hd hdT
            have h2 : min t ((H c - L (r c)) / (|M (r c)| + 1)) ≤ t := min_le_left _ _
            have h3 : 0 < min t ((H c - L (r c)) / (|M (r c)| + 1)) := lt_min ht (div_pos hg hK)
            have h4 : 0 ≤ H d - L (r d) := sub_nonneg.2 (hL d (hS (Finset.mem_insert_of_mem hd)))
            rcases le_total 0 (M (r d)) with h5 | h5
            · exact (mul_le_mul_of_nonneg_right h2 h5).trans h1
            · exact (mul_nonpos_of_nonneg_of_nonpos h3.le h5).trans h4
      exact hgen VS subset_rfl
    have := hmax (L + t • M) fun c hc => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hcT : c ∈ T
      · have h1 := (mem_Tt.1 hcT).2
        nlinarith [hMT c hcT]
      · linarith [hlow c hc hcT]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    nlinarith
  · rw [← Finset.sum_attach]
    conv_lhs => rw [← b.sum_repr z]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun a _ => by simp [hb]

/-- **the criterion**: a complete fan, positive heights `H` on its rays, and the condition that the tight rays of each low function, if they span, form a cone of the fan. Then the fan has a
strictly convex function with these heights, and it is the fan of the faces of the convex hull of the points `(H a)⁻¹ r a`. -/
theorem criterion (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) (hV : ∀ c ∈ Φ, c ⊆ VS) (hne : ∃ z : U, z ≠ 0) (hH : ∀ a ∈ VS, 0 < H a)
    (key : ∀ L, Low r VS H L → Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → Tt r VS H L ∈ Φ) (hsg : ∀ a ∈ VS, {a} ∈ Φ) :
    ∃ f : U → ℝ, LinearOnFan r Φ f ∧ StrictlyConvexOnFan r Φ f ∧ (∀ a ∈ VS, f (r a) = H a) ∧
      (∀ z, f z ≤ 1 ↔ z ∈ convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))) ∧
      IsFaceFan r Φ (convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))) ∧ IsNormalFan r Φ {L | Low r VS H L} := by
  classical
  obtain ⟨hcx, -, hli, hint, hcov⟩ := hF
  have hpos : ∀ M : U →ₗ[ℝ] ℝ, M ≠ 0 → ∃ a ∈ VS, 0 < M (r a) := by
    intro M hM
    by_contra hcon
    push Not at hcon
    have h1 : ∀ z, M z ≤ 0 := fun z => by
      obtain ⟨c, hc, l, hl, rfl⟩ := hcov z trivial
      rw [map_sum]
      exact Finset.sum_nonpos fun a ha => by rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hl a ha) (hcon a (hV c hc ha))
    exact hM (LinearMap.ext fun z => le_antisymm (h1 z) (by have := h1 (-z); rw [map_neg] at this; simpa using this))
  -- the largest value is attained at a function whose tight rays are a cone
  let G := Φ.filter fun c => ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ Tt r VS H L = c
  have hG : ∀ c ∈ G, ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ Tt r VS H L = c := fun c hc => (Finset.mem_filter.1 hc).2
  choose! LL hLL using hG
  have huniq : ∀ {L L'}, Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → Tt r VS H L = Tt r VS H L' → L = L' := by
    intro L L' h1 h2
    refine LinearMap.ext_on h1 ?_
    rintro _ ⟨a, ha, rfl⟩
    have h3 : a ∈ Tt r VS H L := ha
    rw [(mem_Tt.1 h3).2, (mem_Tt.1 (h2 ▸ h3)).2]
  have hmem : ∀ L, Low r VS H L → Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → Tt r VS H L ∈ G ∧ LL (Tt r VS H L) = L := by
    intro L h1 h2
    have h3 : Tt r VS H L ∈ G := Finset.mem_filter.2 ⟨key L h1 h2, L, h1, h2, rfl⟩
    exact ⟨h3, huniq (hLL _ h3).2.1 (hLL _ h3).2.2⟩
  have h0 : Low r VS H 0 := fun a ha => by simpa using (hH a ha).le
  have hGne : G.Nonempty := by
    obtain ⟨L, h1, -, h2⟩ := climb hpos (0 : U) _ 0 h0 le_rfl
    exact ⟨_, (hmem L h1 h2).1⟩
  have hbest : ∀ z, ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ ∀ L', Low r VS H L' → L' z ≤ L z := by
    intro z
    obtain ⟨c, hc, hmax⟩ := G.exists_max_image (fun c => LL c z) hGne
    refine ⟨LL c, (hLL c hc).1, (hLL c hc).2.1, fun L' hL' => ?_⟩
    obtain ⟨L'', h1, h2, h3⟩ := climb hpos z _ L' hL' le_rfl
    have h4 := hmem L'' h1 h3
    have h5 := hmax _ h4.1
    simp only [h4.2] at h5
    exact h2.trans h5
  choose B hB1 hB2 hB3 using hbest
  have hcone : ∀ {L z}, Low r VS H L → Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → (∀ L', Low r VS H L' → L' z ≤ L z) → z ∈ coneOf r (Tt r VS H L) :=
    fun h1 h2 h3 => in_cone h1 _ h3 h2 (hli _ (key _ h1 h2))
  have hTV : ∀ L, Tt r VS H L ⊆ VS := fun L a ha => (mem_Tt.1 ha).1
  -- the value on the cone of tight rays
  have hval : ∀ {L z}, Low r VS H L → z ∈ coneOf r (Tt r VS H L) → B z z = L z := by
    rintro L z h1 ⟨l, hl, rfl⟩
    refine le_antisymm ?_ (hB3 _ L h1)
    rw [sum_apply_tight (fun a ha => (mem_Tt.1 ha).2) l]
    exact low_le (hB1 _) (hTV L) hl
  -- each cone of the fan lies in a cone of tight rays
  have hall : ∀ c ∈ Φ, ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ c ⊆ Tt r VS H L := by
    intro c hc
    let z := ∑ a ∈ c, (1 : ℝ) • r a
    refine ⟨B z, hB1 z, hB2 z, ?_⟩
    have h1 := hcone (hB1 z) (hB2 z) (hB3 z)
    have h2 : z ∈ coneOf r c := ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
    have h3 : z ∈ coneOf r (c ∩ Tt r VS H (B z)) := by rw [← hint c hc _ (key _ (hB1 z) (hB2 z))]; exact ⟨h2, h1⟩
    obtain ⟨l, -, hl⟩ := h3
    intro a ha
    by_contra hn
    have e : ∑ b ∈ c, (1 : ℝ) • r b = ∑ b ∈ c, (if b ∈ c ∩ Tt r VS H (B z) then l b else 0) • r b := by
      refine (show ∑ b ∈ c, (1 : ℝ) • r b = z from rfl).trans (hl.trans ?_)
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
    have h4 := ROTCM.eq_of (hli c hc) e ha
    rw [if_neg fun h => hn (Finset.mem_inter.1 h).2] at h4
    exact one_ne_zero h4
  let f : U → ℝ := fun z => B z z
  have hsub : ∀ z z', f (z + z') ≤ f z + f z' := fun z z' => by
    change B (z + z') (z + z') ≤ _
    rw [map_add]; exact add_le_add (hB3 z _ (hB1 _)) (hB3 z' _ (hB1 _))
  have hlin : LinearOnFan r Φ f := by
    intro c hc
    obtain ⟨L, h1, h2, h3⟩ := hall c hc
    refine ⟨L, fun z hz => hval h1 ?_⟩
    obtain ⟨l, hl, rfl⟩ := hz
    refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], ?_⟩
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h3]
  have hheight : ∀ a ∈ VS, f (r a) = H a := by
    intro a ha
    obtain ⟨L, h1, h2, h3⟩ := hall {a} (hsg a ha)
    have h4 : a ∈ Tt r VS H L := h3 (Finset.mem_singleton_self a)
    rw [show f (r a) = L (r a) from hval h1 ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, by
      simp only [ite_smul, zero_smul, one_smul]; rw [Finset.sum_ite_eq' _ a, if_pos h4]⟩]
    exact (mem_Tt.1 h4).2
  have hsm : ∀ {t : ℝ} {z}, 0 ≤ t → f (t • z) = t * f z := by
    intro t z ht
    have h1 := cone_smul ht (hcone (hB1 z) (hB2 z) (hB3 z))
    have h2 := hval (hB1 z) h1
    change B (t • z) (t • z) = _
    rw [h2, map_smul, smul_eq_mul]
  have hVne : VS.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨c, hc, l, hl, h⟩ := hcov z trivial
    rcases c.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact absurd (by simpa using h) hz
    · exact ⟨a, hV c hc ha⟩
  set P := convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι)) with hPdef
  have hfc : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb _ => by
    refine (hsub _ _).trans ?_
    rw [hsm ha, hsm hb]; exact le_rfl⟩
  have hP1 : ∀ p ∈ P, f p ≤ 1 := by
    intro p hp
    have hc : Convex ℝ {z | f z ≤ 1} := by
      have := hfc.convex_le 1; simpa using this
    refine convexHull_min ?_ hc hp
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hH a ha
    change f ((H a)⁻¹ • r a) ≤ 1
    rw [hsm (inv_nonneg.2 h1.le), hheight a ha, inv_mul_cancel₀ h1.ne']
  have hin : ∀ {c : Finset ι} {l : ι → ℝ}, c ⊆ VS → (∀ a ∈ c, 0 ≤ l a) → ∑ a ∈ c, l a * H a = 1 → ∑ a ∈ c, l a • r a ∈ P := by
    intro c l hc hl h1
    have h2 := (convex_convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))).sum_mem (t := c) (w := fun a => l a * H a) (z := fun a => (H a)⁻¹ • r a)
      (fun a ha => mul_nonneg (hl a ha) (hH a (hc ha)).le) h1 (fun a ha => subset_convexHull ℝ _ ⟨a, hc ha, rfl⟩)
    convert h2 using 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hH a (hc ha)).ne', mul_one]
  -- the points of value one
  have hone : ∀ z, f z = 1 → z ∈ P := by
    intro z hz
    obtain ⟨l, hl, h⟩ := hcone (hB1 z) (hB2 z) (hB3 z)
    have h1 : ∑ a ∈ Tt r VS H (B z), l a * H a = 1 := by
      rw [← sum_apply_tight (r := r) (L := B z) (fun a ha => (mem_Tt.1 ha).2) l, ← h]; exact hz
    rw [h]; exact hin (hTV _) hl h1
  have hf0 : f 0 = 0 := by have := hsm (z := 0) (le_refl (0 : ℝ)); simpa using this
  have hz0 : (0 : U) ∈ P := by
    obtain ⟨a, ha⟩ := hVne
    have hP : ∀ z, z ≠ 0 → 0 < f z := by
      intro z hz
      obtain ⟨l, hl, h⟩ := hcone (hB1 z) (hB2 z) (hB3 z)
      have hz1 : f z = ∑ a ∈ Tt r VS H (B z), l a * H a :=
        (congrArg (B z) h).trans (sum_apply_tight (r := r) (fun a ha => (mem_Tt.1 ha).2) l)
      rw [hz1]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hTV _ ha)).le) fun e => hz ?_
      rw [h]
      refine Finset.sum_eq_zero fun a ha => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hTV _ ha)).le).1 e.symm a ha
      rw [(mul_eq_zero.1 this).resolve_right (hH a (hTV _ ha)).ne', zero_smul]
    obtain ⟨z, hz⟩ := hne
    have h1 := hP z hz
    have h2 := hP (-z) (neg_ne_zero.2 hz)
    have h3 := hone ((f z)⁻¹ • z) (by rw [hsm (inv_nonneg.2 h1.le), inv_mul_cancel₀ h1.ne'])
    have h4 := hone ((f (-z))⁻¹ • -z) (by rw [hsm (inv_nonneg.2 h2.le), inv_mul_cancel₀ h2.ne'])
    have h5 : 0 < f z + f (-z) := by linarith
    have h6 := (convex_convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))) h3 h4 (div_nonneg h1.le h5.le) (div_nonneg h2.le h5.le) (by field_simp)
    convert h6 using 1
    rw [smul_smul, smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    rw [show f z / (f z + f (-z)) * (f z)⁻¹ - f (-z) / (f z + f (-z)) * (f (-z))⁻¹ = 0 by field_simp; ring, zero_smul]
  refine ⟨f, hlin, ⟨hsub, fun z z' h => ?_⟩, hheight, fun z => ⟨fun h => ?_, hP1 z⟩, fun c hc => ?_, fun c hc => ?_⟩
  · have e1 : B (z + z') z + B (z + z') z' = f z + f z' := by rw [← map_add]; exact h
    have e2 := hB3 z _ (hB1 (z + z'))
    have e3 := hB3 z' _ (hB1 (z + z'))
    have e4 : B (z + z') z = B z z := le_antisymm e2 (by change _ = B z z + B z' z' at e1; linarith)
    have e5 : B (z + z') z' = B z' z' := le_antisymm e3 (by change _ = B z z + B z' z' at e1; linarith)
    exact ⟨_, key _ (hB1 (z + z')) (hB2 _), hcone (hB1 _) (hB2 _) (fun L' h' => e4 ▸ hB3 z L' h'), hcone (hB1 _) (hB2 _) (fun L' h' => e5 ▸ hB3 z' L' h')⟩
  · by_cases hz : f z = 0
    · have : z = 0 := by
        obtain ⟨l, hl, h1⟩ := hcone (hB1 z) (hB2 z) (hB3 z)
        have e : ∑ a ∈ Tt r VS H (B z), l a * H a = 0 := by
          rw [← sum_apply_tight (r := r) (L := B z) (fun a ha => (mem_Tt.1 ha).2) l, ← h1]; exact hz
        rw [h1]
        refine Finset.sum_eq_zero fun a ha => ?_
        have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hTV _ ha)).le).1 e a ha
        rw [(mul_eq_zero.1 this).resolve_right (hH a (hTV _ ha)).ne', zero_smul]
      rw [this]; exact hz0
    · have h0 : 0 ≤ f z := by have := hB3 z 0 h0; simpa using this
      have h1 : 0 < f z := lt_of_le_of_ne h0 (Ne.symm hz)
      have h3 := hone ((f z)⁻¹ • z) (by rw [hsm (inv_nonneg.2 h1.le), inv_mul_cancel₀ h1.ne'])
      have := (convex_convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))).smul_mem_of_zero_mem hz0 h3 ⟨h0, h⟩
      rwa [smul_smul, mul_inv_cancel₀ hz, one_smul] at this
  · obtain ⟨hcΦ, hmaxc⟩ : c ∈ Φ ∧ ∀ t ∈ Φ, c ⊆ t → c = t := by simpa only [facets, Finset.mem_filter] using hc
    obtain ⟨L, h1, h2, h3⟩ := hall c hcΦ
    have hcT : c = Tt r VS H L := hmaxc _ (key L h1 h2) h3
    have hmx : ∀ L', Low r VS H L' → ∀ z ∈ coneOf r c, L' z ≤ L z := fun L' h' z hz => by
      rw [← hval h1 (hcT ▸ hz)]; exact hB3 z L' h'
    refine ⟨L, fun p hp => (hB3 p L h1).trans (hP1 p hp), Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · by_cases h4 : L z = 0
      · obtain ⟨l, hl, h⟩ := hz
        have hcV : c ⊆ VS := hV c hcΦ
        have hz : z = 0 := by
          have e : ∑ a ∈ c, l a * H a = 0 := by
            rw [← sum_apply_tight (r := r) (L := L) (fun a ha => (mem_Tt.1 (h3 ha)).2) l, ← h]; exact h4
          rw [h]
          refine Finset.sum_eq_zero fun a ha => ?_
          have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hcV ha)).le).1 e a ha
          rw [(mul_eq_zero.1 this).resolve_right (hH a (hcV ha)).ne', zero_smul]
        have hTne : (Tt r VS H L).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro e
          rw [e] at h2
          obtain ⟨y, hy⟩ := hne
          have : y ∈ (⊤ : Submodule ℝ U) := trivial
          rw [← h2] at this
          simp at this
          exact hy this
        obtain ⟨a, ha⟩ := hTne
        have ha' := mem_Tt.1 ha
        refine ⟨0, le_rfl, (H a)⁻¹ • r a, subset_convexHull ℝ _ ⟨a, ha'.1, rfl⟩, ?_, by rw [hz, zero_smul]⟩
        rw [map_smul, ha'.2, smul_eq_mul, inv_mul_cancel₀ (hH a ha'.1).ne']
      · have e : f z = L z := hval h1 (hcT ▸ hz)
        have h5 : 0 < L z := lt_of_le_of_ne (by have := hB3 z 0 h0; rw [← e]; simpa using this) (Ne.symm h4)
        refine ⟨L z, h5.le, (L z)⁻¹ • z, hone _ (by rw [hsm (inv_nonneg.2 h5.le), e, inv_mul_cancel₀ h4]), by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h4], ?_⟩
        rw [smul_smul, mul_inv_cancel₀ h4, one_smul]
    · rintro ⟨t, ht, p, hp, hLp, rfl⟩
      refine cone_smul ht ?_
      rw [hcT]
      refine hcone h1 h2 fun L' h' => ?_
      rw [hLp]; exact (hB3 p L' h').trans (hP1 p hp)
  · obtain ⟨hcΦ, hmaxc⟩ : c ∈ Φ ∧ ∀ t ∈ Φ, c ⊆ t → c = t := by simpa only [facets, Finset.mem_filter] using hc
    obtain ⟨L, h1, h2, h3⟩ := hall c hcΦ
    have hcT : c = Tt r VS H L := hmaxc _ (key L h1 h2) h3
    refine ⟨L, h1, Set.ext fun z => ⟨fun hz q hq => ?_, fun h => ?_⟩⟩
    · rw [← hval h1 (hcT ▸ hz)]; exact hB3 z q hq
    · rw [hcT]; exact hcone h1 h2 h

/-- a function that is linear on the cones of a complete fan is homogeneous -/
theorem homog (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) {f : U → ℝ} (hf : LinearOnFan r Φ f) {t : ℝ} (ht : 0 ≤ t) (z : U) : f (t • z) = t * f z := by
  obtain ⟨c, hc, h⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := hf c hc
  rw [hL _ (cone_smul ht h), hL _ h, map_smul, smul_eq_mul]

/-- the points `(H a)⁻¹ r a` are the vertices: each of them is an extreme point of the set `f ≤ 1` -/
theorem extreme (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) {f : U → ℝ} (hf : LinearOnFan r Φ f) (hs : StrictlyConvexOnFan r Φ f) {P : Set U} (hP : ∀ z, f z ≤ 1 ↔ z ∈ P)
    {a : ι} (ha : {a} ∈ Φ) (hH : 0 < H a) (h1 : f (r a) = H a) : (H a)⁻¹ • r a ∈ P.extremePoints ℝ := by
  classical
  have hp1 : f ((H a)⁻¹ • r a) = 1 := by rw [homog hF hf (inv_nonneg.2 hH.le), h1, inv_mul_cancel₀ hH.ne']
  have hf0 : f 0 = 0 := by have := homog hF hf (le_refl (0 : ℝ)) 0; simpa using this
  have key : ∀ x ∈ P, ∀ y ∈ P, ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 → α • x + β • y = (H a)⁻¹ • r a → x = (H a)⁻¹ • r a := by
    intro x hx y hy α β hα hβ hαβ h
    have e1 := (hP x).2 hx
    have e2 := (hP y).2 hy
    have e3 := hs.1 (α • x) (β • y)
    rw [h, hp1, homog hF hf hα.le, homog hF hf hβ.le] at e3
    have e4 : α * f x ≤ α := by nlinarith
    have e5 : β * f y ≤ β := by nlinarith
    have e6 : f (α • x + β • y) = f (α • x) + f (β • y) := by
      rw [h, hp1, homog hF hf hα.le, homog hF hf hβ.le]; linarith
    have e7 : α * f x = α := by linarith
    obtain ⟨c, hc, hz, hz'⟩ := hs.2 _ _ e6
    obtain ⟨l, hl, hx1⟩ := hz
    obtain ⟨l', hl', hy1⟩ := hz'
    have hac : a ∈ c := by
      by_contra hn
      have hpc : (H a)⁻¹ • r a ∈ coneOf r c := by
        rw [← h, hx1, hy1]
        exact ⟨fun b => l b + l' b, fun b hb => add_nonneg (hl b hb) (hl' b hb), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => (add_smul _ _ _).symm⟩
      have hpa : (H a)⁻¹ • r a ∈ coneOf r {a} := ⟨fun _ => (H a)⁻¹, fun _ _ => inv_nonneg.2 hH.le, by rw [Finset.sum_singleton]⟩
      have : (H a)⁻¹ • r a ∈ coneOf r ({a} ∩ c) := by rw [← hF.2.2.2.1 _ ha _ hc]; exact ⟨hpa, hpc⟩
      rw [Finset.singleton_inter_of_notMem hn] at this
      obtain ⟨_, -, h0⟩ := this
      rw [h0, Finset.sum_empty, hf0] at hp1
      exact zero_ne_one hp1
    have hsum : ∑ b ∈ c, (l b + l' b) • r b = ∑ b ∈ c, (if b = a then (H a)⁻¹ else 0) • r b := by
      have h2 : ∑ b ∈ c, (if b = a then (H a)⁻¹ else 0) • r b = (H a)⁻¹ • r a := by
        simp only [ite_smul, zero_smul]; rw [Finset.sum_ite_eq' c a, if_pos hac]
      rw [h2, ← h, hx1, hy1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => add_smul _ _ _
    have hzero : ∀ b ∈ c, b ≠ a → l b = 0 := fun b hb hba => by
      have := ROTCM.eq_of (hF.2.2.1 c hc) hsum hb
      rw [if_neg hba] at this
      linarith [hl b hb, hl' b hb]
    have hx2 : α • x = l a • r a := by
      rw [hx1]; exact Finset.sum_eq_single_of_mem a hac fun b hb hba => by rw [hzero b hb hba, zero_smul]
    have e8 : l a * H a = α := by
      rw [← e7, ← homog hF hf hα.le, hx2, homog hF hf (hl a hac), h1]
    have e9 : α⁻¹ • (α • x) = x := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [← e9, hx2, smul_smul, ← e8]
    congr 1
    have : l a ≠ 0 := fun h0 => hα.ne' (by rw [← e8, h0, zero_mul])
    field_simp
  refine mem_extremePoints.2 ⟨(hP _).1 hp1.le, ?_⟩
  rintro x hx y hy ⟨α, β, hα, hβ, hαβ, h⟩
  exact ⟨key x hx y hy α β hα hβ hαβ h, key y hy x hx β α hβ hα (by linarith) (by rw [add_comm]; exact h)⟩

end Gen
end PathRealization

namespace PathRealization
open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Waves -/
section Wave

/-- the value at the angle `2 k t` of the wave with the coefficients `A`, `B` -/
noncomputable def wv (t A B : ℝ) (k : ℤ) : ℝ := A * Real.cos (2 * k * t) + B * Real.sin (2 * k * t)

/-- a wave that has its largest integer value `h` at `k₀` is close to `h cos` -/
theorem wave_bd {t A B h : ℝ} (ht : 0 < t) (ht' : t < Real.pi / 4) (hle : ∀ k, wv t A B k ≤ h) {k₀ : ℤ} (h0 : wv t A B k₀ = h) {e : ℤ} (he : e = 1 ∨ e = -1) {x : ℤ}
    (hx : 0 ≤ x) (hx' : 2 * (x : ℝ) * t ≤ Real.pi) :
    h * Real.cos ((2 * x + 1) * t) ≤ wv t A B (k₀ + e * x) * Real.cos t ∧ wv t A B (k₀ + e * x) * Real.cos t ≤ h * Real.cos ((2 * x - 1) * t) := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  set c := -A * Real.sin (2 * k₀ * t) + B * Real.cos (2 * k₀ * t) with hcdef
  have hp : ∀ y : ℤ, wv t A B (k₀ + y) = h * Real.cos (2 * y * t) + c * Real.sin (2 * y * t) := by
    intro y
    rw [← h0, hcdef]; unfold wv
    rw [show 2 * ((k₀ + y : ℤ) : ℝ) * t = 2 * k₀ * t + 2 * y * t by push_cast; ring, Real.cos_add, Real.sin_add]; ring
  have e1 := hle (k₀ + 1)
  have e2 := hle (k₀ + (-1))
  rw [hp] at e1 e2
  have k1 : Real.cos (2 * ((1 : ℤ) : ℝ) * t) = 1 - 2 * Real.sin t ^ 2 := by rw [show 2 * ((1 : ℤ) : ℝ) * t = 2 * t by push_cast; ring, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq t]
  have k2 : Real.sin (2 * ((1 : ℤ) : ℝ) * t) = 2 * Real.sin t * Real.cos t := by rw [show 2 * ((1 : ℤ) : ℝ) * t = 2 * t by push_cast; ring, Real.sin_two_mul]
  have k3 : 2 * ((-1 : ℤ) : ℝ) * t = -(2 * ((1 : ℤ) : ℝ) * t) := by push_cast; ring
  rw [k3, Real.cos_neg, Real.sin_neg] at e2
  rw [k1, k2] at e1 e2
  have c1 : c * Real.cos t ≤ h * Real.sin t := by
    have : Real.sin t * (c * Real.cos t) ≤ Real.sin t * (h * Real.sin t) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  have c2 : -(h * Real.sin t) ≤ c * Real.cos t := by
    have : Real.sin t * (-(h * Real.sin t)) ≤ Real.sin t * (c * Real.cos t) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  have hsx : 0 ≤ Real.sin (2 * x * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by have : (0 : ℝ) ≤ x := by exact_mod_cast hx
                                                                                positivity) hx'
  rw [show (2 * (x : ℝ) + 1) * t = 2 * x * t + t by ring, show (2 * (x : ℝ) - 1) * t = 2 * x * t - t by ring, Real.cos_add, Real.cos_sub]
  rcases he with rfl | rfl
  · rw [one_mul, hp]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right c1 hsx, mul_le_mul_of_nonneg_right c2 hsx]
  · rw [neg_one_mul, hp, show 2 * ((-x : ℤ) : ℝ) * t = -(2 * x * t) by push_cast; ring, Real.cos_neg, Real.sin_neg]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right c1 hsx, mul_le_mul_of_nonneg_right c2 hsx]

end Wave

/-! ### The angle and the interval of heights -/
section Angle

/-- the data: `(2m+1) t = π/4` and `√2 cos t < β < √2 / cos t` -/
structure Dat (m : ℤ) (t β : ℝ) : Prop where
  hm : 1 ≤ m
  ht : (2 * m + 1) * t = Real.pi / 4
  lo : √2 * Real.cos t < β
  hi : β * Real.cos t < √2

variable {m : ℤ} {t β : ℝ} (P : Dat m t β)
include P

theorem Dat.tpos : 0 < t := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
  have := P.ht
  by_contra h
  nlinarith [Real.pi_pos]

theorem Dat.tsmall : t ≤ Real.pi / 12 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
  have := P.ht
  nlinarith [P.tpos]

theorem Dat.tlt : t < Real.pi / 4 := by linarith [P.tsmall, Real.pi_pos]

theorem Dat.cpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [P.tpos, Real.pi_pos], by linarith [P.tlt, Real.pi_pos]⟩
theorem Dat.spos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi P.tpos (by linarith [P.tlt, Real.pi_pos])
theorem Dat.scsq : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
theorem r2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem Dat.bpos : 0 < β := lt_trans (mul_pos (by positivity) P.cpos) P.lo

/-- `sin t ≤ 0.2625` -/
theorem Dat.ssmall : Real.sin t ≤ 0.2625 := by
  have h1 := Real.sin_le P.tpos.le
  have h2 := P.tsmall
  have h3 := Real.pi_lt_d2
  linarith

theorem Dat.cbig : 0.96 ≤ Real.cos t := by
  have h1 := P.ssmall; have h2 := P.spos; have h3 := P.scsq; have h4 := P.cpos
  nlinarith

/-- `sin t < cos t` -/
theorem Dat.sc : Real.sin t < Real.cos t := by linarith [P.ssmall, P.cbig]

/-- the lower estimate of the mean of two waves with the same height -/
theorem Dat.mid {D : ℤ} (h0 : 0 ≤ D) (h1 : D ≤ 2 * m) : ∃ x : ℤ, 0 ≤ x ∧ x ≤ D ∧
    √2 ≤ Real.cos ((2 * x + 1) * t) + Real.cos ((2 * ((D - x : ℤ) : ℝ) + 1) * t) := by
  have hq := P.ht
  have ht := P.tpos
  have hc4 := Real.cos_pi_div_four
  have hs4 := Real.sin_pi_div_four
  rcases Int.even_or_odd' D with ⟨y, rfl | rfl⟩
  · refine ⟨y, by omega, by omega, ?_⟩
    have h2 : (y : ℝ) ≤ m := by exact_mod_cast (by omega : y ≤ m)
    have h3 : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
    have h4 : Real.cos (Real.pi / 4) ≤ Real.cos ((2 * y + 1) * t) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)
    rw [show 2 * y - y = y by ring]
    rw [hc4] at h4; linarith
  · refine ⟨y, by omega, by omega, ?_⟩
    have h2 : (y : ℝ) ≤ m - 1 := by exact_mod_cast (by omega : y ≤ m - 1)
    have h3 : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
    have e : Real.cos ((2 * y + 1) * t) + Real.cos ((2 * ((2 * y + 1 - y : ℤ) : ℝ) + 1) * t) = 2 * Real.cos ((2 * y + 2) * t) * Real.cos t := by
      rw [show (2 * (y : ℝ) + 1) * t = (2 * y + 2) * t - t by ring, show (2 * ((2 * y + 1 - y : ℤ) : ℝ) + 1) * t = (2 * y + 2) * t + t by push_cast; ring, Real.cos_sub, Real.cos_add]; ring
    rw [e]
    have h4 : Real.cos (Real.pi / 4 - t) ≤ Real.cos ((2 * y + 2) * t) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)
    rw [Real.cos_sub, hc4, hs4] at h4
    have h5 := P.cpos; have h6 := P.spos; have h7 := P.sc; have h8 := P.scsq
    have h9 : (0 : ℝ) < √2 := by positivity
    have h10 : 1 ≤ (Real.cos t + Real.sin t) * Real.cos t := by nlinarith
    have h11 := mul_le_mul_of_nonneg_right h4 h5.le
    nlinarith [mul_le_mul_of_nonneg_left h10 h9.le]

end Angle

/-! ### Which pairs of rays can be tight together -/
section Tight

/-- the coefficient functions on the four letters, the phase, and the sum over a set of letters -/
noncomputable def FF (t : ℝ) (a b : ZMod (3 + 1) → ℝ) (S : Finset (ZMod (3 + 1))) (k : ℤ) : ℝ := wv t (∑ p ∈ S, a p) (∑ p ∈ S, b p) k

/-- the height of a set of letters -/
noncomputable def hh (β : ℝ) (S : Finset (ZMod (3 + 1))) : ℝ := if S.card = 2 then β else 1

/-- the sums of the coefficients are zero -/
structure Zer (a b : ZMod (3 + 1) → ℝ) : Prop where
  sa : ∑ p, a p = 0
  sb : ∑ p, b p = 0

/-- all inequalities, for all proper nonempty sets and all phases -/
structure Lows (t β : ℝ) (a b : ZMod (3 + 1) → ℝ) : Prop extends Zer a b where
  le : ∀ S : Finset (ZMod (3 + 1)), S.Nonempty → S ≠ univ → ∀ k, FF t a b S k ≤ hh β S

variable {m : ℤ} {t β : ℝ} {a b : ZMod (3 + 1) → ℝ} (P : Dat m t β) (Q : Lows t β a b)

theorem FF_add (S T : Finset (ZMod (3 + 1))) (k : ℤ) : FF t a b (S ∪ T) k + FF t a b (S ∩ T) k = FF t a b S k + FF t a b T k := by
  have h1 := sum_union_inter (s₁ := S) (s₂ := T) (f := a)
  have h2 := sum_union_inter (s₁ := S) (s₂ := T) (f := b)
  unfold FF wv
  linear_combination Real.cos (2 * k * t) * h1 + Real.sin (2 * k * t) * h2

theorem FF_empty (k : ℤ) : FF t a b ∅ k = 0 := by unfold FF wv; simp

theorem FF_univ (Q : Zer a b) (k : ℤ) : FF t a b univ k = 0 := by unfold FF wv; rw [Q.sa, Q.sb]; ring

theorem FF_compl (Q : Zer a b) (S : Finset (ZMod (3 + 1))) (k : ℤ) : FF t a b Sᶜ k = -FF t a b S k := by
  have h := FF_add (t := t) (a := a) (b := b) S Sᶜ k
  rw [union_compl, inter_compl, FF_univ Q, FF_empty] at h; linarith

include P in
theorem FF_turn (S : Finset (ZMod (3 + 1))) (k : ℤ) : FF t a b S (k + (4 * m + 2)) = -FF t a b S k := by
  unfold FF wv
  have h : 2 * ((k + (4 * m + 2) : ℤ) : ℝ) * t = 2 * k * t + Real.pi := by push_cast; linear_combination 4 * P.ht
  rw [h, Real.cos_add_pi, Real.sin_add_pi]; ring

include P Q in
/-- the bounds for a tight set; `x` is the distance from the tight phase -/
theorem tight_bd {S : Finset (ZMod (3 + 1))} (h1 : S.Nonempty) (h2 : S ≠ univ) {k₀ k : ℤ} (h0 : FF t a b S k₀ = hh β S) (hk : |k - k₀| ≤ 4 * m + 2) :
    hh β S * Real.cos ((2 * |k - k₀| + 1) * t) ≤ FF t a b S k * Real.cos t ∧ FF t a b S k * Real.cos t ≤ hh β S * Real.cos ((2 * |k - k₀| - 1) * t) := by
  have hq := P.ht
  have hx : 2 * ((|k - k₀| : ℤ) : ℝ) * t ≤ Real.pi := by
    have : ((|k - k₀| : ℤ) : ℝ) ≤ 4 * m + 2 := by exact_mod_cast hk
    nlinarith [P.tpos]
  rcases le_total 0 (k - k₀) with h | h
  · have := wave_bd P.tpos P.tlt (Q.le S h1 h2) h0 (e := 1) (Or.inl rfl) (abs_nonneg (k - k₀)) hx
    rw [one_mul, abs_of_nonneg h, add_sub_cancel] at this
    rw [abs_of_nonneg h]; exact this
  · have := wave_bd P.tpos P.tlt (Q.le S h1 h2) h0 (e := -1) (Or.inr rfl) (abs_nonneg (k - k₀)) hx
    rw [neg_one_mul, abs_of_nonpos h, neg_neg, add_sub_cancel] at this
    rw [abs_of_nonpos h]; exact this

variable {S T : Finset (ZMod (3 + 1))} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ}
  (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)

include P Q hS hS' h1 in
/-- (a) the same set twice -/
theorem ex_same (h2 : FF t a b S l = hh β S) (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ 1 := by
  by_contra hc
  have hb := (tight_bd P Q hS hS' h1 (k := l) (by have := P.hm; omega)).2
  rw [h2] at hb
  have hpos : 0 < hh β S := by unfold hh; split_ifs; exacts [P.bpos, one_pos]
  have h3 := le_of_mul_le_mul_left hb hpos
  have h4 : (2 : ℝ) ≤ ((|l - k| : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ |l - k|)
  have h5 : ((|l - k| : ℤ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hD
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := t) (y := (2 * ((|l - k| : ℤ) : ℝ) - 1) * t) P.tpos.le (by nlinarith [P.ht, P.tpos, Real.pi_pos]) (by nlinarith [P.tpos])
  linarith

include P Q hS hS' hT hT' h1 h2 in
/-- (b) two sets of the same height `η` whose union and intersection have together a height `κ` with `κ cos t < √2 η` -/
theorem ex_cross {η κ : ℝ} (hη : 0 < η) (e1 : hh β S = η) (e2 : hh β T = η) (hκ : ∀ j, FF t a b (S ∪ T) j + FF t a b (S ∩ T) j ≤ κ) (hκ' : κ * Real.cos t < √2 * η)
    (hD : |l - k| ≤ 2 * m) : False := by
  wlog hle : k ≤ l generalizing S T k l
  · exact this hT hT' hS hS' h2 h1 e2 e1 (by rw [union_comm, inter_comm]; exact hκ) (by rwa [abs_sub_comm]) (by omega)
  rw [abs_of_nonneg (by omega)] at hD
  obtain ⟨x, h3, h4, h5⟩ := P.mid (D := l - k) (by omega) hD
  have hm := P.hm
  have b1 := (tight_bd P Q hS hS' h1 (k := k + x) (by rw [add_sub_cancel_left, abs_of_nonneg h3]; omega)).1
  have b2 := (tight_bd P Q hT hT' h2 (k := k + x) (by rw [abs_of_nonpos (by omega)]; omega)).1
  rw [show |k + x - k| = x by rw [add_sub_cancel_left]; exact abs_of_nonneg h3, e1] at b1
  rw [show |k + x - l| = l - k - x by rw [abs_of_nonpos (by omega)]; ring, e2] at b2
  have h6 := hκ (k + x)
  rw [FF_add] at h6
  have h7 := mul_le_mul_of_nonneg_right h6 P.cpos.le
  have h8 := mul_le_mul_of_nonneg_left h5 hη.le
  nlinarith

include P Q hS hS' hT hT' h1 h2 in
/-- (c) two sets whose union and intersection have together the height at most `κ`, `κ` smaller than one height minus `tan t` times the other -/
theorem ex_far {κ : ℝ} (hκ : ∀ j, FF t a b (S ∪ T) j + FF t a b (S ∩ T) j ≤ κ) (hκ' : κ * Real.cos t < hh β S * Real.cos t - hh β T * Real.sin t)
    (hD : |l - k| ≤ 2 * m + 1) : False := by
  have hm := P.hm
  have hD' : |k - l| ≤ 2 * m + 1 := by rwa [abs_sub_comm]
  have b2 := (tight_bd P Q hT hT' h2 (k := k) (by omega)).1
  have h6 := hκ k
  rw [FF_add, h1] at h6
  have hT0 : 0 < hh β T := by unfold hh; split_ifs; exacts [P.bpos, one_pos]
  have h5 : ((|k - l| : ℤ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hD'
  have h7 : -Real.sin t ≤ Real.cos ((2 * ((|k - l| : ℤ) : ℝ) + 1) * t) := by
    rw [← Real.cos_add_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by have h3 := P.tpos.le; have h4 : (0 : ℝ) ≤ ((|k - l| : ℤ) : ℝ) := Int.cast_nonneg (abs_nonneg _); exact mul_nonneg (by linarith) h3) (by linarith [P.tlt, Real.pi_pos]) (by nlinarith [P.ht, P.tpos])
  have h8 := mul_le_mul_of_nonneg_left h7 hT0.le
  have h9 := mul_le_mul_of_nonneg_right h6 P.cpos.le
  nlinarith

include P Q in
/-- (d) one letter in a set of two letters -/
theorem ex_in {S T : Finset (ZMod (3 + 1))} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ} (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (e1 : hh β S = 1) (e2 : hh β T = β) (hκ : ∀ j, FF t a b T j - FF t a b S j ≤ 1) (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ m + 1 := by
  by_contra hc
  have hm := P.hm
  -- the direction `m` steps behind `l`, seen from `k`
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, |j - l| = m ∧ |j - k| = |l - k| + m := by
    rcases le_total k l with h | h
    · refine ⟨l + m, ?_, ?_⟩
      · rw [add_sub_cancel_left]; exact abs_of_nonneg (by omega)
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; ring
    · refine ⟨l - m, ?_, ?_⟩
      · rw [show l - m - l = -m by ring, abs_neg]; exact abs_of_nonneg (by omega)
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; ring
  have b1 := (tight_bd P Q hT hT' h2 (k := j) (by omega)).1
  have b2 := (tight_bd P Q hS hS' h1 (k := j) (by omega)).2
  rw [hj1, e2, P.ht, Real.cos_pi_div_four] at b1
  rw [hj2, e1, one_mul, Int.cast_add] at b2
  have h4 : (m : ℝ) + 2 ≤ ((|l - k| : ℤ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ |l - k|)
  have h5 : ((|l - k| : ℤ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hD
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h7 : Real.cos ((2 * (((|l - k| : ℤ) : ℝ) + m) - 1) * t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [P.ht, P.tpos]) (by nlinarith [P.ht, P.tpos, Real.pi_pos])
  have h8 := mul_le_mul_of_nonneg_right (hκ j) P.cpos.le
  have h9 := P.lo
  have h10 : (0 : ℝ) < √2 := by positivity
  have h11 := mul_lt_mul_of_pos_right h9 h10
  have h12 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h13 : √2 * Real.cos t * √2 = 2 * Real.cos t := by linear_combination Real.cos t * h12
  rw [h13] at h11
  linarith

end Tight
end PathRealization

namespace PathRealization
open Finset FUSSFIX

set_option linter.unusedSectionVars false
set_option linter.deprecated false

local notation "Z4" => ZMod (3 + 1)

section Separation
variable {m : ℤ} {t β : ℝ} {a b : ZMod (3 + 1) → ℝ} (P : Dat m t β) (Q : Lows t β a b)

theorem hh_two {S : Finset Z4} (h : S.card = 2) : hh β S = β := if_pos h
theorem hh_not {S : Finset Z4} (h : S.card ≠ 2) : hh β S = 1 := if_neg h

include Q in
theorem le_one {S : Finset Z4} (h : S.card = 1 ∨ S.card = 3) (k : ℤ) : FF t a b S k ≤ 1 := by
  have h1 : S.Nonempty := card_pos.1 (by omega)
  have h2 : S ≠ univ := fun e => by rw [e, card_univ, ZMod.card] at h; omega
  have := Q.le S h1 h2 k
  rwa [hh_not (by omega)] at this

include Q in
theorem le_two {S : Finset Z4} (h : S.card = 2) (k : ℤ) : FF t a b S k ≤ β := by
  have h1 : S.Nonempty := card_pos.1 (by omega)
  have h2 : S ≠ univ := fun e => by rw [e, card_univ, ZMod.card] at h; omega
  have := Q.le S h1 h2 k
  rwa [hh_two h] at this

theorem FF_sdiff {S T : Finset Z4} (h : S ⊆ T) (k : ℤ) : FF t a b (T \ S) k = FF t a b T k - FF t a b S k := by
  have h1 := FF_add (t := t) (a := a) (b := b) (T \ S) S k
  rw [sdiff_union_of_subset h, sdiff_inter_self, FF_empty] at h1; linarith

include P in
theorem two_cos : 2 * Real.cos t < √2 * β := by
  have h9 := P.lo
  have h10 : (0 : ℝ) < √2 := by positivity
  have h12 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h13 : √2 * (√2 * Real.cos t) = 2 * Real.cos t := by linear_combination Real.cos t * h12
  have := mul_lt_mul_of_pos_left h9 h10
  linarith

include P in
theorem b_far : Real.cos t < β * Real.cos t - Real.sin t := by
  have h9 := P.lo; have h1 := P.cbig; have h2 := P.ssmall
  have h3 : (1.41 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : 1.35 ≤ β := by nlinarith
  nlinarith

include P Q in
theorem ex_in' {S T : Finset Z4} {k l : ℤ} (h : S ⊆ T) (c1 : S.card = 1) (c2 : T.card = 2) (c3 : (T \ S).card = 1) (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ m + 1 :=
  ex_in P Q (card_pos.1 (by omega)) (fun e => by rw [e, card_univ, ZMod.card] at c1; omega) (card_pos.1 (by omega)) (fun e => by rw [e, card_univ, ZMod.card] at c2; omega) h1 h2
    (hh_not (by omega)) (hh_two c2) (fun j => by rw [← FF_sdiff h]; exact le_one Q (Or.inl c3) j) hD

theorem c_compl (S : Finset Z4) : Sᶜ.card + S.card = 4 := by
  have := card_add_card_compl S
  rw [ZMod.card] at this; omega

include P Q in
theorem tight_compl {S : Finset Z4} {k : ℤ} (h1 : FF t a b S k = hh β S) : FF t a b Sᶜ (k + (4 * m + 2)) = hh β Sᶜ := by
  rw [FF_compl Q.toZer, FF_turn P, neg_neg, h1]
  have := c_compl S
  unfold hh; exact if_congr (by omega) rfl rfl

include P Q in
theorem ex_in'' {S T : Finset Z4} {k l : ℤ} (h : S ⊆ T) (c1 : S.card = 2) (c2 : T.card = 3) (c3 : (T \ S).card = 1) (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ m + 1 := by
  have e1 := c_compl S
  have e2 := c_compl T
  have h3 : Sᶜ \ Tᶜ = T \ S := by ext x; simp only [mem_sdiff, mem_compl, not_not]; tauto
  have := ex_in' P Q (S := Tᶜ) (T := Sᶜ) (compl_subset_compl.2 h) (by omega) (by omega) (by rw [h3]; exact c3) (tight_compl P Q h2) (tight_compl P Q h1)
    (by rw [abs_sub_comm] at hD; convert hD using 2; ring)
  rw [abs_sub_comm]; convert this using 2; ring

/-- the nesting bound for phases at a distance of at most half a turn -/
def Near (m : ℤ) (S T : Finset (ZMod (3 + 1))) (D : ℤ) : Prop :=
  (S ⊆ T ∧ |D| ≤ m * ((T.card : ℤ) - S.card) + 1) ∨ (T ⊆ S ∧ |D| ≤ m * ((S.card : ℤ) - T.card) + 1)

include P Q in
theorem nested_distance {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ)
    (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ}
    (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) (inc : S ⊆ T) :
    |l - k| ≤ m * ((T.card : ℤ) - S.card) + 1 := by
  have lo := card_pos.2 hS
  have hi := card_lt_card (ssubset_univ_iff.2 hT')
  rw [card_univ, ZMod.card] at hi
  by_cases eq : S = T
  · subst T
    rw [sub_self, mul_zero, zero_add]
    exact ex_same P Q hS hS' h1 h2 hD
  have lt := card_lt_card (inc.ssubset_of_ne eq)
  by_cases step : T.card = S.card + 1
  · rw [step, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
    have diff : (T \ S).card = 1 := by rw [card_sdiff_of_subset inc]; omega
    by_cases mid : T.card = 2
    · exact ex_in' P Q inc (by omega) mid diff h1 h2 hD
    · exact ex_in'' P Q inc (by omega) (by omega) diff h1 h2 hD
  rw [show (T.card : ℤ) - S.card = 2 by omega, mul_comm m]
  exact hD

include Q in
theorem rim {S : Finset Z4} (hs : S.card ≠ 2) (k : ℤ) :
    FF t a b S k ≤ if S.card = 0 ∨ S.card = 4 then 0 else 1 := by
  have hc := card_le_card (subset_univ S)
  rw [card_univ, ZMod.card] at hc
  split
  · rename_i H
    rcases H with H | H
    · rw [card_eq_zero.1 H, FF_empty]
    · have : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, ZMod.card]; omega)
      rw [this, FF_univ Q.toZer]
  · exact le_one Q (by omega) k

include P Q in
/-- Incomparable tight sets in the nearest half turn differ by one
letter each. The two height endpoints give the two strict separations. -/
theorem separated {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ)
    (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ}
    (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) (hst : ¬ S ⊆ T) (hts : ¬ T ⊆ S) :
    (S ∪ T).card = (S ∩ T).card + 2 ∧ |l - k| = 2 * m + 1 := by
  have a1 : (S ∩ T).card < S.card := card_lt_card
    (inter_subset_left.ssubset_of_ne (fun e => hst (inter_eq_left.1 e)))
  have a2 : (S ∩ T).card < T.card := card_lt_card
    (inter_subset_right.ssubset_of_ne (fun e => hts (inter_eq_right.1 e)))
  have cap := card_le_card (subset_univ (S ∪ T))
  rw [card_univ, ZMod.card] at cap
  have add := card_union_add_card_inter S T
  have hm := P.hm
  by_cases gap : (S ∪ T).card = (S ∩ T).card + 2
  · refine ⟨gap, le_antisymm hD ?_⟩
    by_contra bad
    by_cases mid : S.card = 2
    · exact ex_cross P Q hS hS' hT hT' h1 h2 P.bpos (hh_two mid)
        (hh_two (by omega)) (κ := 2) (fun j => by
          linarith [le_one Q (S := S ∪ T) (by omega) j, le_one Q (S := S ∩ T) (by omega) j])
        (two_cos P) (by omega)
    · refine ex_cross P Q hS hS' hT hT' h1 h2 one_pos (hh_not mid)
        (hh_not (by omega)) (κ := β) (fun j => ?_) (by rw [mul_one]; exact P.hi) (by omega)
      by_cases empty : (S ∩ T).card = 0
      · rw [card_eq_zero.1 empty, FF_empty, add_zero]
        exact le_two Q (by omega) j
      · have : S ∪ T = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, ZMod.card]; omega)
        rw [this, FF_univ Q.toZer, zero_add]
        exact le_two Q (by omega) j
  exfalso
  have small : ∀ j, FF t a b (S ∪ T) j + FF t a b (S ∩ T) j ≤
      if (S ∪ T).card = (S ∩ T).card + 4 then (0 : ℝ) else 1 := by
    intro j
    have u := rim Q (S := S ∪ T) (by omega) j
    have v := rim Q (S := S ∩ T) (by omega) j
    split_ifs at u v ⊢ <;> first | omega | linarith
  split_ifs at small with four
  · have eq : hh β S = hh β T := by unfold hh; exact if_congr (by omega) rfl rfl
    have pos : 0 < hh β T := by unfold hh; split_ifs; exacts [P.bpos, one_pos]
    exact ex_far P Q hS hS' hT hT' h1 h2 small (by rw [eq]; nlinarith [P.sc]) hD
  · by_cases mid : S.card = 2
    · exact ex_far P Q hS hS' hT hT' h1 h2 small
        (by rw [hh_two mid, hh_not (by omega), one_mul, one_mul]; exact b_far P) hD
    · exact ex_far P Q hT hT' hS hS' h2 h1 (κ := 1)
        (by rw [union_comm, inter_comm]; exact small)
        (by rw [hh_two (by omega : T.card = 2), hh_not mid, one_mul, one_mul]; exact b_far P)
        (by rwa [abs_sub_comm])

include P Q in
theorem nearest {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ} (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) :
    Near m S T (l - k) ∨ (S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ |l - k| = 2 * m + 1) ∨ (|l - k| = 2 * m + 1 ∧ (S ⊆ Tᶜ ∧ Tᶜ.card = S.card + 2 ∨ Tᶜ ⊆ S ∧ S.card = Tᶜ.card + 2)) := by
  by_cases st : S ⊆ T
  · exact Or.inl (Or.inl ⟨st, nested_distance P Q hS hS' hT hT' h1 h2 hD st⟩)
  by_cases ts : T ⊆ S
  · exact Or.inl (Or.inr ⟨ts, by rw [abs_sub_comm]; exact nested_distance P Q hT hT' hS hS' h2 h1 (by rwa [abs_sub_comm]) ts⟩)
  obtain ⟨gap, dist⟩ := separated P Q hS hS' hT hT' h1 h2 hD st ts
  have lt1 : (S ∩ T).card < S.card := card_lt_card
    (inter_subset_left.ssubset_of_ne (fun e => st (inter_eq_left.1 e)))
  have lt2 : (S ∩ T).card < T.card := card_lt_card
    (inter_subset_right.ssubset_of_ne (fun e => ts (inter_eq_right.1 e)))
  have add := card_union_add_card_inter S T
  have cap := card_le_card (subset_univ (S ∪ T))
  rw [card_univ, ZMod.card] at cap
  have cc := c_compl T
  right
  by_cases mid : (S ∩ T).card = 1
  · exact Or.inl ⟨by omega, by omega, mid, dist⟩
  refine Or.inr ⟨dist, ?_⟩
  by_cases empty : (S ∩ T).card = 0
  · exact Or.inl ⟨subset_compl_iff_disjoint_right.2 (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 empty)), by omega⟩
  have full : S ∪ T = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, ZMod.card]; omega)
  exact Or.inr ⟨fun x hx => (mem_union.1 (show x ∈ S ∪ T by rw [full]; simp)).resolve_right (mem_compl.1 hx), by omega⟩
include P in
/-- moving the phase by half turns -/
theorem FF_cpl (Q : Zer a b) (S : Finset Z4) (k j : ℤ) : FF t a b (cpl j S) (k - j * (4 * m + 2)) = FF t a b S k := by
  have e : 2 * ((k - j * (4 * m + 2) : ℤ) : ℝ) * t = 2 * k * t - j * Real.pi := by push_cast; linear_combination (-4 * (j : ℝ)) * P.ht
  have e1 : FF t a b S (k - j * (4 * m + 2)) = (-1) ^ j * FF t a b S k := by
    unfold FF wv; rw [e, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi]; ring
  by_cases h : Even j
  · rw [cpl_even h, e1, h.neg_one_zpow, one_mul]
  · rw [cpl_odd h, FF_compl Q, e1, (Int.not_even_iff_odd.1 h).neg_one_zpow]; ring

theorem cpl_prop {S : Finset Z4} (h : S.Nonempty) (h' : S ≠ univ) (j : ℤ) : (cpl j S).Nonempty ∧ cpl j S ≠ univ ∧ hh β (cpl j S) = hh β S := by
  by_cases hj : Even j
  · rw [cpl_even hj]; exact ⟨h, h', rfl⟩
  · rw [cpl_odd hj]
    refine ⟨?_, ?_, ?_⟩
    · rw [nonempty_iff_ne_empty]; intro e; exact h' (compl_eq_empty_iff _ |>.1 e)
    · intro e; exact h.ne_empty (compl_eq_univ_iff _ |>.1 e)
    · have := c_compl S; unfold hh; exact if_congr (by omega) rfl rfl

/-- **the phase bound**: for some number `j` of half turns the sets are nested and the phases are near, or two crossing sets of two letters are a quarter turn away -/
def PhaseBound (m : ℤ) (S T : Finset (ZMod (3 + 1))) (D : ℤ) : Prop :=
  ∃ j : ℤ, Near m S (cpl j T) (D - j * (4 * m + 2)) ∨ (S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ D - j * (4 * m + 2) = 2 * m + 1)

include P Q in
theorem constraints {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ} (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T) :
    PhaseBound m S T (l - k) := by
  have hm := P.hm
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |l - j * (4 * m + 2) - k| ≤ 2 * m + 1 := by
    refine ⟨(l - k + (2 * m + 1)) / (4 * m + 2), abs_le.2 ?_⟩
    have e1 := Int.ediv_mul_le (l - k + (2 * m + 1)) (show (4 * m + 2 : ℤ) ≠ 0 by omega)
    have e2 := Int.lt_ediv_add_one_mul_self (l - k + (2 * m + 1)) (show (0 : ℤ) < 4 * m + 2 by omega)
    constructor <;> linarith
  obtain ⟨g1, g2, g3⟩ := cpl_prop (β := β) hT hT' j
  have hcc : ∀ j, cpl (j + 1) T = (cpl j T)ᶜ := fun j => by
    by_cases h : Even j
    · rw [cpl_even h, cpl_odd (by rw [Int.even_add_one, not_not]; exact h)]
    · rw [cpl_odd h, cpl_even (by rw [Int.even_add_one]; exact h), compl_compl]
  have hcc' : cpl (j - 1) T = (cpl j T)ᶜ := by rw [← compl_compl (cpl (j - 1) T), ← hcc, sub_add_cancel]
  have e : l - j * (4 * m + 2) - k = l - k - j * (4 * m + 2) := by ring
  rcases nearest P Q hS hS' g1 g2 h1 (l := l - j * (4 * m + 2)) (by rw [FF_cpl P Q.toZer, g3, h2]) hj with h | ⟨c1, c2, c3, h⟩ | ⟨h, h3⟩
  · exact ⟨j, Or.inl (e ▸ h)⟩
  · have c2' : T.card = 2 ∧ (S ∩ T).card = 1 := by
      by_cases hj : Even j
      · rw [cpl_even hj] at c2 c3; exact ⟨c2, c3⟩
      · rw [cpl_odd hj] at c2 c3
        have := c_compl T
        have h5 := card_inter_add_card_sdiff S T
        rw [show S ∩ Tᶜ = S \ T by ext x; simp] at c3
        exact ⟨by omega, by omega⟩
    rw [e] at h
    rcases le_total 0 (l - k - j * (4 * m + 2)) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact ⟨j, Or.inr ⟨c1, c2'.1, c2'.2, h⟩⟩
    · rw [abs_of_nonpos h0] at h
      exact ⟨j - 1, Or.inr ⟨c1, c2'.1, c2'.2, by linarith⟩⟩
  · rw [e] at h
    have hq : ∀ x : ℤ, |x| = 2 * m + 1 → (S ⊆ (cpl j T)ᶜ ∧ (cpl j T)ᶜ.card = S.card + 2 ∨ (cpl j T)ᶜ ⊆ S ∧ S.card = (cpl j T)ᶜ.card + 2) → Near m S (cpl j T)ᶜ x := by
      rintro x hx (⟨h4, h5⟩ | ⟨h4, h5⟩)
      · exact Or.inl ⟨h4, by rw [h5, hx]; push_cast; linarith⟩
      · exact Or.inr ⟨h4, by rw [h5, hx]; push_cast; linarith⟩
    rcases le_total 0 (l - k - j * (4 * m + 2)) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact ⟨j + 1, Or.inl (by rw [hcc]; exact hq _ (by rw [abs_of_nonpos (by linarith)]; linarith) h3)⟩
    · rw [abs_of_nonpos h0] at h
      exact ⟨j - 1, Or.inl (by rw [hcc']; exact hq _ (by rw [abs_of_nonneg (by linarith)]; linarith) h3)⟩

end Separation
end PathRealization

namespace PathRealization
open Finset FUSSFIX

set_option linter.unusedSectionVars false
set_option linter.deprecated false

local notation "Z4" => ZMod (3 + 1)

/-! ### Two pairs of sets with the same sizes and the same size of the intersection -/

theorem two_sets {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A B S T : Finset α} (h1 : A.card = S.card) (h2 : B.card = T.card) (h3 : (A ∩ B).card = (S ∩ T).card) :
    ∃ σ : Equiv.Perm α, A.image σ = S ∧ B.image σ = T := by
  classical
  have key : ∀ A B : Finset α, (A \ B).card + (A ∩ B).card = A.card := fun A B => card_sdiff_add_card_inter A B
  have k1 := key A B; have k2 := key S T; have k3 := key B A; have k4 := key T S
  rw [inter_comm B A] at k3; rw [inter_comm T S] at k4
  let F : Finset α → Finset α → Fin 3 → Finset α := fun A B i => if i = 0 then A ∩ B else if i = 1 then A \ B else B \ A
  have hd : ∀ A B : Finset α, ∀ i j, i ≠ j → Disjoint (F A B i) (F A B j) := by
    intro A B i j hij
    rw [disjoint_left]
    fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢ <;> tauto
  obtain ⟨f, hf, -, hf3⟩ := tree (univ : Finset (Fin 3)) (univ : Finset α) (univ : Finset α) (F A B) (F S T) rfl (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
    (fun i _ j _ => by
      by_cases h : i = j
      · subst h; exact Or.inl (Subset.refl _)
      · exact Or.inr (Or.inr (Or.inl (hd A B i j h))))
    (fun i _ j _ => by
      by_cases h : i = j
      · subst h; rw [inter_self, inter_self]
        fin_cases i
        · exact h3
        · change (A \ B).card = (S \ T).card; omega
        · change (B \ A).card = (T \ S).card; omega
      · rw [disjoint_iff_inter_eq_empty.1 (hd A B i j h), disjoint_iff_inter_eq_empty.1 (hd S T i j h)])
  have hinj : Function.Injective f := fun x y h => hf (by simp) (by simp) h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_, ?_⟩
  · change A.image f = S
    have e : A = F A B 0 ∪ F A B 1 := by ext x; simp [F]; tauto
    rw [e, image_union, hf3 0 (mem_univ _), hf3 1 (mem_univ _)]; ext x; simp [F]; tauto
  · change B.image f = T
    have e : B = F A B 0 ∪ F A B 2 := by ext x; simp [F]; tauto
    rw [e, image_union, hf3 0 (mem_univ _), hf3 2 (mem_univ _)]; ext x; simp [F]; tauto

/-! ### Arcs of four letters -/

/-- the arc of `p` letters that begins at the residue `r` -/
def ac (r : ZMod (3 + 1)) (p : ℕ) : Finset (ZMod (3 + 1)) := (Finset.range p).image fun i : ℕ => r + (i : ZMod (3 + 1))

theorem arc_ac (a b : ℤ) (p : ℕ) (h : b = a + p) : arc 3 a b = ac (a : Z4) p := by
  subst h
  ext x
  unfold arc ac
  simp only [mem_image, mem_Ico, mem_range]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    exact ⟨(c - a).toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a + i, ⟨by omega, by omega⟩, by push_cast; ring⟩

/-- Membership of a translated letter is a half-open interval on residues. -/
theorem offset (r : Z4) (x d : ℤ) (p : ℕ) (hp : p ≤ 4) :
    r + (x : Z4) ∈ ac (r + (d : Z4)) p ↔ (x - d) % 4 < p := by
  obtain ⟨a, rfl⟩ := exists_int r
  rw [← Int.cast_add, ← Int.cast_add, ← arc_ac (a + d) (a + d + p) p rfl, mem_arc]
  constructor
  · rintro ⟨k, h1, h2⟩
    omega
  · intro h
    exact ⟨-((x - d) / 4), by omega, by omega⟩

theorem ac_size (r : Z4) (p : Fin 4) : (ac r p).card = p.val := by
  obtain ⟨a, rfl⟩ := exists_int r
  rw [← arc_ac a (a + p.val) p.val rfl]
  have := card_arc (n := 3) (a := a) (b := a + p.val) (by omega) (by omega)
  omega

theorem offset_zero (r : Z4) (x : ℤ) (p : Fin 4) :
    r + (x : Z4) ∈ ac r p ↔ x % 4 < p.val := by
  simpa using offset r x 0 p.val (by omega)

theorem letter (r y : Z4) : ∃ x : ℤ, r + (x : Z4) = y := by
  obtain ⟨a, ha⟩ := exists_int (y - r)
  exact ⟨a, by rw [ha]; abel⟩
theorem even_sub : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → p.val ≤ p'.val → e.val ≤ p'.val - p.val →
    (ac r p ∩ ac (r - (e.val : Z4)) p').card = p.val ∧ (e.val ≠ p'.val - p.val → (r ∈ ac (r - (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r - (e.val : Z4)) p')) := by
  intro r p q e hp hq lt he
  have sub : ac r p ⊆ ac (r - (e.val : Z4)) q := by
    intro y hy
    obtain ⟨x, rfl⟩ := letter r y
    rw [offset_zero] at hy
    rw [sub_eq_add_neg, ← Int.cast_natCast, ← Int.cast_neg, offset _ _ _ _ (by omega)]
    omega
  rw [inter_eq_left.2 sub, ac_size]
  refine ⟨rfl, fun h => ?_⟩
  have u := offset r 0 (-(e.val : ℤ)) q.val (by omega)
  have v := offset r p.val (-(e.val : ℤ)) q.val (by omega)
  simp only [Int.cast_zero, add_zero, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at u v
  rw [u, v]; omega

theorem even_sup : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → p'.val ≤ p.val → e.val ≤ p.val - p'.val →
    (ac r p ∩ ac (r + (e.val : Z4)) p').card = p'.val ∧ (e.val ≠ 0 → (r ∈ ac (r + (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r + (e.val : Z4)) p')) := by
  intro r p q e hp hq lt he
  have sub : ac (r + (e.val : Z4)) q ⊆ ac r p := by
    intro y hy
    obtain ⟨x, rfl⟩ := letter r y
    rw [← Int.cast_natCast, offset _ _ _ _ (by omega)] at hy
    rw [offset_zero]; omega
  rw [inter_eq_right.2 sub, ac_size]
  refine ⟨rfl, fun h => ?_⟩
  have u := offset r 0 e.val q.val (by omega)
  have v := offset r p.val e.val q.val (by omega)
  simp only [Int.cast_zero, add_zero, Int.cast_natCast] at u v
  rw [u, v]; omega

theorem odd_sub : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → p.val + p'.val ≤ 4 → e.val ≤ 4 - p.val - p'.val →
    (ac r p ∩ ac (r + (p.val : Z4) + (e.val : Z4)) p').card = 0 ∧ (e.val ≠ 0 → (r ∈ ac (r + (p.val : Z4) + (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r + (p.val : Z4) + (e.val : Z4)) p')) := by
  intro r p q e hp hq lt he
  have mem : ∀ x : ℤ, r + (x : Z4) ∈ ac (r + (p.val : Z4) + e.val) q ↔ (x - (p.val + (e.val : ℤ))) % 4 < q.val := by
    intro x
    simpa only [Int.cast_add, Int.cast_natCast, add_assoc] using offset r x (p.val + (e.val : ℤ)) q.val (by omega)
  constructor
  · rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_left]
    intro y hy hz
    obtain ⟨x, rfl⟩ := letter r y
    rw [offset_zero] at hy
    rw [mem] at hz
    omega
  · intro h
    have u := mem 0
    have v := mem p.val
    simp only [Int.cast_zero, add_zero, Int.cast_natCast] at u v
    rw [u, v]; omega

theorem odd_sup : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → 4 ≤ p.val + p'.val → e.val ≤ p.val + p'.val - 4 →
    (ac r p ∩ ac (r - (p'.val : Z4) + (e.val : Z4)) p').card = p.val + p'.val - 4 ∧
      (e.val ≠ 0 → (r ∈ ac (r - (p'.val : Z4) + (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r - (p'.val : Z4) + (e.val : Z4)) p')) := by
  intro r p q e hp hq lt he
  have mem : ∀ x : ℤ, r + (x : Z4) ∈ ac (r - (q.val : Z4) + e.val) q ↔ (x - (-(q.val : ℤ) + e.val)) % 4 < q.val := by
    intro x
    simpa only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg, add_assoc] using offset r x (-(q.val : ℤ) + e.val) q.val (by omega)
  constructor
  · have full : ac r p ∪ ac (r - (q.val : Z4) + e.val) q = univ := by
      apply eq_univ_iff_forall.2
      intro y
      obtain ⟨x, rfl⟩ := letter r y
      rw [mem_union, offset_zero, mem]
      omega
    have sum := card_union_add_card_inter (ac r p) (ac (r - (q.val : Z4) + e.val) q)
    rw [full, card_univ, ZMod.card, ac_size, ac_size] at sum
    omega
  · intro h
    have u := mem 0
    have v := mem p.val
    simp only [Int.cast_zero, add_zero, Int.cast_natCast] at u v
    rw [u, v]; omega

theorem cross_arc (r : Z4) : (ac r 2 ∩ ac (r + 1) 2).card = 1 := by
  have one : ac r 2 ∩ ac (r + 1) 2 = {r + 1} := by
    ext y
    obtain ⟨x, rfl⟩ := letter r y
    have u := offset r x 0 2 (by omega)
    have v := offset r x 1 2 (by omega)
    simp only [Int.cast_zero, Int.cast_one, add_zero] at u v
    rw [mem_inter, u, v, mem_singleton, add_right_inj, ← Int.cast_one (R := Z4), FUSSFIX.cast_eq]
    constructor
    · intro h; exact ⟨-(x / 4), by omega⟩
    · rintro ⟨k, hk⟩; omega
  rw [one, card_singleton]

/-- the comparison of two sets of letters in a mixed tight pair with the arcs of their places; `u` is the difference of the two sums of end points up to `j` half turns -/
theorem arcs_match {m : ℤ} (hm : 1 ≤ m) {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {a a' τ : ℤ}
    (hτ : τ = 2 * (a' - a) + T.card - S.card) (h0 : 0 ≤ τ) (h1 : τ ≤ 4 * m + 1) (h : PhaseBound m S T (m * τ + 1)) :
    (S ∩ T).card = (ac (a : Z4) S.card ∩ ac (a' : Z4) T.card).card ∧
      (τ ≤ 4 ∨ ((a : Z4) ∈ ac (a' : Z4) T.card ↔ ((a + S.card : ℤ) : Z4) ∈ ac (a' : Z4) T.card)) := by
  have s1 := card_pos.2 hS
  have s2 := card_lt_card (ssubset_univ_iff.2 hS')
  have t1 := card_pos.2 hT
  have t2 := card_lt_card (ssubset_univ_iff.2 hT')
  rw [card_univ, ZMod.card] at s2 t2
  obtain ⟨p, hp⟩ : ∃ p : Fin 4, p.val = S.card := ⟨⟨S.card, by omega⟩, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p : Fin 4, p.val = T.card := ⟨⟨T.card, by omega⟩, rfl⟩
  have four : ((4 : ℤ) : Z4) = 0 := by decide
  -- the inequality for nested sets
  have nest : ∀ {j q : ℤ}, |m * τ + 1 - j * (4 * m + 2)| ≤ m * q + 1 → 0 ≤ q → q ≤ 2 → (τ - q) % 2 = 0 → -q ≤ τ - 4 * j ∧ τ - 4 * j ≤ q ∧ (τ - 4 * j = -q → τ ≤ 4) := by
    intro j q hb hq0 hq2 hpar
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have c1 : m * (τ - 4 * j - q) ≤ 2 * j := by linarith
    have c2 : 2 * j - 2 ≤ m * (τ - 4 * j + q) := by linarith
    have d1 : τ - 4 * j ≤ q := by
      by_contra hc
      have : 2 ≤ τ - 4 * j - q := by omega
      have : m * 2 ≤ m * (τ - 4 * j - q) := mul_le_mul_of_nonneg_left this (by omega)
      omega
    have d2 : -q ≤ τ - 4 * j := by
      by_contra hc
      have : τ - 4 * j + q ≤ -2 := by omega
      have : m * (τ - 4 * j + q) ≤ m * (-2) := mul_le_mul_of_nonneg_left this (by omega)
      omega
    refine ⟨d2, d1, fun e => ?_⟩
    rw [e, show -q + q = 0 by ring, mul_zero] at c2
    omega
  have hcc := c_compl T
  obtain ⟨j, hj | ⟨c1, c2, c3, hj⟩⟩ := h
  · by_cases ev : Even j
    · obtain ⟨i, hi⟩ := ev
      rw [show cpl j T = T from cpl_even ⟨i, hi⟩ T] at hj
      rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hle := card_le_card h2
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a + 4 * i - a' := ⟨⟨(a + 4 * i - a').toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) - (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he]; push_cast
          linear_combination (i : Z4) * four
        have k := even_sub (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [hp, hp', ← hr] at k
        refine ⟨by rw [k.1, inter_eq_left.2 h2], ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
      · have hle := card_le_card h2
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a' - a - 4 * i := ⟨⟨(a' - a - 4 * i).toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) + (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he]; push_cast
          linear_combination (i : Z4) * four
        have k := even_sup (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [hp, hp', ← hr] at k
        refine ⟨by rw [k.1, inter_eq_right.2 h2], ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
    · obtain ⟨i, hi⟩ := Int.not_even_iff_odd.1 ev
      rw [show cpl j T = Tᶜ from cpl_odd ev T] at hj
      rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hle := card_le_card h2
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a' - a - 4 * i - S.card := ⟨⟨(a' - a - 4 * i - S.card).toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) + (p.val : Z4) + (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he, hp]; push_cast
          linear_combination (i : Z4) * four
        have k := odd_sub (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [← hr, hp, hp'] at k
        refine ⟨by rw [k.1, disjoint_iff_inter_eq_empty.1 (subset_compl_iff_disjoint_right.1 h2), card_empty], ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
      · have hle := card_le_card h2
        have hun : S ∪ T = univ := by
          ext x; simp only [mem_union, mem_univ, iff_true]
          by_cases hx : x ∈ T
          · exact Or.inr hx
          · exact Or.inl (h2 (mem_compl.2 hx))
        have hcu := card_union_add_card_inter S T
        rw [hun, card_univ, ZMod.card] at hcu
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a' - a - 4 * i - 4 + T.card := ⟨⟨(a' - a - 4 * i - 4 + T.card).toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) - (p'.val : Z4) + (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he, hp']; push_cast
          linear_combination ((i : Z4) + 1) * four
        have k := odd_sup (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [← hr, hp, hp'] at k
        refine ⟨by rw [k.1]; omega, ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
  · have e1 : m * (τ - 2 - 4 * j) = 2 * j := by linarith
    have e2 : τ - 2 - 4 * j = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m * (τ - 2 - 4 * j) ≤ m * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : m * 2 ≤ m * (τ - 2 - 4 * j) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    rw [e2, mul_zero] at e1
    have hr : (a' : Z4) = (a : Z4) + 1 := by rw [show a' = a + 1 by omega]; push_cast; ring
    refine ⟨?_, Or.inl (by omega)⟩
    rw [c1, c2, hr, cross_arc, c3]

/-- a tight pair of two different rays of one copy is a pair of the pair rule -/
theorem rule_of_constraints {m : ℕ} (hm : 1 ≤ m) {S T : Finset Z4} {c t t' : ℤ} (h1 : (t - c - ((S.card : ℤ) - 1)) % 2 = 0) (h2 : (t' - c - ((T.card : ℤ) - 1)) % 2 = 0)
    (h : PhaseBound m S T (m * t' - m * t)) (hne : ∀ j : ℤ, S = cpl j T → (m : ℤ) * (t' - t) ≠ j * (4 * m + 2)) : Rule 3 m S T t t' := by
  have hcc := c_compl T
  have hcp : ∀ j : ℤ, (((cpl j T).card : ℤ) - T.card) % 2 = 0 := fun j => by
    by_cases h : Even j
    · rw [cpl_even h]; omega
    · rw [cpl_odd h]; omega
  have cut : ∀ {j q : ℤ}, |(m : ℤ) * t' - m * t - j * (4 * m + 2)| ≤ m * q + 1 → (t' - t - q) % 2 = 0 → |(m : ℤ) * (t' - t) - j * (4 * m + 2)| ≤ m * q := by
    intro j q hb hpar
    obtain ⟨i, hi⟩ : ∃ i, t' - t = q + 2 * i := ⟨(t' - t - q) / 2, by omega⟩
    have e : (m : ℤ) * t' - m * t - j * (4 * m + 2) = m * q + 2 * (m * i - j * (2 * m + 1)) := by
      linear_combination (m : ℤ) * hi
    have e' : (m : ℤ) * (t' - t) - j * (4 * m + 2) = m * q + 2 * (m * i - j * (2 * m + 1)) := by linear_combination (m : ℤ) * hi
    rw [e] at hb; rw [e']
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    generalize (m : ℤ) * q = x at *
    generalize (m : ℤ) * i - j * (2 * m + 1) = y at *
    exact abs_le.2 ⟨by omega, by omega⟩
  obtain ⟨j, hj | ⟨c1, c2, c3, hj⟩⟩ := h
  · have hp := hcp j
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := cut h4 (by omega)
      refine ⟨j, Or.inl ⟨h3.ssubset_of_ne fun e => hne j e ?_, by convert h5 using 3; push_cast; ring⟩⟩
      rw [← e, sub_self, mul_zero] at h5
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)
    · have h5 := cut h4 (by omega)
      refine ⟨j, Or.inr ⟨h3.ssubset_of_ne fun e => hne j e.symm ?_, by convert h5 using 3; push_cast; ring⟩⟩
      rw [e, sub_self, mul_zero] at h5
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, t' - t = 2 * i := ⟨(t' - t) / 2, by omega⟩
    have e : 2 * ((m : ℤ) * i - j * (2 * m + 1) - m) = 1 := by linear_combination hj - (m : ℤ) * hi
    omega

end PathRealization

namespace PathRealization

open F1 F16 F74 FUSSNP
open FUSSRED (Cop)
open FUSSFIX (lz wS Ar av bv Adm)
open ROTCM (rotL)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- the height `b` for the middle node and `1` for the two end nodes -/
noncomputable def hgt (b : ℝ) (i : Fin 3) : ℝ := if i = 1 then b else 1

/-- the vector `ζ^k g ω_i` of `V ⊗ ℂ = V × V`, `ζ = exp(πi/(4m+2))`, `ω_i` the fundamental weights of type `A_3` -/
noncomputable def zv {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (m : ℕ) (k : ℤ) (g : W) (i : Fin 3) : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) :=
  rotL (Fin 3) (k * (Real.pi / (4 * m + 2))) (F16.CoxeterSystem.geometricRepresentation cs g (TWM.fundW (CoxeterMatrix.A 3) i), 0)

section Main
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)

local notation "Z4" => ZMod (3 + 1)
local notation "V" => (Fin 3 →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bil" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3)
local notation "Vx" => FUSS.FussVtx (Fin 3)

theorem p3 : 0 < 3 := by norm_num
theorem irr3 : IsIrreducible (CoxeterMatrix.A 3) := FUSSFIX.irr_typeA p3

/-- the weight of the set `S` -/
noncomputable def ws (S : Finset (ZMod (3 + 1))) : Fin 3 →₀ ℝ := wS cs χ p3 S

theorem ord4 : χ.order = 4 := FUSSFIX.order_A cs χ p3

/-! ### The places of the library as arcs -/

/-- a place given by its time and its node, in the form of the model of the vertices -/
noncomputable def pl (x : ℤ × Fin 3) : ℤ × (Fin 3 →₀ ℝ) := (x.1, SGINST.rt cs χ x.1 x.2)

theorem isPl_pl (x : ℤ × Fin 3) : FUSSP1.IsPl cs χ (pl cs χ x) ↔ FUSSPL.IsPl χ x := by
  constructor
  · rintro ⟨i, h1, h2⟩
    have : x.2 = i := SGINST.rt_inj cs χ _ h2
    unfold FUSSPL.IsPl; rw [this]; exact h1
  · intro h; exact ⟨x.2, h, rfl⟩

theorem ex_pl {y : ℤ × V} (hy : FUSSP1.IsPl cs χ y) : ∃ x, FUSSPL.IsPl χ x ∧ y = pl cs χ x := by
  obtain ⟨i, h1, h2⟩ := hy
  exact ⟨(y.1, i), h1, Prod.ext rfl h2⟩

theorem pl_snd (x : ℤ × Fin 3) : (pl cs χ x).2 = ρ (χ.prod false) (FUSSPL.dv χ x) := by
  unfold pl SGINST.rt FUSSPL.dv
  dsimp only
  rw [FUSSFAN.gT_F, F16.Glue.geometricRepresentation_mul_apply]

theorem lw_pl {x : ℤ × Fin 3} (hx : FUSSPL.IsPl χ x) : FUSSP1.lw χ (pl cs χ x) = ρ (χ.prod false) (FUSSPL.lv χ x) := by
  unfold FUSSP1.lw
  refine FUSSFAN.xv_of cs χ irr3 ?_
  rw [pl_snd]
  have h1 : ρ (SGINST.cox cs χ) (ρ (χ.prod false) (FUSSPL.lv χ x)) = ρ (χ.prod false) (FUSSPL.lv χ (x.1 + 2, x.2)) := by
    unfold SGINST.cox FUSSPL.lv
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    congr 2
    unfold FUSSPL.Fw
    dsimp only
    rw [show (x.1 + 2) / 2 = 1 + x.1 / 2 by omega, show (x.1 + 2) % 2 = x.1 % 2 by omega, zpow_one_add]
    have hK := HXT190.colour_prod_sq cs χ false
    simp only [mul_assoc]
    rw [← mul_assoc (χ.prod false) (χ.prod false) (_ * _), hK, one_mul]
    rw [← mul_assoc (χ.prod false) (χ.prod false) (_ * _), hK, one_mul]
  rw [h1, ← map_sub]
  congr 1
  have hx2 : FUSSPL.IsPl χ (x.1 + 2, x.2) := by unfold FUSSPL.IsPl at hx ⊢; dsimp only; rw [hx]; exact decide_eq_decide.2 (by omega)
  have hp := (FUSSFIX.isPl_iff cs χ p3 x).1 hx
  have h3 := (FUSSFIX.mesh cs χ p3 x.1 x.2 hp).2
  unfold FUSSPL.dv FUSSPL.lv
  rw [h3]
  unfold FUSSFIX.Lt
  rw [FUSSFIX.om'_nat]

/-! ### Equal rays -/

theorem ws_compl (S : Finset Z4) : ws cs χ Sᶜ = -ws cs χ S := (FUSSFIX.neg_wS cs χ p3 S).symm

theorem ws_ne {S : Finset Z4} (h : S.Nonempty) (h' : S ≠ Finset.univ) : ws cs χ S ≠ 0 := by
  intro h0
  have h1 := FUSSFIX.wS_inj cs χ p3 h h' (T := Sᶜ) (by rw [Finset.nonempty_iff_ne_empty]; intro e; exact h' (Finset.compl_eq_empty_iff _ |>.1 e))
    (by intro e; exact h.ne_empty (Finset.compl_eq_univ_iff _ |>.1 e)) (by
      change ws cs χ S = ws cs χ Sᶜ
      rw [ws_compl, h0, neg_zero])
  obtain ⟨x, hx⟩ := h
  have : x ∈ Sᶜ := h1 ▸ hx
  exact Finset.mem_compl.1 this hx

/-- equal rays have sets of the same type -/
theorem ray_card {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (hT : T.Nonempty) (hT' : T ≠ Finset.univ) {θ η : ℝ}
    (h : rotL (Fin 3) θ (ws cs χ S, 0) = rotL (Fin 3) η (ws cs χ T, 0)) : S.card = 2 ↔ T.card = 2 := by
  have h1 : (ws cs χ S, (0 : V)) = rotL (Fin 3) (η - θ) (ws cs χ T, 0) := by
    have h2 := congrArg (rotL (Fin 3) (-θ)) h
    rw [← ROTCM.rotL_add, ← ROTCM.rotL_add, neg_add_cancel] at h2
    rw [show η - θ = -θ + η by ring, ← h2, ROTCM.rotL_apply]; simp
  rw [ROTCM.rotL_apply] at h1
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [smul_zero, sub_zero, add_zero] at e1 e2
  have hs : Real.sin (η - θ) = 0 := (smul_eq_zero.1 e2.symm).resolve_right (ws_ne cs χ hT hT')
  have hc : Real.cos (η - θ) = 1 ∨ Real.cos (η - θ) = -1 := by
    have := Real.sin_sq_add_cos_sq (η - θ)
    rw [hs] at this
    exact mul_self_eq_one_iff.1 (by nlinarith)
  have hcc := c_compl T
  rcases hc with hc | hc
  · rw [hc, one_smul] at e1
    rw [FUSSFIX.wS_inj cs χ p3 hS hS' hT hT' e1]
  · rw [hc, neg_one_smul, ← ws_compl] at e1
    rw [FUSSFIX.wS_inj cs χ p3 hS hS' (T := Tᶜ) (by rw [Finset.nonempty_iff_ne_empty]; intro e; exact hT' (Finset.compl_eq_empty_iff _ |>.1 e))
      (by intro e; exact hT.ne_empty (Finset.compl_eq_univ_iff _ |>.1 e)) e1]
    omega

/-! ### The vertices of the fan in letters -/

variable {m : ℕ} (hm : 2 ≤ m) {vt : ℤ × (Fin 3 →₀ ℝ) → (Fin 3 →₀ ℝ) → FUSS.FussVtx (Fin 3)} (hV : FUSSFAN.Mdl cs χ m vt)

/-- the angle of a phase -/
noncomputable def ag (m : ℕ) (k : ℤ) : ℝ := k * (Real.pi / (4 * m + 2))

theorem ag_eq (t : ℤ) (b : Bool) : Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = ag m (m * t + if b then 1 else 0) := by
  rw [ord4 cs χ]; unfold ag
  have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
  cases b <;> simp <;> field_simp

/-- `v` is the vertex of the place `x` and the set `S` -/
def Is (vt : ℤ × (Fin 3 →₀ ℝ) → (Fin 3 →₀ ℝ) → FUSS.FussVtx (Fin 3)) (v : FUSS.FussVtx (Fin 3)) (x : ℤ × Fin 3) (S : Finset (ZMod (3 + 1))) : Prop :=
  FUSSPL.IsPl χ x ∧ S.card = (x.2 : ℕ) + 1 ∧ ∃ g : W, v = vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x))) ∧ ρ g (FUSSP1.lw χ (pl cs χ x)) = ws cs χ S

theorem card_pp {x : ℤ × Fin 3} {S : Finset Z4} (h : S.card = (x.2 : ℕ) + 1) : S.Nonempty ∧ S ≠ Finset.univ := by
  have := x.2.2
  exact ⟨Finset.card_pos.1 (by omega), fun e => by rw [e, Finset.card_univ, ZMod.card] at h; omega⟩

include hV in
theorem Is_ray {v : Vx} {x : ℤ × Fin 3} {S : Finset Z4} (h : Is cs χ vt v x S) (b : Bool) :
    rays χ m ⟨b, v⟩ = rotL (Fin 3) (ag m (m * x.1 + if b then 1 else 0)) (ws cs χ S, 0) := by
  obtain ⟨h1, -, g, rfl, h2⟩ := h
  have := hV.ray _ ((isPl_pl cs χ x).2 h1) g b
  rw [h2] at this ⊢
  rw [show rays χ m ⟨b, _⟩ = FUSSRAY.ray χ m b _ from rfl, this, ← ag_eq cs χ]; rfl

theorem Is_mk {x : ℤ × Fin 3} (hx : FUSSPL.IsPl χ x) (g : W) : ∃ S, Is cs χ vt (vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x)))) x S := by
  obtain ⟨σ, hσ⟩ := FUSSFIX.perm_of cs χ p3 (g * χ.prod false)
  refine ⟨(Ar cs χ p3 x).image σ, hx, (FUSSFIX.Ar_prop cs χ p3 x σ).2.2, g, rfl, ?_⟩
  rw [lw_pl cs χ hx, ← F16.Glue.geometricRepresentation_mul_apply, FUSSFIX.lv_arc cs χ p3 hx, FUSSFIX.act_wS cs χ p3 hσ]; rfl

/-- a place and a set of the right size give a vertex -/
theorem Is_ex {x : ℤ × Fin 3} (hx : FUSSPL.IsPl χ x) {S : Finset Z4} (hS : S.card = (x.2 : ℕ) + 1) : ∃ g : W, ρ g (FUSSP1.lw χ (pl cs χ x)) = ws cs χ S := by
  obtain ⟨σ, h1, -⟩ := two_sets (A := Ar cs χ p3 x) (B := ∅) (S := S) (T := ∅) (by rw [FUSSFIX.card_Ar, hS]) rfl (by simp)
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ p3 σ
  refine ⟨w * (χ.prod false)⁻¹, ?_⟩
  rw [lw_pl cs χ hx, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, FUSSFIX.lv_arc cs χ p3 hx, FUSSFIX.act_wS cs χ p3 hw, h1]; rfl

include hV hm in
/-- each vertex has a place in each window -/
theorem Is_win {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (s : ℤ) : ∃ x S, Is cs χ vt v x S ∧ s ≤ x.1 ∧ x.1 < s + (4 * m + 2) := by
  obtain ⟨y, g, hy, rfl⟩ := (hV.vert v).1 hv
  have hper : FUSSP1.per χ m = 4 * m + 2 := by unfold FUSSP1.per; rw [ord4 cs χ]; push_cast; ring
  set k := -((y.1 - s) / (4 * (m : ℤ) + 2)) with hk
  have h1 := FUSSFAN.vt_sh cs χ irr3 hV hy.1 g (g * (SGINST.cox cs χ ^ k)⁻¹) k (by
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right])
  obtain ⟨x, hx, he⟩ := ex_pl cs χ (FUSSFAN.sh_pl cs χ irr3 hy.1 (m := m) k)
  rw [h1, he]
  obtain ⟨S, hS⟩ := Is_mk cs χ (vt := vt) hx (g * (SGINST.cox cs χ ^ k)⁻¹)
  refine ⟨x, S, hS, ?_⟩
  have e : x.1 = y.1 + k * (4 * m + 2) := by
    have := congrArg Prod.fst he
    unfold FUSSP1.sh pl at this
    dsimp only at this
    rw [← this, hper]
  have e1 := Int.ediv_mul_le (y.1 - s) (show (4 * (m : ℤ) + 2) ≠ 0 by omega)
  have e2 := Int.lt_ediv_add_one_mul_self (y.1 - s) (show (0 : ℤ) < 4 * (m : ℤ) + 2 by omega)
  rw [e, hk]
  constructor <;> linarith

include hV hm in
theorem Is_vert {v : Vx} {x : ℤ × Fin 3} {S : Finset Z4} (h : Is cs χ vt v x S) : v ∈ verts (P1OF.cpfL cs χ m) := by
  obtain ⟨h1, -, g, rfl, -⟩ := h
  have := hV.win {pl cs χ x} x.1 g (fun y hy => by
    rw [Finset.mem_singleton.1 hy]
    exact ⟨(isPl_pl cs χ x).2 h1, le_rfl, by have := FUSSP1.per_pos cs χ m; change x.1 < _; linarith⟩)
    (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
  exact FUSSFAN.fa_vert cs χ irr3 hV (by omega) this (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))

/-! ### Heights and linear functions -/

open Classical in
/-- the height of a vertex of a copy: `b` if its ray belongs to a set of two letters, else `1` -/
noncomputable def Ht (m : ℕ) (b : ℝ) (a : Cop Bool (FUSS.FussVtx (Fin 3))) : ℝ :=
  if ∃ (S : Finset (ZMod (3 + 1))) (θ : ℝ), S.card = 2 ∧ rays χ m a = rotL (Fin 3) θ (ws cs χ S, 0) then b else 1

theorem Ht_eq {b : ℝ} {a : Cop Bool Vx} {S : Finset Z4} {θ : ℝ} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (h : rays χ m a = rotL (Fin 3) θ (ws cs χ S, 0)) :
    Ht cs χ m b a = hh b S := by
  unfold Ht hh
  by_cases h2 : S.card = 2
  · rw [if_pos ⟨S, θ, h2, h⟩, if_pos h2]
  rw [if_neg ?_, if_neg h2]
  rintro ⟨T, η, h3, h4⟩
  exact h2 <| (ray_card cs χ hS hS' (Finset.card_pos.1 (by omega)) (fun e => by rw [e, Finset.card_univ, ZMod.card] at h3; omega) (h.symm.trans h4)).2 h3

/-- half of the angle `π/(4m+2)` -/
noncomputable def tt (m : ℕ) : ℝ := Real.pi / (8 * m + 4)

/-- the coefficients of a linear function -/
noncomputable def ca (L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ) (p : ZMod (3 + 1)) : ℝ := L (lz cs χ p3 p, 0)
noncomputable def cb (L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ) (p : ZMod (3 + 1)) : ℝ := L (0, lz cs χ p3 p)

theorem ca_sum (L : (V × V) →ₗ[ℝ] ℝ) (S : Finset Z4) : ∑ p ∈ S, ca cs χ L p = L (ws cs χ S, 0) := by
  unfold ca ws wS
  rw [← map_sum]; congr 1
  ext1
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem cb_sum (L : (V × V) →ₗ[ℝ] ℝ) (S : Finset Z4) : ∑ p ∈ S, cb cs χ L p = L (0, ws cs χ S) := by
  unfold cb ws wS
  rw [← map_sum]; congr 1
  ext1
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem L_FF (L : (V × V) →ₗ[ℝ] ℝ) (S : Finset Z4) (k : ℤ) : L (rotL (Fin 3) (ag m k) (ws cs χ S, 0)) = FF (tt m) (ca cs χ L) (cb cs χ L) S k := by
  unfold FF wv
  rw [ca_sum, cb_sum, ROTCM.rotL_apply]
  have e : 2 * (k : ℝ) * tt m = ag m k := by
    unfold tt ag
    have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    have : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
    field_simp; ring
  rw [e]
  dsimp only
  rw [smul_zero, smul_zero, sub_zero, add_zero]
  have : (Real.cos (ag m k) • ws cs χ S, Real.sin (ag m k) • ws cs χ S) = Real.cos (ag m k) • ((ws cs χ S, 0) : V × V) + Real.sin (ag m k) • ((0, ws cs χ S) : V × V) := by
    ext1 <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem zer (L : (V × V) →ₗ[ℝ] ℝ) : Zer (ca cs χ L) (cb cs χ L) := by
  have h : ws cs χ Finset.univ = 0 := FUSSFIX.sum_lz cs χ p3
  constructor
  · rw [ca_sum, h]; exact map_zero L
  · rw [cb_sum, h]; exact map_zero L

/-- the vertices of the two copies -/
noncomputable def VS (m : ℕ) : Finset (Cop Bool (FUSS.FussVtx (Fin 3))) :=
  (verts (P1OF.cpfL cs χ m)).image (Cop.mk false) ∪ (verts (P1OF.cpfL cs χ m)).image (Cop.mk true)

theorem mem_VS {a : Cop Bool Vx} : a ∈ VS cs χ m ↔ a.vx ∈ verts (P1OF.cpfL cs χ m) := by
  obtain ⟨c, v⟩ := a
  unfold VS
  cases c <;> simp

/-- the phases of the vertices of the two copies are all phases -/
theorem phases (S : Finset Z4) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (k : ℤ) : ∃ (x : ℤ × Fin 3) (c : Bool) (j : ℤ), FUSSPL.IsPl χ x ∧ (FUSSFIX.cpl j S).card = (x.2 : ℕ) + 1 ∧
    (m : ℤ) * x.1 + (if c then 1 else 0) = k - j * (4 * m + 2) := by
  have h1 := Finset.card_pos.2 hS
  have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS')
  rw [Finset.card_univ, ZMod.card] at h2
  have hcc := c_compl S
  set e : ℤ := FUSSFIX.c0 cs χ p3 + S.card - 1 with he
  set c := (k - m * e) / 2 with hc
  have h3 : 1 ≤ (FUSSFIX.cpl c S).card ∧ (FUSSFIX.cpl c S).card ≤ 3 ∧ (((FUSSFIX.cpl c S).card : ℤ) - S.card) % 2 = 0 := by
    by_cases h : Even c
    · rw [FUSSFIX.cpl_even h]; omega
    · rw [FUSSFIX.cpl_odd h]; omega
  refine ⟨(e - 4 * c, ⟨(FUSSFIX.cpl c S).card - 1, by omega⟩), decide ((k - m * e) % 2 = 1), c, ?_, by simp only; omega, ?_⟩
  · rw [FUSSFIX.isPl_iff cs χ p3]; simp only; omega
  · simp only [decide_eq_true_eq]
    have e1 : (m : ℤ) * (e - 4 * c) = m * e - 4 * (m * c) := by ring
    have e2 : c * (4 * (m : ℤ) + 2) = 4 * (m * c) + 2 * c := by ring
    rw [e1, e2]
    generalize (m : ℤ) * e = u at *
    split_ifs <;> omega

include hV hm in
theorem lows {b : ℝ} (P : Dat m (tt m) b) {L : (V × V) →ₗ[ℝ] ℝ} (hL : Low (rays χ m) (VS cs χ m) (Ht cs χ m b) L) : Lows (tt m) b (ca cs χ L) (cb cs χ L) := by
  refine { zer cs χ L with le := fun S hS hS' k => ?_ }
  obtain ⟨x, c, j, h1, h2, h3⟩ := phases cs χ (m := m) S hS hS' k
  obtain ⟨g1, g2, g3⟩ := cpl_prop (β := b) hS hS' j
  obtain ⟨g, hg⟩ := Is_ex cs χ h1 h2
  have hI : Is cs χ vt (vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x)))) x (FUSSFIX.cpl j S) := ⟨h1, h2, g, rfl, hg⟩
  have h4 := hL ⟨c, _⟩ (mem_VS cs χ |>.2 (Is_vert cs χ hm hV hI))
  rw [Ht_eq cs χ g1 g2 (Is_ray cs χ hV hI c), Is_ray cs χ hV hI c, L_FF, h3, g3] at h4
  rwa [← FF_cpl P (zer cs χ L) S k j]

/-! ### Tight pairs -/

section Pairs
variable {b : ℝ} (P : Dat m (tt m) b) {L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Low (rays χ m) (VS cs χ m) (Ht cs χ m b) L)

include hV hm P hL in
theorem tight_constraints {v v' : Vx} {x x' : ℤ × Fin 3} {S S' : Finset Z4} (h : Is cs χ vt v x S) (h' : Is cs χ vt v' x' S') {c c' : Bool}
    (hT : (⟨c, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) (hT' : (⟨c', v'⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) :
    PhaseBound m S S' (((m : ℤ) * x'.1 + if c' then 1 else 0) - (m * x.1 + if c then 1 else 0)) := by
  obtain ⟨g1, g2⟩ := card_pp h.2.1
  obtain ⟨g1', g2'⟩ := card_pp h'.2.1
  have e := (mem_Tt.1 hT).2
  have e' := (mem_Tt.1 hT').2
  rw [Ht_eq cs χ g1 g2 (Is_ray cs χ hV h c), Is_ray cs χ hV h c, L_FF] at e
  rw [Ht_eq cs χ g1' g2' (Is_ray cs χ hV h' c'), Is_ray cs χ hV h' c', L_FF] at e'
  exact constraints P (lows cs χ hm hV P hL) g1 g2 g1' g2' e e'

include hV hm P hL in
/-- tight vertices of different copies are linked -/
theorem tight_link {v v' : Vx} (hT : (⟨false, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L)
    (hT' : (⟨true, v'⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) : FUSSFAN.LK cs χ m vt v v' := by
  obtain ⟨x, S, h, -⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 (mem_Tt.1 hT).1) 0
  obtain ⟨x', S', h', w1, w2⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 (mem_Tt.1 hT').1) x.1
  have ht := tight_constraints cs χ hm hV P hL h h' hT hT'
  obtain ⟨g1, g2⟩ := card_pp h.2.1
  obtain ⟨g1', g2'⟩ := card_pp h'.2.1
  have a1 := FUSSFIX.ab_sum cs χ p3 h.1
  have a2 := FUSSFIX.ab_len cs χ p3 x
  have b1 := FUSSFIX.ab_sum cs χ p3 h'.1
  have b2 := FUSSFIX.ab_len cs χ p3 x'
  have c1 := h.2.1
  have c2 := h'.2.1
  obtain ⟨m1, m2⟩ := arcs_match (m := m) (by omega) g1 g2 g1' g2' (a := av cs χ p3 x) (a' := av cs χ p3 x') (τ := x'.1 - x.1) (by omega) (by omega) (by omega) (by
    convert ht using 1; simp; ring)
  have r1 : Ar cs χ p3 x = ac (av cs χ p3 x : Z4) S.card := arc_ac _ _ _ (by rw [c1]; omega)
  have r2 : Ar cs χ p3 x' = ac (av cs χ p3 x' : Z4) S'.card := arc_ac _ _ _ (by rw [c2]; omega)
  rw [← r1, ← r2] at m1
  rw [← r2, show av cs χ p3 x + (S.card : ℤ) = bv cs χ p3 x by omega, ← FUSSFIX.form_dl cs χ p3 h.1 h'.1] at m2
  obtain ⟨σ, s1, s2⟩ := two_sets (A := Ar cs χ p3 x) (B := Ar cs χ p3 x') (S := S) (T := S') (by rw [FUSSFIX.card_Ar, c1]) (by rw [FUSSFIX.card_Ar, c2]) m1.symm
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ p3 σ
  have hh1 : ∀ {y : ℤ × Fin 3}, FUSSPL.IsPl χ y → ρ (w * (χ.prod false)⁻¹) (FUSSP1.lw χ (pl cs χ y)) = ws cs χ ((Ar cs χ p3 y).image σ) := fun {y} hy => by
    rw [lw_pl cs χ hy, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, FUSSFIX.lv_arc cs χ p3 hy, FUSSFIX.act_wS cs χ p3 hw]; rfl
  obtain ⟨k1, -, g, k2, k3⟩ := h
  obtain ⟨k1', -, g', k2', k3'⟩ := h'
  refine ⟨pl cs χ x, pl cs χ x', w * (χ.prod false)⁻¹, (isPl_pl cs χ x).2 k1, (isPl_pl cs χ x').2 k1', by change 0 ≤ x'.1 - x.1; omega, ?_, ?_, ?_, ?_⟩
  · unfold FUSSP1.per; rw [ord4 cs χ]; change x'.1 - x.1 < _; push_cast; linarith
  · refine m2.imp (fun h => by rw [ord4 cs χ]; exact h) fun h => ?_
    rw [pl_snd, lw_pl cs χ k1', F16.Glue.geometricForm_geometricRepresentation]; exact h
  · change v = _ at k2; rw [k2, k3, hh1 k1, s1]
  · change v' = _ at k2'; rw [k2', k3', hh1 k1', s2]

include hV hm P hL in
/-- the tight vertices of one copy are a face -/
theorem tight_face (c : Bool) (f : Finset Vx) (hf : ∀ v ∈ f, (⟨c, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) : f ∈ P1OF.cpfL cs χ m := by
  obtain ⟨U, hU1, -, hU3, -⟩ := FUSSFIX.letter_model cs χ p3 (m := m) (by omega)
  have hfv : ∀ v ∈ f, v ∈ verts (P1OF.cpfL cs χ m) := fun v hv => (mem_VS cs χ).1 (mem_Tt.1 (hf v hv)).1
  have inj := (FUSSRAY.unitProof_FUSSRAY (Fin 3) W (CoxeterMatrix.A 3) cs irr3 χ m (by omega)).2.1
  refine (hU3 f).2 ⟨hfv, fun S t S' t' ha ha' h1 h2 hne => ?_⟩
  have mk : ∀ {S t}, Adm cs χ p3 S t → ∃ x : ℤ × Fin 3, x.1 = t ∧ Is cs χ vt (U S t) x S := by
    intro S t ha
    have hx := FUSSFIX.adm_pl cs χ p3 ha
    have hc : S.card = ((FUSSFIX.nd p3 S : Fin 3) : ℕ) + 1 := by
      obtain ⟨q1, q2⟩ := FUSSFIX.nd_val p3 ha.1 ha.2.1; omega
    obtain ⟨g, hg⟩ := Is_ex cs χ hx hc
    have hI : Is cs χ vt (vt (pl cs χ (t, FUSSFIX.nd p3 S)) (ρ g (FUSSP1.lw χ (pl cs χ (t, FUSSFIX.nd p3 S))))) (t, FUSSFIX.nd p3 S) S := ⟨hx, hc, g, rfl, hg⟩
    have e : U S t = vt (pl cs χ (t, FUSSFIX.nd p3 S)) (ρ g (FUSSP1.lw χ (pl cs χ (t, FUSSFIX.nd p3 S)))) := by
      refine ((inj _ (hU1 S t ha).1 false).2 _ (Is_vert cs χ hm hV hI) false 1 one_pos ?_).2
      have e1 := Is_ray cs χ hV hI false
      rw [show rays χ m ⟨false, _⟩ = FUSSRAY.ray χ m false _ from rfl] at e1
      rw [one_smul, e1, (hU1 S t ha).2 false, ← ag_eq cs χ, ord4 cs χ]
      norm_num [ws]
    exact ⟨_, rfl, e ▸ hI⟩
  obtain ⟨x, e1, hI⟩ := mk ha
  obtain ⟨x', e2, hI'⟩ := mk ha'
  have ht := tight_constraints cs χ hm hV P hL hI hI' (hf _ h1) (hf _ h2)
  rw [e1, e2] at ht
  refine rule_of_constraints (by omega) (c := FUSSFIX.c0 cs χ p3) ha.2.2 ha'.2.2 (by convert ht using 1; ring) fun j hj1 hj2 => hne ?_
  refine ((inj _ (hU1 S t ha).1 false).2 _ (hU1 S' t' ha').1 false 1 one_pos ?_).2
  have r1 := Is_ray cs χ hV hI false
  have r2 := Is_ray cs χ hV hI' false
  rw [show rays χ m ⟨false, _⟩ = FUSSRAY.ray χ m false _ from rfl] at r1 r2
  rw [one_smul, r1, r2, e1, e2, hj1]
  have e3 : ag m (m * t' + if false then 1 else 0) = ag m (m * t + if false then 1 else 0) + j * Real.pi := by
    have h5 : (m : ℝ) * (t' - t) = j * (4 * m + 2) := by exact_mod_cast hj2
    unfold ag
    have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    simp only [Bool.false_eq_true, if_false, add_zero]
    push_cast
    field_simp
    linear_combination h5
  rw [e3, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  by_cases hj : Even j
  · rw [FUSSFIX.cpl_even hj, hj.neg_one_zpow, one_mul, one_mul]
  · rw [FUSSFIX.cpl_odd hj, (Int.not_even_iff_odd.1 hj).neg_one_zpow, ws_compl]; simp

include hV hm P hL in
/-- if the tight rays span, they are a cone of the fan -/
theorem tight_mem (hs : Submodule.span ℝ (rays χ m '' (Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L : Set (Cop Bool Vx))) = ⊤) :
    Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L ∈ FUSSFAN.Xi cs χ m vt := by
  classical
  set T := Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L with hTdef
  let A : Bool → Finset Vx := fun c => (T.filter fun a => a.cp = c).image Cop.vx
  have hA : ∀ c v, v ∈ A c ↔ (⟨c, v⟩ : Cop Bool Vx) ∈ T := by
    intro c v
    simp only [A, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c', v'⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
    · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩
  have hface : ∀ c, A c ∈ P1OF.cpfL cs χ m := fun c => tight_face cs χ hm hV P hL c (A c) fun v hv => (hA c v).1 hv
  have hle : ∀ c, (A c).card ≤ 3 := fun c => by
    obtain ⟨f, -, h1, h2⟩ := hV.pure _ (hface c)
    have := Finset.card_le_card h1
    rwa [h2, Fintype.card_fin] at this
  have hTcc : T = FUSSFAN.cc (A false) (A true) := by
    ext a
    obtain ⟨c, v⟩ := a
    rw [FUSSFAN.mem_cc]
    cases c <;> simp [hA]
  have hcard : 6 ≤ T.card := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (rays χ m '' (T : Set (Cop Bool Vx)))) = 6 := by
      rw [hs, finrank_top]; simp [Module.finrank_prod]
    have h2 := finrank_span_finset_le_card (R := ℝ) (T.image (rays χ m))
    rw [Finset.coe_image] at h2
    have h3 : (T.image (rays χ m)).card ≤ T.card := Finset.card_image_le
    have h4 : Set.finrank ℝ (rays χ m '' (T : Set (Cop Bool Vx))) = 6 := h1
    omega
  have h6 : T.card = (A false).card + (A true).card := by
    conv_lhs => rw [hTcc]
    exact FUSSFAN.cc_card _ _
  have h7 := hle false
  have h8 := hle true
  rw [FUSSFAN.mem_Xi]
  refine ⟨A false, A true, ⟨⟨hface _, by rw [Fintype.card_fin]; omega⟩, ⟨hface _, by rw [Fintype.card_fin]; omega⟩, fun v hv v' hv' => ?_⟩, hTcc.le⟩
  exact tight_link cs χ hm hV P hL ((hA _ _).1 hv) ((hA _ _).1 hv')

end Pairs

end Main
end PathRealization

namespace PathRealization

open F1 F16 F74 FUSSNP
open FUSSRED (Cop)
open ROTCM (rotL)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Last
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)

local notation "Z4" => ZMod (3 + 1)
local notation "V" => (Fin 3 →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Vx" => FUSS.FussVtx (Fin 3)

/-- the interval of the heights in terms of the angle `π/(8m+4)` -/
theorem dat {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (h1 : Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) < b)
    (h2 : b * (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2))) < 2) : Dat m (tt m) b := by
  have h4 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
  have h8 : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
  have e : (m : ℝ) * Real.pi / (4 * m + 2) = Real.pi / 4 - tt m := by unfold tt; field_simp; ring
  have e2 : Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) = √2 * Real.cos (tt m) := by
    rw [e, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  rw [e2] at h1 h2
  refine ⟨by exact_mod_cast hm, ?_, h1, ?_⟩
  · unfold tt; push_cast; field_simp; ring
  · have h9 : (0 : ℝ) < √2 := by positivity
    have h10 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc h9.le
    nlinarith

/-- each vector `ζ^k g ω_i` is the vector of a phase and a set of letters -/
theorem zv_ws (m : ℕ) (k : ℤ) (g : W) (i : Fin 3) : ∃ S : Finset (ZMod (3 + 1)), S.card = (i : ℕ) + 1 ∧ zv cs m k g i = rotL (Fin 3) (ag m k) (ws cs χ S, 0) := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, FUSSPL.IsPl χ (t, i) := by
    cases h : χ.colour i
    · exact ⟨0, by unfold FUSSPL.IsPl; rw [h]; rfl⟩
    · exact ⟨1, by unfold FUSSPL.IsPl; rw [h]; rfl⟩
  obtain ⟨σ, hσ⟩ := FUSSFIX.perm_of cs χ p3 (g * (FUSSPL.Fw χ t)⁻¹)
  refine ⟨(FUSSFIX.Ar cs χ p3 (t, i)).image σ, (FUSSFIX.Ar_prop cs χ p3 (t, i) σ).2.2, ?_⟩
  unfold zv ws
  rw [← FUSSFIX.act_wS cs χ p3 hσ, ← FUSSFIX.lv_arc cs χ p3 ht]
  unfold FUSSPL.lv
  rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]; rfl

/-- each set of letters is the vector of a group element and a fundamental weight -/
theorem ws_zv (m : ℕ) (k : ℤ) {S : Finset (ZMod (3 + 1))} {i : Fin 3} (hS : S.card = (i : ℕ) + 1) : ∃ g : W, rotL (Fin 3) (ag m k) (ws cs χ S, 0) = zv cs m k g i := by
  obtain ⟨T, hT, hz⟩ := zv_ws cs χ m k 1 i
  obtain ⟨σ, h1, -⟩ := two_sets (A := T) (B := ∅) (S := S) (T := ∅) (by rw [hT, hS]) rfl (by simp)
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ p3 σ
  refine ⟨w, ?_⟩
  have h2 : ws cs χ S = ρ w (ws cs χ T) := by rw [← h1]; exact (FUSSFIX.act_wS cs χ p3 hw T).symm
  have h3 : ws cs χ T = TWM.fundW (CoxeterMatrix.A 3) i := by
    unfold zv at hz
    rw [F16.Glue.geometricRepresentation_one_apply] at hz
    have := congrArg (rotL (Fin 3) (-(ag m k))) hz
    rw [show (k : ℝ) * (Real.pi / (4 * m + 2)) = ag m k from rfl, ← ROTCM.rotL_add, ← ROTCM.rotL_add, neg_add_cancel, ROTCM.rotL_apply, ROTCM.rotL_apply] at this
    have := congrArg Prod.fst this
    simpa using this.symm
  rw [h2, h3]; rfl

theorem hgt_hh {b : ℝ} {S : Finset Z4} {i : Fin 3} (hS : S.card = (i : ℕ) + 1) : hgt b i = hh b S := by
  unfold hgt hh
  exact if_congr ⟨fun h => by rw [hS, h]; rfl, fun h => Fin.ext (by rw [hS] at h; simp only [Fin.val_one]; omega)⟩ rfl rfl

/-- each vector `ζ^k g ω_i` is the ray of a vertex of the fan, with the height `hgt b i` -/
theorem all_rays {m : ℕ} (hm : 2 ≤ m) {vt : ℤ × (Fin 3 →₀ ℝ) → (Fin 3 →₀ ℝ) → FUSS.FussVtx (Fin 3)} (hV : FUSSFAN.Mdl cs χ m vt) (b : ℝ) (k : ℤ) (g : W) (i : Fin 3) :
    ∃ a ∈ VS cs χ m, rays χ m a = zv cs m k g i ∧ Ht cs χ m b a = hgt b i := by
  obtain ⟨S, hS, hz⟩ := zv_ws cs χ m k g i
  obtain ⟨g1, g2⟩ := card_pp (x := (0, i)) hS
  obtain ⟨x, c, j, h1, h2, h3⟩ := phases cs χ (m := m) S g1 g2 k
  obtain ⟨q1, q2, q3⟩ := cpl_prop (β := b) g1 g2 j
  obtain ⟨g', hg'⟩ := Is_ex cs χ h1 h2
  obtain ⟨v, hv⟩ : ∃ v, v = vt (pl cs χ x) (ρ g' (FUSSP1.lw χ (pl cs χ x))) := ⟨_, rfl⟩
  have hI : Is cs χ vt v x (FUSSFIX.cpl j S) := ⟨h1, h2, g', hv, hg'⟩
  have hr := Is_ray cs χ hV hI c
  refine ⟨⟨c, v⟩, (mem_VS cs χ).2 (Is_vert cs χ hm hV hI), ?_, by rw [Ht_eq cs χ q1 q2 hr, q3, hgt_hh hS]⟩
  rw [hr, hz, h3]
  have e3 : ag m (k - j * (4 * m + 2)) = ag m k - j * Real.pi := by
    unfold ag
    have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp
  rw [e3, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi]
  by_cases hj : Even j
  · rw [FUSSFIX.cpl_even hj, hj.neg_one_zpow, one_mul, one_mul]
  · rw [FUSSFIX.cpl_odd hj, (Int.not_even_iff_odd.1 hj).neg_one_zpow, ws_compl]; simp

/-- The full height interval of Theorem 5.3. -/
def PathHeights : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ Φ, IsClusterFan cs χ m Φ →
    (∀ b : ℝ, Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) < b →
      b * (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2))) < 2 →
      ∃ f : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) → ℝ, LinearOnFan (rays χ m) Φ f ∧ StrictlyConvexOnFan (rays χ m) Φ f ∧
        (∀ (k : ℤ) (g : W) (i : Fin 3), f (zv cs m k g i) = hgt b i) ∧
        {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}.Finite ∧
        (∀ z, f z ≤ 1 ↔ z ∈ convexHull ℝ {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}) ∧
        IsFaceFan (rays χ m) Φ (convexHull ℝ {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}) ∧
        (∀ (k : ℤ) (g : W) (i : Fin 3), (hgt b i)⁻¹ • zv cs m k g i ∈ (convexHull ℝ {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}).extremePoints ℝ) ∧
        IsNormalFan (rays χ m) Φ {L | ∀ (k : ℤ) (g : W) (i : Fin 3), L (zv cs m k g i) ≤ hgt b i}) ∧
    (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) < √2 ∧
      √2 * (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2))) < 2)

set_option maxHeartbeats 4000000 in
/-- The proof of `PathHeights`; see the proof at the head of this file. -/
theorem path_heights : PathHeights := by
  intro W _ _ cs χ m hm Φ hΦ
  constructor
  · intro b hb1 hb2
    obtain ⟨vt, hV, rfl⟩ := hΦ
    have P := dat (by omega) hb1 hb2
    have hF : IsCompleteFan (⊤ : Submodule ℝ ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ))) (rays χ m) (FUSSFAN.Xi cs χ m vt) := (xi_fuss irr3 hV hm).1.1
    have hm1 : 1 ≤ m := by omega
    have hhpos : ∀ S : Finset Z4, 0 < hh b S := fun S => by unfold hh; split_ifs; exacts [P.bpos, one_pos]
    have hHpos : ∀ a ∈ VS cs χ m, 0 < Ht cs χ m b a := fun a _ => by unfold Ht; split_ifs; exacts [P.bpos, one_pos]
    -- vertices give vectors, and all vectors come from vertices
    have fwd : ∀ a ∈ VS cs χ m, ∃ (k : ℤ) (g : W) (i : Fin 3), rays χ m a = zv cs m k g i ∧ Ht cs χ m b a = hgt b i := by
      rintro ⟨c, v⟩ ha
      obtain ⟨x, S, h, -⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 ha) 0
      obtain ⟨g1, g2⟩ := card_pp h.2.1
      obtain ⟨g, hg⟩ := ws_zv cs χ m (m * x.1 + if c then 1 else 0) h.2.1
      exact ⟨_, g, x.2, (Is_ray cs χ hV h c).trans hg, by rw [Ht_eq cs χ g1 g2 (Is_ray cs χ hV h c), hgt_hh h.2.1]⟩
    have bwd := all_rays cs χ hm hV b
    have hset : (fun a => (Ht cs χ m b a)⁻¹ • rays χ m a) '' (VS cs χ m : Set (Cop Bool Vx)) = {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i} := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨k, g, i, h1, h2⟩ := fwd a ha
        exact ⟨k, g, i, by dsimp only; rw [h1, h2]⟩
      · rintro ⟨k, g, i, rfl⟩
        obtain ⟨a, ha, h1, h2⟩ := bwd k g i
        exact ⟨a, ha, by dsimp only; rw [h1, h2]⟩
    have hlow : {L | Low (rays χ m) (VS cs χ m) (Ht cs χ m b) L} = {L | ∀ (k : ℤ) (g : W) (i : Fin 3), L (zv cs m k g i) ≤ hgt b i} := by
      ext L
      constructor
      · intro h k g i
        obtain ⟨a, ha, h1, h2⟩ := bwd k g i
        rw [← h1, ← h2]; exact h a ha
      · intro h a ha
        obtain ⟨k, g, i, h1, h2⟩ := fwd a ha
        rw [h1, h2]; exact h k g i
    have hsing : ∀ a ∈ VS cs χ m, {a} ∈ FUSSFAN.Xi cs χ m vt := fun a ha => by
      obtain ⟨c, v⟩ := a
      have h1 : ({v} : Finset Vx) ∈ P1OF.cpfL cs χ m := by
        obtain ⟨x, S, ⟨h1, -, g, h2, -⟩, -⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 ha) 0
        change v = _ at h2
        have := hV.win {pl cs χ x} x.1 g (fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact ⟨(isPl_pl cs χ x).2 h1, le_rfl, by have := FUSSP1.per_pos cs χ m; change x.1 < _; linarith⟩)
          (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
        rwa [Finset.image_singleton, ← h2] at this
      have := (FUSSFAN.halves cs χ irr3 hV hm1 c {v}).2 h1
      rwa [Finset.image_singleton] at this
    obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := criterion hF (VS := VS cs χ m) (H := Ht cs χ m b) (fun c hc a ha => by
        obtain ⟨A, A', ⟨h1, h2, -⟩, h3⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
        rw [mem_VS]
        rcases FUSSFAN.mem_cc.1 (h3 ha) with ⟨-, h⟩ | ⟨-, h⟩
        · exact FUSSFAN.fa_vert cs χ irr3 hV hm1 h1.1 h
        · exact FUSSFAN.fa_vert cs χ irr3 hV hm1 h2.1 h)
      ⟨(simpleRoot 0, 0), fun h => by
        have := DFunLike.congr_fun (congrArg Prod.fst h) 0
        simp [simpleRoot] at this⟩
      hHpos (fun L hL hs => tight_mem cs χ hm hV P hL hs) hsing
    rw [hset] at f4 f5
    rw [hlow] at f6
    refine ⟨f, f1, f2, fun k g i => ?_, ?_, f4, f5, fun k g i => ?_, f6⟩
    · obtain ⟨a, ha, h1, h2⟩ := bwd k g i
      rw [← h1, ← h2]; exact f3 a ha
    · rw [← hset]; exact (Finset.finite_toSet _).image _
    · obtain ⟨a, ha, h1, h2⟩ := bwd k g i
      rw [← h1, ← h2]; exact extreme hF f1 f2 f4 (hsing a ha) (hHpos a ha) (f3 a ha)
  · have h4 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h8 : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
    have e : (m : ℝ) * Real.pi / (4 * m + 2) = Real.pi / 4 - tt m := by unfold tt; field_simp; ring
    have e2 : Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) = √2 * Real.cos (tt m) := by
      rw [e, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have h0 : 0 < tt m := by unfold tt; positivity
    have h1 : tt m ≤ Real.pi / 4 := by unfold tt; gcongr; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : Real.cos (tt m) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith [Real.pi_pos]) h0
      rwa [Real.cos_zero] at this
    have h9 : (0 : ℝ) < √2 := by positivity
    have h10 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [e2]
    constructor
    · nlinarith
    · rw [← mul_assoc, h10]; linarith

/-- **The fan of type `A_3` is polytopal at each level `m ≥ 2`**, in the words of the library: the m-fold cluster fan exists, it has a strictly convex function, it is a face fan and a normal
fan, and it does not have the property `NotPolytopal` that the library proves for rank at least 3 and Coxeter number more than 4.

*Hand proof.* Take `b = √2` in `PathHeights`. *Fidelity.* The sentence "for m ≥ 2 the fan of type A3 is polytopal"; for the polytope see `PathHeights`. -/
theorem path_polytopal (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Φ, IsClusterFan cs χ m Φ ∧ (∃ f, LinearOnFan (rays χ m) Φ f ∧ StrictlyConvexOnFan (rays χ m) Φ f) ∧ (∃ P, IsFaceFan (rays χ m) Φ P) ∧ (∃ P, IsNormalFan (rays χ m) Φ P) ∧
      ¬ NotPolytopal (rays χ m) Φ := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs irr3 χ (show 1 ≤ m by omega)
  let Φ := FUSSFAN.Xi cs χ m vt
  have hΦ : IsClusterFan cs χ m Φ := ⟨vt, hV, rfl⟩
  obtain ⟨h1, h2, h3⟩ := path_heights W cs χ m hm Φ hΦ
  obtain ⟨f, f1, f2, -, -, -, f5, -, f6⟩ := h1 (√2) h2 h3
  exact ⟨Φ, hΦ, ⟨f, f1, f2⟩, ⟨_, f5⟩, ⟨_, f6⟩, fun h => h.2.1 ⟨f, f1, f2⟩⟩

end Last
end PathRealization


namespace FUSSARM
open F1 F16

def P1144 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B → 4 < χ.order →
    ∀ m : ℕ, 2 ≤ m → ∀ N, IsNM χ m N → ∃ y : B → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j


theorem higher_test_vector : P1144 := by
  intro B W _ _ M _ _ cs hM χ hc h4 m hm N hN
  exact FANMONE.uniform_test_vector B W M cs hM χ hc m (by omega) (by omega) (fun _ => h4) N hN

end FUSSARM

namespace FUSSNP

section Radius
open F1 F16 F74 VIII93U FANRHO
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {μ φ : ℝ} (P0 : Par χ.order μ φ) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ μ φ ω N)

include P0 hω hM hN in
theorem higher_radius (hc : 3 ≤ Fintype.card B) (h4 : 4 < χ.order) (hle : 2 * φ ≤ μ) :
    2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) :=
  (uniform_negative P0 hω hM hN hc (by linarith [P0.ph]) (Or.inl ⟨hle, h4⟩)).2

end Radius

section Statement
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

def UNIT_FUSSNP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ μ φ : ℝ, 0 < φ → 2 * φ ≤ μ → (χ.order : ℝ) * μ + 2 * φ = Real.pi →
      (∃! N : Matrix B B ℝ, IsAngleMatrix cs χ μ φ ω N) ∧
      (3 ≤ Fintype.card B → 4 < χ.order → ∀ N : Matrix B B ℝ, IsAngleMatrix cs χ μ φ ω N → 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)))) ∧
    ∀ m : ℕ, 2 ≤ m → (∃! Φ, IsClusterFan cs χ m Φ) ∧ ∀ Φ, IsClusterFan cs χ m Φ →
      (FUSSRED.IsFussFan cs χ m Φ ∧ FUSSRED.ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ) ∧
      (∀ (ω : B → B →₀ ℝ) (N : Matrix B B ℝ), IsFundamentalWeights M ω → IsAngleMatrix cs χ (m * Real.pi / (m * χ.order + 2)) (Real.pi / (m * χ.order + 2)) ω N →
        2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) → NotPolytopal (rays χ m) Φ) ∧
      (3 ≤ Fintype.card B → 4 < χ.order → NotPolytopal (rays χ m) Φ)

end Statement

/-! ## Part 0. Convex functions on a complete fan with a finite group -/

section Part0
open F1 F16 F74

/-! ## Piecewise linear functions on a fan: definitions and general lemmas -/

section Gen
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem cone_sum {c : Finset ι} {α : Type*} (S : Finset α) (l : α → ℝ) (v : α → U) (hl : ∀ y ∈ S, 0 ≤ l y) (hv : ∀ y ∈ S, v y ∈ coneOf r c) :
    ∑ y ∈ S, l y • v y ∈ coneOf r c := by
  classical
  choose! g hg0 hg using hv
  refine ⟨fun a => ∑ y ∈ S, l y * g y a, fun a ha => Finset.sum_nonneg fun y hy => mul_nonneg (hl y hy) (hg0 y hy a ha), ?_⟩
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  conv_lhs => rw [hg y hy, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]

theorem cone_ray {c : Finset ι} {a : ι} (ha : a ∈ c) : r a ∈ coneOf r c := by
  classical
  refine ⟨fun x => if x = a then 1 else 0, fun x _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ha]

theorem cone_mono {c c' : Finset ι} (h : c ⊆ c') {z : U} (hz : z ∈ coneOf r c) : z ∈ coneOf r c' := by
  obtain ⟨l, hl, e⟩ := hz
  rw [e]
  exact cone_sum c l r hl fun a ha => cone_ray (h ha)

theorem facet_over {c : Finset ι} (hc : c ∈ Φ) : ∃ f ∈ facets Φ, c ⊆ f := by
  obtain ⟨f, hf, hm⟩ := (Φ.filter (c ⊆ ·)).exists_max_image Finset.card ⟨c, Finset.mem_filter.2 ⟨hc, subset_rfl⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
  refine ⟨f, F1.Glue.mem_facets_iff.2 ⟨h1, fun t ht hs => ?_⟩, h2⟩
  exact Finset.eq_of_subset_of_card_le hs (hm t (Finset.mem_filter.2 ⟨ht, h2.trans hs⟩))

theorem facet_mem {c : Finset ι} (hc : c ∈ facets Φ) : c ∈ Φ := (F1.Glue.mem_facets_iff.1 hc).1

/-- a convex function has, at a nonnegative combination of vectors of one cone, the value of the linear function of the cone -/
theorem lin_comb {f : U → ℝ} (hf : LinearOnFan r Φ f) {c : Finset ι} (hc : c ∈ Φ) {α : Type*} (S : Finset α) (l : α → ℝ) (v : α → U) (hl : ∀ y ∈ S, 0 ≤ l y)
    (hv : ∀ y ∈ S, v y ∈ coneOf r c) : f (∑ y ∈ S, l y • v y) = ∑ y ∈ S, l y * f (v y) := by
  obtain ⟨L, hL⟩ := hf c hc
  rw [hL _ (cone_sum S l v hl hv), map_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [map_smul, smul_eq_mul, hL _ (hv y hy)]

/-- a set of linear maps that keeps the fan, is closed under the right factors, and holds `1` and `-1` -/
structure Sym (r : ι → U) (Φ : Finset (Finset ι)) (S : Finset (U →ₗ[ℝ] U)) : Prop where
  one : LinearMap.id ∈ S
  neg : -LinearMap.id ∈ S
  mul : ∀ g ∈ S, ∀ T ∈ S, T ∘ₗ g ∈ S
  inj : ∀ g ∈ S, ∀ T ∈ S, ∀ T' ∈ S, T ∘ₗ g = T' ∘ₗ g → T = T'
  fan : ∀ g ∈ S, ∀ c ∈ Φ, ∃ c' ∈ Φ, ∀ z ∈ coneOf r c, g z ∈ coneOf r c'

/-- a convex function that is linear on the cones and has all the symmetries -/
structure Good (r : ι → U) (Φ : Finset (Finset ι)) (S : Finset (U →ₗ[ℝ] U)) (F : U → ℝ) : Prop where
  pl : LinearOnFan r Φ F
  sub : ∀ z z', F (z + z') ≤ F z + F z'
  inv : ∀ g ∈ S, ∀ z, F (g z) = F z

theorem avg_good {S : Finset (U →ₗ[ℝ] U)} (hS : Sym r Φ S) {f : U → ℝ} (hf : LinearOnFan r Φ f) (hs : ∀ z z', f (z + z') ≤ f z + f z') :
    Good r Φ S fun z => ∑ T ∈ S, f (T z) := by
  classical
  refine ⟨fun c hc => ?_, fun z z' => ?_, fun g hg z => ?_⟩
  · have h1 : ∀ T ∈ S, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf r c, f (T z) = L z := fun T hT => by
      obtain ⟨c', hc', h⟩ := hS.fan T hT c hc
      obtain ⟨L, hL⟩ := hf c' hc'
      exact ⟨L ∘ₗ T, fun z hz => hL _ (h z hz)⟩
    choose! L hL using h1
    exact ⟨∑ T ∈ S, L T, fun z hz => by rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun T hT => hL T hT z hz⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T _ => by rw [map_add]; exact hs _ _
  · have h1 : S.image (fun T => T ∘ₗ g) = S := by
      refine Finset.eq_of_subset_of_card_le (fun T hT => ?_) ?_
      · obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
        exact hS.mul g hg T' hT'
      · rw [Finset.card_image_of_injOn fun T hT T' hT' h => hS.inj g hg T hT T' hT' h]
    conv_rhs => rw [← h1]
    rw [Finset.sum_image fun T hT T' hT' h => hS.inj g hg T hT T' hT' h]
    rfl

/-- if every symmetric convex function that is linear on the cones is zero, then every convex function that is linear on the cones is linear -/
theorem rigid_of {S : Finset (U →ₗ[ℝ] U)} (hS : Sym r Φ S) (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) (H : ∀ F, Good r Φ S F → ∀ z, F z = 0)
    {f : U → ℝ} (hf : LinearOnFan r Φ f) (hs : ∀ z z', f (z + z') ≤ f z + f z') : ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z := by
  have h0 : f 0 = 0 := by
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨L, hL⟩ := hf c hc
    rw [hL 0 h, map_zero]
  have hA := H _ (avg_good hS hf hs)
  have hp : ∀ z, 0 ≤ f z + f (-z) := fun z => by have := hs z (-z); rwa [add_neg_cancel, h0] at this
  have hneg : ∀ z, f (-z) = -f z := by
    intro z
    have e1 : ∑ T ∈ S, (f (T z) + f (-T z)) = 0 := by
      have h1 := hA z
      have h2 := hA (-z)
      simp only [map_neg] at h1 h2
      rw [Finset.sum_add_distrib, h1, h2, add_zero]
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hp _).1 e1 _ hS.one
    rw [LinearMap.id_apply] at e2; linarith
  have hadd : ∀ z z', f (z + z') = f z + f z' := fun z z' => by
    refine le_antisymm (hs z z') ?_
    have := hs (-z) (-z')
    rw [← neg_add, hneg, hneg, hneg] at this; linarith
  have hpos : ∀ (t : ℝ) z, 0 ≤ t → f (t • z) = t * f z := fun t z ht => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    have := lin_comb hf hc {()} (fun _ => t) (fun _ => z) (fun _ _ => ht) (fun _ _ => hz)
    simpa using this
  refine ⟨{ toFun := f, map_add' := hadd, map_smul' := fun t z => ?_ }, fun z => rfl⟩
  rw [RingHom.id_apply, smul_eq_mul]
  rcases le_total 0 t with h | h
  · exact hpos t z h
  · have := hpos (-t) z (by linarith)
    rw [show (-t) • z = -(t • z) from neg_smul t z, hneg] at this; linarith

theorem pointed (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) {c : Finset ι} (hc : c ∈ Φ) {z : U} (h : z ∈ coneOf r c) (h' : -z ∈ coneOf r c) : z = 0 := by
  obtain ⟨l, hl, e1⟩ := h
  obtain ⟨l', hl', e2⟩ := h'
  have e3 : ∑ a ∈ c, (l a + l' a) • r a = 0 := by
    rw [Finset.sum_congr rfl fun a _ => add_smul (l a) (l' a) (r a), Finset.sum_add_distrib, ← e1, ← e2, add_neg_cancel]
  have e4 : ∀ a ∈ c, l a = 0 := fun a ha => by
    have := ROTCM.eq_zero_of (hF.2.2.1 _ hc) e3 ha
    have := hl a ha; have := hl' a ha; linarith
  rw [e1]; exact Finset.sum_eq_zero fun a ha => by rw [e4 a ha, zero_smul]

theorem glue (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    (H : ∀ f, LinearOnFan r Φ f → (∀ z z', f (z + z') ≤ f z + f z') → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) (L : Finset ι → U →ₗ[ℝ] ℝ)
    (hL : ∀ c ∈ facets Φ, ∀ c' ∈ facets Φ, ∀ z ∈ coneOf r c, L c' z ≤ L c z) : ∃ L0 : U →ₗ[ℝ] ℝ, ∀ c ∈ facets Φ, ∀ z ∈ coneOf r c, L c z = L0 z := by
  have hne : (facets Φ).Nonempty := by
    obtain ⟨c, hc, -⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨f, hf, -⟩ := facet_over hc
    exact ⟨f, hf⟩
  let g : U → ℝ := fun z => (facets Φ).sup' hne fun c => L c z
  have hg : ∀ c ∈ facets Φ, ∀ z ∈ coneOf r c, g z = L c z := fun c hc z hz =>
    le_antisymm (Finset.sup'_le _ _ fun c' hc' => hL c hc c' hc' z hz) (Finset.le_sup' (fun c => L c z) hc)
  obtain ⟨L0, h0⟩ := H g (by
    rintro c hc
    obtain ⟨f, hf, hcf⟩ := facet_over hc
    exact ⟨L f, fun z hz => hg f hf z (cone_mono hcf hz)⟩) (fun z z' => Finset.sup'_le _ _ fun c hc => by
      rw [map_add]; exact add_le_add (Finset.le_sup' (fun c => L c z) hc) (Finset.le_sup' (fun c => L c z') hc))
  exact ⟨L0, fun c hc z hz => by rw [← hg c hc z hz, h0]⟩

/-- on a rigid complete fan no strictly convex function is linear on the cones, and the fan is neither the fan of the faces of a set nor a normal fan -/
theorem corollaries [Nontrivial U] (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    (H : ∀ f, LinearOnFan r Φ f → (∀ z z', f (z + z') ≤ f z + f z') → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) :
    (¬ ∃ f, LinearOnFan r Φ f ∧ StrictlyConvexOnFan r Φ f) ∧ (¬ ∃ P, IsFaceFan r Φ P) ∧ ¬ ∃ P, IsNormalFan r Φ P := by
  obtain ⟨z0, hz0⟩ := exists_ne (0 : U)
  have hcov : ∀ z, ∃ c ∈ facets Φ, z ∈ coneOf r c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨f, hf, h⟩ := facet_over hc
    exact ⟨f, hf, cone_mono h hz⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf, hs, hs'⟩
    obtain ⟨L, hL⟩ := H f hf hs
    obtain ⟨c, hc, h1, h2⟩ := hs' z0 (-z0) (by rw [hL, hL, hL, map_add])
    exact hz0 (pointed hF hc h1 h2)
  · rintro ⟨P, hP⟩
    unfold IsFaceFan at hP
    choose! L hL1 hL2 using hP
    obtain ⟨L0, h0⟩ := glue hF H L (by
      intro c hc c' hc' z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, hp, e, rfl⟩ := hz
      rw [map_smul, map_smul, e, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hL1 c' hc' p hp) ht)
    have h1 : ∀ z, 0 ≤ L0 z ∧ (L0 z = 0 → z = 0) := fun z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      have h2 := h0 c hc z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, -, e, rfl⟩ := hz
      rw [map_smul, e, smul_eq_mul, mul_one] at h2
      exact ⟨by rw [← h2]; exact ht, fun h3 => by rw [h2, h3, zero_smul]⟩
    refine hz0 ((h1 z0).2 (le_antisymm ?_ (h1 z0).1))
    have := (h1 (-z0)).1
    rw [map_neg] at this; linarith
  · rintro ⟨P, hP⟩
    unfold IsNormalFan at hP
    choose! p hp1 hp2 using hP
    obtain ⟨L0, h0⟩ := glue hF H p (by
      intro c hc c' hc' z hz
      rw [hp2 c hc] at hz
      exact hz _ (hp1 c' hc'))
    have h1 : ∀ q ∈ P, ∀ z, q z ≤ L0 z := fun q hq z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      rw [← h0 c hc z hz]
      rw [hp2 c hc] at hz
      exact hz q hq
    have h2 : ∀ q ∈ P, ∀ z, q z = L0 z := fun q hq z => by
      have h3 := h1 q hq (-z)
      rw [map_neg, map_neg] at h3
      linarith [h1 q hq z]
    obtain ⟨c, hc, -⟩ := hcov 0
    have h3 : ∀ z, z ∈ coneOf r c := fun z => by
      rw [hp2 c hc]
      intro q hq
      rw [h2 q hq, h2 _ (hp1 c hc)]
    exact hz0 (pointed hF (facet_mem hc) (h3 _) (h3 _))

end Gen

end Part0

/-! ## Part 5. The places of the carriers and the places of the fan -/

section Part5
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-! ## The places of the carriers and the places of the fan -/

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- the place `(q, j)` as a place of the fan: the time and the root -/
noncomputable def pl (x : ℕ × B) : ℤ × (B →₀ ℝ) := ((x.1 : ℤ), rt cs χ x)

theorem bit_col {j : B} {q : ℕ} : bit χ j = q % 2 ↔ χ.colour j = SGINST.tc (q : ℤ) := by
  unfold FANPOLY.bit SGINST.tc
  cases χ.colour j
  · constructor
    · intro h; exact (decide_eq_false (by simp at h; omega)).symm
    · intro h; have := of_decide_eq_false h.symm; simp; omega
  · constructor
    · intro h; exact (decide_eq_true (by simp at h; omega)).symm
    · intro h; have := of_decide_eq_true h.symm; simp; omega

theorem rt_sg (q : ℕ) (j : B) : SGINST.rt cs χ (q : ℤ) j = rt cs χ (q, j) := by
  unfold SGINST.rt rt; rw [gT_xw]

theorem pl_is {x : ℕ × B} (h : bit χ x.2 = x.1 % 2) : FUSSP1.IsPl cs χ (pl cs χ x) :=
  ⟨x.2, (bit_col cs χ).1 h, (rt_sg cs χ x.1 x.2).symm⟩

/-- each place of the fan with a time `≥ 0` is a place `(q, j)` -/
theorem pl_of {x : ℤ × (B →₀ ℝ)} (h : FUSSP1.IsPl cs χ x) (h0 : 0 ≤ x.1) : ∃ y : ℕ × B, bit χ y.2 = y.1 % 2 ∧ x = pl cs χ y := by
  obtain ⟨i, h1, h2⟩ := h
  obtain ⟨t, d⟩ := x
  dsimp only at h0 h1 h2
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact ⟨(q, i), (bit_col cs χ).2 h1, Prod.ext rfl (by rw [h2]; exact rt_sg cs χ q i)⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
theorem lw_pl {x : ℕ × B} (h : bit χ x.2 = x.1 % 2) : FUSSP1.lw χ (pl cs χ x) = (1 / 2 : ℝ) • lv cs χ ω x := by
  refine FUSSFAN.xv_of cs χ hM ?_
  have h1 := two_rt cs χ hω h
  rw [lv_two] at h1
  show (1 / 2 : ℝ) • lv cs χ ω x - ϱ (SGINST.cox cs χ) ((1 / 2 : ℝ) • lv cs χ ω x) = rt cs χ x
  rw [map_smul, ← smul_sub]
  show (1 / 2 : ℝ) • (lv cs χ ω x - ϱ (χ.prod true * χ.prod false) (lv cs χ ω x)) = rt cs χ x
  rw [← h1, smul_smul]; norm_num

variable {m : ℕ} (hm : 1 ≤ m)

include hω hM hm in
/-- a list of places in `[0, h + 1]` with products zero lists an m-cluster -/
theorem lst_of {z : B → ℕ × B} (h1 : ∀ i, (z i).1 ≤ χ.order + 1) (h2 : ∀ i, bit χ (z i).2 = (z i).1 % 2) (h3 : Function.Injective z)
    (h4 : ∀ i j, i ≠ j → (z i).1 ≤ (z j).1 → ⟪rt cs χ (z i), lv cs χ ω (z j)⟫ = 0) : FUSSP1.Lst cs χ m fun i => pl cs χ (z i) := by
  have ho := ord_two cs χ hω hM
  refine FUSSFAN.mk_lst cs χ hM (fun i => ⟨pl_is cs χ (h2 i), Int.natCast_nonneg _, ?_⟩) (fun i j h => h3 ?_) fun i j hij hle => ?_
  · show ((z i).1 : ℤ) < (m : ℤ) * χ.order + 2
    have a1 := h1 i
    have a2 : χ.order ≤ m * χ.order := Nat.le_mul_of_pos_left _ hm
    have a3 : (z i).1 < m * χ.order + 2 := by omega
    exact_mod_cast a3
  · have h5 : ((z i).1 : ℤ) = (z j).1 := congrArg Prod.fst h
    exact rt_inj cs χ hω hM (h1 i) (h1 j) (h2 i) (h2 j) (congrArg Prod.snd h)
  · have h5 : (z i).1 ≤ (z j).1 := Int.ofNat_le.1 hle
    rw [lw_pl cs χ hω hM (h2 j), map_smul]
    show (1 / 2 : ℝ) • ⟪rt cs χ (z i), lv cs χ ω (z j)⟫ = 0
    rw [h4 i j hij h5, smul_zero]

include hω hM in
/-- **the first facet**: the places of a carrier are in a list of places of `[0, h + 1]` with products zero -/
theorem carrier_list {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) :
    ∃ z : B → ℕ × B, (∀ i, (z i).1 ≤ χ.order + 1) ∧ (∀ i, bit χ (z i).2 = (z i).1 % 2) ∧ Function.Injective z ∧
      (∀ i j, i ≠ j → (z i).1 ≤ (z j).1 → ⟪rt cs χ (z i), lv cs χ ω (z j)⟫ = 0) ∧ ∀ x ∈ X, ∃ i, z i = x := by
  classical
  have P := C.toPos hω hi hs
  obtain ⟨-, g, hg, hXg, hgc⟩ := F60.gamma_pure cs χ _ (P.gam hω hM)
  have hg' := (F16.CpfApi.mem_gammaC_iff χ g).1 hg
  have : Nonempty B := hM.1
  choose! f f1 f2 f3 using fun (a : B →₀ ℝ) (ha : a ∈ aPos cs) => rt_surj cs χ hω hM ha
  have e : B ≃ g := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hgc])
  have k := fun i => hg'.1 (e i).2
  have kI : Function.Injective fun i => f (e i) := fun i j h => by
    have h1 : (e i : B →₀ ℝ) = e j := by rw [← f3 _ (k i), ← f3 _ (k j)]; exact congrArg _ h
    exact e.injective (Subtype.ext h1)
  refine ⟨fun i => f (e i), fun i => f1 _ (k i), fun i => f2 _ (k i), kI, fun i j hij hle => ?_, fun x hx => ?_⟩
  · refine (compat_pl cs χ hω hM hle (f1 _ (k j)) (f2 _ (k i)) (f2 _ (k j))).1 ?_
    rw [f3 _ (k i), f3 _ (k j)]
    exact hg'.2 _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h))
  · have h1 : rt cs χ x ∈ g := hXg (Finset.mem_image_of_mem _ hx)
    refine ⟨e.symm ⟨_, h1⟩, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact rt_inj cs χ hω hM (f1 _ (hg'.1 h1)) (P.win x hx) (f2 _ (hg'.1 h1)) (P.plc x hx) (f3 _ (hg'.1 h1))

/-- the places at the times `h` and `h + 1` -/
noncomputable def tp (χ : Bicolouring cs) (j : B) : ℕ × B := (if bit χ j = χ.order % 2 then χ.order else χ.order + 1, j)

theorem tp_bit (j : B) : bit χ (tp cs χ j).2 = (tp cs χ j).1 % 2 := by
  have := bit_le χ j
  unfold tp; dsimp only; split_ifs with h
  · exact h
  · omega

theorem tp_time {j : B} {t : ℕ} (h1 : χ.order ≤ t) (h2 : t ≤ χ.order + 1) (h : bit χ j = t % 2) : tp cs χ j = (t, j) := by
  unfold tp; split_ifs with h3
  · rw [show χ.order = t by omega]
  · rw [show χ.order + 1 = t by omega]

theorem tp_cases (j : B) : (tp cs χ j).1 = χ.order ∨ (tp cs χ j).1 = χ.order + 1 := by
  unfold tp; dsimp only; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

include hω in
/-- **the second facet** -/
theorem tp_zero {i j : B} (hij : i ≠ j) (hle : (tp cs χ i).1 ≤ (tp cs χ j).1) : ⟪rt cs χ (tp cs χ i), lv cs χ ω (tp cs χ j)⟫ = 0 := by
  have b1 := tp_bit cs χ i
  have b2 := tp_bit cs χ j
  have e1 : tp cs χ i = ((tp cs χ i).1, i) := rfl
  have e2 : tp cs χ j = ((tp cs χ j).1, j) := rfl
  rcases (by have := tp_cases cs χ i; have := tp_cases cs χ j; omega : (tp cs χ j).1 = (tp cs χ i).1 ∨ (tp cs χ j).1 = (tp cs χ i).1 + 1) with h | h
  · rw [e1, e2, h, pr_same cs χ hω, ite_eq_right hij]
  · rw [e1, e2, h, lv_skip hω (by change bit χ j = _ at b2; omega), pr_same cs χ hω, ite_eq_right hij]

end Bridge

end Part5

/-! ## Part 6. The group of the fan and the relation of a row -/

section Part6
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)
open R3EVEN (fuAct fuR)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v
local notation "Vx" => FUSS.FussVtx B
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

/-- `exp(iθ) v` -/
noncomputable def Z (θ : ℝ) (v : B →₀ ℝ) : VC := ROTCM.rotL B θ (v, 0)

theorem Z_eq (θ : ℝ) (v : B →₀ ℝ) : Z θ v = (Real.cos θ • v, Real.sin θ • v) := by
  unfold Z; rw [ROTCM.rotL_apply]; dsimp only; rw [smul_zero, smul_zero, sub_zero, add_zero]

theorem Z_smul (θ c : ℝ) (v : B →₀ ℝ) : Z θ (c • v) = c • Z θ v := by
  rw [Z_eq, Z_eq, Prod.smul_mk, smul_comm, smul_comm (Real.sin θ)]

/-! ### The group of the fan -/

theorem rot_wL (θ : ℝ) (w : W) (z : VC) : ROTCM.rotL B θ (wL cs w z) = wL cs w (ROTCM.rotL B θ z) := by
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply]
  show (Real.cos θ • ϱ w z.1 - Real.sin θ • ϱ w z.2, Real.sin θ • ϱ w z.1 + Real.cos θ • ϱ w z.2) = (ϱ w (Real.cos θ • z.1 - Real.sin θ • z.2), ϱ w (Real.sin θ • z.1 + Real.cos θ • z.2))
  rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]

theorem wL_mul (w w' : W) (z : VC) : wL cs (w * w') z = wL cs w (wL cs w' z) := by
  show (ϱ (w * w') z.1, ϱ (w * w') z.2) = (ϱ w (ϱ w' z.1), ϱ w (ϱ w' z.2))
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]

theorem wL_one (z : VC) : wL cs 1 z = z := by
  show (ϱ 1 z.1, ϱ 1 z.2) = z
  rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]

/-- the map `exp(π i n / L) w`, `L = mh + 2` -/
noncomputable def sy (m n : ℕ) (w : W) : VC →ₗ[ℝ] VC := ROTCM.rotL B ((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) ∘ₗ wL cs w

theorem sy_apply (m n : ℕ) (w : W) (z : VC) : sy cs χ m n w z = ROTCM.rotL B ((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (wL cs w z) := rfl

theorem sy_mul (m n n' : ℕ) (w w' : W) : sy cs χ m n' w' ∘ₗ sy cs χ m n w = sy cs χ m (n' + n) (w' * w) := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, sy_apply, sy_apply, sy_apply, ← rot_wL, wL_mul, ← ROTCM.rotL_add]
  congr 2; push_cast; ring

theorem LR_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity

theorem sy_mod (m n : ℕ) (w : W) : sy cs χ m (n % (2 * (m * χ.order + 2))) w = sy cs χ m n w := by
  refine LinearMap.ext fun z => ?_
  have hL := (LR_pos cs χ m).ne'
  obtain ⟨k, hk⟩ : ∃ k, n = n % (2 * (m * χ.order + 2)) + 2 * (m * χ.order + 2) * k := ⟨_, (Nat.mod_add_div _ _).symm⟩
  have h1 : (n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = ((n % (2 * (m * χ.order + 2)) : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) + (k : ℕ) * (2 * Real.pi) := by
    have h2 : (n : ℝ) = ((n % (2 * (m * χ.order + 2)) : ℕ) : ℝ) + 2 * ((m : ℝ) * χ.order + 2) * k := by exact_mod_cast hk
    rw [h2]; field_simp
  rw [sy_apply, sy_apply, h1, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem sy_neg (m : ℕ) : sy cs χ m (m * χ.order + 2) 1 = -LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  have hL := (LR_pos cs χ m).ne'
  have h1 : ((m * χ.order + 2 : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = Real.pi := by push_cast; field_simp
  rw [sy_apply, h1, wL_one, ROTCM.rotL_apply, Real.cos_pi, Real.sin_pi]
  refine Prod.ext ?_ ?_ <;> simp

open Classical in
/-- the group generated by `W` and `exp(π i / L)` -/
noncomputable def syms (m : ℕ) : Finset (VC →ₗ[ℝ] VC) :=
  letI := Fintype.ofFinite W
  ((Finset.range (2 * (m * χ.order + 2))) ×ˢ (Finset.univ : Finset W)).image fun p => sy cs χ m p.1 p.2

theorem mem_syms {m : ℕ} {T : VC →ₗ[ℝ] VC} : T ∈ syms cs χ m ↔ ∃ (n : ℕ) (w : W), T = sy cs χ m n w := by
  classical
  let := Fintype.ofFinite W
  unfold syms
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, -, rfl⟩; exact ⟨p.1, p.2, rfl⟩
  · rintro ⟨n, w, rfl⟩
    exact ⟨(n % (2 * (m * χ.order + 2)), w), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), Finset.mem_univ _⟩, sy_mod cs χ m n w⟩

theorem cone_map {c c' : Finset (Cop Bool Vx)} {m : ℕ} (g : VC →ₗ[ℝ] VC) (h : ∀ a ∈ c, g (rays χ m a) ∈ coneOf (rays χ m) c') {z : VC} (hz : z ∈ coneOf (rays χ m) c) :
    g z ∈ coneOf (rays χ m) c' := by
  obtain ⟨l, hl, e⟩ := hz
  rw [e, map_sum]
  have := cone_sum c l (fun a => g (rays χ m a)) hl h
  simpa only [map_smul] using this

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hM : IsIrreducible M) (hV : FUSSFAN.Mdl cs χ m vt) (hm : 1 ≤ m)

include hM hV hm in
/-- `W` and `exp(π i / L)` keep the fan -/
theorem sy_fan (n : ℕ) (w : W) : ∀ c ∈ FUSSFAN.Xi cs χ m vt, ∃ c' ∈ FUSSFAN.Xi cs χ m vt, ∀ z ∈ coneOf (rays χ m) c, sy cs χ m n w z ∈ coneOf (rays χ m) c' := by
  have h1 : ∀ c ∈ FUSSFAN.Xi cs χ m vt, ∃ c' ∈ FUSSFAN.Xi cs χ m vt, ∀ z ∈ coneOf (rays χ m) c, wL cs w z ∈ coneOf (rays χ m) c' := fun c hc => by
    obtain ⟨A, A', hP, hcA⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    refine ⟨_, (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, FUSSFAN.Pr_W cs χ hV hm hP w, subset_rfl⟩, fun z hz => cone_map cs χ (wL cs w) (fun a ha => ?_) hz⟩
    have key : ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ b, ray χ m b (fuAct cs w v) = wL cs w (ray χ m b v) := fun v hv b =>
      ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).1 v hv).1 w |>.2 b
    rcases (FUSSFAN.mem_cc).1 (hcA ha) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have := cone_ray (r := rays χ m) (a := ⟨false, fuAct cs w a.vx⟩) ((FUSSFAN.mem_cc (A := A.image (fuAct cs w)) (A' := A'.image (fuAct cs w))).2 (Or.inl ⟨rfl, Finset.mem_image_of_mem _ h3⟩))
      show wL cs w (ray χ m a.cp a.vx) ∈ _
      rw [h2, ← key _ (FUSSFAN.fa_vert cs χ hM hV hm hP.1.1 h3)]; exact this
    · have := cone_ray (r := rays χ m) (a := ⟨true, fuAct cs w a.vx⟩) ((FUSSFAN.mem_cc (A := A.image (fuAct cs w)) (A' := A'.image (fuAct cs w))).2 (Or.inr ⟨rfl, Finset.mem_image_of_mem _ h3⟩))
      show wL cs w (ray χ m a.cp a.vx) ∈ _
      rw [h2, ← key _ (FUSSFAN.fa_vert cs χ hM hV hm hP.2.1.1 h3)]; exact this
  have h2 : ∀ c ∈ FUSSFAN.Xi cs χ m vt, ∃ c' ∈ FUSSFAN.Xi cs χ m vt, ∀ z ∈ coneOf (rays χ m) c, ROTCM.rotL B (Real.pi / ((m : ℝ) * χ.order + 2)) z ∈ coneOf (rays χ m) c' := fun c hc => by
    obtain ⟨A, A', hP, hcA⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    refine ⟨_, (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, FUSSFAN.Pr_zt cs χ hM hV hm hP, subset_rfl⟩, fun z hz => cone_map cs χ (ROTCM.rotL B _) (fun a ha => ?_) hz⟩
    show ROTCM.rotL B _ (ray χ m a.cp a.vx) ∈ _
    rcases (FUSSFAN.mem_cc).1 (hcA ha) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hv := FUSSFAN.vfacts cs χ hM hV hm (FUSSFAN.fa_vert cs χ hM hV hm hP.1.1 h4)
      rw [h3, hv.2.2.1]
      exact cone_ray (r := rays χ m) (a := ⟨true, a.vx⟩) ((FUSSFAN.mem_cc).2 (Or.inr ⟨rfl, h4⟩))
    · have h5 := FUSSFAN.fa_vert cs χ hM hV hm hP.2.1.1 h4
      have h6 : (fuR χ m)^[m * χ.order + 1] a.vx ∈ verts (P1OF.cpfL cs χ m) := by
        have h7 : ∀ k : ℕ, (fuR χ m)^[k] a.vx ∈ verts (P1OF.cpfL cs χ m) := fun k => by
          induction k with
          | zero => exact h5
          | succ k ih => rw [Function.iterate_succ_apply']; exact (FUSSFAN.vfacts cs χ hM hV hm ih).1
        exact h7 _
      have hv := (FUSSFAN.vfacts cs χ hM hV hm h6).2.2.2
      rw [← Function.iterate_succ_apply' (fuR χ m), (FUSSFAN.vfacts cs χ hM hV hm h5).2.1] at hv
      rw [h3, hv]
      exact cone_ray (r := rays χ m) (a := ⟨false, (fuR χ m)^[m * χ.order + 1] a.vx⟩) ((FUSSFAN.mem_cc).2 (Or.inl ⟨rfl, Finset.mem_image_of_mem _ h4⟩))
  intro c hc
  induction n with
  | zero =>
    obtain ⟨c', h3, h4⟩ := h1 c hc
    refine ⟨c', h3, fun z hz => ?_⟩
    rw [sy_apply, Nat.cast_zero, zero_mul, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]
    exact h4 z hz
  | succ n ih =>
    obtain ⟨c', h3, h4⟩ := ih
    obtain ⟨c'', h5, h6⟩ := h2 c' h3
    refine ⟨c'', h5, fun z hz => ?_⟩
    have := h6 _ (h4 z hz)
    rw [sy_apply, ← ROTCM.rotL_add] at this
    rw [sy_apply, show ((n + 1 : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = Real.pi / ((m : ℝ) * χ.order + 2) + (n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) by push_cast; ring]
    exact this

include hM hV hm in
theorem syms_sym : Sym (rays χ m) (FUSSFAN.Xi cs χ m vt) (syms cs χ m) where
  one := (mem_syms cs χ).2 ⟨0, 1, LinearMap.ext fun z => by
    rw [sy_apply, wL_one, Nat.cast_zero, zero_mul, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]; rfl⟩
  neg := (mem_syms cs χ).2 ⟨_, _, (sy_neg cs χ m).symm⟩
  mul g hg T hT := by
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    obtain ⟨n', w', rfl⟩ := (mem_syms cs χ).1 hT
    exact (mem_syms cs χ).2 ⟨_, _, sy_mul cs χ m n n' w w'⟩
  inj g hg T hT T' hT' h := by
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    refine LinearMap.ext fun z => ?_
    have h1 : sy cs χ m n w (ROTCM.rotL B (-((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (wL cs w⁻¹ z)) = z := by
      rw [sy_apply, ← rot_wL, ← ROTCM.rotL_add, add_neg_cancel, ← wL_mul, mul_inv_cancel, wL_one, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]
    have h2 := LinearMap.congr_fun h (ROTCM.rotL B (-((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (wL cs w⁻¹ z))
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, h1] at h2
  fan g hg c hc := by
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    exact sy_fan cs χ hM hV hm n w c hc

/-! ### The relation of a row, and one cone -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {μ φ : ℝ}

include hω in
/-- **the relation of a row** for the angles `μ`, `φ` -/
theorem rel_row (P0 : Par χ.order μ φ) (hM : IsIrreducible M) {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order)
    (hs' : χ.order ≤ s + 1) :
    Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i)) + Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i)) =
      ∑ j, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) +
        ∑ x ∈ X, (Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x)) • Z ((x.1 : ℝ) * μ) (lv cs χ ω x) := by
  have hT := C.times hω hM hi hs hs'
  obtain ⟨u, hu⟩ : ∃ u, u = lv cs χ ω (s, i) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = lv cs χ ω (s + 2, i) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = ((s : ℝ) + 1) * μ + φ := ⟨_, rfl⟩
  have key : ∀ p q : ℝ, ∑ j, pcM cs χ μ φ ω s X b i j • p • lv cs χ ω (s + 1, j) +
      ∑ x ∈ X, (Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x)) • (p * Real.cos (tu μ φ (s + 1) x) + q * Real.sin (tu μ φ (s + 1) x)) • lv cs χ ω x =
      (p * Real.cos μ + q * Real.sin μ) • u + (p * Real.cos μ - q * Real.sin μ) • u' := fun p q => by
    have a1 : ∑ j, pcM cs χ μ φ ω s X b i j • p • lv cs χ ω (s + 1, j) = p • (Real.cos μ • (u + u') - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b) := by
      conv_rhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (Real.cos μ • (u + u') - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, hu, hu']; rfl
    have a2 : ∑ x ∈ X, (Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x)) • (p * Real.cos (tu μ φ (s + 1) x) + q * Real.sin (tu μ φ (s + 1) x)) • lv cs χ ω x =
        (p * Real.sin μ) • wvM cs χ μ φ ω (s + 1) X b + (q * Real.sin μ) • (u - u') := by
      have h1 : u - u' = ∑ x ∈ X, b x • lv cs χ ω x := by rw [hu, hu']; exact C.eq
      rw [h1]; unfold wvM
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h2 := (sin_tu P0 (hT x hx).1 (hT x hx).2).1
      rw [smul_smul, smul_smul, smul_smul, ← add_smul, Real.cot_eq_cos_div_sin]
      congr 1; field_simp
    rw [a1, a2]; module
  have k1 := key (Real.cos α) (Real.sin α)
  have k2 := key (Real.sin α) (-Real.cos α)
  have e1 : (s : ℝ) * μ + φ = α - μ := by rw [hα]; ring
  have e2 : ((s : ℝ) + 2) * μ + φ = α + μ := by rw [hα]; ring
  have e3 : ∀ x : ℕ × B, (x.1 : ℝ) * μ = α - tu μ φ (s + 1) x := fun x => by rw [hα]; unfold tu; push_cast; ring
  rw [← hu, ← hu', ← hα, e1, e2]
  simp only [e3, Z_eq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk]
    rw [Real.cos_sub, Real.cos_add, ← k1]
    simp only [Real.cos_sub]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk]
    rw [Real.sin_sub, Real.sin_add]
    have : ∀ x : ℕ × B, Real.sin (α - tu μ φ (s + 1) x) = Real.sin α * Real.cos (tu μ φ (s + 1) x) + -Real.cos α * Real.sin (tu μ φ (s + 1) x) := fun x => by rw [Real.sin_sub]; ring
    simp only [this]
    rw [k2]; module

end Fan

end Part6

/-! ## Part 7. An invariant convex function is zero -/

section Part7
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Zero
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v
local notation "Vx" => FUSS.FussVtx B
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hM : IsIrreducible M) (hV : FUSSFAN.Mdl cs χ m vt) (hm : 1 ≤ m)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

/-- the vertex of a place -/
noncomputable def vp (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (x : ℕ × B) : Vx := vt (pl cs χ x) (ϱ 1 (FUSSP1.lw χ (pl cs χ x)))

include hM hV hω in
/-- the ray of the vertex of a place: `2 r₁ = exp(iμt) l`, `2 r₂ = exp(i(μt + φ)) l` with `μ = mπ/L`, `φ = π/L` -/
theorem ray_vp {x : ℕ × B} (h : bit χ x.2 = x.1 % 2) (b : Bool) :
    Z ((x.1 : ℝ) * ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) + if b then Real.pi / ((m : ℝ) * χ.order + 2) else 0) (lv cs χ ω x) = (2 : ℝ) • rays χ m ⟨b, vp cs χ vt x⟩ := by
  have h1 : rays χ m ⟨b, vp cs χ vt x⟩ = _ := hV.ray (pl cs χ x) (pl_is cs χ h) 1 b
  rw [h1, F16.Glue.geometricRepresentation_one_apply, lw_pl cs χ hω hM h]
  show _ = (2 : ℝ) • Z _ ((1 / 2 : ℝ) • lv cs χ ω x)
  rw [Z_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  congr 1
  show _ = Real.pi * ((m : ℝ) * ((x.1 : ℤ) : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)
  rw [Int.cast_natCast]
  split_ifs <;> ring

include hM hV hω hm in
/-- **one cone**: the places of a carrier in the first copy and the places at the times `h`, `h + 1` in the second copy -/
theorem one_cone {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) :
    ∃ c ∈ FUSSFAN.Xi cs χ m vt, (∀ x ∈ X, (⟨false, vp cs χ vt x⟩ : Cop Bool Vx) ∈ c) ∧ ∀ j, (⟨true, vp cs χ vt (tp cs χ j)⟩ : Cop Bool Vx) ∈ c := by
  classical
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := carrier_list cs χ hω hM C hi hs
  have ho := ord_two cs χ hω hM
  have L1 := lst_of cs χ hω hM hm z1 z2 z3 z4
  have t1 : ∀ j, (tp cs χ j).1 ≤ χ.order + 1 := fun j => by have := tp_cases cs χ j; omega
  have L2 := lst_of cs χ hω hM hm t1 (tp_bit cs χ) (fun i j h => congrArg Prod.snd h : Function.Injective (tp cs χ)) (fun i j => tp_zero cs χ hω)
  have F1 := (hV.full _).2 ⟨_, 1, L1, rfl⟩
  have F2 := (hV.full _).2 ⟨_, 1, L2, rfl⟩
  have hL : (χ.order : ℤ) + 1 < FUSSP1.per χ m := by
    show (χ.order : ℤ) + 1 < (m : ℤ) * χ.order + 2
    have a2 : χ.order ≤ m * χ.order := Nat.le_mul_of_pos_left _ hm
    have a3 : (χ.order : ℤ) ≤ (m : ℤ) * χ.order := by exact_mod_cast a2
    omega
  have hP : FUSSFAN.Pr cs χ m vt (Finset.univ.image fun i => vp cs χ vt (z i)) (Finset.univ.image fun j => vp cs χ vt (tp cs χ j)) := by
    refine ⟨F1, F2, fun v hv v' hv' => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
    have p1 := pl_is cs χ (z2 i)
    have p2 := pl_is cs χ (tp_bit cs χ j)
    have b1 := z2 i
    have b2 := tp_bit cs χ j
    have a1 := z1 i
    have e1 : z i = ((z i).1, (z i).2) := rfl
    have e2 : tp cs χ j = ((tp cs χ j).1, j) := rfl
    have hbj : bit χ j = (tp cs χ j).1 % 2 := b2
    have lk : 0 ≤ ((tp cs χ j).1 : ℤ) - (z i).1 → (((tp cs χ j).1 : ℤ) - (z i).1 ≤ χ.order ∨ ⟪rt cs χ (z i), FUSSP1.lw χ (pl cs χ (tp cs χ j))⟫ = 0) →
        FUSSFAN.LK cs χ m vt (vp cs χ vt (z i)) (vp cs χ vt (tp cs χ j)) := fun h1 h2 =>
      ⟨pl cs χ (z i), pl cs χ (tp cs χ j), 1, p1, p2, h1, by
        show ((tp cs χ j).1 : ℤ) - (z i).1 < _
        have := t1 j; omega, h2, rfl, rfl⟩
    rcases tp_cases cs χ j with h | h
    · rcases (by omega : (z i).1 ≤ χ.order ∨ (z i).1 = χ.order + 1) with h3 | h3
      · exact lk (by omega) (Or.inl (by omega))
      · -- the place of the first copy is later: the wrap rule
        refine FUSSFAN.wrap cs χ hM hV p2 p1 ?_ ?_ ?_ 1
        · show 0 < ((z i).1 : ℤ) - (tp cs χ j).1; omega
        · show ((z i).1 : ℤ) - (tp cs χ j).1 < _; omega
        · rw [lw_pl cs χ hω hM b1, map_smul]
          show (1 / 2 : ℝ) • ⟪rt cs χ (tp cs χ j), lv cs χ ω (z i)⟫ = 0
          have hne : j ≠ (z i).2 := fun h4 => by have h8 := congrArg (bit χ) h4; omega
          rw [e1, e2, h, h3, lv_skip hω (by rw [b1]; omega), pr_same cs χ hω, ite_eq_right hne, smul_zero]
    · rcases (by omega : 1 ≤ (z i).1 ∨ (z i).1 = 0) with h3 | h3
      · exact lk (by omega) (Or.inl (by omega))
      · refine lk (by omega) (Or.inr ?_)
        obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
        have h5 := hs1 j
        have h6 := bit_le χ j
        have h7 := bit_le χ (st j)
        have hne : (z i).2 ≠ st j := fun h4 => by rw [h4] at b1; omega
        rw [lw_pl cs χ hω hM b2, map_smul, e1, e2, h, h3, show χ.order + 1 = 1 + χ.order by omega, hs2 j 1 (by omega), map_neg,
          show ((1 : ℕ), st j) = (0 + 1, st j) from rfl, lv_skip hω (by omega), pr_same cs χ hω, ite_eq_right hne, neg_zero, smul_zero]
  refine ⟨_, (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, hP, subset_rfl⟩, fun x hx => ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := z5 x hx
    exact (FUSSFAN.mem_cc).2 (Or.inl ⟨rfl, Finset.mem_image_of_mem (fun i => vp cs χ vt (z i)) (Finset.mem_univ i)⟩)
  · exact (FUSSFAN.mem_cc).2 (Or.inr ⟨rfl, Finset.mem_image_of_mem (fun j => vp cs χ vt (tp cs χ j)) (Finset.mem_univ j)⟩)

include hM hV hω hm in
/-- **an invariant convex function that is linear on the cones is zero** if the spectral radius of `N(mπ/L, π/L)` is greater than `2` -/
theorem good_zero {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) (Real.pi / ((m : ℝ) * χ.order + 2)) ω N)
    (hρ : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) (hF : IsCompleteFan (⊤ : Submodule ℝ VC) (rays χ m) (FUSSFAN.Xi cs χ m vt)) {F : VC → ℝ}
    (G : Good (rays χ m) (FUSSFAN.Xi cs χ m vt) (syms cs χ m) F) (z : VC) : F z = 0 := by
  classical
  have hL := LR_pos cs χ m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.pi / ((m : ℝ) * χ.order + 2) := ⟨_, rfl⟩
  have hμφ : μ = m * φ := by rw [hμ, hφ]; ring
  have P0 : Par χ.order μ φ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]; positivity
    · rw [hφ]; positivity
    · rw [hμ, hφ]; field_simp
  rw [← hμ, ← hφ] at hN
  -- the values of `F` on the orbit of a node
  obtain ⟨y, hy⟩ : ∃ y : B → ℝ, y = fun j => F (ω j, 0) := ⟨_, rfl⟩
  have orb : ∀ (n : ℕ) (g : W) (j : B), F (Z ((n : ℝ) * φ) (ϱ g (ω j))) = y j := fun n g j => by
    have h1 : Z ((n : ℝ) * φ) (ϱ g (ω j)) = sy cs χ m n g (ω j, 0) := by
      rw [sy_apply, ← hφ]
      show _ = ROTCM.rotL B _ (ϱ g (ω j), ϱ g 0)
      rw [map_zero]; rfl
    rw [h1, G.inv _ ((mem_syms cs χ).2 ⟨n, g, rfl⟩), hy]
  have F0 : F 0 = 0 := by
    obtain ⟨c, hc, h0⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨L, hL'⟩ := G.pl c hc
    rw [hL' 0 h0, map_zero]
  have Fn : ∀ z, 0 ≤ F z := fun z => by
    have h1 := G.sub z (-z)
    have h2 := G.inv _ (syms_sym cs χ hM hV hm).neg z
    rw [add_neg_cancel, F0] at h1
    have h3 : F (-z) = F z := h2
    linarith
  -- the inequality of a row
  have row : ∀ i, ∑ j, N i j * y j ≤ 2 * y i := fun i => by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have hT := C.times hω hM hi hs hs'
    have R := rel_row cs χ hω P0 hM C hi hs hs'
    obtain ⟨c, hc, c1, c2⟩ := one_cone cs χ hM hV hm hω C hi hs
    have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
    have e1 : ∑ j, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) =
        ∑ j with bit χ j = (s + 1) % 2, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) := by
      symm
      refine Finset.sum_filter_of_ne fun j _ h => ?_
      by_contra h'
      have := bit_le χ j
      exact h (by rw [(pc_eq P0 hω hM C hi hs hs' j).1 (by omega), zero_smul])
    have e2 : ∑ j with bit χ j = (s + 1) % 2, pcM cs χ μ φ ω s X b i j * y j = ∑ j, pcM cs χ μ φ ω s X b i j * y j := by
      refine Finset.sum_filter_of_ne fun j _ h => ?_
      by_contra h'
      have := bit_le χ j
      exact h (by rw [(pc_eq P0 hω hM C hi hs hs' j).1 (by omega), zero_mul])
    have I := lin_comb G.pl hc ((Finset.univ.filter fun j => bit χ j = (s + 1) % 2).disjSum X)
      (Sum.elim (fun j => pcM cs χ μ φ ω s X b i j) fun x => Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x))
      (Sum.elim (fun j => Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j))) fun x => Z ((x.1 : ℝ) * μ) (lv cs χ ω x))
      (by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨j, -, rfl⟩ | ⟨x, hx', rfl⟩
        · exact (pc_eq P0 hω hM C hi hs hs' j).2.1
        · exact div_nonneg (mul_nonneg s0.le (C.pos x hx').le) (sin_tu P0 (hT x hx').1 (hT x hx').2).1.le)
      (by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨j, hj, rfl⟩ | ⟨x, hx', rfl⟩
        · have hj' := (Finset.mem_filter.1 hj).2
          have h1 := ray_vp cs χ hM hV hω (x := (s + 1, j)) hj' true
          rw [← hμ, ← hφ] at h1
          push_cast at h1
          rw [ite_eq_left rfl] at h1
          show Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) ∈ _
          rw [h1, ← tp_time cs χ hs' (by omega) hj']
          exact cone_smul zero_le_two (cone_ray (c2 j))
        · have h1 := ray_vp cs χ hM hV hω (C.plc x hx') false
          rw [← hμ, ite_eq_right (by decide), add_zero] at h1
          show Z ((x.1 : ℝ) * μ) (lv cs χ ω x) ∈ _
          rw [h1]
          exact cone_smul zero_le_two (cone_ray (c1 x hx')))
    rw [Finset.sum_disjSum, Finset.sum_disjSum] at I
    simp only [Sum.elim_inl, Sum.elim_inr] at I
    rw [← e1, ← R] at I
    have v1 : ∀ j, F (Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j))) = y j := fun j => by
      have := orb ((s + 1) * m + 1) (xw cs χ (s + 1)) j
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v2 : ∀ x : ℕ × B, F (Z ((x.1 : ℝ) * μ) (lv cs χ ω x)) = y x.2 := fun x => by
      have := orb (x.1 * m) (xw cs χ x.1) x.2
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v3 : F (Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i))) = y i := by
      have := orb (s * m + 1) (xw cs χ s) i
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v4 : F (Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i))) = y i := by
      have := orb ((s + 2) * m + 1) (xw cs χ (s + 2)) i
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    simp only [v1, v2] at I
    rw [e2, ← row_sum P0 hω hM C hi hs hs' y] at I
    have I2 := G.sub (Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i))) (Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i)))
    rw [I, v3, v4] at I2
    have E : ∑ j, N i j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [E]; linarith
  obtain ⟨h0, hE⟩ := N_pos P0 hω hM hN
  have y0 : ∀ j, y j = 0 := fun j => heights_zero h0 hM.2 (fun i j h => by
    obtain ⟨h3, h4⟩ := (SimpleGraph.fromRel_adj _ i j).1 h
    exact hE i j h3 (h4.elim id fun h5 => by rwa [M.symmetric i j])) (fun i => by rw [hy]; exact Fn _) row hρ j
  -- all rays
  obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L, hL'⟩ := G.pl c hc
  obtain ⟨A, A', hP, hcA⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
  have hr : ∀ a ∈ c, L (rays χ m a) = 0 := fun a ha => by
    have hv : a.vx ∈ verts (P1OF.cpfL cs χ m) := by
      rcases (FUSSFAN.mem_cc).1 (hcA ha) with ⟨-, h⟩ | ⟨-, h⟩
      · exact FUSSFAN.fa_vert cs χ hM hV hm hP.1.1 h
      · exact FUSSFAN.fa_vert cs χ hM hV hm hP.2.1.1 h
    obtain ⟨x, g, hx, hvx⟩ := (hV.vert _).1 hv
    obtain ⟨p, hp, rfl⟩ := pl_of cs χ hx.1 hx.2.1
    have h1 : rays χ m a = _ := (congrArg (ray χ m a.cp) hvx).trans (hV.ray _ hx.1 g a.cp)
    rw [lw_pl cs χ hω hM hp] at h1
    have h2 : (2 : ℝ) • rays χ m a = Z (((p.1 * m + if a.cp then 1 else 0 : ℕ) : ℝ) * φ) (ϱ (g * xw cs χ p.1) (ω p.2)) := by
      rw [h1, map_smul]
      show (2 : ℝ) • Z _ ((1 / 2 : ℝ) • ϱ g (ϱ (xw cs χ p.1) (ω p.2))) = _
      rw [Z_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, F16.Glue.geometricRepresentation_mul_apply]
      congr 1
      show Real.pi * ((m : ℝ) * ((p.1 : ℤ) : ℝ) + if a.cp then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = _
      rw [Int.cast_natCast, hφ]
      split_ifs <;> push_cast <;> ring
    have h3 : (2 : ℝ) • rays χ m a ∈ coneOf (rays χ m) c := cone_smul zero_le_two (cone_ray ha)
    have h4 := hL' _ h3
    rw [h2, orb, y0, ← h2, map_smul, smul_eq_mul] at h4
    linarith
  obtain ⟨l, hl, e⟩ := hz
  rw [hL' z ⟨l, hl, e⟩, e, map_sum]
  exact Finset.sum_eq_zero fun a ha => by rw [map_smul, hr a ha, smul_zero]

end Zero

end Part7

/-! ## Part 8. Existence of the matrix, the criterion -/

section Part8
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {μ φ : ℝ} {ω : B → B →₀ ℝ}

variable (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
/-! ### The fan -/

/-- a convex function that is linear on the cones of a complete fan is subadditive -/
theorem subadd_of_convex {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    {f : U → ℝ} (hf : LinearOnFan r Φ f) (hc : ConvexOn ℝ Set.univ f) (z z' : U) : f (z + z') ≤ f z + f z' := by
  obtain ⟨c, hcΦ, h1⟩ := hF.2.2.2.2 (z + z') trivial
  obtain ⟨L, hL⟩ := hf c hcΦ
  have h2 := cone_smul (t := 1 / 2) (by norm_num) h1
  have h3 := hc.2 (Set.mem_univ z) (Set.mem_univ z') (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [← smul_add, hL _ h2, map_smul, ← hL _ h1, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
  linarith

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hm : 2 ≤ m)
include hω hM hV hm in
/-- **the criterion**: if the spectral radius of `N(mπ/L, π/L)` is greater than `2`, then the fan `X(W, m)` has only linear convex functions -/
theorem rigid_of_rho {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) (Real.pi / ((m : ℝ) * χ.order + 2)) ω N)
    (hρ : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) :
    (∀ f, LinearOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
      (¬ ∃ f, LinearOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f ∧ StrictlyConvexOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f) ∧
      (¬ ∃ P, IsFaceFan (rays χ m) (FUSSFAN.Xi cs χ m vt) P) ∧ ¬ ∃ P, IsNormalFan (rays χ m) (FUSSFAN.Xi cs χ m vt) P := by
  have hm1 : 1 ≤ m := by omega
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (rays χ m) (FUSSFAN.Xi cs χ m vt) := (xi_fuss hM hV hm).1.1
  have H := fun f hf hs => rigid_of (f := f) (syms_sym cs χ hM hV hm1) hF (fun F G => good_zero cs χ hM hV hm1 hω hN hρ hF G) hf hs
  obtain ⟨i⟩ := hM.1
  have : Nontrivial ((B →₀ ℝ) × (B →₀ ℝ)) := ⟨(simpleRoot i, 0), 0, fun h => by
    have := DFunLike.congr_fun (congrArg Prod.fst h) i
    simp [simpleRoot] at this⟩
  exact ⟨fun f hf hc => H f hf (subadd_of_convex hF hf hc), corollaries hF H⟩

end Main

end Part8

section Part9
open F1 F16 F74 VIII93U FANRHO
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Uniq
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {m : ℕ} (hM : IsIrreducible M) (hm : 1 ≤ m)

include hM hm in
/-- two models of the vertices agree -/
theorem mdl_eq {vt vt' : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hV' : FUSSFAN.Mdl cs χ m vt') {x : ℤ × (B →₀ ℝ)} (hx : FUSSP1.IsPl cs χ x) (g : W) :
    vt x (ϱ g (FUSSP1.lw χ x)) = vt' x (ϱ g (FUSSP1.lw χ x)) := by
  classical
  have ver : ∀ {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}, FUSSFAN.Mdl cs χ m vt → vt x (ϱ g (FUSSP1.lw χ x)) ∈ verts (P1OF.cpfL cs χ m) := fun {vt} hV => by
    have h := hV.win {x} x.1 g (fun y hy => by
        rw [Finset.mem_singleton.1 hy]
        have := FUSSP1.per_pos cs χ m
        exact ⟨hx, le_rfl, by linarith⟩) (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
    exact FUSSFAN.fa_vert cs χ hM hV hm h (Finset.mem_image_of_mem (fun x => vt x (ϱ g (FUSSP1.lw χ x))) (Finset.mem_singleton_self x))
  refine (((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.1 _ (ver hV) false).2 _ (ver hV') false 1 one_pos ?_).2
  rw [one_smul, hV.ray x hx g false, hV'.ray x hx g false]

include hM hm in
theorem lk_eq {vt vt' : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hV' : FUSSFAN.Mdl cs χ m vt') {v v' : FUSS.FussVtx B} (h : FUSSFAN.LK cs χ m vt v v') :
    FUSSFAN.LK cs χ m vt' v v' := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨x, x', w, h1, h2, h3, h4, h5, by rw [h6, mdl_eq cs χ hM hm hV hV' h1], by rw [h7, mdl_eq cs χ hM hm hV hV' h2]⟩

include hM hm in
/-- **the fan does not depend on the model of the vertices** -/
theorem xi_eq {vt vt' : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hV' : FUSSFAN.Mdl cs χ m vt') : FUSSFAN.Xi cs χ m vt = FUSSFAN.Xi cs χ m vt' := by
  refine Finset.ext fun c => ?_
  rw [FUSSFAN.mem_Xi, FUSSFAN.mem_Xi]
  constructor <;> rintro ⟨A, A', ⟨h1, h2, h3⟩, h4⟩
  · exact ⟨A, A', ⟨h1, h2, fun v hv v' hv' => lk_eq cs χ hM hm hV hV' (h3 v hv v' hv')⟩, h4⟩
  · exact ⟨A, A', ⟨h1, h2, fun v hv v' hv' => lk_eq cs χ hM hm hV' hV (h3 v hv v' hv')⟩, h4⟩

end Uniq
theorem higher_rigidity : UNIT_FUSSNP := by
  intro B W _ _ M _ _ cs hM χ
  have mp : ∀ {μ φ : ℝ}, 0 < φ → 2 * φ ≤ μ → (χ.order : ℝ) * μ + 2 * φ = Real.pi → Par χ.order μ φ := fun h1 h2 h3 => ⟨by linarith, h1, h3⟩
  refine ⟨fun ω hω μ φ h1 h2 h3 => ⟨angle_unique hω hM μ φ, fun hc h4 N hN => higher_radius (mp h1 h2 h3) hω hM hN hc h4 h2⟩, fun m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (show 1 ≤ m by omega)
    exact ⟨_, ⟨vt, hV, rfl⟩, by rintro Φ ⟨vt', hV', rfl⟩; exact xi_eq cs χ hM (by omega) hV' hV⟩
  rintro Φ ⟨vt, hV, rfl⟩
  refine ⟨xi_fuss hM hV hm, fun ω N hω hN hρ => rigid_of_rho hω hM hV hm hN hρ, fun hc h4 => ?_⟩
  obtain ⟨-, ω, -, -, hω, -⟩ := data_exist B W M cs hM
  obtain ⟨N, hN, -⟩ := angle_unique (χ := χ) hω hM (m * Real.pi / (m * χ.order + 2)) (Real.pi / (m * χ.order + 2))
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL := LR_pos cs χ m
  refine rigid_of_rho hω hM hV hm hN (higher_radius (mp (by positivity) ?_ ?_) hω hM hN hc h4 ?_)
  · rw [← mul_div_assoc]; gcongr
  · field_simp
  · rw [← mul_div_assoc]; gcongr

/-- **for each finite irreducible Coxeter group of rank `≥ 3`** there is a two-colouring (the diagram is a tree); and for each two-colouring `χ`, if the Coxeter number `χ.order` is greater than `4`, then for
each `m ≥ 2` the fan `X(W, m)` exists, it is a complete simplicial fan, and it is not polytopal -/
theorem higher_exclusion (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (hc : 3 ≤ Fintype.card B) :
    Nonempty (Bicolouring cs) ∧ ∀ χ : Bicolouring cs, 4 < χ.order → ∀ m : ℕ, 2 ≤ m → ∃ Φ, IsClusterFan cs χ m Φ ∧ IsCompleteFan ⊤ (rays χ m) Φ ∧ NotPolytopal (rays χ m) Φ := by
  obtain ⟨χ₀, -⟩ := data_exist B W M cs hM
  refine ⟨⟨χ₀⟩, fun χ h4 m hm => ?_⟩
  obtain ⟨⟨Φ, hΦ, -⟩, h⟩ := (higher_rigidity B W M cs hM χ).2 m hm
  exact ⟨Φ, hΦ, (h Φ hΦ).1.1.1, (h Φ hΦ).2.2 hc h4⟩

end Part9

end FUSSNP



namespace FANONE

open F1 F16 F74 FUSS FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

/-- No invariance is asked. -/
def IsFan {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ ∧ ∀ (b : Bool) (s : Finset (FussVtx B)), s.image (Cop.mk b) ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m

/-! ## Part 1. A relabelling of a fan -/

section Move
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {ρ : ι → U} {r : κ → U} {e : ι → κ}

omit [LinearOrder ι] in
theorem cone_im (he : Function.Injective e) {c : Finset ι} (hr : ∀ a ∈ c, r (e a) = ρ a) : coneOf r (c.image e) = coneOf ρ c := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => l (e a), fun a ha => hl _ (Finset.mem_image_of_mem e ha), ?_⟩
    rw [Finset.sum_image fun a _ b _ h => he h]
    exact Finset.sum_congr rfl fun a ha => by rw [hr a ha]
  · rintro ⟨l, hl, rfl⟩
    classical
    refine ⟨fun b => if h : ∃ a, e a = b then l h.choose else 0, fun b hb => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      have h : ∃ a', e a' = e a := ⟨a, rfl⟩
      dsimp only
      rw [dite_eq_left h, he h.choose_spec]; exact hl a ha
    · rw [Finset.sum_image fun a _ b _ h => he h]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h : ∃ a', e a' = e a := ⟨a, rfl⟩
      dsimp only
      rw [dite_eq_left h, he h.choose_spec, hr a ha]

/-- an injective relabelling of a complete simplicial fan is one -/
theorem move (he : Function.Injective e) {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) (hr : ∀ c ∈ Φ, ∀ a ∈ c, r (e a) = ρ a) :
    IsCompleteFan ⊤ r (Φ.image fun c => c.image e) := by
  obtain ⟨⟨h0, h1⟩, -, h3, h4, h5⟩ := hF
  refine ⟨⟨Finset.mem_image.2 ⟨∅, h0, Finset.image_empty e⟩, ?_⟩, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · intro s hs t hts
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨c', hc', rfl⟩ := Finset.subset_image_iff.1 hts
    exact Finset.mem_image_of_mem _ (h1 c hc c' hc')
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    have hb : Function.Bijective (fun a : c => (⟨e a, Finset.mem_image_of_mem e a.2⟩ : c.image e)) := by
      constructor
      · intro a b h; exact Subtype.ext (he (congrArg Subtype.val h))
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨⟨a, ha⟩, rfl⟩
    refine (linearIndependent_equiv (Equiv.ofBijective _ hb)).1 ?_
    convert h3 c hc using 1
    funext a
    exact hr c hc a a.2
  · intro s hs s' hs'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hs'
    rw [← Finset.image_inter _ _ he, cone_im he (hr c hc), cone_im he (hr c' hc'), cone_im he (hr _ (h1 c hc _ Finset.inter_subset_left)), h4 c hc c' hc']
  · intro x _
    obtain ⟨c, hc, hx⟩ := h5 x trivial
    exact ⟨_, Finset.mem_image_of_mem _ hc, by rw [cone_im he (hr c hc)]; exact hx⟩

end Move


end FANONE

namespace UCore
open F1 F16
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the colouring `χ` carried to the system `cs.reindex e` (Mathlib). The commutation
field: the simple reflection `i'` of `cs.reindex e` is the simple reflection `e⁻¹ i'` of `cs`
(`CoxeterSystem.reindex_simple`), so equal colours commute by `χ.comm`. -/
def reindexCol {B' : Type} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') :
    Bicolouring (cs.reindex e) where
  colour := fun i' => χ.colour (e.symm i')
  comm := fun i j h => by
    rw [CoxeterSystem.reindex_simple, CoxeterSystem.reindex_simple]
    exact χ.comm (e.symm i) (e.symm j) h


end UCore

namespace RELABELAux

open F1 F16 UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Linear

variable {B B' : Type}

/-- the transport `E`. -/
noncomputable def tE (e : B ≃ B') : (B →₀ ℝ) ≃ₗ[ℝ] (B' →₀ ℝ) := Finsupp.domLCongr e

theorem tE_single (e : B ≃ B') (i : B) (r : ℝ) : tE e (Finsupp.single i r) = Finsupp.single (e i) r :=
  Finsupp.domLCongr_single e i r

theorem tE_apply (e : B ≃ B') (v : B →₀ ℝ) (i' : B') : tE e v i' = v (e.symm i') := rfl

theorem tE_simpleRoot (e : B ≃ B') (i : B) : tE e (simpleRoot i) = simpleRoot (e i) := tE_single e i 1

theorem tE_eq_simpleRoot (e : B ≃ B') (a : B →₀ ℝ) (i : B) : tE e a = simpleRoot (e i) ↔ a = simpleRoot i := by
  rw [← tE_simpleRoot]
  exact (tE e).injective.eq_iff

theorem tE_eq_neg_simpleRoot (e : B ≃ B') (a : B →₀ ℝ) (i : B) :
    tE e a = -simpleRoot (e i) ↔ a = -simpleRoot i := by
  rw [← tE_simpleRoot, ← map_neg]
  exact (tE e).injective.eq_iff

theorem ex_tE {e : B ≃ B'} {p q : B → Prop} {p' q' : B' → Prop} (hp : ∀ i, p' (e i) ↔ p i)
    (hq : ∀ i, q' (e i) ↔ q i) : (∃ i', p' i' ∧ q' i') ↔ ∃ i, p i ∧ q i := by
  constructor
  · rintro ⟨i', h1, h2⟩
    refine ⟨e.symm i', (hp _).mp ?_, (hq _).mp ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact h1
    · rw [Equiv.apply_symm_apply]
      exact h2
  · rintro ⟨i, h1, h2⟩
    exact ⟨e i, (hp i).mpr h1, (hq i).mpr h2⟩

/-- the canonical form at a simple root. -/
theorem form_tE (M : CoxeterMatrix B) (e : B ≃ B') (i : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot (e i)) (tE e v) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j r =>
    rw [tE_single]
    simp [F16.CoxeterMatrix.geometricForm, simpleRoot, CoxeterMatrix.reindex_apply]

end Linear

section Rep

variable {B B' W : Type} [Group W] {M : CoxeterMatrix B}

/-- the simple reflections. -/
theorem rep_simple_tE (cs : CoxeterSystem M W) (e : B ≃ B') (i : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation (cs.reindex e) (cs.simple i) (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) := by
  have hs : (cs.reindex e).simple (e i) = cs.simple i := by
    rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply]
  have h := F16.Glue.geometricRepresentation_simple_apply (cs.reindex e) (e i) (tE e v)
  rw [hs] at h
  rw [h, F16.Glue.geometricRepresentation_simple_apply cs i v, form_tE]
  simp only [map_sub, map_smul, tE_simpleRoot]

/-- the geometric representation. -/
theorem rep_tE (cs : CoxeterSystem M W) (e : B ≃ B') (u : W) :
    ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs u v) := by
  refine cs.simple_induction_left (p := fun u => ∀ v : B →₀ ℝ,
    F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs u v)) u ?_ ?_
  · intro v
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · intro u0 i ih v
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ih]
    exact rep_simple_tE cs e i _

/-- roots. -/
theorem mem_roots_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ roots (cs.reindex e) ↔ a ∈ roots cs := by
  constructor
  · rintro ⟨u, i', h⟩
    refine ⟨u, e.symm i', (tE e).injective ?_⟩
    rw [← rep_tE, tE_simpleRoot, Equiv.apply_symm_apply]
    exact h
  · rintro ⟨u, i, rfl⟩
    exact ⟨u, e i, by rw [← tE_simpleRoot, rep_tE]⟩

omit [Group W] in
/-- non-negativity. -/
theorem isNonneg_tE (e : B ≃ B') (a : B →₀ ℝ) : IsNonneg (tE e a) ↔ IsNonneg a := by
  constructor
  · intro h i
    have h2 := h (e i)
    rwa [tE_apply, Equiv.symm_apply_apply] at h2
  · intro h i'
    rw [tE_apply]
    exact h _

/-- positive roots. -/
theorem mem_positiveRoots_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ positiveRoots (cs.reindex e) ↔ a ∈ positiveRoots cs := by
  show (tE e a ∈ roots (cs.reindex e) ∧ IsNonneg (tE e a)) ↔ (a ∈ roots cs ∧ IsNonneg a)
  exact and_congr (mem_roots_tE cs e a) (isNonneg_tE e a)

end Rep

section Sys

variable {B B' W : Type} [Fintype B] [Fintype B'] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the almost positive roots. -/
theorem mem_aPos_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ aPos (cs.reindex e) ↔ a ∈ aPos cs := by
  rw [F44.Bridge.mem_aPos, F44.Bridge.mem_aPos]
  refine or_congr (mem_positiveRoots_tE cs e a) ?_
  constructor
  · rintro ⟨i', h⟩
    exact ⟨e.symm i', (tE_eq_neg_simpleRoot e a _).mp (by rw [Equiv.apply_symm_apply]; exact h)⟩
  · rintro ⟨i, h⟩
    exact ⟨e i, (tE_eq_neg_simpleRoot e a i).mpr h⟩

omit [Fintype B] [Fintype B'] [Finite W] in

theorem col_tE {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') (b : Bool) (i : B) :
    (reindexCol χ e).colour (e i) = b ↔ χ.colour i = b := by
  show χ.colour (e.symm (e i)) = b ↔ χ.colour i = b
  rw [Equiv.symm_apply_apply]

omit [Fintype B] [Fintype B'] [Finite W] in
theorem multiset_noncommProd_congr {α : Type*} [Monoid α] {m1 m2 : Multiset α} (h : m1 = m2)
    (c1 : {x | x ∈ m1}.Pairwise Commute) (c2 : {x | x ∈ m2}.Pairwise Commute) :
    m1.noncommProd c1 = m2.noncommProd c2 := by
  subst h
  rfl

/-- the colour products. -/
theorem prod_reindexCol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (b : Bool) :
    (reindexCol χ e).prod b = χ.prod b := by
  have hS : (Finset.univ.filter fun i' : B' => (reindexCol χ e).colour i' = b) =
      (Finset.univ.filter fun i : B => χ.colour i = b).map e.toEmbedding := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨e.symm i', h, e.apply_symm_apply i'⟩
    · rintro ⟨i, h, rfl⟩
      exact (col_tE χ e b i).mpr h
  unfold Bicolouring.prod Finset.noncommProd
  apply multiset_noncommProd_congr
  rw [hS, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  show (cs.reindex e).simple (e i) = cs.simple i
  rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply]


end Sys
end RELABELAux

namespace Relabel

open F1 F16 F74 FUSS P1OF ROTCM FUSSRAY FUSSRED RELABELAux UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

set_option linter.unusedSectionVars false

section Re
variable {B B' W : Type} [Fintype B] [Fintype B'] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B')

theorem order_re : (reindexCol χ e).order = χ.order := by
  unfold Bicolouring.order; rw [prod_reindexCol, prod_reindexCol]

theorem col_re (b : Bool) (i : B) : (reindexCol χ e).colour (e i) = b ↔ χ.colour i = b := col_tE χ e b i

include cs in
theorem fund_re (i : B) : TWM.fundW (M.reindex e) (e i) = tE e (TWM.fundW M i) := by
  classical
  have h : ∀ y : B' →₀ ℝ, F16.CoxeterMatrix.geometricForm (M.reindex e) y (TWM.fundW (M.reindex e) (e i)) = F16.CoxeterMatrix.geometricForm (M.reindex e) y (tE e (TWM.fundW M i)) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv]
    | single j r =>
      obtain ⟨j, rfl⟩ := e.surjective j
      have h1 := FUSSI2.weight_pair (cs.reindex e) (e i) (e j)
      have h2 := FUSSI2.weight_pair cs i j
      have h3 : F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot (e j)) (tE e (TWM.fundW M i)) = if j = i then 1 / 2 else 0 := by rw [form_tE]; exact h2
      have h4 : (Finsupp.single (e j) r : B' →₀ ℝ) = r • simpleRoot (e j) := by simp [simpleRoot]
      rw [h4, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h3]
      congr 1
      refine h1.trans ?_
      simp only [e.injective.eq_iff]
  have co : ∀ (k : B') (y : B' →₀ ℝ), 2 * F16.CoxeterMatrix.geometricForm (M.reindex e) y (TWM.fundW (M.reindex e) k) = y k := by
    intro k y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply, mul_add, hu, hv]; rfl
    | single j r =>
      have h1 : F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot j) (TWM.fundW (M.reindex e) k) = if j = k then 1 / 2 else 0 := FUSSI2.weight_pair (cs.reindex e) k j
      have h4 : (Finsupp.single j r : B' →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
      rw [Finsupp.single_apply, h4, map_smul, LinearMap.smul_apply, h1, smul_eq_mul]
      split_ifs <;> ring
  ext k
  have h5 := h (TWM.fundW (M.reindex e) k)
  rw [F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm _ (tE e _)] at h5
  rw [← co k, ← co k (tE e _), h5]

theorem lam_re (x : B →₀ ℝ) : TWU.lamV (reindexCol χ e) (tE e x) = tE e (TWU.lamV χ x) := by
  unfold TWU.lamV
  rw [show tE e x = Finsupp.equivMapDomain e x from rfl, Finsupp.sum_equivMapDomain, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, fund_re cs e i]
  congr 2
  unfold TWU.epsCol
  have : (reindexCol χ e).colour (e i) = χ.colour i := (col_re cs χ e _ i).2 rfl
  rw [this]

theorem ex1 (b : Bool) (x : B →₀ ℝ) : (∃ j, (reindexCol χ e).colour j = b ∧ tE e x = simpleRoot j) ↔ ∃ j, χ.colour j = b ∧ x = simpleRoot j :=
  ex_tE (col_tE χ e b) fun i => tE_eq_simpleRoot e x i

theorem ex2 (b : Bool) (x : B →₀ ℝ) : (∃ j, (reindexCol χ e).colour j = b ∧ tE e x = -simpleRoot j) ↔ ∃ j, χ.colour j = b ∧ x = -simpleRoot j :=
  ex_tE (col_tE χ e b) fun i => tE_eq_neg_simpleRoot e x i

theorem RP_re (x : B →₀ ℝ) : RP (reindexCol χ e) (tE e x) = tE e (RP χ x) := by
  unfold RP
  simp only [ex1, ex2, prod_reindexCol, rep_tE]
  split_ifs <;> simp

/-- the map of the labels -/
noncomputable def lb (a : (B →₀ ℝ) × ℕ) : (B' →₀ ℝ) × ℕ := (tE e a.1, a.2)

omit [Fintype B] [Fintype B'] in
theorem lb_inj : Function.Injective (lb (B := B) e) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext ((tE e).injective h1) h2

omit [Fintype B] [Fintype B'] in
theorem lb_surj : Function.Surjective (lb (B := B) e) := fun a => ⟨((tE e).symm a.1, a.2), Prod.ext ((tE e).apply_symm_apply _) rfl⟩

theorem rotP_re (m : ℕ) (a : (B →₀ ℝ) × ℕ) : rotP (reindexCol χ e) m (lb e a) = lb e (rotP χ m a) := by
  have h1 : ((lb e a).1 ∈ positiveRoots (cs.reindex e) ∧ (lb e a).2 < m) ↔ (a.1 ∈ positiveRoots cs ∧ a.2 < m) := and_congr (mem_positiveRoots_tE cs e a.1) Iff.rfl
  unfold rotP
  by_cases h : a.1 ∈ positiveRoots cs ∧ a.2 < m
  · rw [ite_eq_left h, ite_eq_left (h1.2 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h')]; exact Prod.ext (RP_re cs χ e a.1) rfl

theorem rotP_it (m n : ℕ) (a : (B →₀ ℝ) × ℕ) : (rotP (reindexCol χ e) m)^[n] (lb e a) = lb e ((rotP χ m)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotP_re]

theorem compat_re (m : ℕ) (a b : (B →₀ ℝ) × ℕ) : CompatP (reindexCol χ e) m (lb e a) (lb e b) ↔ CompatP χ m a b := by
  unfold CompatP
  refine exists_congr fun n => ?_
  rw [rotP_it, rotP_it, ← e.exists_congr_right]
  refine exists_congr fun i => and_congr ?_ ?_
  · unfold lb; rw [Prod.ext_iff, Prod.ext_iff]; exact and_congr (tE_eq_neg_simpleRoot e _ i) Iff.rfl
  · unfold lb; dsimp only; rw [tE_apply, Equiv.symm_apply_apply]

theorem labels_re (m : ℕ) (a : (B →₀ ℝ) × ℕ) : lb e a ∈ labelsM (cs.reindex e) m ↔ a ∈ labelsM cs m := by
  classical
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  unfold lb
  rw [mem_aPos_tE, mem_positiveRoots_tE]

theorem gamma_re (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) : f.map ⟨lb e, lb_inj e⟩ ∈ gammaP (reindexCol χ e) m ↔ f ∈ gammaP χ m := by
  classical
  unfold gammaP
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
  simp only [Finset.subset_iff, Finset.forall_mem_map, Function.Embedding.coeFn_mk, labels_re, compat_re, (lb_inj e).ne_iff]

theorem inSlice_re (s : ℕ) (b : B →₀ ℝ) : InSlice (reindexCol χ e) s (tE e b) ↔ InSlice χ s b := by
  unfold InSlice
  rw [order_re, prod_reindexCol, prod_reindexCol, ← e.exists_congr_right]
  simp only [col_re, ← tE_simpleRoot, rep_tE, (tE e).injective.eq_iff]

theorem slice_re (b : B →₀ ℝ) : sliceOf (reindexCol χ e) (tE e b) = sliceOf χ b := by
  unfold sliceOf; simp only [inSlice_re]

theorem pos_re (m : ℕ) (a : (B →₀ ℝ) × ℕ) : pos (reindexCol χ e) m (lb e a) = pos χ m a := by
  unfold pos lb
  simp only [ex2, order_re, slice_re]
  congr

/-- the map of the vertices -/
noncomputable def vm (v : FussVtx B) : FussVtx B' := ⟨tE e v.root, v.colour, tE e v.pt⟩

omit [Fintype B] [Fintype B'] in
theorem vm_inj : Function.Injective (vm (B := B) e) := fun a b h => by
  cases a; cases b
  simp only [vm, FussVtx.mk.injEq, (tE e).injective.eq_iff] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

omit [Fintype B] [Fintype B'] in
theorem vm_surj : Function.Surjective (vm (B := B) e) := fun a =>
  ⟨⟨(tE e).symm a.root, a.colour, (tE e).symm a.pt⟩, by simp [vm]⟩

theorem phase_re (m : ℕ) (v : FussVtx B) : phase (reindexCol χ e) m (vm e v) = phase χ m v := by
  unfold phase
  have h1 : pos (reindexCol χ e) m ((vm e v).root, (vm e v).colour) = pos χ m (v.root, v.colour) := pos_re cs χ e m (v.root, v.colour)
  have h2 : turns (reindexCol χ e) m (vm e v) = turns χ m v := by
    unfold turns vm; simp only [ex2]
    congr
  rw [h1, h2, order_re]

/-- the map of `V ⊗ ℂ` -/
noncomputable def E2 : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] ((B' →₀ ℝ) × (B' →₀ ℝ)) := LinearEquiv.prodCongr (tE e) (tE e)

theorem ray_re (m : ℕ) (b : Bool) (v : FussVtx B) : ray (reindexCol χ e) m b (vm e v) = E2 e (ray χ m b v) := by
  unfold ray
  rw [phase_re, order_re, rotL_apply, rotL_apply]
  change _ = (tE e _, tE e _)
  simp only [map_sub, map_add, map_smul, map_zero]; rfl

theorem pf_re (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) : pf (reindexCol χ e) (f.map ⟨lb e, lb_inj e⟩) z = (pf χ f z).image (vm e) := by
  classical
  unfold pf
  ext v
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by unfold vm lamL lb; dsimp only; rw [lam_re, rep_tE]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by unfold vm lamL lb; dsimp only; rw [lam_re, rep_tE]⟩

theorem cpfL_re (m : ℕ) (s : Finset (FussVtx B)) : s.image (vm e) ∈ cpfL (cs.reindex e) (reindexCol χ e) m ↔ s ∈ cpfL cs χ m := by
  classical
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, z, hf, h⟩
    obtain ⟨g, rfl⟩ : ∃ g : Finset ((B →₀ ℝ) × ℕ), f = g.map ⟨lb e, lb_inj e⟩ := by
      refine ⟨f.preimage (lb e) (lb_inj e).injOn, ?_⟩
      ext a; obtain ⟨a, rfl⟩ := lb_surj e a
      simp
    refine ⟨g, z, (gamma_re cs χ e m g).1 hf, ?_⟩
    rw [pf_re] at h
    exact Finset.image_injective (vm_inj e) h
  · rintro ⟨f, z, hf, rfl⟩
    exact ⟨_, z, (gamma_re cs χ e m f).2 hf, pf_re cs χ e f z⟩

/-- the map of the vertices of the two copies -/
noncomputable def cm (a : Cop Bool (FussVtx B)) : Cop Bool (FussVtx B') := ⟨a.cp, vm e a.vx⟩

omit [Fintype B] [Fintype B'] in
theorem cm_inj : Function.Injective (cm (B := B) e) := fun a b h => by
  cases a; cases b
  simp only [cm, Cop.mk.injEq, (vm_inj e).eq_iff] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

omit [Fintype B] [Fintype B'] in
theorem cm_surj : Function.Surjective (cm (B := B) e) := fun a => by
  obtain ⟨v, hv⟩ := vm_surj e a.vx
  exact ⟨⟨a.cp, v⟩, by cases a; simp only [cm]; rw [hv]⟩

/-- **the fan of `cs` goes to the fan of `cs.reindex e`** -/
theorem isFan_re {m : ℕ} {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (h : FANONE.IsFan cs χ m Φ) :
    FANONE.IsFan (cs.reindex e) (reindexCol χ e) m (Φ.image fun c => c.image (cm e)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hE : IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => E2 e (ray χ m a.cp a.vx)) Φ := by
    have co : ∀ c : Finset (Cop Bool (FussVtx B)), coneOf (fun a => E2 e (ray χ m a.cp a.vx)) c = E2 e '' coneOf (fun a => ray χ m a.cp a.vx) c := fun c => by
      ext z; constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨_, ⟨l, hl, rfl⟩, by rw [map_sum]; simp only [map_smul]⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨l, hl, by rw [map_sum]; simp only [map_smul]⟩
    refine ⟨h1, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' hc' => ?_, fun z _ => ?_⟩
    · exact (h3 c hc).map' (E2 e).toLinearMap (LinearMap.ker_eq_bot.2 (E2 e).injective)
    · rw [co, co, co, ← Set.image_inter (E2 e).injective, h4 c hc c' hc']
    · obtain ⟨c, hc, hz⟩ := h5 ((E2 e).symm z) trivial
      exact ⟨c, hc, by rw [co]; exact ⟨_, hz, (E2 e).apply_symm_apply z⟩⟩
  refine ⟨FANONE.move (cm_inj e) hE fun c _ a _ => ray_re cs χ e m a.cp a.vx, fun b s => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : Finset (FussVtx B), s = t.image (vm e) := by
    refine ⟨s.preimage (vm e) (vm_inj e).injOn, ?_⟩
    ext a; obtain ⟨a, rfl⟩ := vm_surj e a
    simp [(vm_inj e).eq_iff]
  rw [cpfL_re, ← h6 b t, Finset.image_image, show (Cop.mk b ∘ vm e) = cm e ∘ Cop.mk b from rfl, ← Finset.image_image]
  exact (Finset.image_injective (cm_inj e)).mem_finset_image

end Re
end Relabel


namespace Geometry

open F1 F16 F74 FUSS FUSSRED FUSSNP
open Relabel (cm_inj E2 ray_re isFan_re)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- `P` is a convex polytope with `0` in its interior: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`. -/
def IsPolytope0 {U : Type} [AddCommGroup U] [Module ℝ U] (P : Set U) : Prop := (∃ S : Set U, S.Finite ∧ P = convexHull ℝ S) ∧ ∀ z : U, ∃ t : ℝ, 0 < t ∧ t • z ∈ P

/-- **the fan with the rays `r a` and the ray sets `Φ` is polytopal**: there is a function that is linear on each cone, convex, and strictly convex on the fan; the fan is the fan of the faces of
a convex polytope `P` with `0` inside (`IsPolytope0`: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`); and it is the normal fan of the convex hull of a finite set of
linear functions. -/
def Polytopal {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  (∃ f : U → ℝ, LinearOnFan r Φ f ∧ ConvexOn ℝ Set.univ f ∧ StrictlyConvexOnFan r Φ f) ∧
    (∃ P : Set U, IsPolytope0 P ∧ IsFaceFan r Φ P) ∧
    ∃ S : Set (U →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFan r Φ (convexHull ℝ S)

section Gen
variable {U U' : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {r : ι → U} {r' : κ → U'}
  {Φ : Finset (Finset ι)} {Φ' : Finset (Finset κ)}

theorem facets_im {T : ι → κ} (hT : Function.Injective T) : facets (Φ.image fun c => c.image T) = (facets Φ).image fun c => c.image T := by
  have inj := Finset.image_injective hT
  ext d
  simp only [facets, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    exact ⟨c, ⟨hc, fun t ht hct => inj (h _ ⟨t, ht, rfl⟩ (Finset.image_subset_image hct))⟩, rfl⟩
  · rintro ⟨c, ⟨hc, h⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hct
    exact congrArg _ (h t ht ((Finset.image_subset_image_iff hT).1 hct))

theorem facet_over {c : Finset ι} (hc : c ∈ Φ) : ∃ d ∈ facets Φ, c ⊆ d := by
  obtain ⟨d, hd, hmax⟩ := (Φ.filter fun d => c ⊆ d).exists_max_image Finset.card ⟨c, Finset.mem_filter.2 ⟨hc, Finset.Subset.refl _⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
  exact ⟨d, Finset.mem_filter.2 ⟨h1, fun t ht hdt => Finset.eq_of_subset_of_card_le hdt (hmax t (Finset.mem_filter.2 ⟨ht, h2.trans hdt⟩))⟩, h2⟩

/-- the two fans have the same cones, up to the linear map `E` -/
def Same (E : U ≃ₗ[ℝ] U') (r : ι → U) (Φ : Finset (Finset ι)) (r' : κ → U') (Φ' : Finset (Finset κ)) : Prop :=
  (∀ c ∈ Φ, ∃ d ∈ Φ', coneOf r' d = E '' coneOf r c) ∧ (∀ d ∈ Φ', ∃ c ∈ Φ, coneOf r' d = E '' coneOf r c) ∧
    ∀ c ∈ facets Φ, ∃ d ∈ facets Φ', coneOf r' d = E '' coneOf r c

theorem same_im {T : ι → κ} (hT : Function.Injective T) (E : U ≃ₗ[ℝ] U') (h : ∀ c ∈ Φ, ∀ a ∈ c, r' (T a) = E (r a)) : Same E r Φ r' (Φ.image fun c => c.image T) := by
  have co : ∀ c ∈ Φ, coneOf r' (c.image T) = E '' coneOf r c := fun c hc => by
    rw [FANONE.cone_im (ρ := fun a => E (r a)) hT (h c hc)]
    ext z; constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rw [map_sum]; simp only [map_smul]⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, hl, by rw [map_sum]; simp only [map_smul]⟩
  refine ⟨fun c hc => ⟨_, Finset.mem_image_of_mem _ hc, co c hc⟩, fun d hd => ?_, fun c hc => ⟨c.image T, ?_, co c (Finset.mem_filter.1 hc).1⟩⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    exact ⟨c, hc, co c hc⟩
  · rw [facets_im hT]; exact Finset.mem_image_of_mem _ hc

variable {E : U ≃ₗ[ℝ] U'} (S : Same E r Φ r' Φ')
include S

theorem lin_pull {f : U' → ℝ} (h : LinearOnFan r' Φ' f) : LinearOnFan r Φ (f ∘ E) := fun c hc => by
  obtain ⟨d, hd, e⟩ := S.1 c hc
  obtain ⟨L, hL⟩ := h d hd
  exact ⟨L ∘ₗ E.toLinearMap, fun z hz => hL (E z) (by rw [e]; exact ⟨z, hz, rfl⟩)⟩

theorem str_pull {f : U' → ℝ} (h : StrictlyConvexOnFan r' Φ' f) : StrictlyConvexOnFan r Φ (f ∘ E) := by
  refine ⟨fun z z' => by simp only [Function.comp, map_add]; exact h.1 _ _, fun z z' h1 => ?_⟩
  simp only [Function.comp, map_add] at h1
  obtain ⟨d, hd, h2, h3⟩ := h.2 _ _ h1
  obtain ⟨c, hc, e⟩ := S.2.1 d hd
  rw [e] at h2 h3
  exact ⟨c, hc, by simpa using h2, by simpa using h3⟩

theorem face_pull {P : Set U'} (h : IsFaceFan r' Φ' P) : IsFaceFan r Φ (E ⁻¹' P) := fun c hc => by
  obtain ⟨d, hd, e⟩ := S.2.2 c hc
  obtain ⟨L, h1, h2⟩ := h d hd
  refine ⟨L ∘ₗ E.toLinearMap, fun p hp => h1 _ hp, ?_⟩
  ext z
  have : z ∈ coneOf r c ↔ E z ∈ coneOf r' d := by rw [e]; simp
  rw [this, h2]
  constructor
  · rintro ⟨t, ht, p, hp, h3, h4⟩
    exact ⟨t, ht, E.symm p, by simpa using hp, by simpa using h3, E.injective (by rw [h4, map_smul, E.apply_symm_apply])⟩
  · rintro ⟨t, ht, p, hp, h3, rfl⟩
    exact ⟨t, ht, E p, hp, h3, map_smul _ _ _⟩

/-- the linear functions, moved by `E` -/
theorem norm_pull {Q : Set (U' →ₗ[ℝ] ℝ)} (h : IsNormalFan r' Φ' Q) : IsNormalFan r Φ ((fun L : U' →ₗ[ℝ] ℝ => L ∘ₗ E.toLinearMap) '' Q) := fun c hc => by
  obtain ⟨d, hd, e⟩ := S.2.2 c hc
  obtain ⟨p, h1, h2⟩ := h d hd
  refine ⟨_, ⟨p, h1, rfl⟩, ?_⟩
  ext z
  have : z ∈ coneOf r c ↔ E z ∈ coneOf r' d := by rw [e]; simp
  rw [this, h2]
  constructor
  · rintro h3 _ ⟨q, hq, rfl⟩; exact h3 q hq
  · exact fun h3 q hq => h3 _ ⟨q, hq, rfl⟩

theorem poly_pull (h : Polytopal r' Φ') : Polytopal r Φ := by
  obtain ⟨⟨f, h1, h2, h3⟩, ⟨P, ⟨⟨A, h4, h5⟩, h6⟩, h7⟩, Q, h8, h9⟩ := h
  refine ⟨⟨f ∘ E, lin_pull S h1, h2.comp_linearMap E.toLinearMap, str_pull S h3⟩, ⟨_, ⟨⟨E.symm '' A, h4.image _, ?_⟩, fun z => ?_⟩, face_pull S h7⟩, _, h8.image (fun L : U' →ₗ[ℝ] ℝ => L ∘ₗ E.toLinearMap), ?_⟩
  · have := E.symm.toLinearMap.image_convexHull A
    rw [h5, ← LinearEquiv.image_symm_eq_preimage]; exact this
  · obtain ⟨t, ht, h⟩ := h6 (E z)
    exact ⟨t, ht, by change E _ ∈ P; rwa [map_smul]⟩
  · have := (LinearMap.lcomp ℝ ℝ E.toLinearMap).image_convexHull Q
    have h10 := norm_pull S h9
    change IsNormalFan r Φ ((LinearMap.lcomp ℝ ℝ E.toLinearMap) '' convexHull ℝ Q) at h10
    rw [this] at h10; exact h10

end Gen

section Fan
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem homog (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : LinearOnFan r Φ f) {t : ℝ} (ht : 0 ≤ t) (z : U) : f (t • z) = t * f z := by
  obtain ⟨c, hc, l, hl, hz⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := h c hc
  rw [hL z ⟨l, hl, hz⟩, hL (t • z) ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [hz, Finset.smul_sum]; simp only [smul_smul]⟩, map_smul, smul_eq_mul]

theorem conv_of (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : LinearOnFan r Φ f) (hs : ∀ z z', f (z + z') ≤ f z + f z') : ConvexOn ℝ Set.univ f :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ => by rw [smul_eq_mul, smul_eq_mul, ← homog hF h ha, ← homog hF h hb]; exact hs _ _⟩

omit [LinearOrder ι] in
theorem cone_sub {c d : Finset ι} (h : c ⊆ d) : coneOf r c ⊆ coneOf r d := by
  classical
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => ?_, ?_⟩
  · by_cases ha : a ∈ c
    · simp only [ha, ite_true]; exact hl a ha
    · simp only [ha, ite_false]; exact le_rfl
  · rw [← Finset.sum_subset h fun a _ ha => by simp [ha]]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-- the set `f ≤ 1` of a function that is linear on the cones has a positive multiple of each vector -/
theorem absorb (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : LinearOnFan r Φ f) (z : U) : ∃ t : ℝ, 0 < t ∧ f (t • z) ≤ 1 := by
  have h0 : 0 < |f z| + 1 := by positivity
  refine ⟨(|f z| + 1)⁻¹, inv_pos.2 h0, ?_⟩
  rw [homog hF h (inv_nonneg.2 h0.le), inv_mul_le_iff₀ h0, mul_one]
  linarith [le_abs_self (f z)]

/-- a complete fan that is the normal fan of some set is the normal fan of the convex hull of a finite set: one function for each maximal cone is enough -/
theorem norm_fin (hF : IsCompleteFan ⊤ r Φ) {Q : Set (U →ₗ[ℝ] ℝ)} (h : IsNormalFan r Φ Q) : ∃ S : Set (U →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFan r Φ (convexHull ℝ S) := by
  choose p h1 h2 using h
  refine ⟨Set.range fun c : {c // c ∈ facets Φ} => p c.1 c.2, Set.finite_range _, fun c hc => ⟨p c hc, subset_convexHull ℝ _ ⟨⟨c, hc⟩, rfl⟩, Set.Subset.antisymm (fun z hz q hq => ?_) fun z hz => ?_⟩⟩
  · have hcv : Convex ℝ {q : U →ₗ[ℝ] ℝ | q z ≤ p c hc z} := convex_halfSpace_le (f := fun q : U →ₗ[ℝ] ℝ => q z) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
    refine convexHull_min ?_ hcv hq
    rintro _ ⟨d, rfl⟩
    rw [h2 c hc] at hz
    exact hz _ (h1 d.1 d.2)
  · obtain ⟨c0, hc0, hz0⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := facet_over hc0
    have hzd : z ∈ coneOf r d := cone_sub hcd hz0
    rw [h2 d hd] at hzd
    rw [h2 c hc]
    exact fun q hq => (hzd q hq).trans (hz _ (subset_convexHull ℝ _ ⟨⟨d, hd⟩, rfl⟩))


end Fan

section Model

open FANRAD (Gm Dg Big Full)
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- Express an arbitrary full simple path, when its indexing is exact,
in the standard coordinates of the letter model. -/
theorem path_coordinates {v : B → ℝ} {κ : ℝ} (G : Dg M v κ)
    {e : ℕ → B} {a : ℕ} (F : Full M e a) (ha : 1 ≤ a) (hc : Fintype.card B = a + 1) :
    ∃ σ : B ≃ Fin (a + 1), ∀ i j, M i j = (CoxeterMatrix.A (a + 1)) (σ i) (σ j) := by
  let f : Fin (a + 1) → B := fun i => e (i.val + 1)
  have sur : Function.Surjective f := fun x => by
    obtain ⟨k, k1, k2, rfl⟩ := F.all G ha x
    exact ⟨⟨k - 1, by omega⟩, by unfold f; simp only; rw [Nat.sub_add_cancel k1]⟩
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨sur, by rw [Fintype.card_fin, hc]⟩
  have inj : ∀ k l, 1 ≤ k → k ≤ a + 1 → 1 ≤ l → l ≤ a + 1 → e k = e l → k = l := by
    intro k l h1 h2 h3 h4 he
    have eq : (⟨k-1, by omega⟩ : Fin (a+1)) = ⟨l-1, by omega⟩ := by
      apply bij.1
      change e (k-1+1) = e (l-1+1)
      rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3]
    have := congrArg Fin.val eq
    dsimp at this
    omega
  let σ := Equiv.ofBijective f bij
  have upper : ∀ i j : Fin (a+1), i.val < j.val →
      M (f i) (f j) = (CoxeterMatrix.A (a+1)) i j := by
    intro i j hij
    have ne : i ≠ j := by omega
    have rev : ¬ (2 ≤ i.val + 1 ∧ e (j.val + 1) = e (i.val + 1 - 1)) := by
      rintro ⟨k,hk⟩
      have := inj _ _ (by omega) (by omega) (by omega) (by omega) hk
      omega
    have row := F.1 (i.val + 1) (by omega) (by omega) (e (j.val + 1))
    rw [if_neg rev, add_zero] at row
    change Gm M (f i) (f j) = _ at row
    simp only [CoxeterMatrix.A, Matrix.of_apply, if_neg ne]
    by_cases near : i.val + 1 = j.val
    · rw [if_pos (by simp [near])]
      rw [if_pos (by rw [near])] at row
      rcases G.val (f i) (f j) with t|t|t|t
      · linarith [t.1]
      · exact t.2
      · rw [row] at t; norm_num at t
      · rw [row] at t; norm_num at t
    · rw [if_neg (by omega)]
      rw [if_neg (by
        intro he
        have := inj _ _ (by omega) (by omega) (by omega) (by omega) he
        omega)] at row
      rcases G.val (f i) (f j) with t|t|t|t
      · exact t.2.resolve_left (fun h => ne (bij.1 h))
      · linarith [t.1]
      · rw [row] at t; norm_num at t
      · rw [row] at t; norm_num at t
  refine ⟨σ.symm, ?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := σ.surjective x
  obtain ⟨j,rfl⟩ := σ.surjective y
  rw [σ.symm_apply_apply, σ.symm_apply_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · exact upper i j h
  · rw [M.diagonal, (CoxeterMatrix.A _).diagonal]
  · rw [M.symmetric, (CoxeterMatrix.A _).symmetric]
    exact upper j i h

end Model
section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem cluster_iff (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ)
    (Ψ : Finset (Finset (Cop Bool (FussVtx B)))) : IsClusterFan cs χ m Ψ ↔ Ψ = Φ := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (show 1 ≤ m by omega)
  have key : ∀ Ψ, IsClusterFan cs χ m Ψ → Ψ = Φ := by
    rintro _ ⟨vt', hV', rfl⟩
    have H := (xi_fuss hM hV' hm).1
    exact FANUNIQ.ray_fan_eq cs χ hM (by omega) H.1 hΦ.1 H.2.1 hΦ.2
  refine ⟨key Ψ, ?_⟩
  rintro rfl
  have h : IsClusterFan cs χ m (FUSSFAN.Xi cs χ m vt) := ⟨vt,hV,rfl⟩
  rwa [← key _ h]

/-- type `A_3` with the standard names of the nodes -/
theorem model_poly {M : CoxeterMatrix (Fin 3)} (h : M = _root_.CoxeterMatrix.A 3) (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m)
    {Φ : Finset (Finset (Cop Bool (FussVtx (Fin 3))))} (hΦ : FANONE.IsFan cs χ m Φ) : Polytopal (rays χ m) Φ := by
  subst h
  have hC := (cluster_iff cs PathRealization.irr3 χ hm hΦ Φ).2 rfl
  obtain ⟨h1, h2, h3⟩ := PathRealization.path_heights W cs χ m hm Φ hC
  obtain ⟨f, f1, f2, -, f3, f4, f5, -, f6⟩ := h1 (√2) h2 h3
  refine ⟨⟨f, f1, conv_of (r := rays χ m) hΦ.1 f1 f2.1, f2⟩, ⟨_, ⟨⟨_, f3, rfl⟩, fun z => ?_⟩, f5⟩, norm_fin (r := rays χ m) hΦ.1 f6⟩
  obtain ⟨t, ht, h⟩ := absorb (r := rays χ m) hΦ.1 f1 z
  exact ⟨t, ht, (f4 _).1 h⟩

theorem transport_poly {χ : Bicolouring cs} {m : ℕ} (hm : 2 ≤ m) (h : ∃ e : B ≃ Fin 3, ∀ i j, M i j = (_root_.CoxeterMatrix.A 3) (e i) (e j)) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) :
    Polytopal (rays χ m) Φ := by
  obtain ⟨e, he⟩ := h
  have hM : M.reindex e = _root_.CoxeterMatrix.A 3 := by
    ext i j
    rw [CoxeterMatrix.reindex_apply, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact poly_pull (same_im (cm_inj e) (E2 e) fun c _ a _ => ray_re cs χ e m a.cp a.vx) (model_poly hM (cs.reindex e) (UCore.reindexCol χ e) hm (isFan_re cs χ e hΦ))


open VIII93U FANRHO

/-- The complete higher-level decision at rank at least three, in terms
of the order alone and with both realizations as finite convex hulls. -/
theorem higher_criterion (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hc : 3 ≤ Fintype.card B) {m : ℕ} (hm : 2 ≤ m)
    {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) :
    (Polytopal (rays χ m) Φ ↔ χ.order ≤ 4) ∧ (NotPolytopal (rays χ m) Φ ↔ 4 < χ.order) := by
  have pos : χ.order ≤ 4 → Polytopal (rays χ m) Φ := by
    intro h4
    have h2 := ord_two cs χ (FUSSARM.om_wt cs) hM
    obtain ⟨v, hv, he⟩ := perron cs χ hM
    have G := FANRAD.mkDg cs hM hc h2 hv he
    have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
    have h4' : (χ.order : ℝ) ≤ 4 := by exact_mod_cast h4
    have hp := Real.pi_pos
    have u := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi / 4 by positivity)
      (div_le_self hp.le (show (1 : ℝ) ≤ χ.order by linarith)) (div_le_div_of_nonneg_left hp.le (by linarith) h4')
    rw [Real.cos_pi_div_four] at u
    have small : ∀ i, ¬ FANRAD.Big M i := fun i hi => by
      unfold FANRAD.Big at hi
      nlinarith [G.D_le i, G.k0, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have nz : (χ.order : ℝ) ≠ 0 := by linarith
    obtain ⟨e,a,ha,F,ord,card⟩ := full_path G h2 (by field_simp) small
    have ca : Fintype.card B = a + 1 := by omega
    have num := path_coordinates G F ha ca
    rw [show a + 1 = 3 by omega] at num
    exact transport_poly cs hm num hΦ
  have neg : 4 < χ.order → NotPolytopal (rays χ m) Φ := by
    intro h4
    have hC := (cluster_iff cs hM χ hm hΦ Φ).2 rfl
    exact (((higher_rigidity B W M cs hM χ).2 m hm).2 Φ hC).2.2 hc h4
  have excl : Polytopal (rays χ m) Φ → NotPolytopal (rays χ m) Φ → False := by
    rintro ⟨⟨f, h, -, g⟩, -⟩ n
    exact n.2.1 ⟨f,h,g⟩
  exact ⟨⟨fun p => le_of_not_gt (fun t => excl p (neg t)), pos⟩,
    ⟨fun n => lt_of_not_ge (fun t => excl (pos t) n), neg⟩⟩

end Main
end Geometry
end UniformBC

/- Lean's types and transitive axiom dependencies for the two results and their corollaries. -/
#check UniformBC.PathRealization.path_heights
#print axioms UniformBC.PathRealization.path_heights
#check UniformBC.PathRealization.path_polytopal
#print axioms UniformBC.PathRealization.path_polytopal
#check UniformBC.Geometry.model_poly
#print axioms UniformBC.Geometry.model_poly
#check UniformBC.Geometry.transport_poly
#print axioms UniformBC.Geometry.transport_poly
#check UniformBC.Geometry.higher_criterion
#print axioms UniformBC.Geometry.higher_criterion
#check UniformBC.FUSSNP.uniform_negative
#print axioms UniformBC.FUSSNP.uniform_negative
#check UniformBC.FANMONE.uniform_test_vector
#print axioms UniformBC.FANMONE.uniform_test_vector
#check UniformBC.FUSSARM.higher_test_vector
#print axioms UniformBC.FUSSARM.higher_test_vector
#check UniformBC.FANRAD.first_radius
#print axioms UniformBC.FANRAD.first_radius
#check UniformBC.FANRAD.uniform_rigidity
#print axioms UniformBC.FANRAD.uniform_rigidity
#check UniformBC.FANRAD.uniform_exclusion
#print axioms UniformBC.FANRAD.uniform_exclusion
#check UniformBC.FUSSNP.higher_radius
#print axioms UniformBC.FUSSNP.higher_radius
#check UniformBC.FUSSNP.higher_rigidity
#print axioms UniformBC.FUSSNP.higher_rigidity
#check UniformBC.FUSSNP.higher_exclusion
#print axioms UniformBC.FUSSNP.higher_exclusion
