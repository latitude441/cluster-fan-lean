/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.R2
public import Library.Base025.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R5

open F26

/-- the closed face of the fan of `Φ_q` in `V_q` with sign vector `σ`: the `y ∈ V_q` with `(γ, y) = 0` where
`σ γ = 0`, `(γ, y) ≥ 0` where `σ γ = 1` and `(γ, y) ≤ 0` where `σ γ = -1`, for every `γ ∈ Φ_q`. -/
def FanFaceOf {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ)
    (σ : (B →₀ ℝ) → SignType) : Set (B →₀ ℝ) :=
  {y | y ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQ cs q,
    (σ γ = 0 → E1.formP M γ y = 0) ∧ (σ γ = 1 → 0 ≤ E1.formP M γ y) ∧ (σ γ = -1 → E1.formP M γ y ≤ 0)}

/-- a face of the fan of `Φ_q` (the fan of the arrangement of the hyperplanes of `Φ_q` in `V_q`): `FanFaceOf σ` for a
sign vector `σ` that some `y ∈ V_q` has exactly (`sign (γ, y) = σ γ` for every `γ ∈ Φ_q`). -/
def IsFanFace {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ)
    (C : Set (B →₀ ℝ)) : Prop :=
  ∃ σ : (B →₀ ℝ) → SignType, (∃ y ∈ R0.VQ cs q, ∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ y) = σ γ) ∧
    C = FanFaceOf cs q σ

/-- the closed face, with sign vector `τ`, of the arrangement in `L` of the hyperplanes `γ^⊥ ∩ L`, `γ ∈ Φ_q` with
`L ⊄ γ^⊥` (`L = Fix(-u)`). -/
def LFaceOf {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W)
    (τ : (B →₀ ℝ) → SignType) : Set (B →₀ ℝ) :=
  {y | y ∈ R0B.Lfix cs u ∧ ∀ γ ∈ R0.PhiQ cs q, ¬ (∀ z ∈ R0B.Lfix cs u, E1.formP M γ z = 0) →
    (τ γ = 0 → E1.formP M γ y = 0) ∧ (τ γ = 1 → 0 ≤ E1.formP M γ y) ∧ (τ γ = -1 → E1.formP M γ y ≤ 0)}

/-- a face of that arrangement in `L`: `LFaceOf τ` for a sign vector `τ` that some `y ∈ L` has exactly on the
hyperplanes that do not contain `L`. -/
def IsLFace {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W)
    (C : Set (B →₀ ℝ)) : Prop :=
  ∃ τ : (B →₀ ℝ) → SignType, (∃ y ∈ R0B.Lfix cs u, ∀ γ ∈ R0.PhiQ cs q, ¬ (∀ z ∈ R0B.Lfix cs u, E1.formP M γ z = 0) →
    SignType.sign (E1.formP M γ y) = τ γ) ∧ C = LFaceOf cs q u τ

/-- a simplicial cone: the combinations with coefficients `≥ 0` of a linearly independent finite set of vectors. -/
def IsSimplicialCone {B : Type} (C : Set (B →₀ ℝ)) : Prop :=
  ∃ s : Finset (B →₀ ℝ), LinearIndependent ℝ (fun x : s => (x : B →₀ ℝ)) ∧
    C = {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ x ∈ s, 0 ≤ t x) ∧ y = ∑ x ∈ s, t x • x}

/--
(a) a face `C` of the fan of `Φ_q` with `-u C = C` lies in `L`;
(b) `L` is the union of the faces `C` of the fan with `C ⊆ L`; these faces are the faces of the arrangement of the hyperplanes
`γ^⊥ ∩ L`, `γ ∈ Φ_q`, `L ⊄ γ^⊥`, in `L`; and they are simplicial cones. -/
def UNIT_R5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
      (∀ C : Set (B →₀ ℝ), IsFanFace cs q C →
        (fun y => -(CoxeterSystem.geometricRepresentation cs u y)) '' C = C → C ⊆ R0B.Lfix cs u) ∧
      R0B.Lfix cs u = ⋃₀ {C | IsFanFace cs q C ∧ C ⊆ R0B.Lfix cs u} ∧
      {C | IsFanFace cs q C ∧ C ⊆ R0B.Lfix cs u} = {C | IsLFace cs q u C} ∧
      (∀ C : Set (B →₀ ℝ), IsFanFace cs q C → C ⊆ R0B.Lfix cs u → IsSimplicialCone C)

end R5

namespace HXR5

open F26

section Basic

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

theorem fP_add (γ x y : B →₀ ℝ) : E1.formP M γ (x + y) = E1.formP M γ x + E1.formP M γ y := by
  unfold E1.formP; rw [map_add]; ring

theorem fP_smul (γ x : B →₀ ℝ) (c : ℝ) : E1.formP M γ (c • x) = c * E1.formP M γ x := by
  unfold E1.formP; rw [map_smul, smul_eq_mul]; ring

theorem fP_neg (γ x : B →₀ ℝ) : E1.formP M γ (-x) = -E1.formP M γ x := by
  unfold E1.formP; rw [map_neg]; ring

theorem fP_sub (γ x y : B →₀ ℝ) : E1.formP M γ (x - y) = E1.formP M γ x - E1.formP M γ y := by
  unfold E1.formP; rw [map_sub]; ring

theorem fP_symm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := HXR2Aux.formP_symm x y

theorem fP_rep (cs : CoxeterSystem M W) (w : W) (a b : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs w a) (CoxeterSystem.geometricRepresentation cs w b) =
      E1.formP M a b := HXR2Aux.form_rep cs w a b

theorem rep_mul (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F26.Glue.geometricRepresentation_mul_apply cs w w' v

theorem rep_inv_rep (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F26.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem rep_rep_inv (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F26.Glue.geometricRepresentation_apply_inv_apply cs w v

theorem fP_rep_right (cs : CoxeterSystem M W) (w : W) (a v : B →₀ ℝ) :
    E1.formP M a (CoxeterSystem.geometricRepresentation cs w v) =
      E1.formP M (CoxeterSystem.geometricRepresentation cs w⁻¹ a) v := by
  rw [← fP_rep cs w⁻¹ a, rep_inv_rep]

theorem fP_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) : 0 < E1.formP M v v := by
  unfold E1.formP
  have h := F26.Glue.geometricForm_pos cs v hv
  have h2 : (0 : ℝ) < F16.CoxeterMatrix.geometricForm M v v := h
  linarith

theorem eq_zero_of_self [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : E1.formP M v v = 0) : v = 0 := by
  by_contra h
  have := fP_pos cs v h
  linarith

theorem roots_finite [Finite W] (cs : CoxeterSystem M W) : (roots cs).Finite :=
  (Set.finite_range (fun p : W × B => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))).subset
    (by rintro β ⟨w, i, rfl⟩; exact ⟨(w, i), rfl⟩)

theorem mem_dom (x : B →₀ ℝ) :
    x ∈ F25.closedChamberOn M Set.univ ↔ ∀ j : B, 0 ≤ E1.formP M (simpleRoot j) x := by
  constructor
  · intro h j
    have h1 := h j (Set.mem_univ j)
    have h2 : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot j) x := h1
    unfold E1.formP
    linarith
  · intro h j _
    have h1 := h j
    unfold E1.formP at h1
    have h2 : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot j) x := by linarith
    exact h2

theorem par_univ (cs : CoxeterSystem M W) (w : W) : w ∈ F25.parabolic cs Set.univ := by
  unfold F25.parabolic
  rw [Set.image_univ, cs.subgroup_closure_range_simple]
  exact Subgroup.mem_top w

theorem rep_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F26.Glue.geometricRepresentation_mem_roots cs w hβ

theorem sign_fP_nonneg {x : ℝ} {s : SignType} (h : SignType.sign x = s) (hx : 0 ≤ x) : s = 0 ∨ s = 1 := by
  rcases hx.lt_or_eq with h1 | h1
  · right; rw [← h, sign_pos h1]
  · left; rw [← h, ← h1, sign_zero]

end Basic

end HXR5

namespace HXR5

open F26

section R5a

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- Lift to `W`: for a fan face realised by `y0` and finitely many points `v` of it, there is `t` and `w ∈ W` with
`w (y0 + t q)` dominant, such that for every root `β` with `(β, q) < 0`, `(β, y0 + t q) < 0`, and with `(β, q) > 0`,
`(β, v + t q) ≥ 0` for both given points. -/
theorem lift_exists [Finite W] (cs : CoxeterSystem M W) (q y0 y z : B →₀ ℝ) :
    ∃ t : ℝ, ∀ β ∈ roots cs, (E1.formP M β q < 0 → E1.formP M β (y0 + t • q) < 0) ∧
      (0 < E1.formP M β q → 0 ≤ E1.formP M β (y + t • q) ∧ 0 ≤ E1.formP M β (z + t • q)) := by
  have hev : ∀ᶠ t in (Filter.atTop : Filter ℝ), ∀ β ∈ roots cs, (E1.formP M β q < 0 → E1.formP M β (y0 + t • q) < 0) ∧
      (0 < E1.formP M β q → 0 ≤ E1.formP M β (y + t • q) ∧ 0 ≤ E1.formP M β (z + t • q)) := by
    rw [Filter.eventually_all_finite (roots_finite cs)]
    intro β _
    by_cases ha : E1.formP M β q = 0
    · exact Filter.Eventually.of_forall (fun t =>
        ⟨fun h => absurd h (by rw [ha]; exact lt_irrefl 0), fun h => absurd h (by rw [ha]; exact lt_irrefl 0)⟩)
    · have hapos : 0 < |E1.formP M β q| := abs_pos.mpr ha
      filter_upwards [Filter.eventually_gt_atTop
        ((|E1.formP M β y0| + |E1.formP M β y| + |E1.formP M β z|) / |E1.formP M β q|)] with t htt
      have key : |E1.formP M β y0| + |E1.formP M β y| + |E1.formP M β z| < t * |E1.formP M β q| := by
        rwa [div_lt_iff₀ hapos] at htt
      rw [fP_add, fP_add, fP_add, fP_smul]
      have a0 := neg_abs_le (E1.formP M β y0)
      have a0' := le_abs_self (E1.formP M β y0)
      have a1 := neg_abs_le (E1.formP M β y)
      have a2 := neg_abs_le (E1.formP M β z)
      have b0 := abs_nonneg (E1.formP M β y0)
      have b1 := abs_nonneg (E1.formP M β y)
      have b2 := abs_nonneg (E1.formP M β z)
      refine ⟨fun hn => ?_, fun hp => ?_⟩
      · rw [abs_of_neg hn] at key
        linarith
      · rw [abs_of_pos hp] at key
        constructor <;> linarith
  exact hev.exists

/-- a closed face of the fan of `Φ_q` meets each `G`-orbit at most once: `y ∈ C`, `g ∈ Stab(q)`, `g y ∈ C` give
`g y = y`. -/
theorem face_fix [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {C : Set (B →₀ ℝ)} (hC : R5.IsFanFace cs q C)
    {g : W} (hg : g ∈ R0B.Stab cs q) {y : B →₀ ℝ} (hy : y ∈ C)
    (hgy : CoxeterSystem.geometricRepresentation cs g y ∈ C) :
    CoxeterSystem.geometricRepresentation cs g y = y := by
  obtain ⟨σ, ⟨y0, hy0V, hy0⟩, rfl⟩ := hC
  have hgq : CoxeterSystem.geometricRepresentation cs g q = q := hg
  obtain ⟨t, ht⟩ := lift_exists cs q y0 y (CoxeterSystem.geometricRepresentation cs g y)
  obtain ⟨w, -, hw⟩ := F25.pfd_exists cs Set.univ (y0 + t • q)
  have hw' : ∀ j : B, 0 ≤ E1.formP M (simpleRoot j)
      (CoxeterSystem.geometricRepresentation cs w (y0 + t • q)) := (mem_dom _).1 hw
  -- dominance of the two lifted points
  have hdom : ∀ v, v ∈ R5.FanFaceOf cs q σ →
      (∀ β ∈ roots cs, 0 < E1.formP M β q → 0 ≤ E1.formP M β (v + t • q)) → ∀ j : B,
      0 ≤ E1.formP M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs w (v + t • q)) := by
    intro v hvC hvt j
    have h0 := hw' j
    rw [fP_rep_right] at h0 ⊢
    have hβ : CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot j) ∈ roots cs :=
      rep_mem_roots cs w⁻¹ (F26.Glue.simpleRoot_mem_roots cs j)
    rcases lt_trichotomy (E1.formP M (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot j)) q) 0
      with hn | h0q | hp
    · exact absurd ((ht _ hβ).1 hn) (not_lt.mpr h0)
    · have hPhi : CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot j) ∈ R0.PhiQ cs q := ⟨hβ, h0q⟩
      have hs := hy0 _ hPhi
      rw [fP_add, fP_smul, h0q, mul_zero, add_zero] at h0
      rw [fP_add, fP_smul, h0q, mul_zero, add_zero]
      have hvβ := hvC.2 _ hPhi
      rcases sign_fP_nonneg hs h0 with h1 | h1
      · exact le_of_eq (hvβ.1 h1).symm
      · exact hvβ.2.1 h1
    · exact hvt _ hβ hp
  have hY := hdom y hy (fun β hβ hp => ((ht β hβ).2 hp).1)
  have hZ := hdom _ hgy (fun β hβ hp => ((ht β hβ).2 hp).2)
  have e1 : CoxeterSystem.geometricRepresentation cs g (y + t • q) =
      CoxeterSystem.geometricRepresentation cs g y + t • q := by
    rw [map_add, map_smul, hgq]
  have hconj : CoxeterSystem.geometricRepresentation cs (w * g * w⁻¹)
      (CoxeterSystem.geometricRepresentation cs w (y + t • q)) =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g y + t • q) := by
    rw [rep_mul, rep_mul, rep_inv_rep, e1]
  have hZ' : CoxeterSystem.geometricRepresentation cs (w * g * w⁻¹)
      (CoxeterSystem.geometricRepresentation cs w (y + t • q)) ∈ F25.closedChamberOn M Set.univ := by
    rw [hconj]; exact (mem_dom _).2 hZ
  have hU := F25.pfd_unique cs ((mem_dom _).2 hY) (par_univ cs (w * g * w⁻¹)) hZ'
  have hU' : CoxeterSystem.geometricRepresentation cs (w * g * w⁻¹)
      (CoxeterSystem.geometricRepresentation cs w (y + t • q)) =
      CoxeterSystem.geometricRepresentation cs w (y + t • q) := hU
  rw [hconj] at hU'
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) hU'
  rw [rep_inv_rep, rep_inv_rep] at this
  exact add_right_cancel this

end R5a

end HXR5

namespace HXR5

open F26

section R5bcd

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- `Stab(q)` is closed under inverses. -/
theorem stab_inv (cs : CoxeterSystem M W) (q : B →₀ ℝ) {g : W} (hg : g ∈ R0B.Stab cs q) : g⁻¹ ∈ R0B.Stab cs q := by
  have hgq : CoxeterSystem.geometricRepresentation cs g q = q := hg
  show CoxeterSystem.geometricRepresentation cs g⁻¹ q = q
  conv_lhs => rw [← hgq]
  exact rep_inv_rep cs g q

/-- `g ∈ Stab(q)` maps `Φ_q` into `Φ_q`. -/
theorem stab_PhiQ (cs : CoxeterSystem M W) (q : B →₀ ℝ) {g : W} (hg : g ∈ R0B.Stab cs q) {γ : B →₀ ℝ}
    (hγ : γ ∈ R0.PhiQ cs q) : CoxeterSystem.geometricRepresentation cs g γ ∈ R0.PhiQ cs q := by
  have hgq : CoxeterSystem.geometricRepresentation cs g q = q := hg
  refine ⟨rep_mem_roots cs g hγ.1, ?_⟩
  have h := fP_rep cs g γ q
  rw [hgq] at h
  rw [h]; exact hγ.2

/-- `g ∈ Stab(q)` maps `V_q` into `V_q`. -/
theorem stab_VQ (cs : CoxeterSystem M W) (q : B →₀ ℝ) {g : W} (hg : g ∈ R0B.Stab cs q) {v : B →₀ ℝ}
    (hv : v ∈ R0.VQ cs q) : CoxeterSystem.geometricRepresentation cs g v ∈ R0.VQ cs q := by
  have hle : (R0.VQ cs q).map (CoxeterSystem.geometricRepresentation cs g) ≤ R0.VQ cs q := by
    unfold R0.VQ
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨γ, hγ, rfl⟩; exact stab_PhiQ cs q hg hγ)
  exact hle (Submodule.mem_map_of_mem hv)

/-- A vector orthogonal to `Φ_q` is orthogonal to `V_q`. -/
theorem vq_orth (q : B →₀ ℝ) (cs : CoxeterSystem M W) {a x : B →₀ ℝ} (hx : x ∈ R0.VQ cs q)
    (h : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ a = 0) : E1.formP M x a = 0 := by
  have hle : R0.VQ cs q ≤ LinearMap.ker (LinearMap.flip (HXR2Aux.Bf M) a) := by
    unfold R0.VQ
    refine Submodule.span_le.2 (fun γ hγ => ?_)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, HXR2Aux.Bf_apply]
    exact h γ hγ
  have h2 := LinearMap.mem_ker.1 (hle hx)
  simpa only [LinearMap.flip_apply, HXR2Aux.Bf_apply] using h2

/-- A vector of `V_q` orthogonal to `Φ_q` is zero. -/
theorem vq_zero [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {a : B →₀ ℝ} (ha : a ∈ R0.VQ cs q)
    (h : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ a = 0) : a = 0 :=
  eq_zero_of_self cs a (vq_orth q cs ha h)

/-- Orthogonal projection onto a subspace. -/
theorem proj_exists [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (y : B →₀ ℝ) :
    ∃ p ∈ U, ∀ x ∈ U, E1.formP M x p = E1.formP M x y := by
  obtain ⟨p, hpU, hp⟩ := HXR2Aux.exists_rep (HXR2Aux.Bf M)
    (fun x y => by rw [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply, fP_symm])
    (fun v hv => by rw [HXR2Aux.Bf_apply]; exact fP_pos cs v hv) U y
  refine ⟨p, hpU, fun x hx => ?_⟩
  have := hp x hx
  rwa [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply] at this

/-- for elliptic `u`, `L = Fix(-u) ⊆ V_q`. -/
theorem Lfix_sub_VQ [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {u : W} (hu : R0B.IsElliptic cs q u)
    {y : B →₀ ℝ} (hy : y ∈ R0B.Lfix cs u) : y ∈ R0.VQ cs q := by
  have hyL : CoxeterSystem.geometricRepresentation cs u y = -y := hy
  obtain ⟨p, hpU, hp⟩ := proj_exists cs (R0.VQ cs q) y
  have hr : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ (y - p) = 0 := by
    intro γ hγ
    rw [fP_sub, hp γ (Submodule.subset_span hγ), sub_self]
  have hur : CoxeterSystem.geometricRepresentation cs u (y - p) = y - p := (hu.2 (y - p)).2 hr
  have h1 : E1.formP M (y - p) y = 0 := by
    have h := fP_rep cs u (y - p) y
    rw [hur, hyL, fP_neg] at h
    linarith
  have h2 : E1.formP M (y - p) p = 0 := by
    rw [fP_symm]; exact vq_orth q cs hpU hr
  have h3 : E1.formP M (y - p) (y - p) = 0 := by rw [fP_sub, h1, h2, sub_zero]
  have h4 := eq_zero_of_self cs _ h3
  have : y = p := sub_eq_zero.1 h4
  rw [this]; exact hpU

theorem fanFace_sub_VQ (cs : CoxeterSystem M W) (q : B →₀ ℝ) {C : Set (B →₀ ℝ)} (hC : R5.IsFanFace cs q C)
    {x : B →₀ ℝ} (hx : x ∈ C) : x ∈ R0.VQ cs q := by
  obtain ⟨σ, _, rfl⟩ := hC
  exact hx.1

/-- a fan face `C` with `-u C = C` lies in `L`. -/
theorem partA [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {u : W} (hu : R0B.IsElliptic cs q u)
    {C : Set (B →₀ ℝ)} (hC : R5.IsFanFace cs q C)
    (himg : (fun y => -(CoxeterSystem.geometricRepresentation cs u y)) '' C = C) : C ⊆ R0B.Lfix cs u := by
  intro y hy
  have huq : CoxeterSystem.geometricRepresentation cs u q = q := hu.1
  have h1 : -(CoxeterSystem.geometricRepresentation cs u y) ∈ C := by rw [← himg]; exact ⟨y, hy, rfl⟩
  have h2 : -(CoxeterSystem.geometricRepresentation cs u (-(CoxeterSystem.geometricRepresentation cs u y))) ∈ C := by
    rw [← himg]; exact ⟨_, h1, rfl⟩
  have e2 : -(CoxeterSystem.geometricRepresentation cs u (-(CoxeterSystem.geometricRepresentation cs u y))) =
      CoxeterSystem.geometricRepresentation cs (u * u) y := by
    rw [map_neg, neg_neg, rep_mul]
  rw [e2] at h2
  have hu2 : u * u ∈ R0B.Stab cs q := by
    show CoxeterSystem.geometricRepresentation cs (u * u) q = q
    rw [rep_mul, huq, huq]
  have hfix := face_fix cs q hC hu2 hy h2
  have ha : CoxeterSystem.geometricRepresentation cs u (y + CoxeterSystem.geometricRepresentation cs u y) =
      y + CoxeterSystem.geometricRepresentation cs u y := by
    rw [map_add, ← rep_mul, hfix, add_comm]
  have hyV := fanFace_sub_VQ cs q hC hy
  have h1V := fanFace_sub_VQ cs q hC h1
  have haV : y + CoxeterSystem.geometricRepresentation cs u y ∈ R0.VQ cs q := by
    have := (R0.VQ cs q).sub_mem hyV h1V
    rwa [sub_neg_eq_add] at this
  have h0 := vq_zero cs q haV ((hu.2 _).1 ha)
  show CoxeterSystem.geometricRepresentation cs u y = -y
  exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h0)

/-- The sign vector of `y`. -/
noncomputable def signVec (M : CoxeterMatrix B) (y : B →₀ ℝ) : (B →₀ ℝ) → SignType := fun γ => SignType.sign (E1.formP M γ y)

theorem self_mem (cs : CoxeterSystem M W) (q : B →₀ ℝ) {σ : (B →₀ ℝ) → SignType} {y : B →₀ ℝ}
    (hyV : y ∈ R0.VQ cs q) (hy : ∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ y) = σ γ) :
    y ∈ R5.FanFaceOf cs q σ := by
  refine ⟨hyV, fun γ hγ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [← hy γ hγ] at h; exact sign_eq_zero_iff.1 h
  · rw [← hy γ hγ] at h; exact le_of_lt (sign_eq_one_iff.1 h)
  · rw [← hy γ hγ] at h; exact le_of_lt (sign_eq_neg_one_iff.1 h)

/-- `-v` maps the face of `y` into itself when `v ∈ Stab(q)` and `v y = -y`. -/
theorem negmap_mem (cs : CoxeterSystem M W) (q : B →₀ ℝ) {v : W} (hv : v ∈ R0B.Stab cs q) {y : B →₀ ℝ}
    (hyv : CoxeterSystem.geometricRepresentation cs v y = -y) {z : B →₀ ℝ} (hz : z ∈ R5.FanFaceOf cs q (signVec M y)) :
    -(CoxeterSystem.geometricRepresentation cs v z) ∈ R5.FanFaceOf cs q (signVec M y) := by
  refine ⟨(R0.VQ cs q).neg_mem (stab_VQ cs q hv hz.1), fun γ hγ => ?_⟩
  have hδ := stab_PhiQ cs q (stab_inv cs q hv) hγ
  have hσ : signVec M y (CoxeterSystem.geometricRepresentation cs v⁻¹ γ) = -signVec M y γ := by
    unfold signVec
    rw [← fP_rep_right, hyv, fP_neg, Left.sign_neg]
  have hzδ := hz.2 _ hδ
  rw [hσ] at hzδ
  rw [fP_neg, fP_rep_right]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, neg_zero] at hzδ; rw [hzδ.1 rfl, neg_zero]
  · rw [h] at hzδ; have := hzδ.2.2 rfl; linarith
  · rw [h, neg_neg] at hzδ; have := hzδ.2.1 rfl; linarith

theorem ownFace_isFanFace [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {u : W} (hu : R0B.IsElliptic cs q u)
    {y : B →₀ ℝ} (hy : y ∈ R0B.Lfix cs u) : R5.IsFanFace cs q (R5.FanFaceOf cs q (signVec M y)) :=
  ⟨signVec M y, ⟨y, Lfix_sub_VQ cs q hu hy, fun _ _ => rfl⟩, rfl⟩

/-- the fan face of a point `y ∈ L` lies in `L`. -/
theorem ownFace_sub [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {u : W} (hu : R0B.IsElliptic cs q u)
    {y : B →₀ ℝ} (hy : y ∈ R0B.Lfix cs u) : R5.FanFaceOf cs q (signVec M y) ⊆ R0B.Lfix cs u := by
  have hyL : CoxeterSystem.geometricRepresentation cs u y = -y := hy
  have hyL' : CoxeterSystem.geometricRepresentation cs u⁻¹ y = -y := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs u⁻¹) hyL
    rw [rep_inv_rep, map_neg] at h
    exact neg_eq_iff_eq_neg.1 h.symm
  refine partA cs q hu (ownFace_isFanFace cs q hu hy) ?_
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact negmap_mem cs q hu.1 hyL hx
  · intro hz
    refine ⟨-(CoxeterSystem.geometricRepresentation cs u⁻¹ z), negmap_mem cs q (stab_inv cs q hu.1) hyL' hz, ?_⟩
    show -(CoxeterSystem.geometricRepresentation cs u (-(CoxeterSystem.geometricRepresentation cs u⁻¹ z))) = z
    rw [map_neg, neg_neg, rep_rep_inv]

theorem mem_ownFace [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {u : W} (hu : R0B.IsElliptic cs q u)
    {y : B →₀ ℝ} (hy : y ∈ R0B.Lfix cs u) : y ∈ R5.FanFaceOf cs q (signVec M y) :=
  self_mem cs q (Lfix_sub_VQ cs q hu hy) (fun _ _ => rfl)

end R5bcd

end HXR5

namespace HXR5

open F26

section R5e1

variable {B : Type}

/-- the cone of a finite family with a dual family of linear forms is simplicial. -/
theorem simp_of_dual {ι : Type} [DecidableEq ι] (K : Finset ι) (g : ι → (B →₀ ℝ)) (φ : ι → (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ i ∈ K, ∀ j ∈ K, φ i (g j) = if i = j then 1 else 0) :
    R5.IsSimplicialCone {x | ∃ c : ι → ℝ, (∀ j ∈ K, 0 ≤ c j) ∧ x = ∑ j ∈ K, c j • g j} := by
  classical
  have hinj : Set.InjOn g K := by
    intro i hi j hj hij
    by_contra hne
    have h2 := hφ i hi j hj
    rw [if_neg hne, ← hij, hφ i hi i hi, if_pos rfl] at h2
    exact one_ne_zero h2
  have hch : ∀ j ∈ K, ∀ h : ∃ j' ∈ K, g j' = g j, h.choose = j :=
    fun j hj h => hinj h.choose_spec.1 hj h.choose_spec.2
  refine ⟨K.image g, ?_, ?_⟩
  · rw [linearIndependent_iff']
    intro s a hs x hx
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 x.2
    have h1 := congrArg (φ j) hs
    rw [map_sum, map_zero] at h1
    rw [Finset.sum_eq_single x] at h1
    · rw [map_smul, smul_eq_mul, ← hjx, hφ j hj j hj, if_pos rfl, mul_one] at h1
      exact h1
    · intro b _ hb
      obtain ⟨k, hk, hkb⟩ := Finset.mem_image.1 b.2
      rw [map_smul, smul_eq_mul, ← hkb, hφ j hj k hk, if_neg, mul_zero]
      intro hjk
      apply hb
      apply Subtype.ext
      rw [← hkb, ← hjx, hjk]
    · intro hxs
      exact absurd hx hxs
  · ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun v => if h : ∃ j ∈ K, g j = v then c h.choose else 0, ?_, ?_⟩
      · intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
        have h : ∃ j' ∈ K, g j' = g j := ⟨j, hj, rfl⟩
        show 0 ≤ (if h : ∃ j' ∈ K, g j' = g j then c h.choose else 0)
        rw [dif_pos h, hch j hj h]
        exact hc j hj
      · rw [Finset.sum_image (by intro i hi j hj hij; exact hinj hi hj hij)]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have h : ∃ j' ∈ K, g j' = g j := ⟨j, hj, rfl⟩
        show c j • g j = (if h : ∃ j' ∈ K, g j' = g j then c h.choose else 0) • g j
        rw [dif_pos h, hch j hj h]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun j => t (g j), fun j hj => ht _ (Finset.mem_image_of_mem g hj), ?_⟩
      rw [Finset.sum_image (by intro i hi j hj hij; exact hinj hi hj hij)]

end R5e1

end HXR5

namespace HXR5

open F26

section R5e2

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

theorem fP_sum_univ (v x : B →₀ ℝ) :
    E1.formP M v x = ∑ k, v k * E1.formP M (simpleRoot k) x := by
  have h := F26.Glue.form_eq_sum (M := M) v x
  have h' : F16.CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x := h
  have hs : ∑ k ∈ v.support, 2 * (v k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x) =
      ∑ k, 2 * (v k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x) :=
    Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
      have : v k = 0 := by simpa using hk
      rw [this, zero_mul, mul_zero])
  unfold E1.formP
  rw [h', Finset.mul_sum, hs]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem fP_sum_right {ι : Type} (γ : B →₀ ℝ) (K : Finset ι) (c : ι → ℝ) (g : ι → (B →₀ ℝ)) :
    E1.formP M γ (∑ j ∈ K, c j • g j) = ∑ j ∈ K, c j * E1.formP M γ (g j) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, smul_eq_mul]; ring)

theorem fP_rep_inv_right (cs : CoxeterSystem M W) (w : W) (a v : B →₀ ℝ) :
    E1.formP M a (CoxeterSystem.geometricRepresentation cs w⁻¹ v) =
      E1.formP M (CoxeterSystem.geometricRepresentation cs w a) v := by
  rw [← fP_rep cs w a, rep_rep_inv]

/-- Riesz vector of a linear form on a subspace, for a symmetric positive definite form (generic). -/
theorem rep_gen {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ v, v ≠ 0 → 0 < Bf v v)
    (U : Submodule ℝ V) (f : V →ₗ[ℝ] ℝ) : ∃ ρ ∈ U, ∀ u ∈ U, Bf u ρ = f u := by
  let Br : LinearMap.BilinForm ℝ U := Bf.restrict U
  have hBr : ∀ x n : U, Br x n = Bf (x : V) (n : V) := fun x n => rfl
  have key : ∀ x : U, (∀ n : U, Br x n = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have hx0 : (x : V) ≠ 0 := fun h => hne (Subtype.ext (by simpa using h))
    have h1 := hpos (x : V) hx0
    have h2 := hx x
    rw [hBr] at h2
    linarith
  have hnd : Br.Nondegenerate :=
    ⟨key, fun n hn => key n (fun m => by rw [hBr, hsymm, ← hBr]; exact hn m)⟩
  let f' : Module.Dual ℝ U := f.comp U.subtype
  refine ⟨((Br.toDual hnd).symm f' : U), ((Br.toDual hnd).symm f').2, fun u hu => ?_⟩
  have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := Br) (hB := hnd) f' ⟨u, hu⟩
  rw [hsymm]
  exact h

/-- Riesz vector of a linear form on a subspace (positive definite form, finite `W`). -/
theorem rep_functional [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (f : (B →₀ ℝ) →ₗ[ℝ] ℝ) : ∃ p ∈ U, ∀ u ∈ U, E1.formP M u p = f u := by
  obtain ⟨p, hp, hpf⟩ := rep_gen (HXR2Aux.Bf M)
    (fun x y => by rw [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply, fP_symm])
    (fun v hv => by rw [HXR2Aux.Bf_apply]; exact fP_pos cs v hv) U f
  refine ⟨p, hp, fun u hu => ?_⟩
  have := hpf u hu
  rwa [HXR2Aux.Bf_apply] at this

/-- A root orthogonal to a dominant vector `x` has zero coordinates off the walls of `x`. -/
theorem supp_zero (cs : CoxeterSystem M W) {x β : B →₀ ℝ} (hdom : ∀ k, 0 ≤ E1.formP M (simpleRoot k) x)
    (hβ : β ∈ roots cs) (h0 : E1.formP M β x = 0) (k : B) (hk : E1.formP M (simpleRoot k) x ≠ 0) : β k = 0 := by
  rw [fP_sum_univ] at h0
  rcases (F26.Glue.root_nonneg_or_nonpos cs β hβ).1 with hn | hn
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hn i) (hdom i))).1 h0 k (Finset.mem_univ k)
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hk
  · have h1 := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => by nlinarith [hn i, hdom i])).1 h0 k (Finset.mem_univ k)
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hk

theorem cond_of (σ : SignType) (s r : ℝ) (hs : SignType.sign s = σ) (h0 : s = 0 → r = 0)
    (h : (0 ≤ s ∧ 0 ≤ r) ∨ (s ≤ 0 ∧ r ≤ 0)) : (σ = 0 → r = 0) ∧ (σ = 1 → 0 ≤ r) ∧ (σ = -1 → r ≤ 0) := by
  subst hs
  refine ⟨fun h1 => h0 (sign_eq_zero_iff.1 h1), fun h1 => ?_, fun h1 => ?_⟩
  · have := sign_eq_one_iff.1 h1
    rcases h with ⟨_, h⟩ | ⟨h', _⟩
    · exact h
    · linarith
  · have := sign_eq_neg_one_iff.1 h1
    rcases h with ⟨h', _⟩ | ⟨_, h⟩
    · linarith
    · exact h

theorem sum_facts (β a : B → ℝ) (K : Finset B) (c : B → ℝ) (hc : ∀ j ∈ K, 0 ≤ c j)
    (hterm : ∀ k, 0 ≤ β k * a k) (hβ : ∀ k, 0 ≤ β k) (haK : ∀ j ∈ K, 0 < a j) :
    0 ≤ ∑ k, β k * a k ∧ 0 ≤ ∑ j ∈ K, c j * β j ∧ (∑ k, β k * a k = 0 → ∑ j ∈ K, c j * β j = 0) := by
  refine ⟨Finset.sum_nonneg (fun k _ => hterm k), Finset.sum_nonneg (fun j hj => mul_nonneg (hc j hj) (hβ j)), ?_⟩
  intro hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm k)).1 hs
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have h1 := hz j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h1 with h | h
  · rw [h, mul_zero]
  · exact absurd h (ne_of_gt (haK j hj))

/-- every closed face of the fan of `Φ_q` is a simplicial cone. -/
theorem fanFace_simplicial [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {C : Set (B →₀ ℝ)}
    (hC : R5.IsFanFace cs q C) : R5.IsSimplicialCone C := by
  classical
  obtain ⟨σ, ⟨y0, hy0V, hy0⟩, rfl⟩ := hC
  obtain ⟨t, ht⟩ := lift_exists cs q y0 y0 y0
  obtain ⟨w, -, hw⟩ := F25.pfd_exists cs Set.univ (y0 + t • q)
  have hw' : ∀ j : B, 0 ≤ E1.formP M (simpleRoot j)
      (CoxeterSystem.geometricRepresentation cs w (y0 + t • q)) := (mem_dom _).1 hw
  have hab : ∀ k : B, E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w (y0 + t • q)) =
      E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w y0) +
        t * E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w q) := by
    intro k; rw [map_add, map_smul, fP_add, fP_smul]
  have hbdom : ∀ k : B, 0 ≤ E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w q) := by
    intro k
    by_contra hneg0
    have hneg := not_le.1 hneg0
    have hβ := rep_mem_roots cs w⁻¹ (F26.Glue.simpleRoot_mem_roots cs k)
    rw [fP_rep_right] at hneg
    have h1 := (ht _ hβ).1 hneg
    have h0 := hw' k
    rw [fP_rep_right] at h0
    linarith
  obtain ⟨I0, hI0⟩ : ∃ I0 : Set B, ∀ i, i ∈ I0 ↔
      E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w q) = 0 :=
    ⟨{i | E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w q) = 0}, fun i => Iff.rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset B, ∀ i, i ∈ K ↔ (i ∈ I0 ∧
      0 < E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w y0)) :=
    ⟨Finset.univ.filter (fun i => i ∈ I0 ∧
      0 < E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w y0)), fun i => by simp⟩
  have hanonneg : ∀ i ∈ I0, 0 ≤ E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w y0) := by
    intro i hi
    have h := hw' i
    rw [hab i, (hI0 i).1 hi, mul_zero, add_zero] at h
    exact h
  have hαU : ∀ i ∈ I0, simpleRoot i ∈ Finsupp.supported ℝ ℝ I0 := by
    intro i hi
    rw [Finsupp.mem_supported']
    intro k hk
    have hne : k ≠ i := fun e => hk (e ▸ hi)
    exact F26.Glue.simpleRoot_apply_of_ne hne
  have hdual : ∀ j : B, ∃ p ∈ Finsupp.supported ℝ ℝ I0, ∀ u ∈ Finsupp.supported ℝ ℝ I0, E1.formP M u p = u j := by
    intro j
    obtain ⟨p, hp, hpf⟩ := rep_functional cs (Finsupp.supported ℝ ℝ I0) (Finsupp.lapply j)
    exact ⟨p, hp, fun u hu => by rw [hpf u hu, Finsupp.lapply_apply]⟩
  choose f hfU hf using hdual
  have hPhiU : ∀ γ ∈ R0.PhiQ cs q, CoxeterSystem.geometricRepresentation cs w γ ∈ Finsupp.supported ℝ ℝ I0 := by
    intro γ hγ
    rw [Finsupp.mem_supported']
    intro k hk
    have hβ := rep_mem_roots cs w hγ.1
    have h0 : E1.formP M (CoxeterSystem.geometricRepresentation cs w γ)
        (CoxeterSystem.geometricRepresentation cs w q) = 0 := by rw [fP_rep]; exact hγ.2
    exact supp_zero cs hbdom hβ h0 k (fun e => hk ((hI0 k).2 e))
  have hVU : ∀ v ∈ R0.VQ cs q, CoxeterSystem.geometricRepresentation cs w v ∈ Finsupp.supported ℝ ℝ I0 := by
    have hle : (R0.VQ cs q).map (CoxeterSystem.geometricRepresentation cs w) ≤ Finsupp.supported ℝ ℝ I0 := by
      unfold R0.VQ
      rw [Submodule.map_span]
      exact Submodule.span_le.2 (by rintro _ ⟨γ, hγ, rfl⟩; exact hPhiU γ hγ)
    exact fun v hv => hle (Submodule.mem_map_of_mem hv)
  have hUV : ∀ u ∈ Finsupp.supported ℝ ℝ I0, CoxeterSystem.geometricRepresentation cs w⁻¹ u ∈ R0.VQ cs q := by
    have hle : Finsupp.supported ℝ ℝ I0 ≤ (R0.VQ cs q).comap (CoxeterSystem.geometricRepresentation cs w⁻¹) := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      show CoxeterSystem.geometricRepresentation cs w⁻¹ (Finsupp.single i 1) ∈ R0.VQ cs q
      apply Submodule.subset_span
      refine ⟨rep_mem_roots cs w⁻¹ (F26.Glue.simpleRoot_mem_roots cs i), ?_⟩
      rw [← fP_rep_right]
      exact (hI0 i).1 hi
    exact fun u hu => hle hu
  have hγi : ∀ i ∈ I0, CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i) ∈ R0.PhiQ cs q := by
    intro i hi
    refine ⟨rep_mem_roots cs w⁻¹ (F26.Glue.simpleRoot_mem_roots cs i), ?_⟩
    rw [← fP_rep_right]
    exact (hI0 i).1 hi
  have hE1 : ∀ γ ∈ R0.PhiQ cs q, ∀ j, E1.formP M γ (CoxeterSystem.geometricRepresentation cs w⁻¹ (f j)) =
      (CoxeterSystem.geometricRepresentation cs w γ) j := by
    intro γ hγ j
    rw [fP_rep_inv_right, hf j _ (hPhiU γ hγ)]
  have hE2 : ∀ γ : B →₀ ℝ, E1.formP M γ y0 = ∑ k, (CoxeterSystem.geometricRepresentation cs w γ) k *
      E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w y0) := by
    intro γ
    rw [← fP_rep cs w γ y0, fP_sum_univ]
  have hβ0 : ∀ γ ∈ R0.PhiQ cs q, ∀ k, k ∉ I0 → (CoxeterSystem.geometricRepresentation cs w γ) k = 0 := by
    intro γ hγ k hk
    have h := hPhiU γ hγ
    rw [Finsupp.mem_supported'] at h
    exact h k hk
  have haK : ∀ j ∈ K, 0 < E1.formP M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs w y0) :=
    fun j hj => ((hK j).1 hj).2
  have hset : R5.FanFaceOf cs q σ = {x | ∃ c : B → ℝ, (∀ j ∈ K, 0 ≤ c j) ∧
      x = ∑ j ∈ K, c j • CoxeterSystem.geometricRepresentation cs w⁻¹ (f j)} := by
    ext x
    constructor
    · rintro ⟨hxV, hx⟩
      obtain ⟨c, hc'⟩ : ∃ c : B → ℝ, ∀ j, c j =
          E1.formP M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs w x) := ⟨_, fun j => rfl⟩
      refine ⟨c, ?_, ?_⟩
      · intro j hj
        have hjI := ((hK j).1 hj).1
        have hs := hy0 _ (hγi j hjI)
        rw [← fP_rep_right] at hs
        have h1 : σ (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot j)) = 1 := by
          rw [← hs]; exact sign_pos (haK j hj)
        have h2 := (hx _ (hγi j hjI)).2.1 h1
        rw [← fP_rep_right] at h2
        rw [hc' j]
        exact h2
      · have hvU := hVU x hxV
        have hzero : ∀ i ∈ I0, i ∉ K →
            E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w x) = 0 := by
          intro i hi hiK
          have ha0 : E1.formP M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w y0) = 0 := by
            rcases (hanonneg i hi).lt_or_eq with h | h
            · exact absurd ((hK i).2 ⟨hi, h⟩) hiK
            · exact h.symm
          have hs := hy0 _ (hγi i hi)
          rw [← fP_rep_right, ha0, sign_zero] at hs
          have h2 := (hx _ (hγi i hi)).1 hs.symm
          rw [← fP_rep_right] at h2
          exact h2
        have hdU : CoxeterSystem.geometricRepresentation cs w x - ∑ j ∈ K, c j • f j ∈
            Finsupp.supported ℝ ℝ I0 :=
          Submodule.sub_mem _ hvU (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hfU j)))
        have hdα : ∀ i ∈ I0, E1.formP M (simpleRoot i)
            (CoxeterSystem.geometricRepresentation cs w x - ∑ j ∈ K, c j • f j) = 0 := by
          intro i hi
          rw [fP_sub, fP_sum_right]
          have hfi : ∀ j, E1.formP M (simpleRoot i) (f j) = (simpleRoot i : B →₀ ℝ) j :=
            fun j => hf j _ (hαU i hi)
          simp only [hfi]
          by_cases hiK : i ∈ K
          · rw [Finset.sum_eq_single i (fun j _ hji => by rw [F26.Glue.simpleRoot_apply_of_ne hji, mul_zero])
              (fun h => absurd hiK h), F26.Glue.simpleRoot_apply_self, mul_one, hc' i, sub_self]
          · rw [Finset.sum_eq_zero (fun j hj => by
              have hji : j ≠ i := fun e => hiK (e ▸ hj)
              rw [F26.Glue.simpleRoot_apply_of_ne hji, mul_zero]), sub_zero]
            exact hzero i hi hiK
        have hd0 : CoxeterSystem.geometricRepresentation cs w x - ∑ j ∈ K, c j • f j = 0 := by
          apply eq_zero_of_self cs
          rw [fP_sum_univ]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hk : k ∈ I0
          · rw [hdα k hk, mul_zero]
          · have h := hdU
            rw [Finsupp.mem_supported'] at h
            rw [h k hk, zero_mul]
        have hv : CoxeterSystem.geometricRepresentation cs w x = ∑ j ∈ K, c j • f j := sub_eq_zero.1 hd0
        have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) hv
        rw [rep_inv_rep, map_sum] at this
        refine this.trans (Finset.sum_congr rfl (fun j _ => ?_))
        exact map_smul _ _ _
    · rintro ⟨c, hc, rfl⟩
      refine ⟨Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hUV _ (hfU j))), fun γ hγ => ?_⟩
      rw [fP_sum_right]
      simp only [hE1 γ hγ]
      have hs := hy0 γ hγ
      rw [hE2 γ] at hs
      have hβ := rep_mem_roots cs w hγ.1
      have hterm_sign : ∀ k, (CoxeterSystem.geometricRepresentation cs w γ) k = 0 ∨ k ∈ I0 := by
        intro k
        by_cases hk : k ∈ I0
        · exact Or.inr hk
        · exact Or.inl (hβ0 γ hγ k hk)
      rcases (F26.Glue.root_nonneg_or_nonpos cs _ hβ).1 with hn | hn
      · obtain ⟨h1, h2, h3⟩ := sum_facts (fun k => (CoxeterSystem.geometricRepresentation cs w γ) k)
          (fun k => E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w y0)) K c hc
          (fun k => by
            rcases hterm_sign k with h | h
            · simp only [h, zero_mul, le_refl]
            · exact mul_nonneg (hn k) (hanonneg k h))
          (fun k => hn k) haK
        exact cond_of _ _ _ hs h3 (Or.inl ⟨h1, h2⟩)
      · obtain ⟨h1, h2, h3⟩ := sum_facts (fun k => -(CoxeterSystem.geometricRepresentation cs w γ) k)
          (fun k => E1.formP M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w y0)) K c hc
          (fun k => by
            rcases hterm_sign k with h | h
            · simp only [h, neg_zero, zero_mul, le_refl]
            · exact mul_nonneg (by linarith [hn k]) (hanonneg k h))
          (fun k => by linarith [hn k]) haK
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_nonneg, neg_eq_zero] at h1 h2 h3
        exact cond_of _ _ _ hs h3 (Or.inr ⟨h1, h2⟩)
  rw [hset]
  refine simp_of_dual K (fun j => CoxeterSystem.geometricRepresentation cs w⁻¹ (f j))
    (fun i => HXR2Aux.Bf M (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i))) ?_
  intro i hi j _
  rw [HXR2Aux.Bf_apply, fP_rep, hf j _ (hαU i ((hK i).1 hi).1)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact F26.Glue.simpleRoot_apply_self i
  · rw [if_neg hij]
    exact F26.Glue.simpleRoot_apply_of_ne (Ne.symm hij)

end R5e2

end HXR5

namespace HXR5

open F26

section R5W

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- A fan face inside `L` equals the `L`-face with the same sign vector. -/
theorem lface_eq [Finite W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) {u : W} (hu : R0B.IsElliptic cs q u)
    {σ : (B →₀ ℝ) → SignType} (hsub : R5.FanFaceOf cs q σ ⊆ R0B.Lfix cs u) :
    R5.FanFaceOf cs q σ = R5.LFaceOf cs q u σ := by
  ext x
  constructor
  · intro hx
    exact ⟨hsub hx, fun γ hγ _ => hx.2 γ hγ⟩
  · rintro ⟨hxL, hx⟩
    refine ⟨Lfix_sub_VQ cs q hu hxL, fun γ hγ => ?_⟩
    by_cases hn : ∀ z ∈ R0B.Lfix cs u, E1.formP M γ z = 0
    · have h0 := hn x hxL
      rw [h0]
      exact ⟨fun _ => rfl, fun _ => le_refl 0, fun _ => le_refl 0⟩
    · exact hx γ hγ hn

theorem assembly : R5.UNIT_R5 := by
  intro B W _ M _ _ cs _ _ χ e q _ u hu
  refine ⟨fun C hC himg => partA cs q hu hC himg, ?_, ?_, fun C hC _ => fanFace_simplicial cs q hC⟩
  · ext y
    constructor
    · intro hy
      exact ⟨_, ⟨ownFace_isFanFace cs q hu hy, ownFace_sub cs q hu hy⟩, mem_ownFace cs q hu hy⟩
    · rintro ⟨C, ⟨_, hsub⟩, hyC⟩
      exact hsub hyC
  · ext C
    constructor
    · rintro ⟨hFan, hsub⟩
      obtain ⟨σ, ⟨y0, hy0V, hy0⟩, rfl⟩ := hFan
      have hy0F := self_mem cs q hy0V hy0
      exact ⟨σ, ⟨y0, hsub hy0F, fun γ hγ _ => hy0 γ hγ⟩, lface_eq cs q hu hsub⟩
    · rintro ⟨τ, ⟨y0, hy0L, hy0⟩, rfl⟩
      have heq : R5.LFaceOf cs q u τ = R5.LFaceOf cs q u (signVec M y0) := by
        ext x
        constructor
        · rintro ⟨hxL, hx⟩
          refine ⟨hxL, fun γ hγ hn => ?_⟩
          have h := hx γ hγ hn
          rw [← hy0 γ hγ hn] at h
          exact h
        · rintro ⟨hxL, hx⟩
          refine ⟨hxL, fun γ hγ hn => ?_⟩
          rw [← hy0 γ hγ hn]
          exact hx γ hγ hn
      rw [heq, ← lface_eq cs q hu (ownFace_sub cs q hu hy0L)]
      exact ⟨ownFace_isFanFace cs q hu hy0L, ownFace_sub cs q hu hy0L⟩

end R5W

end HXR5

theorem R5.unitProof_R5 : R5.UNIT_R5 := HXR5.assembly
