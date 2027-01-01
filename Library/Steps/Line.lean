/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clfoldopp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

open Topology Filter
namespace LINEZ
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `V_ℂ^reg` in coordinates: no positive root `u` has `(u, z) = 0`. -/
def RegC (cs : CoxeterSystem M W) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0}

/-- `z` lies on the mirror of the positive root `u` and on no other mirror. -/
def OnMirror (cs : CoxeterSystem M W) (u : Lbl cs) (z : B → ℂ) : Prop :=
  pr M u.1 z = 0 ∧ ∀ u' : Lbl cs, IsNonneg u'.1 → pr M u'.1 z = 0 → u' = u

/-- `f` is bounded near `z₀` on `V_ℂ^reg`. -/
def Bdd (cs : CoxeterSystem M W) {E : Type} [NormedAddCommGroup E] (f : (B → ℂ) → E) (z₀ : B → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝 z₀, z ∈ RegC cs → ‖f z‖ ≤ C

/-- `End(V_ℂ)`. -/
abbrev EndV (B : Type) [Fintype B] : Type := (B → ℂ) →L[ℂ] (B → ℂ)

/-- `π_u`, the orthogonal projection `x ↦ (u, x) u` on the line of the root `u` (roots have length 1). -/
noncomputable def pi1 (M : CoxeterMatrix B) (u : B →₀ ℝ) : EndV B := (pr M u).smulRight (cv u)

/-- The form `d log (u, ·) ⊗ P` at `z`: `ξ ↦ ((u, ξ) / (u, z)) P`. -/
noncomputable def dl (M : CoxeterMatrix B) (u : B →₀ ℝ) (z : B → ℂ) (P : EndV B) : (B → ℂ) →L[ℂ] EndV B :=
  (pr M u z)⁻¹ • (pr M u).smulRight P

/-- The connection form of the periods, `Om = ∑_u d log (u, ·) ⊗ π_u`, the sum over the positive roots. -/
noncomputable def Om (cs : CoxeterSystem M W) (z : B → ℂ) : (B → ℂ) →L[ℂ] EndV B :=
  ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then dl M u.1 z (pi1 M u.1) else 0

/-- `Th` has at `z₀` at most a simple pole along the mirror of `u`, and its residue at the points of the mirror near `z₀` has the property `P`: near `z₀`,
`Th = d log (u, ·) ⊗ R + (bounded)` with `R` holomorphic near `z₀`, and `P (R z)` for all `z` near `z₀` with `(u, z) = 0`. -/
def PoleRes (cs : CoxeterSystem M W) (Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B) (u : Lbl cs) (z₀ : B → ℂ) (P : EndV B → Prop) : Prop :=
  ∃ R : (B → ℂ) → EndV B, AnalyticAt ℂ R z₀ ∧ Bdd cs (fun z => Th z - dl M u.1 z (R z)) z₀ ∧ ∀ᶠ z in 𝓝 z₀, pr M u.1 z = 0 → P (R z)

/-- The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns). -/
noncomputable def gC (cs : CoxeterSystem M W) (g : W) : EndV B :=
  ∑ i, (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).smulRight (cv (F16.CoxeterSystem.geometricRepresentation cs g (simpleRoot i)))

/-- `Th` is invariant under the scaling `z ↦ c z`, as a one-form. -/
def ScaleInv (cs : CoxeterSystem M W) (Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B) : Prop :=
  ∀ c : ℂ, c ≠ 0 → ∀ z ∈ RegC cs, ∀ ξ, Th (c • z) (c • ξ) = Th z ξ

/-- `Th` is `W`-invariant: `Th_{gz}(g ξ) = g Th_z(ξ) g⁻¹`. -/
def WInv (cs : CoxeterSystem M W) (Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B) : Prop :=
  ∀ g : W, ∀ z ∈ RegC cs, ∀ ξ x, Th (gC cs g z) (gC cs g ξ) (gC cs g x) = gC cs g (Th z ξ x)

/-- `P` is a projection onto the line of `u`. -/
def ProjOn (u : B →₀ ℝ) (P : EndV B) : Prop := P ∘L P = P ∧ LinearMap.range P.toLinearMap = Submodule.span ℂ {cv u}

end Defs

/-- `W` is a finite Coxeter group, not necessarily irreducible, `V_ℂ` its complexified reflection representation in the coordinates of the simple roots. a holomorphic map on `V_ℂ^reg` that is homogeneous of a negative integer degree and is bounded near ONE point of each mirror that lies on no other mirror, is 0. a holomorphic one-form on `V_ℂ^reg` with values in `End(V_ℂ)` that is invariant under scaling and has, at one such point of each mirror, a simple pole with the residue `π_u`, is `Om`. if the form is also `W`-invariant, then it is enough that the residues are projections (of any kernel) onto the line of the root, and that this holds at one such point of ONE mirror of each `W`-orbit
of mirrors.
(4) `Om` itself has all properties in (2) and (3), at each point that lies on exactly one mirror, and each mirror has such points. -/
def UNIT_LINE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    ((∀ e : VC cs, vc cs e ∈ RegC cs ↔ e ∈ Reg cs) ∧ (∀ (g : W) (e : VC cs), gC cs g (vc cs e) = vc cs (g • e))) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : (B → ℂ) → E) (m : ℤ), DifferentiableOn ℂ f (RegC cs) → m < 0 →
      (∀ c : ℂ, c ≠ 0 → ∀ z ∈ RegC cs, f (c • z) = c ^ m • f z) →
      (∀ u : Lbl cs, IsNonneg u.1 → ∃ z₀, OnMirror cs u z₀ ∧ Bdd cs f z₀) → ∀ z ∈ RegC cs, f z = 0) ∧
    (∀ Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B, DifferentiableOn ℂ Th (RegC cs) → ScaleInv cs Th →
      (∀ u : Lbl cs, IsNonneg u.1 → ∃ z₀, OnMirror cs u z₀ ∧ PoleRes cs Th u z₀ (· = pi1 M u.1)) → ∀ z ∈ RegC cs, Th z = Om cs z) ∧
    (∀ Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B, DifferentiableOn ℂ Th (RegC cs) → ScaleInv cs Th → WInv cs Th →
      (∀ u : Lbl cs, IsNonneg u.1 → ∃ (g : W) (u' : Lbl cs) (z₀ : B → ℂ), IsNonneg u'.1 ∧
        (F16.CoxeterSystem.geometricRepresentation cs g u'.1 = u.1 ∨ F16.CoxeterSystem.geometricRepresentation cs g u'.1 = -u.1) ∧
        OnMirror cs u' z₀ ∧ PoleRes cs Th u' z₀ (ProjOn u'.1)) → ∀ z ∈ RegC cs, Th z = Om cs z) ∧
    (DifferentiableOn ℂ (Om cs) (RegC cs) ∧ ScaleInv cs (Om cs) ∧ WInv cs (Om cs) ∧
      ∀ u : Lbl cs, IsNonneg u.1 → ProjOn u.1 (pi1 M u.1) ∧ (∃ z₀, OnMirror cs u z₀) ∧ ∀ z₀, OnMirror cs u z₀ → PoleRes cs (Om cs) u z₀ (· = pi1 M u.1))

end LINEZ

namespace LINEZ
section General
open Filter Topology Metric Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `f` is bounded near `z` on the set `U`: some constant bounds `‖f x‖` for all `x ∈ U` near `z`. -/
def BddNear (f : V → E) (U : Set V) (z : V) : Prop := ∃ C : ℝ, ∀ᶠ x in 𝓝 z, x ∈ U → ‖f x‖ ≤ C

/-! ### one variable -/

/-- bounded near the puncture -/
def PB (g : ℂ → E) (a : ℂ) : Prop := ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] a, ‖g t‖ ≤ C

omit [NormedSpace ℂ E] in
theorem PB.lo {g : ℂ → E} {a : ℂ} (h : PB g a) : (fun z => g z - g a) =o[𝓝[≠] a] fun z => (z - a)⁻¹ := by
  obtain ⟨C, hC⟩ := h
  refine IsBoundedUnder.isLittleO_sub_self_inv ⟨C + ‖g a‖, eventually_map.2 (hC.mono fun z hz => ?_)⟩
  exact norm_sub_le_of_le hz le_rfl

theorem removable [CompleteSpace E] {g : ℂ → E} {s : Set ℂ} {a : ℂ} (hs : s ∈ 𝓝 a) (hd : DifferentiableOn ℂ g (s \ {a})) (h : PB g a) :
    ∃ G : ℂ → E, DifferentiableOn ℂ G s ∧ ∀ t, t ≠ a → G t = g t :=
  ⟨_, Complex.differentiableOn_update_limUnder_of_isLittleO hs hd h.lo, fun _ ht => Function.update_of_ne ht _ _⟩

theorem removable_finite [CompleteSpace E] (T : Finset ℂ) : ∀ g : ℂ → E, DifferentiableOn ℂ g (↑T)ᶜ → (∀ a ∈ T, PB g a) →
    ∃ G : ℂ → E, Differentiable ℂ G ∧ ∀ t ∉ T, G t = g t := by
  classical
  induction T using Finset.induction_on with
  | empty => intro g hd _; exact ⟨g, by simpa [differentiableOn_univ] using hd, fun t _ => rfl⟩
  | insert a T ha ih =>
    intro g hd hb
    have hs : ((↑T : Set ℂ)ᶜ) ∈ 𝓝 a := T.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using ha)
    obtain ⟨g1, h1, h2⟩ := removable hs (hd.mono fun t ht => by simpa [not_or, and_comm] using ht) (hb a (Finset.mem_insert_self a T))
    obtain ⟨G, h3, h4⟩ := ih g1 h1 fun b hbT => by
      obtain ⟨C, hC⟩ := hb b (Finset.mem_insert_of_mem hbT)
      have hab : b ≠ a := fun h => ha (h ▸ hbT)
      refine ⟨C, (hC.and (eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hab))).mono fun t ht => ?_⟩
      rw [h2 t ht.2]; exact ht.1
    refine ⟨G, h3, fun t ht => ?_⟩
    rw [Finset.mem_insert, not_or] at ht
    rw [h4 t ht.2, h2 t ht.1]

theorem cauchy_punct [CompleteSpace E] {g : ℂ → E} {r ρ : ℝ} (hρ : ρ < r) (hr : 0 < r) (hd : DifferentiableOn ℂ g (ball 0 r \ {0})) (h : PB g 0)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) (h0 : t ≠ 0) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z - t)⁻¹ • g z) = g t := by
  obtain ⟨G, h1, h2⟩ := removable (ball_mem_nhds (0 : ℂ) hr) hd h
  have hρ0 : 0 < ρ := dist_nonneg.trans_lt ht
  have h3 : DiffContOnCl ℂ G (ball 0 ρ) := (h1.mono (by rw [closure_ball _ hρ0.ne']; exact closedBall_subset_ball hρ)).diffContOnCl
  have h4 := h3.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ht
  rw [← h2 t h0, ← h4]
  congr 1
  refine circleIntegral.integral_congr hρ0.le fun z hz => ?_
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; exact hρ0.ne hz
  simp only [h2 z hz0]

/-- the Cauchy integral of a holomorphic family is holomorphic in the parameter -/
theorem cauchy_param [CompleteSpace E] {F : ℂ × ℂ → E} {s₀ : ℂ} {r ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < r)
    (hF : DifferentiableOn ℂ F (ball s₀ r ×ˢ (ball 0 r \ {0}))) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) :
    DifferentiableOn ℂ (fun s => ∮ z in C(0, ρ), (z - t)⁻¹ • F (s, z)) (ball s₀ r) := by
  intro s₁ hs₁
  have hsub : ∀ z ∈ sphere (0 : ℂ) ρ, z ∈ ball (0 : ℂ) r \ {0} := fun z hz => ⟨by
    rw [mem_ball, mem_sphere.1 hz]; exact hρ, fun h => by rw [mem_singleton_iff.1 h] at hz; simp at hz; exact hρ0.ne hz⟩
  have hzt : ∀ z ∈ sphere (0 : ℂ) ρ, z - t ≠ 0 := fun z hz h => by
    rw [sub_eq_zero.1 h] at hz; exact (mem_ball.1 ht).ne (mem_sphere.1 hz)
  obtain ⟨d, hd, hdr⟩ : ∃ d > 0, closedBall s₁ (2 * d) ⊆ ball s₀ r := by
    obtain ⟨e, he, h⟩ := Metric.isOpen_ball.mem_nhds hs₁ |> Metric.nhds_basis_closedBall.mem_iff.1
    exact ⟨e / 2, by positivity, by rwa [mul_div_cancel₀ _ (two_ne_zero)]⟩
  let K : ℂ → ℂ → E := fun s z => (z - t)⁻¹ • F (s, z)
  have hopen : IsOpen (ball s₀ r ×ˢ (ball (0 : ℂ) r \ {0})) := isOpen_ball.prod (isOpen_ball.sdiff isClosed_singleton)
  have hKd : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ s ∈ ball s₀ r, DifferentiableAt ℂ (fun s => K s z) s := fun z hz s hs => by
    have h1 : DifferentiableAt ℂ F (s, z) := hF.differentiableAt (hopen.mem_nhds ⟨hs, hsub z hz⟩)
    exact (DifferentiableAt.comp s h1 (differentiableAt_id.prodMk (differentiableAt_const z))).const_smul _
  have hKc : ∀ s ∈ ball s₀ r, Continuous fun θ : ℝ => K s (circleMap 0 ρ θ) := fun s hs => by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    have hz := circleMap_mem_sphere (0 : ℂ) hρ0.le θ
    have hc : ContinuousAt (circleMap 0 ρ) θ := (continuous_circleMap 0 ρ).continuousAt
    refine ContinuousAt.smul ((hc.sub continuousAt_const).inv₀ (hzt _ hz)) ?_
    exact ContinuousAt.comp (f := fun θ : ℝ => (s, circleMap 0 ρ θ)) (hF.differentiableAt (hopen.mem_nhds ⟨hs, hsub _ hz⟩)).continuousAt (continuousAt_const.prodMk hc)
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ∈ closedBall s₁ (2 * d), ∀ z ∈ sphere (0 : ℂ) ρ, ‖K s z‖ ≤ M := by
    have hcomp : IsCompact (closedBall s₁ (2 * d) ×ˢ sphere (0 : ℂ) ρ) := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hcont : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (closedBall s₁ (2 * d) ×ˢ sphere (0 : ℂ) ρ) := by
      refine ContinuousOn.smul ((continuousOn_snd.sub continuousOn_const).inv₀ fun p hp => hzt _ hp.2) ?_
      exact hF.continuousOn.mono fun p hp => ⟨hdr hp.1, hsub _ hp.2⟩
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
    exact ⟨M, fun s hs z hz => hM (s, z) ⟨hs, hz⟩⟩
  have hball : ∀ s ∈ ball s₁ d, closedBall s d ⊆ closedBall s₁ (2 * d) := fun s hs =>
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hs])
  have hs1 : ∀ s ∈ ball s₁ d, s ∈ ball s₀ r := fun s hs => hdr (hball s hs (mem_closedBall_self hd.le))
  have key := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (F := K) (F' := fun s z => deriv (fun s => K s z) s) (x₀ := s₁) (c := 0) (R := ρ)
    (s := ball s₁ d) (bound := fun _ => M / d) (ball_mem_nhds _ hd)
    (Filter.mem_of_superset (ball_mem_nhds s₁ hd) fun s hs => (hKc s (hs1 s hs)).aestronglyMeasurable)
    ((hKc s₁ hs₁).intervalIntegrable _ _) ?_ ?_ (circleIntegrable_const _ _ _) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · have hlim : ∀ θ : ℝ, Tendsto (fun n : ℕ => ((d / (n + 2) : ℝ) : ℂ)⁻¹ • (K (s₁ + ((d / (n + 2) : ℝ) : ℂ)) (circleMap 0 ρ θ) - K s₁ (circleMap 0 ρ θ))) atTop
        (𝓝 (deriv (fun s => K s (circleMap 0 ρ θ)) s₁)) := fun θ => by
      have h1 := (hKd _ (circleMap_mem_sphere (0 : ℂ) hρ0.le θ) s₁ hs₁).hasDerivAt.tendsto_slope_zero
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · have h2 : Tendsto (fun n : ℕ => d / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have h4 := (Complex.continuous_ofReal.tendsto 0).comp h2
        rw [Complex.ofReal_zero] at h4
        exact h4
      · have : (d / ((n : ℝ) + 2)) ≠ 0 := by positivity
        exact Complex.ofReal_ne_zero.2 this
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (Eventually.of_forall hlim)
    refine Continuous.aestronglyMeasurable (Continuous.const_smul ((hKc _ ?_).sub (hKc s₁ hs₁)) _)
    refine hs1 _ ?_
    have h3 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_lt_self hd (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  · intro z hz s hs
    rw [abs_of_pos hρ0] at hz
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd ?_ fun w hw => hM w (hball s hs (sphere_subset_closedBall hw)) z hz
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    rw [closure_ball _ hd.ne'] at hw
    exact (hKd z hz w (hdr (hball s hs hw))).differentiableWithinAt
  · intro z hz s hs
    rw [abs_of_pos hρ0] at hz
    exact (hKd z hz s (hs1 s hs)).hasDerivAt

/-- the bound at the puncture spreads over a disc of parameters -/
theorem spread_ball [CompleteSpace E] {F : ℂ × ℂ → E} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball s₀ r ×ˢ (ball 0 r \ {0}))) {s₁ : ℂ} (hs₁ : s₁ ∈ ball s₀ r)
    (h1 : ∀ᶠ s in 𝓝 s₁, PB (fun t => F (s, t)) 0) {s : ℂ} (hs : s ∈ ball s₀ r) : PB (fun t => F (s, t)) 0 := by
  set ρ := r / 2 with hρd
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < r := half_lt_self hr
  have hopen : IsOpen (ball s₀ r ×ˢ (ball (0 : ℂ) r \ {0})) := isOpen_ball.prod (isOpen_ball.sdiff isClosed_singleton)
  let G : ℂ → ℂ → E := fun s t => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z - t)⁻¹ • F (s, z)
  have hslice : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun t => F (s, t)) (ball 0 r \ {0}) := fun s hs =>
    hF.comp (f := fun t => (s, t)) ((differentiable_const s).prodMk differentiable_id).differentiableOn fun t ht => ⟨hs, ht⟩
  have heq : ∀ t ∈ ball (0 : ℂ) ρ, t ≠ 0 → EqOn (fun s => G s t) (fun s => F (s, t)) (ball s₀ r) := by
    intro t ht h0
    have ht' : t ∈ ball (0 : ℂ) r \ {0} := ⟨ball_subset_ball hρ.le ht, h0⟩
    have ha : AnalyticOnNhd ℂ (fun s => G s t) (ball s₀ r) := ((cauchy_param hρ0 hρ hF ht).const_smul _).analyticOnNhd isOpen_ball
    have hb : AnalyticOnNhd ℂ (fun s => F (s, t)) (ball s₀ r) :=
      (hF.comp (f := fun s => (s, t)) (differentiable_id.prodMk (differentiable_const t)).differentiableOn fun s hs => ⟨hs, ht'⟩).analyticOnNhd isOpen_ball
    refine ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball s₀ r).isPreconnected hs₁ ?_
    filter_upwards [h1, isOpen_ball.mem_nhds hs₁] with s h2 h3
    exact cauchy_punct hρ hr (hslice s h3) h2 ht h0
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ sphere (0 : ℂ) ρ, ‖F (s, z)‖ ≤ M := by
    refine (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn ((hslice s hs).continuousOn.mono fun z hz => ⟨?_, ?_⟩)
    · rw [mem_ball, mem_sphere.1 hz]; exact hρ
    · intro h; rw [mem_singleton_iff.1 h] at hz; simp at hz; exact hρ0.ne hz
  refine ⟨‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * (2 * Real.pi * ρ * ((ρ / 2)⁻¹ * M)), ?_⟩
  have h5 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) (ρ / 2) ∧ t ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds _ (by positivity))).and self_mem_nhdsWithin
  refine h5.mono fun t ht => ?_
  have h6 : F (s, t) = G s t := (heq t (ball_subset_ball (by linarith) ht.1) ht.2 hs).symm
  show ‖F (s, t)‖ ≤ _
  rw [h6]
  show ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z - t)⁻¹ • F (s, z)‖ ≤ _
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left (circleIntegral.norm_integral_le_of_norm_le_const hρ0.le fun z hz => ?_) (norm_nonneg _)
  rw [norm_smul, norm_inv]
  have h7 : ρ / 2 ≤ ‖z - t‖ := by
    have h8 : ‖z‖ = ρ := by simpa using hz
    have h9 : ‖t‖ < ρ / 2 := by simpa using ht.1
    have := norm_sub_norm_le z t
    linarith
  have hM0 := (norm_nonneg _).trans (hM z hz)
  exact mul_le_mul (inv_anti₀ (by positivity) h7) (hM z hz) (norm_nonneg _) (by positivity)

/-- the bound at the puncture spreads over a connected open set of parameters -/
theorem spread [CompleteSpace E] {F : ℂ × ℂ → E} {D : Set ℂ} (hD : IsPreconnected D)
    (hF : ∀ s₀ ∈ D, ∃ r > 0, DifferentiableOn ℂ F (ball s₀ r ×ˢ (ball 0 r \ {0}))) {s₁ : ℂ} (hs₁ : s₁ ∈ D)
    (h1 : ∀ᶠ s in 𝓝 s₁, PB (fun t => F (s, t)) 0) {s : ℂ} (hs : s ∈ D) : PB (fun t => F (s, t)) 0 := by
  have h2 : D ⊆ {s | ∀ᶠ s' in 𝓝 s, PB (fun t => F (s', t)) 0} := by
    refine hD.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨s₁, hs₁, h1⟩ ?_
    rintro s₀ ⟨hc, hs₀⟩
    obtain ⟨r, hr, hr2⟩ := hF s₀ hs₀
    obtain ⟨s₂, h3, h4⟩ := mem_closure_iff_nhds.1 hc _ (ball_mem_nhds s₀ hr)
    filter_upwards [ball_mem_nhds s₀ hr] with s' hs'
    exact spread_ball hr hr2 h3 h4 hs'
  exact (h2 hs).self_of_nhds

/-! ### the arrangement -/

variable {ι : Type*} [Finite ι]

/-- the complement of the hyperplanes `ker (ℓ i)` -/
def Cpl (ℓ : ι → V →L[ℂ] ℂ) : Set V := {x | ∀ i, ℓ i x ≠ 0}

/-- `z` lies on the hyperplane `ker (ℓ i)` and on no other hyperplane of the family -/
def OnlyOn (ℓ : ι → V →L[ℂ] ℂ) (i : ι) (z : V) : Prop := ℓ i z = 0 ∧ ∀ j, ℓ j z = 0 → (ℓ j).ker = (ℓ i).ker

theorem isOpen_Cpl (ℓ : ι → V →L[ℂ] ℂ) : IsOpen (Cpl ℓ) := by
  have : Cpl ℓ = ⋂ i, {x | ℓ i x ≠ 0} := by ext; simp [Cpl]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (ℓ i).continuous continuous_const

/-- finitely many nonzero functionals have a common point where none is 0 -/
theorem avoid {κ : Type*} [Finite κ] (φ : κ → V →L[ℂ] ℂ) (h : ∀ k, φ k ≠ 0) : ∃ v, ∀ k, φ k v ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (k := ℂ) (E := V) (p := fun k => (φ k).ker)
    (Set.eq_univ_of_forall fun v => by obtain ⟨k, hk⟩ := hc v; exact Set.mem_iUnion.2 ⟨k, hk⟩)
  exact h k (ContinuousLinearMap.ext fun v => by
    have : v ∈ (φ k).ker := by rw [hk]; trivial
    exact this)

/-- a finite set of parameters does not cut the plane -/
theorem conn_cof {T : Set ℂ} (hT : T.Finite) : IsPreconnected Tᶜ :=
  (hT.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

/-- the bound at one generic point of a hyperplane gives, at each generic point `p` of it, the bound along each transversal line -/
theorem bound_line [CompleteSpace E] {ℓ : ι → V →L[ℂ] ℂ} {f : V → E} (hf : DifferentiableOn ℂ f (Cpl ℓ)) {i : ι} {z p v : V}
    (hz : OnlyOn ℓ i z) (hb : BddNear f (Cpl ℓ) z) (hp : OnlyOn ℓ i p) (hv : ∀ j, ℓ j v ≠ 0) : PB (fun t : ℂ => f (p + t • v)) 0 := by
  let γ : ℂ × ℂ → V := fun q => p + q.1 • (z - p) + q.2 • v
  have hγ : Differentiable ℂ γ := by fun_prop
  have hval : ∀ j q, ℓ j (γ q) = ℓ j p + q.1 * (ℓ j z - ℓ j p) + q.2 * ℓ j v := fun j q => by simp [γ]
  have hker : ∀ j, (ℓ j).ker = (ℓ i).ker → ℓ j z = 0 ∧ ℓ j p = 0 := fun j hj => by
    have h1 : z ∈ (ℓ j).ker := by rw [hj]; exact hz.1
    have h2 : p ∈ (ℓ j).ker := by rw [hj]; exact hp.1
    exact ⟨h1, h2⟩
  let T : Set ℂ := {s | ∃ j, (ℓ j).ker ≠ (ℓ i).ker ∧ ℓ j p + s * (ℓ j z - ℓ j p) = 0}
  have hT : T.Finite := by
    have : T ⊆ ⋃ j, {s | (ℓ j).ker ≠ (ℓ i).ker ∧ ℓ j p + s * (ℓ j z - ℓ j p) = 0} := fun s ⟨j, h⟩ => Set.mem_iUnion.2 ⟨j, h⟩
    refine (Set.finite_iUnion fun j => Set.Subsingleton.finite ?_).subset this
    rintro s ⟨hj, h1⟩ s' ⟨_, h2⟩
    have hpj : ℓ j p ≠ 0 := fun h => hj (hp.2 j h)
    have h3 : ℓ j z - ℓ j p ≠ 0 := fun h => hpj (by simpa [h] using h1)
    exact mul_right_cancel₀ h3 (by linear_combination h1 - h2)
  have hopT : IsOpen Tᶜ := hT.isClosed.isOpen_compl
  have hgood : ∀ s₀ ∈ Tᶜ, ∃ r > 0, ∀ q ∈ ball s₀ r ×ˢ (ball (0 : ℂ) r \ {0}), γ q ∈ Cpl ℓ := by
    intro s₀ hs₀
    have h1 : ∀ j, ∀ᶠ q in 𝓝 (s₀, (0 : ℂ)), (ℓ j).ker ≠ (ℓ i).ker → ℓ j (γ q) ≠ 0 := fun j => by
      by_cases hj : (ℓ j).ker = (ℓ i).ker
      · exact Eventually.of_forall fun q h => absurd hj h
      · have h2 : ℓ j (γ (s₀, 0)) ≠ 0 := fun h => hs₀ ⟨j, hj, by rw [hval] at h; simpa using h⟩
        exact (((ℓ j).continuous.comp hγ.continuous).continuousAt.eventually_ne h2).mono fun q h _ => h
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h1)
    refine ⟨r, hr, fun q hq j => ?_⟩
    by_cases hj : (ℓ j).ker = (ℓ i).ker
    · rw [hval, (hker j hj).1, (hker j hj).2]
      simpa using ⟨fun h => hq.2.2 h, hv j⟩
    · exact h2 q (by rw [← ball_prod_same]; exact ⟨hq.1, hq.2.1⟩) j hj
  have hnotT : ∀ (x : V) (s : ℂ), OnlyOn ℓ i x → γ (s, 0) = x → s ∈ Tᶜ := by
    rintro x s hx hs ⟨j, hj, h⟩
    refine hj (hx.2 j ?_)
    rw [← hs, hval]; simpa using h
  have h1 : γ (1, 0) = z := by simp [γ]
  have h0 : γ (0, 0) = p := by simp [γ]
  have hF : ∀ s₀ ∈ Tᶜ, ∃ r > 0, DifferentiableOn ℂ (f ∘ γ) (ball s₀ r ×ˢ (ball 0 r \ {0})) := fun s₀ hs₀ => by
    obtain ⟨r, hr, h⟩ := hgood s₀ hs₀
    exact ⟨r, hr, hf.comp hγ.differentiableOn h⟩
  have hnear : ∀ᶠ s in 𝓝 (1 : ℂ), PB (fun t => (f ∘ γ) (s, t)) 0 := by
    obtain ⟨C, hC⟩ := hb
    rw [← h1] at hC
    have h2 := hγ.continuous.continuousAt.eventually hC
    obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    obtain ⟨r, hr, h4⟩ := hgood 1 (hnotT z 1 hz h1)
    filter_upwards [ball_mem_nhds (1 : ℂ) (lt_min he hr)] with s hs
    refine ⟨C, ?_⟩
    have h5 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) (min e r) ∧ t ≠ 0 :=
      (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds _ (lt_min he hr))).and self_mem_nhdsWithin
    refine h5.mono fun t ht => h3 (s, t) ?_ (h4 (s, t) ⟨ball_subset_ball (min_le_right _ _) hs, ball_subset_ball (min_le_right _ _) ht.1, ht.2⟩)
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hs, ball_subset_ball (min_le_left _ _) ht.1⟩
  have := spread (conn_cof hT) hF (hnotT z 1 hz h1) hnear (hnotT p 0 hp h0)
  simpa [γ, Function.comp_def] using this

theorem line [CompleteSpace E] {ℓ : ι → V →L[ℂ] ℂ} {f : V → E} (hf : DifferentiableOn ℂ f (Cpl ℓ)) {m : ℤ} (hm : m < 0)
    (hom : ∀ c : ℂ, c ≠ 0 → ∀ x ∈ Cpl ℓ, f (c • x) = c ^ m • f x)
    (hb : ∀ i, ∃ z, OnlyOn ℓ i z ∧ BddNear f (Cpl ℓ) z) : ∀ x ∈ Cpl ℓ, f x = 0 := by
  classical
  intro x hx
  -- the direction
  obtain ⟨v, hv⟩ := avoid (κ := ι ⊕ {q : ι × ι // (ℓ q.1).ker ≠ (ℓ q.2).ker})
    (Sum.elim ℓ fun q => ℓ q.1.1 x • ℓ q.1.2 - ℓ q.1.2 x • ℓ q.1.1) (by
      rintro (i | ⟨⟨i, j⟩, hij⟩) h
      · exact hx i (by have := DFunLike.congr_fun h x; simpa using this)
      · refine hij (Submodule.ext fun y => ?_)
        have h1 : ℓ i x * ℓ j y - ℓ j x * ℓ i y = 0 := by have := DFunLike.congr_fun h y; simpa using this
        show ℓ i y = 0 ↔ ℓ j y = 0
        constructor
        · intro h2; rw [h2, mul_zero, sub_zero] at h1; exact (mul_eq_zero.1 h1).resolve_left (hx i)
        · intro h2; rw [h2, mul_zero, zero_sub, neg_eq_zero] at h1; exact (mul_eq_zero.1 h1).resolve_left (hx j))
  have hv1 : ∀ i, ℓ i v ≠ 0 := fun i => hv (Sum.inl i)
  have hv2 : ∀ i j, (ℓ i).ker ≠ (ℓ j).ker → ℓ i x * ℓ j v - ℓ j x * ℓ i v ≠ 0 := fun i j h => by simpa using hv (Sum.inr ⟨(i, j), h⟩)
  have hop := isOpen_Cpl ℓ
  have := Fintype.ofFinite ι
  let T : Finset ℂ := Finset.univ.image fun i => -(ℓ i x) / ℓ i v
  have hT : ∀ t : ℂ, t ∉ T → x + t • v ∈ Cpl ℓ := fun t ht i h => ht (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by
    rw [map_add, map_smul, smul_eq_mul] at h
    rw [div_eq_iff (hv1 i)]; linear_combination -h⟩)
  let g : ℂ → E := fun t => f (x + t • v)
  obtain ⟨G, hG, hGg⟩ := removable_finite T g (hf.comp (by fun_prop) fun t ht => hT t (by simpa using ht)) (by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨z, hz, hbz⟩ := hb i
    set a := -(ℓ i x) / ℓ i v with ha'
    have h1 : ∀ j, ℓ j (x + a • v) = ℓ j x + a * ℓ j v := fun j => by simp
    have h2 : a * ℓ i v = -(ℓ i x) := div_mul_cancel₀ _ (hv1 i)
    have hp : OnlyOn ℓ i (x + a • v) := ⟨by rw [h1, h2]; ring, fun j hj => by
      by_contra hne
      refine hv2 j i hne ?_
      rw [h1] at hj
      have h3 : ℓ i v * (ℓ j x * ℓ i v - ℓ i x * ℓ j v) = 0 := by linear_combination (ℓ i v * ℓ i v) * hj - (ℓ i v * ℓ j v) * h2
      exact (mul_eq_zero.1 h3).resolve_left (hv1 i)⟩
    obtain ⟨C, hC⟩ := bound_line hf hz hbz hp hv1
    refine ⟨C, ?_⟩
    have h4 : Tendsto (fun t : ℂ => t - a) (𝓝[≠] a) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => sub_ne_zero.2 ht⟩
      exact ((continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)).mono_left nhdsWithin_le_nhds
    refine (h4.eventually hC).mono fun t ht => ?_
    have h5 : x + a • v + (t - a) • v = x + t • v := by rw [sub_smul]; abel
    have ht : ‖f (x + a • v + (t - a) • v)‖ ≤ C := ht
    rw [h5] at ht
    exact ht)
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    have hvU : v ∈ Cpl ℓ := hv1
    have h1 : Tendsto (fun t : ℂ => t⁻¹ • x + v) (cocompact ℂ) (𝓝 v) := by
      have h2 : Tendsto (fun t : ℂ => t⁻¹ • x) (cocompact ℂ) (𝓝 ((0 : ℂ) • x)) := hinv.smul_const x
      simpa using h2.add_const v
    have h3 : Tendsto (fun t : ℂ => f (t⁻¹ • x + v)) (cocompact ℂ) (𝓝 (f v)) :=
      (hf.continuousOn.continuousAt (hop.mem_nhds hvU)).tendsto.comp h1
    have h4 : Tendsto (fun t : ℂ => t ^ m) (cocompact ℂ) (𝓝 0) := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -((n : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
      have h5 : Tendsto (fun t : ℂ => (t⁻¹) ^ (n + 1)) (cocompact ℂ) (𝓝 0) := by
        have := hinv.pow (n + 1)
        simpa using this
      refine h5.congr fun t => ?_
      rw [hn, zpow_neg, inv_pow]; norm_cast
    have h6 := h4.smul h3
    rw [zero_smul] at h6
    refine h6.congr' ?_
    have h7 : ∀ᶠ t in cocompact ℂ, t ∉ T := by
      have := T.finite_toSet.isCompact.compl_mem_cocompact
      exact this
    have h8 : ∀ᶠ t in cocompact ℂ, t ≠ (0 : ℂ) := by
      have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
      exact this
    have h9 : ∀ᶠ t in cocompact ℂ, t⁻¹ • x + v ∈ Cpl ℓ := h1.eventually (hop.mem_nhds hvU)
    filter_upwards [h7, h8, h9] with t ht h0 ht9
    rw [hGg t ht, ← hom t h0 _ ht9]
    show f _ = f _
    rw [smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have h0 : (0 : ℂ) ∉ T := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    rw [div_eq_iff (hv1 i), zero_mul, neg_eq_zero] at hi
    exact hx i hi
  have h1 := hG.apply_eq_of_tendsto_cocompact 0 hlim
  rw [hGg 0 h0] at h1
  simpa [g] using h1

end General
end LINEZ

namespace LINEZ
section Cox
set_option linter.unusedSectionVars false
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-! ### roots and the action in coordinates -/

theorem sum_simple (v : B →₀ ℝ) : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
  ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]

theorem pos_root {u : Lbl cs} (h : IsNonneg u.1) : u.1 ∈ roots cs := by
  rcases (F16.mem_aPos cs u.1).1 u.2 with h1 | ⟨i, hi⟩
  · exact h1.1
  · exfalso
    have h2 := h i
    rw [hi] at h2
    simp [simpleRoot] at h2
    linarith

theorem lbl_of {v : B →₀ ℝ} (hv : v ∈ roots cs) (h : IsNonneg v) : v ∈ aPos cs := (F16.mem_aPos cs v).2 (Or.inl ⟨hv, h⟩)

theorem root_one {v : B →₀ ℝ} (hv : v ∈ roots cs) : bf v v = 1 := by
  obtain ⟨g, i, rfl⟩ := hv
  rw [F16.Glue.geometricForm_geometricRepresentation]
  simp [F16.CoxeterMatrix.geometricForm, simpleRoot]

theorem root_ne {v : B →₀ ℝ} (hv : v ∈ roots cs) : v ≠ 0 := fun h => by
  have := root_one cs hv
  rw [h] at this; simp at this

/-- each root is a positive root up to sign -/
theorem root_sign {v : B →₀ ℝ} (hv : v ∈ roots cs) : ∃ u : Lbl cs, IsNonneg u.1 ∧ (v = u.1 ∨ v = -u.1) := by
  rcases (F8.root_nonneg_or_nonpos cs v hv).1 with h | h
  · exact ⟨⟨v, lbl_of cs hv h⟩, h, Or.inl rfl⟩
  · have h1 : IsNonneg (-v) := fun i => by have := h i; simpa using this
    exact ⟨⟨-v, lbl_of cs ((F16.Glue.neg_mem_roots_iff cs v).2 hv) h1⟩, h1, Or.inr (neg_neg v).symm⟩

/-- two positive roots that agree up to sign are equal -/
theorem pos_eq {u u' : Lbl cs} (h : IsNonneg u.1) (h' : IsNonneg u'.1) (e : u.1 = u'.1 ∨ u.1 = -u'.1) : u = u' := by
  rcases e with e | e
  · exact Subtype.ext e
  · exfalso
    refine root_ne cs (pos_root cs h) (Finsupp.ext fun i => ?_)
    have h1 := h i
    have h2 := h' i
    have h3 : u.1 i = -u'.1 i := by rw [e]; rfl
    show u.1 i = 0
    linarith

theorem pr_neg (u : B →₀ ℝ) (z : B → ℂ) : pr M (-u) z = -pr M u z := by
  rw [pr_apply, pr_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_neg, LinearMap.neg_apply]; push_cast; ring

theorem pr_cv (u v : B →₀ ℝ) : pr M u (cv v) = ((bf u v : ℝ) : ℂ) := by
  rw [pr_apply, form_sum u v]; push_cast; rfl

theorem cv_neg (u : B →₀ ℝ) : cv (-u) = -cv u := by funext i; simp [cv]

/-- the points of `V_ℂ` as pairs of real vectors -/
theorem vc_surj (z : B → ℂ) : ∃ v : (B →₀ ℝ) × (B →₀ ℝ), vc cs (toVC cs v) = z := by
  obtain ⟨e, he⟩ := (vcH cs).surjective z
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  exact ⟨v, he⟩

theorem gC_vc' (g : W) (v : (B →₀ ℝ) × (B →₀ ℝ)) : gC cs g (vc cs (toVC cs v)) = vc cs (toVC cs (CLSTAB.act cs g v)) := by
  have h : ∀ (w : B →₀ ℝ) (j : B), (σ g w) j = ∑ i, w i * (σ g (simpleRoot i)) j := fun w j => by
    conv_lhs => rw [sum_simple w]
    rw [map_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  funext j
  have h1 : gC cs g (vc cs (toVC cs v)) j = ∑ i, vc cs (toVC cs v) i * ((σ g (simpleRoot i) j : ℝ) : ℂ) := by
    simp [gC, Finset.sum_apply, cv]
  rw [h1]
  show ∑ i, ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I) * _ = (((σ g v.1) j : ℝ) : ℂ) + (((σ g v.2) j : ℝ) : ℂ) * Complex.I
  rw [h, h]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gC_vc (g : W) (e : VC cs) : gC cs g (vc cs e) = vc cs (g • e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [gC_vc', smul_toVC]

theorem gC_mul (g g' : W) (z : B → ℂ) : gC cs (g * g') z = gC cs g (gC cs g' z) := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, gC_vc, gC_vc, gC_vc, mul_smul]

theorem gC_one (z : B → ℂ) : gC cs 1 z = z := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, gC_vc, one_smul]

theorem gC_inv (g : W) (z : B → ℂ) : gC cs g⁻¹ (gC cs g z) = z := by rw [← gC_mul, inv_mul_cancel, gC_one]

theorem gC_inv' (g : W) (z : B → ℂ) : gC cs g (gC cs g⁻¹ z) = z := by rw [← gC_mul, mul_inv_cancel, gC_one]

theorem gC_cv (g : W) (v : B →₀ ℝ) : gC cs g (cv v) = cv (σ g v) := by
  have h : ∀ w : B →₀ ℝ, cv w = vc cs (toVC cs (w, 0)) := fun w => by
    funext i
    show (w i : ℂ) = (w i : ℂ) + (((0 : B →₀ ℝ) i : ℝ) : ℂ) * Complex.I
    simp
  rw [h, gC_vc', h]
  congr 2
  show ((σ g v, σ g 0) : (B →₀ ℝ) × (B →₀ ℝ)) = _
  rw [map_zero]

theorem pr_gC (g : W) (u : B →₀ ℝ) (z : B → ℂ) : pr M (σ g u) (gC cs g z) = pr M u z := by
  obtain ⟨v, rfl⟩ := vc_surj cs z
  rw [gC_vc', pr_vc, pr_vc]
  show ((bf (σ g u) (σ g v.1) : ℝ) : ℂ) + ((bf (σ g u) (σ g v.2) : ℝ) : ℂ) * _ = _
  rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]

/-- a root form is zero on no regular point -/
theorem regC_root {z : B → ℂ} (hz : z ∈ RegC cs) {v : B →₀ ℝ} (hv : v ∈ roots cs) : pr M v z ≠ 0 := by
  obtain ⟨u, hu, h | h⟩ := root_sign cs hv
  · rw [h]; exact hz u hu
  · rw [h, pr_neg]; exact neg_ne_zero.2 (hz u hu)

theorem regC_gC (g : W) {z : B → ℂ} (hz : z ∈ RegC cs) : gC cs g z ∈ RegC cs := fun u hu => by
  have h1 : σ g (σ g⁻¹ u.1) = u.1 := by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
  rw [← h1, pr_gC]
  exact regC_root cs hz (F16.Glue.geometricRepresentation_mem_roots cs _ (pos_root cs hu))

/-- for each root there is a group element that acts as its reflection -/
theorem refl_ex {v : B →₀ ℝ} (hv : v ∈ roots cs) : ∃ t : W, cs.IsReflection t ∧ ∀ y : B →₀ ℝ, σ t y = y - (2 * bf v y) • v := by
  obtain ⟨g, i, rfl⟩ := hv
  refine ⟨g * cs.simple i * g⁻¹, (cs.isReflection_simple i).conj g, fun y => ?_⟩
  have h1 : σ g (σ g⁻¹ y) = y := by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, map_sub, h1, map_smul]
  congr 3
  conv_rhs => rw [← h1]
  rw [F16.Glue.geometricForm_geometricRepresentation]

theorem refl_gC {v : B →₀ ℝ} (hv : v ∈ roots cs) : ∃ t : W, cs.IsReflection t ∧ ∀ z : B → ℂ, gC cs t z = z - (2 * pr M v z) • cv v := by
  obtain ⟨t, ht, h⟩ := refl_ex cs hv
  refine ⟨t, ht, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := vc_surj cs z
  rw [gC_vc', pr_vc]
  funext j
  show (((σ t y.1) j : ℝ) : ℂ) + (((σ t y.2) j : ℝ) : ℂ) * Complex.I = ((y.1 j : ℂ) + (y.2 j : ℂ) * Complex.I) - (2 * (_ + _ * Complex.I)) * (v j : ℂ)
  rw [h, h]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem regC_iff (e : VC cs) : vc cs e ∈ RegC cs ↔ e ∈ Reg cs := by
  refine ⟨fun h t ht he => ?_, fun h u hu => pr_ne cs (pos_root cs hu) h⟩
  obtain ⟨g, i, rfl⟩ := ht
  have hv : σ g (simpleRoot i) ∈ roots cs := ⟨g, i, rfl⟩
  have h1 : gC cs (g * cs.simple i * g⁻¹) (vc cs e) = vc cs e := by rw [gC_vc, he]
  have h2 : gC cs (g * cs.simple i * g⁻¹) (vc cs e) = vc cs e - (2 * pr M (σ g (simpleRoot i)) (vc cs e)) • cv (σ g (simpleRoot i)) := by
    obtain ⟨z, hz⟩ : ∃ z, gC cs g z = vc cs e := ⟨_, gC_inv' cs g _⟩
    have h3 : ∀ z, gC cs (cs.simple i) z = z - (2 * pr M (simpleRoot i) z) • cv (simpleRoot i) := fun z => by
      obtain ⟨y, rfl⟩ := vc_surj cs z
      rw [gC_vc', pr_vc]
      funext j
      show (((σ (cs.simple i) y.1) j : ℝ) : ℂ) + (((σ (cs.simple i) y.2) j : ℝ) : ℂ) * Complex.I = ((y.1 j : ℂ) + (y.2 j : ℂ) * Complex.I) - (2 * (_ + _ * Complex.I)) * (simpleRoot i j : ℂ)
      rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, F16.Glue.geometricReflection_apply]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [← hz, gC_mul, gC_mul, gC_inv, h3, map_sub, map_smul, gC_cv, pr_gC]
  rw [h1] at h2
  have h4 : (2 * pr M (σ g (simpleRoot i)) (vc cs e)) • cv (σ g (simpleRoot i)) = 0 := by
    have := sub_eq_self.1 h2.symm
    exact this
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact regC_root cs h hv (by simpa using h5)
  · have h6 := pr_cv (M := M) (σ g (simpleRoot i)) (σ g (simpleRoot i))
    rw [h5, map_zero, root_one cs hv] at h6
    simp at h6

end Cox
end LINEZ

namespace LINEZ
section Cox2
set_option linter.unusedSectionVars false
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-! ### the form `Om` -/

theorem pi1_apply (u : B →₀ ℝ) (x : B → ℂ) : pi1 M u x = pr M u x • cv u := rfl

theorem dl_apply (u : B →₀ ℝ) (z : B → ℂ) (P : EndV B) (ξ x : B → ℂ) : dl M u z P ξ x = ((pr M u z)⁻¹ * pr M u ξ) • P x := by
  simp [dl, smul_smul]

theorem Om_apply (z ξ x : B → ℂ) : Om cs z ξ x = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then ((pr M u.1 z)⁻¹ * pr M u.1 ξ * pr M u.1 x) • cv u.1 else 0 := by
  classical
  simp only [Om, sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [dl_apply, pi1_apply, smul_smul]
  · rfl

theorem Om_scale : ScaleInv cs (Om cs) := fun c hc z _ ξ => by
  classical
  ext1 x
  rw [Om_apply, Om_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · congr 1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_inv]
    field_simp
  · rfl

/-- the positive root on the mirror of `g u` -/
theorem perm_ex (g : W) (u : Lbl cs) : ∃ u' : Lbl cs, IsNonneg u.1 → IsNonneg u'.1 ∧ (σ g u.1 = u'.1 ∨ σ g u.1 = -u'.1) := by
  by_cases h : IsNonneg u.1
  · obtain ⟨u', h1, h2⟩ := root_sign cs (F16.Glue.geometricRepresentation_mem_roots cs g (pos_root cs h))
    exact ⟨u', fun _ => ⟨h1, h2⟩⟩
  · exact ⟨u, fun h' => absurd h' h⟩

theorem sg_inv (g : W) (v : B →₀ ℝ) : σ g⁻¹ (σ g v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, map_one]; rfl

theorem Om_inv : WInv cs (Om cs) := fun g z _ ξ x => by
  classical
  rw [Om_apply, Om_apply, map_sum]
  choose τ hτ using perm_ex cs
  have hττ : ∀ g u, IsNonneg u.1 → τ g⁻¹ (τ g u) = u := fun g u hu => by
    obtain ⟨h1, h2⟩ := hτ g u hu
    obtain ⟨h3, h4⟩ := hτ g⁻¹ (τ g u) h1
    refine pos_eq cs h3 hu ?_
    have h5 : σ g⁻¹ (τ g u).1 = u.1 ∨ σ g⁻¹ (τ g u).1 = -u.1 := by
      rcases h2 with h | h
      · left; rw [← h, sg_inv]
      · right; rw [← sg_inv cs g u.1, h, map_neg, neg_neg]
    rcases h4 with h | h <;> rcases h5 with h' | h' <;> rw [h] at h'
    · exact Or.inl h'
    · exact Or.inr h'
    · right; rw [← h', neg_neg]
    · left; exact neg_injective h'
  have h1 : ∀ F : Lbl cs → B → ℂ, ∑ u : Lbl cs, (if IsNonneg u.1 then F u else 0) = ∑ u ∈ Finset.univ.filter (fun u : Lbl cs => IsNonneg u.1), F u := fun F => (Finset.sum_filter _ _).symm
  have h2 : ∀ F : Lbl cs → B → ℂ, ∑ u : Lbl cs, gC cs g (if IsNonneg u.1 then F u else 0) = ∑ u ∈ Finset.univ.filter (fun u : Lbl cs => IsNonneg u.1), gC cs g (F u) := fun F => by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [h1, h2]
  symm
  refine Finset.sum_nbij' (τ g) (τ g⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro u hu; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hτ g u (Finset.mem_filter.1 hu).2).1⟩
  · intro u hu; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hτ g⁻¹ u (Finset.mem_filter.1 hu).2).1⟩
  · intro u hu; exact hττ g u (Finset.mem_filter.1 hu).2
  · intro u hu; have := hττ g⁻¹ u (Finset.mem_filter.1 hu).2; rwa [inv_inv] at this
  · intro u hu
    have h3 : ∀ y, pr M (σ g u.1) (gC cs g y) = pr M u.1 y := pr_gC cs g u.1
    rw [map_smul, gC_cv, ← h3 z, ← h3 ξ, ← h3 x]
    rcases (hτ g u (Finset.mem_filter.1 hu).2).2 with h | h
    · rw [h]
    · rw [h, pr_neg, pr_neg, pr_neg, cv_neg, smul_neg, ← neg_smul]
      congr 1
      rw [inv_neg]; ring

theorem gen_diff {V F : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] {a : V →L[ℂ] ℂ} {z : V} (h : a z ≠ 0) (v : F) :
    DifferentiableAt ℂ (fun z => (a z)⁻¹ • v) z := by
  have h1 : DifferentiableAt ℂ (fun z => (a z)⁻¹) z := a.differentiableAt.inv h
  exact h1.smul_const v

theorem dl_diff {u : B →₀ ℝ} {z : B → ℂ} (h : pr M u z ≠ 0) (P : EndV B) : DifferentiableAt ℂ (fun z => dl M u z P) z := by
  exact gen_diff (F := (B → ℂ) →L[ℂ] EndV B) h ((pr M u).smulRight P)

theorem Om_diff : DifferentiableOn ℂ (Om cs) (RegC cs) := fun z hz => by
  classical
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold Om
  refine DifferentiableAt.fun_sum (𝕜 := ℂ) (F := (B → ℂ) →L[ℂ] EndV B) fun u _ => ?_
  split_ifs with h
  · exact dl_diff (hz u h) _
  · exact differentiableAt_const _

/-! ### bounds -/

theorem Bdd.add {E : Type} [NormedAddCommGroup E] {f g : (B → ℂ) → E} {z₀ : B → ℂ} (hf : Bdd cs f z₀) (hg : Bdd cs g z₀) : Bdd cs (fun z => f z + g z) z₀ := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, (hC.and hD).mono fun z h hz => norm_add_le_of_le (h.1 hz) (h.2 hz)⟩

theorem Bdd.neg {E : Type} [NormedAddCommGroup E] {f : (B → ℂ) → E} {z₀ : B → ℂ} (hf : Bdd cs f z₀) : Bdd cs (fun z => -f z) z₀ := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, hC.mono fun z h hz => by rw [norm_neg]; exact h hz⟩

theorem Bdd.of_cont {E : Type} [NormedAddCommGroup E] {f : (B → ℂ) → E} {z₀ : B → ℂ} (hf : ContinuousAt f z₀) : Bdd cs f z₀ :=
  ⟨‖f z₀‖ + 1, ((hf.norm).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h _ => h.le⟩

theorem Bdd.sum {E ι : Type} [NormedAddCommGroup E] (s : Finset ι) {f : ι → (B → ℂ) → E} {z₀ : B → ℂ} (hf : ∀ i ∈ s, Bdd cs (f i) z₀) : Bdd cs (fun z => ∑ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun z _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Bdd.add cs (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- near a point on the mirror of `u` alone, the other terms of `Om` are bounded -/
theorem Om_rest {u : Lbl cs} (hu : IsNonneg u.1) {z₀ : B → ℂ} (h : OnMirror cs u z₀) : Bdd cs (fun z => Om cs z - dl M u.1 z (pi1 M u.1)) z₀ := by
  classical
  have h1 : (fun z => Om cs z - dl M u.1 z (pi1 M u.1)) = fun z => ∑ u' ∈ Finset.univ.erase u, if IsNonneg u'.1 then dl M u'.1 z (pi1 M u'.1) else 0 := by
    funext z
    rw [Om, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), ite_eq_left hu]
    exact add_sub_cancel_left (G := (B → ℂ) →L[ℂ] EndV B) _ _
  rw [h1]
  refine Bdd.sum cs _ fun u' hu' => Bdd.of_cont cs ?_
  split_ifs with h2
  · exact (dl_diff (fun h3 => (Finset.mem_erase.1 hu').1 (h.2 u' h2 h3)) _).continuousAt
  · exact continuousAt_const

/-- a holomorphic map that is 0 on the mirror of `u` is, divided by `(u, z)`, bounded -/
theorem quot_bdd {u : Lbl cs} (hu : IsNonneg u.1) {z₀ : B → ℂ} (h : pr M u.1 z₀ = 0) {R : (B → ℂ) → EndV B} (hR : AnalyticAt ℂ R z₀)
    (h0 : ∀ᶠ z in 𝓝 z₀, pr M u.1 z = 0 → R z = 0) : Bdd cs (fun z => dl M u.1 z (R z)) z₀ := by
  have h1 : pr M u.1 (cv u.1) = 1 := by rw [pr_cv, root_one cs (pos_root cs hu)]; simp
  obtain ⟨K, t, ht, hK⟩ := (hR.contDiffAt (n := 1)).exists_lipschitzOnWith
  let q : (B → ℂ) → B → ℂ := fun z => z - pr M u.1 z • cv u.1
  have hq : Tendsto q (𝓝 z₀) (𝓝 z₀) := by
    have : Continuous q := continuous_id.sub ((pr M u.1).continuous.smul continuous_const)
    have h2 := this.tendsto z₀
    simpa [q, h] using h2
  refine ⟨K * ‖(cv u.1 : B → ℂ)‖ * ‖pr M u.1‖, ?_⟩
  filter_upwards [ht, hq.eventually ht, hq.eventually h0] with z hz hqz h0z hreg
  have h3 : pr M u.1 z ≠ 0 := hreg u hu
  have h4 : R (q z) = 0 := h0z (by simp [q, h1])
  have h5 : ‖R z‖ ≤ K * (‖pr M u.1 z‖ * ‖(cv u.1 : B → ℂ)‖) := by
    have h6 := hK.dist_le_mul z hz (q z) hqz
    rw [h4, dist_zero_right, dist_eq_norm] at h6
    simpa [q, norm_smul] using h6
  have h7 : ‖dl M u.1 z (R z)‖ ≤ ‖pr M u.1 z‖⁻¹ * (‖pr M u.1‖ * ‖R z‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [dl_apply, norm_smul, norm_mul, norm_inv]
    have h8 := (pr M u.1).le_opNorm ξ
    have h9 := (R z).le_opNorm x
    calc ‖pr M u.1 z‖⁻¹ * ‖pr M u.1 ξ‖ * ‖R z x‖ ≤ ‖pr M u.1 z‖⁻¹ * (‖pr M u.1‖ * ‖ξ‖) * (‖R z‖ * ‖x‖) := by gcongr
      _ = _ := by ring
  have h8 : 0 < ‖pr M u.1 z‖ := norm_pos_iff.2 h3
  calc ‖dl M u.1 z (R z)‖ ≤ ‖pr M u.1 z‖⁻¹ * (‖pr M u.1‖ * (K * (‖pr M u.1 z‖ * ‖(cv u.1 : B → ℂ)‖))) := h7.trans (by gcongr)
    _ = K * ‖(cv u.1 : B → ℂ)‖ * ‖pr M u.1‖ := by field_simp

theorem dl_sub (u : B →₀ ℝ) (z : B → ℂ) (P Q : EndV B) : dl M u z (P - Q) = dl M u z P - dl M u z Q := by
  ext1 ξ; ext1 x
  rw [sub_apply, sub_apply, dl_apply, dl_apply, dl_apply, sub_apply, smul_sub]

/-- a simple pole with the residue `π_u`: the difference to `Om` is bounded -/
theorem diff_bdd {Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B} {u : Lbl cs} (hu : IsNonneg u.1) {z₀ : B → ℂ} (h : OnMirror cs u z₀)
    (hP : PoleRes cs Th u z₀ (· = pi1 M u.1)) : Bdd cs (fun z => Th z - Om cs z) z₀ := by
  obtain ⟨R, hR, h1, h2⟩ := hP
  have h3 := quot_bdd cs hu h.1 (R := fun z => R z - pi1 M u.1) (hR.sub analyticAt_const) (h2.mono fun z hz h0 => by rw [hz h0, sub_self])
  have h4 := Bdd.add cs (Bdd.add cs h1 h3) (Bdd.neg cs (Om_rest cs hu h))
  refine (funext fun z => ?_ : (fun z => Th z - Om cs z) = _) ▸ h4
  rw [dl_sub]; abel

theorem Om_pole {u : Lbl cs} (hu : IsNonneg u.1) {z₀ : B → ℂ} (h : OnMirror cs u z₀) : PoleRes cs (Om cs) u z₀ (· = pi1 M u.1) :=
  ⟨fun _ => pi1 M u.1, analyticAt_const, Om_rest cs hu h, Eventually.of_forall fun _ _ => rfl⟩

end Cox2
end LINEZ

namespace LINEZ
section Cox3
set_option linter.unusedSectionVars false
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-! ### the residue of an invariant form -/

theorem res_proj {Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B} (hW : WInv cs Th) {u : Lbl cs} (hu : IsNonneg u.1) {z₀ : B → ℂ} (h : OnMirror cs u z₀)
    (hP : PoleRes cs Th u z₀ (ProjOn u.1)) : PoleRes cs Th u z₀ (· = pi1 M u.1) := by
  obtain ⟨R, hR, ⟨C, hC⟩, h2⟩ := hP
  refine ⟨R, hR, ⟨C, hC⟩, ?_⟩
  obtain ⟨t, -, ht⟩ := refl_gC cs (pos_root cs hu)
  set S := gC cs t with hS
  have huu : pr M u.1 (cv u.1) = 1 := by rw [pr_cv, root_one cs (pos_root cs hu)]; simp
  have hSu : S (cv u.1) = -cv u.1 := by rw [ht, huu]; module
  have hoth : ∀ᶠ z in 𝓝 z₀, ∀ u' : Lbl cs, IsNonneg u'.1 → u' ≠ u → pr M u'.1 z ≠ 0 := by
    refine eventually_all.2 fun u' => ?_
    by_cases h1 : IsNonneg u'.1 ∧ u' ≠ u
    · exact ((pr M u'.1).continuous.continuousAt.eventually_ne (fun h3 => h1.2 (h.2 u' h1.1 h3))).mono fun z hz _ _ => hz
    · exact Eventually.of_forall fun z h3 h4 => absurd ⟨h3, h4⟩ h1
  filter_upwards [h2, hR.eventually_analyticAt, (hC.and hoth).eventually_nhds] with z hz2 hzR hzN hz0
  have hproj := hz2 hz0
  -- the two sides of the mirror
  let y : ℂ → B → ℂ := fun e => z + e • cv u.1
  have hyc : Tendsto y (𝓝 0) (𝓝 z) := by
    have : Continuous y := by fun_prop
    simpa [y] using this.tendsto 0
  have hyn : Tendsto (fun e => y (-e)) (𝓝 0) (𝓝 z) := by
    have : Continuous fun e => y (-e) := by fun_prop
    simpa [y] using this.tendsto 0
  have hyr : ∀ᶠ e in 𝓝[≠] (0 : ℂ), y e ∈ RegC cs ∧ y (-e) ∈ RegC cs ∧ ‖Th (y e) - dl M u.1 (y e) (R (y e))‖ ≤ C ∧ ‖Th (y (-e)) - dl M u.1 (y (-e)) (R (y (-e)))‖ ≤ C := by
    have hpu : ∀ e, pr M u.1 (y e) = e := fun e => by simp [y, hz0, huu]
    filter_upwards [nhdsWithin_le_nhds (hyc.eventually hzN), nhdsWithin_le_nhds (hyn.eventually hzN), self_mem_nhdsWithin] with e h3 h4 h5
    have hreg : ∀ e', e' ≠ 0 → (∀ u' : Lbl cs, IsNonneg u'.1 → u' ≠ u → pr M u'.1 (y e') ≠ 0) → y e' ∈ RegC cs := fun e' he' h6 u' hu' => by
      by_cases h7 : u' = u
      · rw [h7, hpu]; exact he'
      · exact h6 u' hu' h7
    have r1 := hreg e h5 h3.2
    have r2 := hreg (-e) (neg_ne_zero.2 h5) h4.2
    exact ⟨r1, r2, h3.1 r1, h4.1 r2⟩
  have hSy : ∀ e, S (y e) = y (-e) := fun e => by
    show S (z + e • cv u.1) = z + (-e) • cv u.1
    rw [map_add, map_smul, hSu, ht z, hz0]; simp
  have hcomm : ∀ x, R z (S x) = S (R z x) := fun x => by
    have l1 : Tendsto (fun e => R (y (-e)) (S x) - S (R (y e) x)) (𝓝[≠] 0) (𝓝 (R z (S x) - S (R z x))) := by
      have a1 : Tendsto (fun e => R (y (-e))) (𝓝 0) (𝓝 (R z)) := hzR.continuousAt.tendsto.comp hyn
      have a2 : Tendsto (fun e => R (y e)) (𝓝 0) (𝓝 (R z)) := hzR.continuousAt.tendsto.comp hyc
      exact ((((ContinuousLinearMap.apply ℂ (B → ℂ) (S x)).continuous.tendsto (R z)).comp a1).sub ((S.continuous.tendsto _).comp (((ContinuousLinearMap.apply ℂ (B → ℂ) x).continuous.tendsto (R z)).comp a2))).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun e : ℂ => ‖e‖ * (‖S‖ * (C * ‖(cv u.1 : B → ℂ)‖ * ‖x‖) + C * ‖(cv u.1 : B → ℂ)‖ * ‖S x‖)) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      have h3 := this.mul_const (‖S‖ * (C * ‖(cv u.1 : B → ℂ)‖ * ‖x‖) + C * ‖(cv u.1 : B → ℂ)‖ * ‖S x‖)
      rw [zero_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have l3 : Tendsto (fun e => R (y (-e)) (S x) - S (R (y e) x)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ l2
      filter_upwards [hyr, self_mem_nhdsWithin] with e ⟨r1, r2, b1, b2⟩ he
      have he : e ≠ 0 := he
      set D1 := Th (y e) - dl M u.1 (y e) (R (y e)) with hD1
      set D2 := Th (y (-e)) - dl M u.1 (y (-e)) (R (y (-e))) with hD2
      have hpu : ∀ e, pr M u.1 (y e) = e := fun e => by simp [y, hz0, huu]
      have e1 : Th (y e) (cv u.1) x = e⁻¹ • R (y e) x + D1 (cv u.1) x := by
        rw [hD1, sub_apply, sub_apply, dl_apply, hpu, huu, mul_one]; abel
      have e2 : Th (y (-e)) (cv u.1) (S x) = (-e)⁻¹ • R (y (-e)) (S x) + D2 (cv u.1) (S x) := by
        rw [hD2, sub_apply, sub_apply, dl_apply, hpu, huu, mul_one]; abel
      have e3 := hW t (y e) r1 (cv u.1) x
      rw [← hS, hSy, hSu, map_neg, neg_apply, e1, e2, map_add, map_smul, inv_neg] at e3
      have e4 : R (y (-e)) (S x) - S (R (y e) x) = e • (S (D1 (cv u.1) x) + D2 (cv u.1) (S x)) := by
        have e5 := congrArg (fun w => e • w) e3
        simp only [smul_neg, smul_add, neg_smul, smul_smul, mul_inv_cancel₀ he, one_smul, neg_add, neg_neg] at e5
        rw [smul_add, ← sub_eq_iff_eq_add'.2 e5.symm.symm]
        abel
      rw [e4, norm_smul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      · refine (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((D1 (cv u.1)).le_opNorm x).trans ?_) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_right ((D1.le_opNorm _).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))) (norm_nonneg _)
      · refine ((D2 (cv u.1)).le_opNorm _).trans ?_
        exact mul_le_mul_of_nonneg_right ((D2.le_opNorm _).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg _))) (norm_nonneg _)
    exact sub_eq_zero.1 (tendsto_nhds_unique l1 l3)
  -- linear algebra
  obtain ⟨hid, hrange⟩ := hproj
  have hin : ∀ x, ∃ c : ℂ, c • cv u.1 = R z x := fun x => by
    have : R z x ∈ LinearMap.range (R z).toLinearMap := ⟨x, rfl⟩
    rw [hrange] at this
    exact Submodule.mem_span_singleton.1 this
  have hfix : R z (cv u.1) = cv u.1 := by
    have : cv u.1 ∈ LinearMap.range (R z).toLinearMap := by rw [hrange]; exact Submodule.mem_span_singleton_self _
    obtain ⟨x, hx⟩ := this
    have hx : R z x = cv u.1 := hx
    rw [← hx]
    exact DFunLike.congr_fun hid x
  ext1 x
  obtain ⟨c, hc⟩ := hin x
  have h3 := hcomm x
  rw [ht x, map_sub, map_smul, hfix, ← hc, map_smul, hSu] at h3
  have h4 : (2 : ℂ) • (c • (cv u.1 : B → ℂ)) = (2 : ℂ) • (pr M u.1 x • cv u.1) := by
    have : c • (cv u.1 : B → ℂ) = c • -cv u.1 + (2 * pr M u.1 x) • cv u.1 := sub_eq_iff_eq_add.1 h3
    calc (2 : ℂ) • (c • (cv u.1 : B → ℂ)) = c • cv u.1 + c • cv u.1 := two_smul _ _
      _ = (c • -cv u.1 + (2 * pr M u.1 x) • cv u.1) + c • cv u.1 := by rw [← this]
      _ = _ := by module
  rw [← hc, pi1_apply]
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h4

/-! ### transport by the group -/

theorem mirror_gC {g : W} {u u' : Lbl cs} (hu : IsNonneg u.1) (hu' : IsNonneg u'.1) (h : σ g u'.1 = u.1 ∨ σ g u'.1 = -u.1) {z₀ : B → ℂ} (hz : OnMirror cs u' z₀) :
    OnMirror cs u (gC cs g z₀) := by
  refine ⟨?_, fun w hw hw0 => ?_⟩
  · have h1 := pr_gC cs g u'.1 z₀
    rw [hz.1] at h1
    rcases h with h | h
    · rwa [h] at h1
    · rw [h, pr_neg] at h1; exact neg_eq_zero.1 h1
  · obtain ⟨v, hv, hv2⟩ := root_sign cs (F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ (pos_root cs hw))
    have h1 := pr_gC cs g⁻¹ w.1 (gC cs g z₀)
    rw [gC_inv, hw0] at h1
    have h2 : pr M v.1 z₀ = 0 := by
      rcases hv2 with h | h
      · rwa [h] at h1
      · rw [h, pr_neg] at h1; exact neg_eq_zero.1 h1
    have h3 := hz.2 v hv h2
    subst h3
    have h4 : σ g (σ g⁻¹ w.1) = w.1 := by have := sg_inv cs g⁻¹ w.1; rwa [inv_inv] at this
    refine pos_eq cs hw hu ?_
    rw [← h4]
    rcases hv2 with h5 | h5 <;> rcases h with h6 | h6 <;> rw [h5] <;> simp [h6]

theorem bdd_gC {Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B} (hW : WInv cs Th) (g : W) {z₀ : B → ℂ} (h : Bdd cs Th z₀) : Bdd cs Th (gC cs g z₀) := by
  obtain ⟨C, hC⟩ := h
  have h1 : Tendsto (gC cs g⁻¹) (𝓝 (gC cs g z₀)) (𝓝 z₀) := by
    have := (gC cs g⁻¹).continuous.tendsto (gC cs g z₀)
    rwa [gC_inv] at this
  refine ⟨‖gC cs g‖ * (max C 0 * ‖gC cs g⁻¹‖ * ‖gC cs g⁻¹‖), (h1.eventually hC).mono fun z hz hreg => ?_⟩
  have hr := regC_gC cs g⁻¹ hreg
  have hb := (hz hr).trans (le_max_left C 0)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h2 := hW g _ hr (gC cs g⁻¹ ξ) (gC cs g⁻¹ x)
  rw [gC_inv', gC_inv', gC_inv'] at h2
  rw [h2]
  calc _ ≤ ‖gC cs g‖ * ‖Th (gC cs g⁻¹ z) (gC cs g⁻¹ ξ) (gC cs g⁻¹ x)‖ := (gC cs g).le_opNorm _
    _ ≤ ‖gC cs g‖ * (max C 0 * (‖gC cs g⁻¹‖ * ‖ξ‖) * (‖gC cs g⁻¹‖ * ‖x‖)) := by
        refine mul_le_mul_of_nonneg_left (((Th (gC cs g⁻¹ z) (gC cs g⁻¹ ξ)).le_opNorm _).trans ?_) (norm_nonneg _)
        refine mul_le_mul (((Th (gC cs g⁻¹ z)).le_opNorm _).trans (mul_le_mul hb ((gC cs g⁻¹).le_opNorm _) (norm_nonneg _) hC0)) ((gC cs g⁻¹).le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- the forms of the positive roots -/
noncomputable def lf (u : {u : Lbl cs // IsNonneg u.1}) : (B → ℂ) →L[ℂ] ℂ := pr M u.1.1

theorem cpl_eq : Cpl (lf cs) = RegC cs := by
  ext z; exact ⟨fun h u hu => h ⟨u, hu⟩, fun h u => h u.1 u.2⟩

theorem only_on {u : Lbl cs} (hu : IsNonneg u.1) {z₀ : B → ℂ} (h : OnMirror cs u z₀) : OnlyOn (lf cs) ⟨u, hu⟩ z₀ :=
  ⟨h.1, fun j hj => by rw [Subtype.ext (h.2 j.1 j.2 hj) (a2 := (⟨u, hu⟩ : {u : Lbl cs // IsNonneg u.1}))]⟩

theorem line_W {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : (B → ℂ) → E} {m : ℤ} (hf : DifferentiableOn ℂ f (RegC cs)) (hm : m < 0)
    (hom : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ RegC cs, f (c • z) = c ^ m • f z) (hb : ∀ u : Lbl cs, IsNonneg u.1 → ∃ z₀, OnMirror cs u z₀ ∧ Bdd cs f z₀) :
    ∀ z ∈ RegC cs, f z = 0 := by
  rw [← cpl_eq] at hf hom ⊢
  refine line hf hm hom fun u => ?_
  obtain ⟨z₀, h1, C, h2⟩ := hb u.1 u.2
  exact ⟨z₀, only_on cs u.2 h1, C, by rw [cpl_eq]; exact h2⟩

/-- an invariant form with a bounded difference to `Om` at one point of each mirror -/
theorem rigid_bdd {Th : (B → ℂ) → (B → ℂ) →L[ℂ] EndV B} (hd : DifferentiableOn ℂ Th (RegC cs)) (hs : ScaleInv cs Th)
    (hb : ∀ u : Lbl cs, IsNonneg u.1 → ∃ z₀, OnMirror cs u z₀ ∧ Bdd cs (fun z => Th z - Om cs z) z₀) : ∀ z ∈ RegC cs, Th z = Om cs z := by
  intro z hz
  have h1 := line_W (E := (B → ℂ) →L[ℂ] EndV B) cs (f := fun z => Th z - Om cs z) (m := -1) (hd.sub (Om_diff cs)) (by norm_num) (fun c hc z hz => by
    ext1 ξ
    have h2 : c⁻¹ • ξ = c⁻¹ • ξ := rfl
    have h3 : ξ = c • (c⁻¹ • ξ) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have h4 := hs c hc z hz (c⁻¹ • ξ)
    have h5 := Om_scale cs c hc z hz (c⁻¹ • ξ)
    rw [← h3, map_smul] at h4 h5
    show Th (c • z) ξ - Om cs (c • z) ξ = c ^ (-1 : ℤ) • (Th z ξ - Om cs z ξ)
    rw [h4, h5, zpow_neg_one, smul_sub]) hb z hz
  exact sub_eq_zero.1 h1

theorem pi1_proj {u : Lbl cs} (hu : IsNonneg u.1) : ProjOn u.1 (pi1 M u.1) := by
  have huu : pr M u.1 (cv u.1) = 1 := by rw [pr_cv, root_one cs (pos_root cs hu)]; simp
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · ext1 x
    show pi1 M u.1 (pi1 M u.1 x) = pi1 M u.1 x
    simp [pi1_apply, huu]
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨pr M u.1 x, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨cv u.1, by show pi1 M u.1 (cv u.1) = _; rw [pi1_apply, huu, one_smul]⟩

/-- each mirror has a point that lies on no other mirror -/
theorem mirror_ex {u : Lbl cs} (hu : IsNonneg u.1) : ∃ z₀, OnMirror cs u z₀ := by
  let K := (pr M u.1).ker
  obtain ⟨v, hv⟩ := avoid (V := K) (κ := {u' : Lbl cs // IsNonneg u'.1 ∧ u' ≠ u}) (fun u' => (pr M u'.1.1).comp K.subtypeL) (by
    rintro ⟨u', hu', hne⟩ h0
    apply hne
    set c := bf u.1 u'.1 with hc
    have hc' : bf u'.1 u.1 = c := F16.Glue.geometricForm_comm _ _
    have h1 := root_one cs (pos_root cs hu)
    have h1' := root_one cs (pos_root cs hu')
    -- the point `u' - (u, u') u` of the mirror of `u`
    have h2 : (cv (u'.1 - c • u.1) : B → ℂ) ∈ K := by
      show pr M u.1 _ = 0
      rw [pr_cv, map_sub, map_smul, h1, ← hc]; simp
    have h3 : pr M u'.1 (cv (u'.1 - c • u.1)) = 0 := DFunLike.congr_fun h0 ⟨_, h2⟩
    rw [pr_cv, map_sub, map_smul, h1', hc'] at h3
    have h4 : 1 - c * c = 0 := by exact_mod_cast h3
    refine pos_eq cs hu' hu ?_
    have h5 : ∀ e : ℝ, e * c = 1 → e * e = 1 → u'.1 = e • u.1 := fun e he hee => by
      by_contra hne
      have h6 := F16.Glue.geometricForm_pos cs (u'.1 - e • u.1) (sub_ne_zero.2 hne)
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1, h1', hc', ← hc] at h6
      nlinarith
    rcases mul_self_eq_one_iff.1 (by linarith : c * c = 1) with h6 | h6
    · left; rw [h5 1 (by rw [h6]; norm_num) (by norm_num), one_smul]
    · right; rw [h5 (-1) (by rw [h6]; norm_num) (by norm_num), neg_one_smul])
  refine ⟨v.1, v.2, fun u' hu' h => ?_⟩
  by_contra hne
  exact hv ⟨u', hu', hne⟩ h

end Cox3

theorem unitProof_LINE : UNIT_LINE := by
  intro B W _ _ M _ _ cs
  refine ⟨⟨regC_iff cs, gC_vc cs⟩, fun E _ _ _ f m hf hm hom hb => line_W cs hf hm hom hb, fun Th hd hs hp => ?_, fun Th hd hs hW hp => ?_,
    Om_diff cs, Om_scale cs, Om_inv cs, fun u hu => ⟨pi1_proj cs hu, mirror_ex cs hu, fun z₀ h => Om_pole cs hu h⟩⟩
  · exact rigid_bdd cs hd hs fun u hu => by
      obtain ⟨z₀, h1, h2⟩ := hp u hu
      exact ⟨z₀, h1, diff_bdd cs hu h1 h2⟩
  · refine rigid_bdd cs hd hs fun u hu => ?_
    obtain ⟨g, u', z₀, hu', hg, h1, h2⟩ := hp u hu
    have hD : WInv cs (fun z => Th z - Om cs z) := fun g z hz ξ x => by
      show Th (gC cs g z) (gC cs g ξ) (gC cs g x) - Om cs (gC cs g z) (gC cs g ξ) (gC cs g x) = gC cs g (Th z ξ x - Om cs z ξ x)
      rw [hW g z hz, Om_inv cs g z hz, map_sub]
    exact ⟨_, mirror_gC cs hu hu' hg h1, bdd_gC cs hD g (diff_bdd cs hu' h1 (res_proj cs hW hu' h1 h2))⟩

end LINEZ
