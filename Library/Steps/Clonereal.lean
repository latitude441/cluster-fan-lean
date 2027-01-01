/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Covertube
public import Library.Steps.Clrfuniq

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CLONEREAL
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI REDUCE COVERTUBE

/-- `W` is a finite irreducible Coxeter group of rank at least 2 with a colouring `χ`, `S = CS χ`, `Orb = V_ℂ^reg / W`. `W` has a period map (`HolForm`) if and only if there is a flat map `G : S → Orb` with one frame that is real for this `R`, such that one point of `Orb`
has exactly one preimage.
(2) For any real form `R`: -/
def UNIT_CLONEREAL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    -- (0)
    (∃ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R) ∧
    ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R →
      -- (1)
      (HolForm cs χ ↔ ∃ G : CS χ → Orb cs, IsFlat cs χ G ∧ RealAt cs χ R G ∧ ∃ u, ∃! s, G s = u) ∧
      -- (2)
      (HolForm cs χ ↔ ∃ Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs, IsTube0 cs χ R Γ ∧ OneFibre χ Γ) ∧
      (HolForm cs χ ↔ ∃ Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs, IsTube0 cs χ R Γ ∧ OpenFibre χ Γ)

end CLONEREAL

namespace CLONEREAL
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI ONECLUSTER REDUCE COVERTUBE
open FANCHAR (Lists mem_ap)
open Topology Filter

section Turn
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- a frame followed by a linear change of the coordinates is a frame -/
theorem frame_lin {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) : IsFrame cs χ (fun z => L (g z)) e := by
  have := frame_scale (s := 0) (e := e) (e₁ := e) (by simp) h L
  simpa using this

/-- a flat map after the flow is flat -/
theorem flat_act (hM : IsIrreducible M) {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) {G : CS χ → Orb cs} (hG : IsFlat cs χ G) (t : ℂ) : IsFlat cs χ fun s => G (act t s) := by
  have hc : Continuous (act t) := hF.cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨act₀, hF₀, hlin, -, -⟩ := flow_main cs χ hM (J_S cs χ hM)
  have hact : act = act₀ := flow_unique (w := wH cs χ hM) (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) hF hF₀
  subst hact
  refine ⟨hG.1.comp hc, fun s α e hs he => ?_⟩
  obtain ⟨α', hα'⟩ := (CS_iff cs χ hM _).1 (act t s).2
  obtain ⟨g, hg⟩ := hG.2 (act t s) α' e hα' he
  obtain ⟨L, hL⟩ := hlin t α α' s hs hα'
  refine ⟨fun z => L.symm (g z), hs, he, frame_lin hg.2.2.1 L.symm, ?_⟩
  have h1 : Tendsto (fun p : CS χ × Reg cs => (act t p.1, p.2)) (𝓝 (s, e)) (𝓝 (act t s, e)) := ((hc.comp continuous_fst).prodMk continuous_snd).tendsto (s, e)
  filter_upwards [h1.eventually hg.2.2.2, (continuous_fst.tendsto (s, e)).eventually hL] with p h2 h3 h4
  have h5 := h2 h4
  rw [LinearEquiv.eq_symm_apply, ← h3]; exact h5

theorem im_pos_exp {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : 0 < (Complex.exp ((t : ℂ) * Complex.I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- **the turn**: near one point of the tube of `O` the flow for the time `iθ`, `0 ≤ θ < π`, is the multiplication by `e^(iθ)` in the chart of the tube -/
theorem turn (hM : IsIrreducible M) {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi) :
    ∃ s₀ : CS χ, ∀ᶠ s in 𝓝 s₀, s.1 ∈ Tube χ O ∧ (act ((θ : ℂ) * Complex.I) s).1 ∈ Tube χ O ∧ wq χ O (act ((θ : ℂ) * Complex.I) s).1 = Complex.exp ((θ : ℂ) * Complex.I) • wq χ O s.1 := by
  have hc := lists_O cs χ
  obtain ⟨T, J, -, -, -, -, -, -, -, -, -, -, act₀, f1, f2, -, f4, -⟩ := unitProof_CLHALF B W M cs hM χ
  have hact : act = act₀ := f2 act hF
  subst hact
  set φ := θ / 2 with hφ
  have hφI : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hsum : act ((θ : ℂ) * Complex.I) = fun s => act ((φ : ℂ) * Complex.I) (act ((φ : ℂ) * Complex.I) s) := funext fun s => by
    rw [← hF.add]; congr 1; rw [hφ]; push_cast; ring
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [hφ]; push_cast; ring
  -- one step
  have step : ∀ s : CS χ, s.1 ∈ Tube χ O → wq χ O (act ((φ : ℂ) * Complex.I) s).1 = Complex.exp ((φ : ℂ) * Complex.I) • wq χ O s.1 := fun s hs =>
    f4 s O hc (fun i => by
      have h2 : 0 < (wq χ O s.1 i).im := hs i
      have h3 := (mem_Hhalf (wq χ O s.1 i).re (wq χ O s.1 i).im).2 (Or.inl h2)
      rw [Complex.re_add_im] at h3
      exact h3) φ hφI
  -- the start point
  set δ := (Real.pi - θ) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hw : (fun _ => Complex.exp ((δ : ℂ) * Complex.I) : B → ℂ) ∈ HP B := fun i => im_pos_exp hδ0 (by linarith)
  let s₀ : CS χ := pt hM hc hw
  have hs₀ : wq χ O s₀.1 = fun _ => Complex.exp ((δ : ℂ) * Complex.I) := pt_wq hM hc hw
  have hco : Continuous fun s : CS χ => wq χ O s.1 := (wqH cs χ hM hc).continuous.comp continuous_subtype_val
  have hop : ∀ t : ℝ, 0 ≤ t → t ≤ θ → ∀ᶠ s : CS χ in 𝓝 s₀, ∀ i, 0 < (Complex.exp ((t : ℂ) * Complex.I) * wq χ O s.1 i).im := fun t t0 t1 => by
    refine eventually_all.2 fun i => ?_
    have h2 : Continuous fun s : CS χ => (Complex.exp ((t : ℂ) * Complex.I) * wq χ O s.1 i).im := Complex.continuous_im.comp (continuous_const.mul ((continuous_apply i).comp hco))
    refine (h2.tendsto s₀).eventually (lt_mem_nhds ?_)
    rw [hs₀]
    show 0 < (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I)).im
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    exact im_pos_exp (by linarith) (by linarith)
  refine ⟨s₀, ?_⟩
  filter_upwards [hop 0 le_rfl h0, hop φ hφI.1 (by linarith), hop θ h0 le_rfl] with s e1 e2 e3
  have t1 : s.1 ∈ Tube χ O := fun i => by have := e1 i; simpa using this
  have t2 := step s t1
  have t3 : (act ((φ : ℂ) * Complex.I) s).1 ∈ Tube χ O := fun i => by rw [t2]; exact e2 i
  have t4 := step _ t3
  rw [t2, smul_smul, hexp] at t4
  have t5 : wq χ O (act ((θ : ℂ) * Complex.I) s).1 = Complex.exp ((θ : ℂ) * Complex.I) • wq χ O s.1 := by rw [hsum]; exact t4
  exact ⟨t1, fun i => by rw [t5]; exact e3 i, t5⟩

/-- each nonzero complex number becomes real after a turn by an angle in `[0, π)` -/
theorem ex_turn {c : ℂ} (hc : c ≠ 0) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi ∧ ∃ r : ℝ, r ≠ 0 ∧ Complex.exp ((θ : ℂ) * Complex.I) * c = r := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have h := Complex.norm_mul_exp_arg_mul_I c
  have hm : ∀ z : ℂ, z * c = (‖c‖ : ℂ) * (z * Complex.exp ((c.arg : ℂ) * Complex.I)) := fun z => by
    rw [mul_left_comm, h]
  have h1 := Complex.neg_pi_lt_arg c
  have h2 := Complex.arg_le_pi c
  rcases lt_or_ge 0 c.arg with h3 | h3
  · refine ⟨Real.pi - c.arg, by linarith, by linarith, -‖c‖, neg_ne_zero.2 hn, ?_⟩
    rw [hm, ← Complex.exp_add]
    have : ((Real.pi - c.arg : ℝ) : ℂ) * Complex.I + (c.arg : ℂ) * Complex.I = Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]; push_cast; ring
  · refine ⟨-c.arg, by linarith, by linarith, ‖c‖, hn, ?_⟩
    rw [hm, ← Complex.exp_add]
    have : ((-c.arg : ℝ) : ℂ) * Complex.I + (c.arg : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]

/-- a real form contains the real multiples of its elements -/
theorem rf_real {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) (r : ℝ) : (fun z => (r : ℂ) * f z) ∈ R e := by
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds.2 f).1 hf
  refine (hq.self_of_nhds.2 _).2 ⟨fun i => r * c i, hc.mono fun z hz => ?_⟩
  simp only [hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- **a flat map that is real for one real form gives, after a turn of `S`, a flat map that is real for another real form** -/
theorem change_form (hM : IsIrreducible M) (hB : 2 ≤ Fintype.card B) {R R' : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) (hR' : IsRealForm cs χ R') {G : CS χ → Orb cs} (hG : IsFlat cs χ G) (h1 : RealAt cs χ R' G) :
    ∃ A : CS χ → CS χ, Function.Bijective A ∧ IsFlat cs χ (fun s => G (A s)) ∧ RealAt cs χ R fun s => G (A s) := by
  obtain ⟨c, hc, hcR⟩ := CLRFUNIQ.unitProof_CLRFUNIQ B W M cs hM hB χ R R' hR hR'
  obtain ⟨θ, h0, hpi, r, hr, hrc⟩ := ex_turn hc
  obtain ⟨act, hF, -, -, -⟩ := flow_main cs χ hM (J_S cs χ hM)
  set t : ℂ := (θ : ℂ) * Complex.I with ht
  have hinv : ∀ s, act (-t) (act t s) = s := fun s => by rw [← hF.add, neg_add_cancel, hF.zero]
  have hinv' : ∀ s, act t (act (-t) s) = s := fun s => by rw [← hF.add, add_neg_cancel, hF.zero]
  refine ⟨act t, ⟨Function.LeftInverse.injective hinv, Function.RightInverse.surjective hinv'⟩, flat_act hM hF hG t, ?_⟩
  obtain ⟨s₀, hs₀⟩ := turn hM hF h0 hpi
  have hcO := lists_O cs χ
  let α : CLHALF.Idx χ := (⟨O, hcO⟩, Finset.univ)
  have hU : ∀ {z : TT χ × TT χ}, z ∈ Tube χ O → z ∈ Ut χ α ∧ wm χ α z = wq χ O z := fun {z} hz => ⟨by rw [← tube_Ut cs χ hM hcO]; exact hz, wm_cone cs χ hM hcO _ (tube_cone cs χ hM hcO hz)⟩
  obtain ⟨a1, a2, a3⟩ := hs₀.self_of_nhds
  obtain ⟨e, he⟩ := oc_surj cs (G (act t s₀))
  obtain ⟨g, hg⟩ := hG.2 (act t s₀) α e (hU a2).1 he.symm
  have hgr := all_real hM hR' hG h1 hg
  let L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (-t)) (Complex.exp_ne_zero _)
  have hLa : ∀ v, L v = Complex.exp (-t) • v := fun v => rfl
  refine ⟨s₀, α, e, fun z => L (g z), ⟨(hU a1).1, he.symm, frame_lin hg.2.2.1 L, ?_⟩, fun i => ?_⟩
  · have hcont : Continuous (act t) := hF.cont.comp (continuous_const.prodMk continuous_id)
    have h2 : Tendsto (fun p : CS χ × Reg cs => (act t p.1, p.2)) (𝓝 (s₀, e)) (𝓝 (act t s₀, e)) := ((hcont.comp continuous_fst).prodMk continuous_snd).tendsto (s₀, e)
    filter_upwards [h2.eventually hg.2.2.2, (continuous_fst.tendsto (s₀, e)).eventually hs₀] with p h3 ⟨b1, b2, b3⟩ h4
    have h5 : wm χ α (act t p.1).1 = g (vc cs p.2.1) := h3 h4
    rw [(hU b2).2, b3] at h5
    show _ = L (g (vc cs p.2.1))
    rw [← h5, hLa, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul, (hU b1).2]
  · have h2 := (hcR e (fun z => g z i)).1 (hgr i)
    have h3 := rf_real hR h2 r⁻¹
    have h4 : Complex.exp (-t) = (r⁻¹ : ℝ) * c := by
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
      rw [Complex.exp_neg]
      push_cast
      rw [← hrc]
      field_simp
    have h5 : (fun z => L (g z) i) = fun z => ((r⁻¹ : ℝ) : ℂ) * (c * g z i) := funext fun z => by
      rw [hLa, Pi.smul_apply, smul_eq_mul, h4, mul_assoc]
    rw [h5]; exact h3

end Turn

theorem unitProof_CLONEREAL : UNIT_CLONEREAL := by
  intro B W _ _ M _ _ cs hM hB χ
  obtain ⟨m1, m2⟩ := CLCOVER.unitProof_CLCOVER B W M cs hM hB χ
  obtain ⟨n1, n2, n3⟩ := COVERTUBE.unitProof_COVERTUBE B W M cs hM hB χ
  have hex : ∃ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R := by
    obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    obtain ⟨p, d, -, -, -, -, -, -, -, -, -, R, hR, -⟩ := CLHREAL.unitProof_CLHREAL B W M cs hM hB χ ω ((F9.Glue.isFundamentalWeights_iff_F8 M ω).1 hω)
    exact ⟨R, hR⟩
  refine ⟨hex, fun R hR => ?_⟩
  have key : HolForm cs χ → ∃ G : CS χ → Orb cs, IsFlat cs χ G ∧ RealAt cs χ R G ∧ ∃ u, ∃! s, G s = u := fun h => by
    obtain ⟨R', G, hR', hG, hr, u, s, hs, hu⟩ := m2.1 h
    obtain ⟨A, hA, h1, h2⟩ := change_form hM hB hR hR' hG hr
    obtain ⟨s', rfl⟩ := hA.2 s
    exact ⟨_, h1, h2, u, s', hs, fun s'' h3 => hA.1 (hu _ h3)⟩
  have tube : HolForm cs χ → ∃ Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs, IsTube cs χ R Γ := fun h => by
    obtain ⟨G, hG, hr, hu⟩ := key h
    obtain ⟨t1, t2, t3⟩ := orb_top hM χ
    obtain ⟨u, s, hs, hu⟩ := hu
    exact tube_of_flat cs χ hM hR hG (CLCOVER.cov_inj (m1 R G hR hG hr).1.1 ⟨u, fun a b ha hb => (hu a ha).trans (hu b hb).symm⟩) hr
  have t30 : ∀ {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs}, IsTube cs χ R Γ → IsTube0 cs χ R Γ := fun h => ⟨h.real, h.cont, h.flat, h.wall, h.perm⟩
  refine ⟨⟨key, fun ⟨G, hG, hr, hu⟩ => m2.2 ⟨R, G, hR, hG, hr, hu⟩⟩, ⟨fun h => ?_, fun ⟨Γ, hT, h1⟩ => n2.2 ⟨R, Γ, hR, hT, h1⟩⟩, ⟨fun h => ?_, fun ⟨Γ, hT, h1⟩ => n3.2 ⟨R, Γ, hR, hT, h1⟩⟩⟩
  · obtain ⟨Γ, hT⟩ := tube h
    exact ⟨Γ, t30 hT, (n1 R Γ hR (t30 hT)).2.1.1 hT⟩
  · obtain ⟨Γ, hT⟩ := tube h
    exact ⟨Γ, t30 hT, (n1 R Γ hR (t30 hT)).2.2.1.1 hT⟩

end CLONEREAL
