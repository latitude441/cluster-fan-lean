/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Flatcharts
public import Library.Steps.Flatconj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 8.7 with the printed proof

Source: the paper on the geometry of the doubled cluster fan, Theorem 8.7 and its proof in Appendix B. The file `Library/Steps/Fliso3.lean` has another proof of the same statement, which does not use a period map. The proof here is the printed one. It has one input, the cited
Proposition A.13 on the period map of `V_ℂ`, at the level `1`; it is the hypothesis `PropA13`. The hand proof and the comparison with the text are in the comment of `stab_hol_print`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter
open scoped Manifold ContDiff

namespace STABPRINT
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP FLISO3 APPB APPB6
open FANCHAR (Lists lft time mem_ap)
open JOIN68 (IsPi)

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- **The part of Proposition A.13 that the text cites, at the level `1`.** There is a homeomorphism `Υ : V_ℂ → V_ℂ` that commutes with `W` and maps `V_ℂ^reg` onto itself, and `f ↦ f ∘ Υ` is an isomorphism from the local system of the flat functions onto the local system `L`
of the complex linear combinations of the components of the flat charts: near `z₀`, for a flat chart `Q` at `z₀`, a function `f` near `Υ(z₀)` is a flat function if and only if `f ∘ Υ` is a linear combination of the components `Q_a`.
The cited proposition says also that `Υ` is a biholomorphic map from `M°` to `V_ℂ^reg`; the proof below does not need this clause, so it is not a part of the hypothesis. -/
def PropA13 (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ k, IsDecoration cs χ k → ∀ P : VC cs → TT χ × TT χ, IsPi cs χ k P →
    ∃ Υ : VC cs ≃ₜ VC cs, (∀ (g : W) (z : VC cs), Υ (g • z) = g • Υ z) ∧ (∀ z, Υ z ∈ Reg cs ↔ z ∈ Reg cs) ∧
      ∀ z₀ ∈ Reg cs, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (g : W), z₀ ∈ St cs χ k c g → ∀ Q, IsFlatChart k P z₀ hc g Q →
        ∀ f : (B → ℂ) → ℂ, IsFlatFunction cs χ f (vc cs (Υ z₀)) ↔ ∃ d : B → ℂ, ∀ᶠ z in 𝓝 z₀, f (vc cs (Υ z)) = ∑ i, d i * Q z i

end Def

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- if the components of `G` are solutions near a regular point and each solution near it is a linear combination of them, then the derivative of `G` is invertible there: each linear form is the derivative of a solution -/
theorem inv_of_span (hM : IsIrreducible M) (e : Reg cs) {G : (B → ℂ) → B → ℂ} (h1 : ∀ i, IsSol cs χ (fun z => G z i) (vc cs e.1))
    (h2 : ∀ f, IsSol cs χ f (vc cs e.1) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, c i * G z i) : (fderiv ℂ G (vc cs e.1)).IsInvertible := by
  have hd : ∀ i, DifferentiableAt ℂ (fun z => G z i) (vc cs e.1) := fun i => (h1 i).1.differentiableAt
  have h10 : HasFDerivAt G (ContinuousLinearMap.pi fun i => fderiv ℂ (fun z => G z i) (vc cs e.1)) (vc cs e.1) := hasFDerivAt_pi.2 fun i => (hd i).hasFDerivAt
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (reg_near e)
  have hinj : Function.Injective (fderiv ℂ G (vc cs e.1)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    funext j
    obtain ⟨f, hf, hf'⟩ := CLSOL.exist_sol cs χ hM Metric.isOpen_ball (convex_ball (vc cs e.1) ρ) hb (Metric.mem_ball_self hρ) (ContinuousLinearMap.proj j)
    obtain ⟨c, hc⟩ := h2 f (hf _ (Metric.mem_ball_self hρ))
    have h3 : HasFDerivAt (fun z => ∑ i, c i * G z i) (∑ i, c i • fderiv ℂ (fun z => G z i) (vc cs e.1)) (vc cs e.1) := HasFDerivAt.fun_sum fun i _ => (hd i).hasFDerivAt.const_mul (c i)
    have h4 : fderiv ℂ f (vc cs e.1) = ∑ i, c i • fderiv ℂ (fun z => G z i) (vc cs e.1) := by rw [Filter.EventuallyEq.fderiv_eq hc]; exact h3.fderiv
    have h5 : ∀ i, fderiv ℂ (fun z => G z i) (vc cs e.1) v = 0 := fun i => by
      have := congrFun hv i
      rw [h10.fderiv] at this; exact this
    have h6 : v j = fderiv ℂ f (vc cs e.1) v := by rw [hf']; rfl
    rw [h6, h4]; simp [h5]
  have hbij : Function.Bijective (fderiv ℂ G (vc cs e.1)).toLinearMap := ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℂ G (vc cs e.1)).toLinearMap)).1 hinj⟩
  exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, by ext v; rfl⟩

/-- the coordinates of the printed map: near `x₀` the map `x ↦ w_α(Π(Υ⁻¹(conj x)))` has a basis of the solutions as its components -/
theorem per_print (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {P : VC cs → TT χ × TT χ} (hP : IsPi cs χ k P) (Υ : VC cs ≃ₜ VC cs)
    (hR : ∀ z, Υ z ∈ Reg cs ↔ z ∈ Reg cs)
    (hL : ∀ z₀ ∈ Reg cs, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (g : W), z₀ ∈ St cs χ k c g → ∀ Q, IsFlatChart k P z₀ hc g Q →
        ∀ f : (B → ℂ) → ℂ, IsFlatFunction cs χ f (vc cs (Υ z₀)) ↔ ∃ d : B → ℂ, ∀ᶠ z in 𝓝 z₀, f (vc cs (Υ z)) = ∑ i, d i * Q z i)
    (e : Reg cs) (α : CLHALF.Idx χ) (hα : P (Υ.symm (cjV e.1)) ∈ Ut χ α) :
    ∃ G : (B → ℂ) → B → ℂ, (∀ᶠ x in 𝓝 e.1, wm χ α (P (Υ.symm (cjV x))) = G (vc cs x)) ∧ (∀ i, IsSol cs χ (fun z => G z i) (vc cs e.1)) ∧
      ∀ f, IsSol cs χ f (vc cs e.1) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, c i * G z i := by
  have hPc := P_cont hM hk hP
  have hz0 : Υ.symm (cjV e.1) ∈ Reg cs := (hR _).1 (by rw [Homeomorph.apply_symm_apply]; exact cj_reg e.2)
  obtain ⟨⟨c, hc, -, hU, g, hg⟩, h2⟩ := compare hM hk hP hz0
  obtain ⟨β, hU⟩ : ∃ β, P (Υ.symm (cjV e.1)) ∈ UA χ hc β := ⟨_, hU⟩
  obtain ⟨⟨Q, hQ⟩, h3⟩ := h2 c hc β g hU hg
  have h4 := h3 Q hQ _ ((isK_GG hM hc _).2 rfl)
  have hf := hL _ hz0 c hc g hg Q hQ
  have ev : vc cs (Υ (Υ.symm (cjV e.1))) = vc cs (cjR e).1 := by rw [Homeomorph.apply_symm_apply]; rfl
  rw [ev] at hf
  have hff : ∀ f : (B → ℂ) → ℂ, IsSol cs χ f (bar (vc cs e.1)) ↔ ∃ d : B → ℂ, ∀ᶠ z in 𝓝 (Υ.symm (cjV e.1)), f (vc cs (Υ z)) = ∑ i, d i * Q z i := fun f => by
    rw [← hf f, flat_functions hM (cjR e) f, solP_iff, vc_cjR]
  -- the flat functions `f_a = Q_a ∘ Υ⁻¹` near the conjugate point
  let fa : B → (B → ℂ) → ℂ := fun i x => Q (Υ.symm ((vcH cs).symm x)) i
  have hvc : ∀ z, (vcH cs).symm (vc cs z) = z := fun z => (vcH cs).symm_apply_apply z
  have hfa : ∀ i, IsSol cs χ (fa i) (bar (vc cs e.1)) := fun i => (hff _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => by
    show Q (Υ.symm ((vcH cs).symm (vc cs (Υ z)))) i = _
    rw [hvc, Homeomorph.symm_apply_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]⟩
  -- the solutions `p_a = i conj f_a(conj x)`
  let p : B → (B → ℂ) → ℂ := fun i x => Complex.I * starRingEnd ℂ (fa i (bar x))
  have hp : ∀ i, IsSol cs χ (p i) (vc cs e.1) := fun i => sol_cg (hfa i)
  have hθ : Tendsto (fun x : VC cs => Υ.symm (cjV x)) (𝓝 e.1) (𝓝 (Υ.symm (cjV e.1))) := (Υ.symm.continuous.comp cj_cont).continuousAt
  have h5 : ∀ᶠ x in 𝓝 e.1, wm χ (⟨c, hc⟩, β) (P (Υ.symm (cjV x))) = fun i => p i (vc cs x) := by
    filter_upwards [hθ.eventually h4] with x hx
    funext i
    show _ = Complex.I * starRingEnd ℂ (Q (Υ.symm ((vcH cs).symm (bar (vc cs x)))) i)
    rw [← vc_cj, hvc, hx i, map_mul, Complex.conj_conj, Complex.conj_I, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]; rfl
  obtain ⟨N, N', -, hN', h6⟩ := trans_real cs χ hM α (⟨c, hc⟩, β) _ hα hU
  have h7 : ∀ x, (N'.map ((↑) : ℝ → ℂ)).mulVec ((N.map ((↑) : ℝ → ℂ)).mulVec fun j => p j x) = fun j => p j x := fun x => mat_inv hN' _
  refine ⟨fun x => (N.map ((↑) : ℝ → ℂ)).mulVec fun j => p j x, ?_, fun i => ?_, fun f hs => ?_⟩
  · filter_upwards [h5, (hPc.continuousAt.tendsto.comp hθ).eventually h6] with x h8 h9
    exact h9.trans (congrArg _ h8)
  · exact CLHREAL.sol_sum cs χ Finset.univ hp fun j => (N i j : ℂ)
  · have hs' : IsSol cs χ f (bar (bar (vc cs e.1))) := by rwa [bar_bar]
    obtain ⟨d, hd⟩ := (hff _).1 (sol_cg hs')
    have hx : Tendsto (fun x : B → ℂ => Υ.symm ((vcH cs).symm (bar x))) (𝓝 (vc cs e.1)) (𝓝 (Υ.symm (cjV e.1))) := by
      have h8 : Continuous fun x : B → ℂ => Υ.symm ((vcH cs).symm (bar x)) := Υ.symm.continuous.comp ((vcH cs).symm.continuous.comp bar_cont)
      have h9 := h8.tendsto (vc cs e.1)
      rwa [← vc_cj, hvc] at h9
    refine ⟨fun j => ∑ i, starRingEnd ℂ (d i) * (N' i j : ℂ), ?_⟩
    filter_upwards [hx.eventually hd] with x h8
    have e1 : vc cs (Υ (Υ.symm ((vcH cs).symm (bar x)))) = bar x := by rw [Homeomorph.apply_symm_apply]; exact (vcH cs).apply_symm_apply _
    rw [e1, bar_bar] at h8
    have h9 : f x = ∑ i, starRingEnd ℂ (d i) * p i x := by
      have h10 := congrArg (starRingEnd ℂ) h8
      rw [map_mul, Complex.conj_conj, Complex.conj_I, map_sum] at h10
      have h11 : f x = Complex.I * ∑ i, starRingEnd ℂ (d i * Q (Υ.symm ((vcH cs).symm (bar x))) i) := by
        rw [← h10]; linear_combination (f x) * Complex.I_mul_I
      rw [h11, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = starRingEnd ℂ (d i) * (Complex.I * starRingEnd ℂ (Q (Υ.symm ((vcH cs).symm (bar x))) i))
      rw [map_mul]; ring
    rw [h9]
    have h12 := fun i => congrFun (h7 x) i
    calc ∑ i, starRingEnd ℂ (d i) * p i x = ∑ i, starRingEnd ℂ (d i) * ∑ j, (N' i j : ℂ) * ((N.map ((↑) : ℝ → ℂ)).mulVec fun j => p j x) j := Finset.sum_congr rfl fun i _ => by rw [← h12 i]; rfl
      _ = ∑ j, (∑ i, starRingEnd ℂ (d i) * (N' i j : ℂ)) * ((N.map ((↑) : ℝ → ℂ)).mulVec fun j => p j x) j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- the printed map `Ψ([x]) = Π(Υ⁻¹(conj x))` as a homeomorphism `V_ℂ^reg / W → S_W` -/
theorem map_print (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {P : VC cs → TT χ × TT χ} (hP : IsPi cs χ k P) (Υ : VC cs ≃ₜ VC cs)
    (hE : ∀ (g : W) (z : VC cs), Υ (g • z) = g • Υ z) (hR : ∀ z, Υ z ∈ Reg cs ↔ z ∈ Reg cs) :
    ∃ Φ : Orb cs ≃ₜ CS χ, ∀ x : Reg cs, (Φ (oc cs x)).1 = P (Υ.symm (cjV x.1)) := by
  obtain ⟨p, _, hw, hp, hPP⟩ := P_eq hM hk
  obtain ⟨Ψ, hΨ⟩ := PP_homeo cs χ hM hw hk hp
  have hE' : ∀ (g : W) (z : VC cs), Υ.symm (g • z) = g • Υ.symm z := fun g z => by rw [Homeomorph.symm_apply_eq, hE, Homeomorph.apply_symm_apply]
  let a : Reg cs → Reg cs := fun x => ⟨Υ.symm (cjV x.1), (hR _).1 (by rw [Homeomorph.apply_symm_apply]; exact cj_reg x.2)⟩
  let b : Reg cs → Reg cs := fun x => ⟨cjV (Υ x.1), cj_reg ((hR _).2 x.2)⟩
  have ha : Continuous a := (Υ.symm.continuous.comp (cj_cont.comp continuous_subtype_val)).subtype_mk _
  have hb : Continuous b := (cj_cont.comp (Υ.continuous.comp continuous_subtype_val)).subtype_mk _
  have hab : ∀ x, a (b x) = x := fun x => Subtype.ext (by show Υ.symm (cjV (cjV (Υ x.1))) = x.1; rw [cj_cj, Homeomorph.symm_apply_apply])
  have hba : ∀ x, b (a x) = x := fun x => Subtype.ext (by show cjV (Υ (Υ.symm (cjV x.1))) = x.1; rw [Homeomorph.apply_symm_apply, cj_cj])
  have hra : ∀ x y : Reg cs, oc cs x = oc cs y → oc cs (a x) = oc cs (a y) := fun x y h => by
    obtain ⟨g, hg⟩ := (oc_eq cs).1 h
    exact (oc_eq cs).2 ⟨g, by show g • Υ.symm (cjV y.1) = Υ.symm (cjV x.1); rw [← hg, cj_smul, hE']⟩
  have hrb : ∀ x y : Reg cs, oc cs x = oc cs y → oc cs (b x) = oc cs (b y) := fun x y h => by
    obtain ⟨g, hg⟩ := (oc_eq cs).1 h
    exact (oc_eq cs).2 ⟨g, by show g • cjV (Υ y.1) = cjV (Υ x.1); rw [← hg, hE, cj_smul]⟩
  let A : Orb cs → Orb cs := Quotient.lift (fun x => oc cs (a x)) fun x y h => hra x y (Quotient.sound h)
  let B' : Orb cs → Orb cs := Quotient.lift (fun x => oc cs (b x)) fun x y h => hrb x y (Quotient.sound h)
  let Θ : Orb cs ≃ₜ Orb cs :=
    { toFun := A
      invFun := B'
      left_inv := fun u => by obtain ⟨x, rfl⟩ := oc_surj cs u; exact congrArg (oc cs) (hba x)
      right_inv := fun u => by obtain ⟨x, rfl⟩ := oc_surj cs u; exact congrArg (oc cs) (hab x)
      continuous_toFun := (oc_quot cs).isQuotientMap.continuous_iff.2 ((oc_cont cs).comp ha)
      continuous_invFun := (oc_quot cs).isQuotientMap.continuous_iff.2 ((oc_cont cs).comp hb) }
  exact ⟨Θ.trans Ψ, fun x => by rw [hPP P hP]; exact hΨ (a x)⟩

/-- the clauses of Theorem 8.7 for a homeomorphism `Φ` whose chart coordinates are bases of the solutions -/
theorem hol_of_print (hM : IsIrreducible M) {Φ : Orb cs ≃ₜ CS χ} (hΦ : IsPer cs χ Φ) : S_hol cs hM χ := by
  let _ := CLMFD.sCharted χ hM
  obtain ⟨m1, m2, m3, m4, m5⟩ := ((CLMFD.unitProof_CLMFD B W M cs).2.2.2.1 χ hM).1
  obtain ⟨c1, c2, h1⟩ := (((CLMFD.unitProof_CLMFD B W M cs).2.2.2.1 χ hM).2.1 Φ).1 hΦ
  have hfree := (CLMFD.unitProof_CLMFD B W M cs).1
  let Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CS χ := ⟨Φ.toEquiv, c1, c2⟩
  have key : ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), (CLMFD.sCh χ hM (⟨c, hc⟩, β)).source = {s | s.1 ∈ UA χ hc β} ∧ ∀ K, IsK χ c K → ∀ s, CLMFD.sCh χ hM (⟨c, hc⟩, β) s = wC χ c K s.1 := fun c hc β =>
    ⟨(m5 _).1, fun K hK s => by obtain rfl := (isK_GG hM hc K).1 hK; exact (m5 _).2 s⟩
  refine ⟨⟨m1, m2, m3, by simp, fun e he => ?_, fun c hc β => ⟨_, (m4 _).2 ⟨_, rfl⟩, key c hc β⟩⟩, ?_⟩
  · obtain ⟨α, rfl⟩ := (m4 e).1 he
    exact ⟨α.1.1, α.1.2, α.2, key _ _ _⟩
  refine ⟨Ψ, ⟨fun e => (CLMFD.oc_local cs e).comp _ _ (Ψ.isLocalDiffeomorph (oc cs e)), hfree, HOLALL.oc_cov.homeomorph_comp Φ, fun x => HOLALL.pi_bij Φ x⟩, fun x c hc β K hK hx => ?_, fun A s₀ o₀ he T hT c hc => ?_⟩
  · obtain rfl := (isK_GG hM hc K).1 hK
    obtain ⟨G, g1, g2, g3, -⟩ := hΦ x (⟨c, hc⟩, β) hx
    exact ⟨fun i z => G z i, g1.mono fun x' h i => congrFun h i, germs_basis (e := x) (g := G) ⟨g2, g3⟩⟩
  · let _ := c
    have hG := BRCHART.good_of cs χ T hM he hT
    have hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := HOLALL.theta_S hM he hT
    have hset : {e : OpenPartialHomeomorph A.S (B → ℂ) | IsChartJ A e} = {e | BRCHART.IsChart A e} := Set.ext fun e => chartJ_iff hM hG hS e
    obtain ⟨Θ, hΘ⟩ := (((BRCHART.unitProof_BRCHART B W M cs hM χ A s₀ o₀ he).2.2.2.2 c (hc.trans hset)).2.1 T hT).1
    exact ⟨Ψ.trans Θ, fun x => hΘ (Ψ x)⟩

/-- **Theorem 8.7, with the printed proof.** Proposition A.13 of the cited paper, at the level `1`, implies all clauses of Theorem 8.7.

HAND PROOF. Let `Υ` be the homeomorphism of Proposition A.13. The complex conjugation commutes with `W` and preserves `V_ℂ^reg`, so `x ↦ Υ⁻¹(conj x)` is a homeomorphism of `V_ℂ^reg` that commutes with `W`. By Lemma B.5 the map `Π` induces a homeomorphism `V_ℂ^reg / W → S_W`.
So `Ψ([x]) = Π(Υ⁻¹(conj x))` is a well defined homeomorphism `V_ℂ^reg / W → S_W` (`map_print`). Let `x₀ ∈ V_ℂ^reg` and `z₀ = Υ⁻¹(conj x₀)`, and take `C_*`, `P_*` and the flat chart `Q` at `z₀` from Lemma B.4. By Proposition A.13 the functions `f_a = Q_a ∘ Υ⁻¹` are a basis
of the flat functions near `conj x₀`. By Lemma B.4(2), `w_(C_*)(Ψ([x]))_a = i conj (f_a(conj x))` near `x₀`. By Lemma B.6 these functions of `x` are solutions of the system, and each solution near `x₀` is a linear combination of them (`per_print`). For another set `U(C, A)` that
contains `Ψ([x₀])` the coordinates change by a real invertible matrix, so they are a basis too. This is (3). Each linear form is the derivative at `x₀` of a solution, so the derivative of the coordinates is invertible (`inv_of_span`). So `Ψ` is locally biholomorphic, and as it is
a homeomorphism, it is biholomorphic. The other claims of (2) follow, because `V_ℂ^reg → V_ℂ^reg / W` is the covering quotient map of a free action. (4) is the composition with the biholomorphic map `ϑ × ϑ` of Lemma 8.6(5).

FIDELITY. The conclusion `S_hol` is word for word the statement of the formal theorem for Theorem 8.7 (`FLISO3.S_hol`); so this is a second proof of the same statement. The only hypothesis besides the irreducibility of `W` is `PropA13`, the cited proposition. The steps are those
of the print, with two differences. The print deduces that `Ψ` is biholomorphic from the clause of Proposition A.13 that `Υ` is biholomorphic; here it follows from the clause on the flat functions. The print treats the rank `1` separately by an explicit map (Lemma B.7), because
it needs no citation there; here the general argument covers the rank `1`, because Proposition A.13 holds for each rank. -/
theorem stab_hol_print (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (hA : PropA13 cs χ) : S_hol cs hM χ := by
  obtain ⟨⟨k, hk⟩, hJ⟩ := JOIN68.viii_10_5 cs hM χ
  obtain ⟨P, hP, -⟩ := (hJ k hk).1
  obtain ⟨Υ, h1, h2, h3⟩ := hA k hk P hP
  obtain ⟨Φ, hΦ⟩ := map_print hM hk hP Υ h1 h2
  refine hol_of_print hM (Φ := Φ) fun e α hα => ?_
  rw [hΦ e] at hα
  obtain ⟨G, g1, g2, g3⟩ := per_print hM hk hP Υ h2 h3 e α hα
  refine ⟨G, ?_, g2, inv_of_span hM e g2 g3, g3⟩
  filter_upwards [(continuous_subtype_val.continuousAt (x := e)).eventually g1] with x hx
  rw [hΦ x]; exact hx

end Pf
end STABPRINT
