/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clhalf
public import Library.Steps.Lfold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The linear form `z ↦ (u, z)` on `V_ℂ` for a real vector `u`; `z` has its coordinates in the basis of the simple roots, and `( , )` is the complex bilinear extension of the reflection form (the roots have length 1). -/
noncomputable def pr (M : CoxeterMatrix B) (u : B →₀ ℝ) : (B → ℂ) →L[ℂ] ℂ :=
  ∑ i, ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ) • ContinuousLinearMap.proj i

/-- A real vector as a point of `V_ℂ`. -/
noncomputable def cv (u : B →₀ ℝ) : B → ℂ := fun i => (u i : ℂ)

/-- A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector. -/
noncomputable def vc (cs : CoxeterSystem M W) (e : VC cs) : B → ℂ := cx e.1 e.2

/-- `f ∈ Sol(W)` near `z₀`: `f` is holomorphic near `z₀`, and near `z₀` `d_ξ d_η f = ∑_u ((u, ξ) (u, η) / (u, z)) d_u f` (sum over the positive roots `u`, of length 1) and
`d_z f = ((h + 2) / 2) f`. The positive roots are the labels with nonnegative coordinates. -/
def IsSol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1) else 0) ∧
    fderiv ℂ f z z = (((χ.order : ℂ) + 2) / 2) * f z

/-- The orbit space `V_ℂ^reg / W`. -/
abbrev Orb (cs : CoxeterSystem M W) : Type := MulAction.orbitRel.Quotient W (Reg cs)

/-- The orbit of a regular point. -/
noncomputable def oc (cs : CoxeterSystem M W) (e : Reg cs) : Orb cs := Quotient.mk'' e

/-- The homeomorphism `Φ : V_ℂ^reg / W → S` is a period map: near each regular point `e`, for each flat chart `w_α` at `Φ[e]`, the map `w_α ∘ Φ` is a map `G` of `z` that is holomorphic with an
invertible derivative, and the elements of `Sol(W)` near `e` are exactly the linear combinations of the coordinates of `G`. -/
def IsPer (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Φ : Orb cs ≃ₜ CS χ) : Prop :=
  ∀ (e : Reg cs) (α : CLHALF.Idx χ), (Φ (oc cs e)).1 ∈ Ut χ α → ∃ G : (B → ℂ) → B → ℂ,
    (∀ᶠ e' in 𝓝 e, wm χ α (Φ (oc cs e')).1 = G (vc cs e'.1)) ∧ (∀ i, IsSol cs χ (fun z => G z i) (vc cs e.1)) ∧ (fderiv ℂ G (vc cs e.1)).IsInvertible ∧
    ∀ f, IsSol cs χ f (vc cs e.1) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, c i * G z i

/-- `(I)_W`: some biholomorphic map `Φ : V_ℂ^reg / W → S` has the functions of `Sol(W)` as the pullbacks of the flat functions. -/
def HolForm (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop := ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ

end Def

/-- the Coxeter group of type `A_m` satisfies `(I)`, for each of its colourings. It has three parts: Theorem 1.3 of Bridgeland and Ruddat, arXiv 2505.03433 (the stability space of type `A_m` is the space
of the polynomials with simple roots, and the flat coordinates are the periods of `√q dx`); and the
identification of their space and its flat charts with `CS χ`. None of the three parts is in Lean. -/
def BridgelandRuddatA (m : ℕ) : Prop :=
  ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A m) W), ∀ χ : Bicolouring cs, HolForm cs χ

/-- The embedding `V'_ℂ → V_ℂ` of a folding. -/
noncomputable def LV {Q Q' : CoxFactor} (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (e : VC Q'.cs) : VC Q.cs :=
  toVC Q.cs (Lm ((toVC Q'.cs).symm e).1, Lm ((toVC Q'.cs).symm e).2)

/-- The action of `δ` on `V_ℂ`. -/
noncomputable def dC {Q : CoxFactor} (δ : Equiv.Perm Q.B) (e : VC Q.cs) : VC Q.cs := toVC Q.cs (dV δ ((toVC Q.cs).symm e).1, dV δ ((toVC Q.cs).symm e).2)

/-- The weight of a label `a`: `1` if `δ a = a`, and `1/√2` if not. -/
noncomputable def wt {B : Type} (δ : Equiv.Perm B) (a : B →₀ ℝ) : ℝ := open Classical in if dV δ a = a then 1 else (Real.sqrt 2)⁻¹

/-- `Φ'` is the restriction of `Φ` to the folded space: `V'_ℂ^reg` is in `V_ℂ^reg`, and for `z ∈ V'_ℂ^reg` with `Φ'[z] = (x', y')` the point `Φ[z]` is the pair of the functions
`x(a) = c_a x'(a')`, `y(a) = c_a y'(a')`; `a'` is the label of `W'` under the label `a` of `W`, and `c_a` is the weight. -/
def IsRes (Q : CoxFactor) (δ : Equiv.Perm Q.B) (Q' : CoxFactor) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (Φ : Orb Q.cs ≃ₜ CS Q.chi) (Φ' : Orb Q'.cs ≃ₜ CS Q'.chi) : Prop :=
  (∀ e, LV Lm e ∈ Reg Q.cs ↔ e ∈ Reg Q'.cs) ∧
  ∀ (e' : Reg Q'.cs) (e : Reg Q.cs), e.1 = LV Lm e'.1 → ∀ (a : Lbl Q.cs) (a' : Lbl Q'.cs), OnRay δ Lm a'.1 a.1 →
    (Φ (oc Q.cs e)).1.1.1 a = wt δ a.1 * (Φ' (oc Q'.cs e')).1.1.1 a' ∧ (Φ (oc Q.cs e)).1.2.1 a = wt δ a.1 * (Φ' (oc Q'.cs e')).1.2.1 a'

/-- **Folding of the holomorphic form.** -/
def UNIT_CLFOLDOPP : Prop :=
  -- (1) a period map carries multiplication by `e^(2s/(h+2))` to the flow of the Euler field of `S`
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (Φ : Orb cs ≃ₜ CS χ), IsPer cs χ Φ →
    ∀ act, IsFlow (Ut χ) (wm χ) (CS χ) act → ∀ (s : ℂ) (e e' : Reg cs), vc cs e'.1 = Complex.exp (2 / ((χ.order : ℂ) + 2) * s) • vc cs e.1 → act s (Φ (oc cs e)) = Φ (oc cs e')) ∧
  -- (2) each folding by an involution `δ` of the diagram: a period map of `W` that sends the orbits of `V'_ℂ^reg` onto the points of `S` that `δ` fixes restricts to a period map of `W'`
  (∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 → ∀ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G), IsFold Q δ Q' orb Lm ψ →
    ∀ Φ : Orb Q.cs ≃ₜ CS Q.chi, IsPer Q.cs Q.chi Φ →
    (∀ z : CS Q.chi, (∃ (e' : Reg Q'.cs) (e : Reg Q.cs), e.1 = LV Lm e'.1 ∧ Φ (oc Q.cs e) = z) ↔ ∀ a b : Lbl Q.cs, b.1 = dV δ a.1 → z.1.1.1 b = z.1.1.1 a ∧ z.1.2.1 b = z.1.2.1 a) →
    ∃ Φ' : Orb Q'.cs ≃ₜ CS Q'.chi, IsPer Q'.cs Q'.chi Φ' ∧ IsRes Q δ Q' Lm Φ Φ') ∧
  -- (3) the folding by the opposition involution `-w₀` (Coxeter number even, `-w₀ ≠ 1`): each period map of `W` restricts to a period map of `W'`
  (∀ Q : CoxFactor, Even Q.chi.order → HXRF.U01Aux.oppPerm Q ≠ 1 → ∀ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G), IsFold Q (HXRF.U01Aux.oppPerm Q) Q' orb Lm ψ →
    ∀ Φ : Orb Q.cs ≃ₜ CS Q.chi, IsPer Q.cs Q.chi Φ → ∃ Φ' : Orb Q'.cs ≃ₜ CS Q'.chi, IsPer Q'.cs Q'.chi Φ' ∧ IsRes Q (HXRF.U01Aux.oppPerm Q) Q' Lm Φ Φ') ∧
  -- (4) type `B_n` from the named hypothesis for type `A_(2n-1)`
  (∀ n : ℕ, 2 ≤ n → BridgelandRuddatA (2 * n - 1) →
    ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), HolForm cs χ) ∧
  -- (5) each folding by an involution `δ` of the diagram: a period map of `W` with `Φ[δ z] = δ Φ[z]` restricts to a period map of `W'`
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 → ∀ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G), IsFold Q δ Q' orb Lm ψ →
    ∀ Φ : Orb Q.cs ≃ₜ CS Q.chi, IsPer Q.cs Q.chi Φ →
    (∀ e e' : Reg Q.cs, e'.1 = dC δ e.1 → ∀ a b : Lbl Q.cs, b.1 = dV δ a.1 → (Φ (oc Q.cs e')).1.1.1 b = (Φ (oc Q.cs e)).1.1.1 a ∧ (Φ (oc Q.cs e')).1.2.1 b = (Φ (oc Q.cs e)).1.2.1 a) →
    ∃ Φ' : Orb Q'.cs ≃ₜ CS Q'.chi, IsPer Q'.cs Q'.chi Φ' ∧ IsRes Q δ Q' Lm Φ Φ'

end CLFOLDOPP

namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

structure FD where
  Q : CoxFactor
  δ : Equiv.Perm Q.B
  Q' : CoxFactor
  orb : Q'.B → Finset Q.B
  Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)
  ψ : Q'.G →* Q.G
  hδ : IsColDiag Q δ
  hδ2 : δ * δ = 1
  hδ1 : δ ≠ 1
  hF : IsFold Q δ Q' orb Lm ψ

open private iter_ray rot_mem rot_dv lm_cox compatible_fibre compatibleEq dv_simple dv_neg
  from Library.StepsRd.Tw25main.Unitfoldclus

namespace FD
variable (D : FD)

local notation "β" => F16.CoxeterMatrix.geometricForm

theorem dd (a : D.Q.B →₀ ℝ) : dV D.δ (dV D.δ a) = a := fold_isoAux.diagram_invol D.hδ2 a

theorem dmem {a : D.Q.B →₀ ℝ} (ha : a ∈ aPos D.Q.cs) : dV D.δ a ∈ aPos D.Q.cs := fold_isoAux.diagram_aPos D.hδ ha

theorem form_d (x y : D.Q.B →₀ ℝ) : β D.Q.M (dV D.δ x) (dV D.δ y) = β D.Q.M x y := HXT489Aux.form_mapDomain D.δ D.hδ.1 x y

theorem lm_fix (v : D.Q'.B →₀ ℝ) : dV D.δ (D.Lm v) = D.Lm v := (D.hF.lm_range _).1 ⟨v, rfl⟩

theorem dV_add (x y : D.Q.B →₀ ℝ) : dV D.δ (x + y) = dV D.δ x + dV D.δ y := Finsupp.mapDomain_add

theorem dV_simple (i : D.Q.B) : dV D.δ (simpleRoot i) = simpleRoot (D.δ i) := by
  simp [dV, simpleRoot, Finsupp.mapDomain_single]

/-- the simple root of an orbit: one simple root, or the normed sum of two -/
theorem lm_simple' (b : D.Q'.B) {i : D.Q.B} (hi : i ∈ D.orb b) :
    (D.δ i = i ∧ D.Lm (simpleRoot b) = simpleRoot i) ∨ (D.δ i ≠ i ∧ D.Lm (simpleRoot b) = (Real.sqrt 2)⁻¹ • (simpleRoot i + simpleRoot (D.δ i))) := by
  classical
  have h := D.hF.lm_simple b
  rw [D.hF.orb_eq b i hi] at h
  by_cases he : D.δ i = i
  · refine Or.inl ⟨he, ?_⟩
    rw [h, he]; simp
  · refine Or.inr ⟨he, ?_⟩
    have hne : i ≠ D.δ i := fun e => he e.symm
    rw [h, Finset.sum_pair hne, Finset.card_pair hne]; norm_num

theorem sq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem form_lm1 (b : D.Q'.B) : β D.Q.M (D.Lm (simpleRoot b)) (D.Lm (simpleRoot b)) = 1 := by
  obtain ⟨i, hi⟩ := D.hF.orb_ne b
  rcases D.lm_simple' b hi with ⟨-, h⟩ | ⟨hne, h⟩
  · rw [h, F16.Glue.geometricForm_simpleRoot_self]
  · have h0 : β D.Q.M (simpleRoot i) (simpleRoot (D.δ i)) = 0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq D.Q.chi (Ne.symm hne) (D.hδ.2 i).symm
    have h0' : β D.Q.M (simpleRoot (D.δ i)) (simpleRoot i) = 0 := by rw [F16.Glue.geometricForm_comm]; exact h0
    rw [h]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, h0, h0', F16.Glue.geometricForm_simpleRoot_self]
    have := sq2
    linear_combination 2 * this

/-- the embedding is an isometry -/
theorem iso (y z : D.Q'.B →₀ ℝ) : β D.Q.M (D.Lm y) (D.Lm z) = β D.Q'.M y z := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | single j r =>
    have e : (Finsupp.single j r : D.Q'.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
    rw [e, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, fold_isoAux.pulled_form D.hF j z, D.form_lm1, mul_one]

/-- a root on the ray over a positive root is positive -/
theorem nonneg_of_ray {a : D.Q.B →₀ ℝ} (ha : a ∈ roots D.Q.cs) {a' : D.Q'.B →₀ ℝ} (hp : IsNonneg a') (h : OnRay D.δ D.Lm a' a) : IsNonneg a := by
  obtain ⟨t, ht, he⟩ := h
  rcases (F20.Glue.root_nonneg_or_nonpos D.Q.cs a ha).1 with hn | hn
  · exact hn
  intro j
  obtain ⟨k, hj⟩ := D.hF.orb_cover j
  have hcoord := DFunLike.congr_fun he j
  rw [fold_ontoAux.coord_lm D.hF hj, Finsupp.smul_apply, smul_eq_mul] at hcoord
  have hnon : 0 ≤ t * piD D.δ a j := hcoord ▸ mul_nonneg (fold_ontoAux.coeff_pos D.hF k).le (hp k)
  have hproj := nonneg_of_mul_nonneg_right hnon ht
  rw [fold_ontoAux.proj_coord] at hproj
  have := hn (D.δ.symm j)
  linarith

/-- the sum over the orbit `{a, δ a}` -/
noncomputable def osum (a : D.Q.B →₀ ℝ) : D.Q.B →₀ ℝ := open Classical in if dV D.δ a = a then a else a + dV D.δ a

/-- the weight of a root of the big group -/
noncomputable def kap (a : D.Q.B →₀ ℝ) : ℝ := open Classical in if dV D.δ a = a then 1 else (Real.sqrt 2)⁻¹

theorem kap_pos (a : D.Q.B →₀ ℝ) : 0 < D.kap a := by unfold kap; split_ifs <;> positivity

theorem kap_d (a : D.Q.B →₀ ℝ) : D.kap (dV D.δ a) = D.kap a := by
  unfold kap; rw [D.dd]
  by_cases h : dV D.δ a = a
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun e => h e.symm]

theorem osum_d (a : D.Q.B →₀ ℝ) : D.osum (dV D.δ a) = D.osum a := by
  unfold osum; rw [D.dd]
  by_cases h : dV D.δ a = a
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg fun e => h e.symm, add_comm]

theorem osum_neg (a : D.Q.B →₀ ℝ) : D.osum (-a) = -D.osum a ∧ D.kap (-a) = D.kap a := by
  have h : dV D.δ (-a) = -dV D.δ a := by
    have := (Finsupp.lmapDomain ℝ ℝ D.δ).map_neg a
    exact this
  unfold osum kap; rw [h]
  by_cases e : dV D.δ a = a
  · rw [if_pos e, if_pos (by rw [e]), if_pos e, if_pos (by rw [e])]; exact ⟨rfl, rfl⟩
  · rw [if_neg e, if_neg fun c => e (neg_injective c), if_neg e, if_neg fun c => e (neg_injective c)]; exact ⟨by abel, rfl⟩

theorem osum_sig (g : D.Q'.G) (a : D.Q.B →₀ ℝ) : sig D.Q (D.ψ g) (D.osum a) = D.osum (sig D.Q (D.ψ g) a) ∧ D.kap (sig D.Q (D.ψ g) a) = D.kap a := by
  have hc := (D.hF.psi_range (D.ψ g)).1 ⟨g, rfl⟩ a
  have hinj : Function.Injective (sig D.Q (D.ψ g)) := fun x y h => by
    have := congrArg (sig D.Q (D.ψ g)⁻¹) h
    simpa [sig, ← F16.Glue.geometricRepresentation_mul_apply] using this
  unfold osum kap; rw [hc]
  by_cases e : dV D.δ a = a
  · rw [if_pos e, if_pos (by rw [e]), if_pos e, if_pos (by rw [e])]; exact ⟨rfl, rfl⟩
  · rw [if_neg e, if_neg fun c => e (hinj c), if_neg e, if_neg fun c => e (hinj c), map_add]; exact ⟨rfl, rfl⟩

theorem osum_ray {a : D.Q.B →₀ ℝ} {a' : D.Q'.B →₀ ℝ} (h : D.Lm a' = D.kap a • D.osum a) : OnRay D.δ D.Lm a' a := by
  unfold kap osum at h
  by_cases e : dV D.δ a = a
  · rw [if_pos e, if_pos e] at h
    refine ⟨1, one_pos, ?_⟩
    rw [h, piD, e, ← two_smul ℝ a]; simp [smul_smul]
  · rw [if_neg e, if_neg e] at h
    refine ⟨2 * (Real.sqrt 2)⁻¹, by positivity, ?_⟩
    rw [h, piD, smul_smul]; congr 1; ring

/-- **the folded root is the weighted sum of the roots over it** -/
theorem lm_root {a : D.Q.B →₀ ℝ} (ha : a ∈ aPos D.Q.cs) {a' : D.Q'.B →₀ ℝ} (ha' : a' ∈ aPos D.Q'.cs) (hr : OnRay D.δ D.Lm a' a) :
    D.Lm a' = D.kap a • D.osum a := by
  have hs : ∀ (b : D.Q'.B) (i : D.Q.B), i ∈ D.orb b → D.Lm (simpleRoot b) = D.kap (simpleRoot i) • D.osum (simpleRoot i) := by
    intro b i hi
    have hiff : dV D.δ (simpleRoot i) = simpleRoot i ↔ D.δ i = i := by
      rw [D.dV_simple]
      exact ⟨fun h => Finsupp.single_left_injective one_ne_zero h, fun h => by rw [h]⟩
    unfold kap osum
    rcases D.lm_simple' b hi with ⟨he, h⟩ | ⟨he, h⟩
    · rw [if_pos (hiff.2 he), if_pos (hiff.2 he), one_smul, h]
    · rw [if_neg (fun c => he (hiff.1 c)), if_neg (fun c => he (hiff.1 c)), h, D.dV_simple]
  suffices h : ∃ a0 ∈ aPos D.Q.cs, D.Lm a' = D.kap a0 • D.osum a0 by
    obtain ⟨a0, h0, h1⟩ := h
    rcases fold_orb D.Q D.δ D.hδ D.hδ2 D.hδ1 D.Q' D.orb D.Lm D.ψ D.hF a0 a h0 ha a' (D.osum_ray h1) hr with e | e
    · rw [e]; exact h1
    · rw [e, D.kap_d, D.osum_d]; exact h1
  rcases (fold_ontoAux.mem_parts D.Q' a').1 ha' with ⟨⟨g, b, rfl⟩, hp⟩ | ⟨b, rfl⟩
  · obtain ⟨i, hi⟩ := D.hF.orb_ne b
    have h1 : D.Lm (sig D.Q' g (simpleRoot b)) = D.kap (sig D.Q (D.ψ g) (simpleRoot i)) • D.osum (sig D.Q (D.ψ g) (simpleRoot i)) := by
      rw [D.hF.equivar, hs b i hi, map_smul, (D.osum_sig g _).1, (D.osum_sig g _).2]
    have hroot : sig D.Q (D.ψ g) (simpleRoot i) ∈ roots D.Q.cs := ⟨D.ψ g, i, rfl⟩
    exact ⟨_, (fold_ontoAux.mem_parts _ _).2 (Or.inl ⟨hroot, D.nonneg_of_ray hroot hp (D.osum_ray h1)⟩), h1⟩
  · obtain ⟨i, hi⟩ := D.hF.orb_ne b
    exact ⟨-simpleRoot i, (fold_ontoAux.mem_parts _ _).2 (Or.inr ⟨i, rfl⟩), by rw [map_neg, hs b i hi, (D.osum_neg _).1, (D.osum_neg _).2, smul_neg]⟩

/-- the form of a root with a vector of the folded space -/
theorem form_root {a : D.Q.B →₀ ℝ} (ha : a ∈ aPos D.Q.cs) {a' : D.Q'.B →₀ ℝ} (ha' : a' ∈ aPos D.Q'.cs) (hr : OnRay D.δ D.Lm a' a) (v : D.Q'.B →₀ ℝ) :
    β D.Q.M a (D.Lm v) = D.kap a * β D.Q'.M a' v := by
  have h1 : β D.Q.M (dV D.δ a) (D.Lm v) = β D.Q.M a (D.Lm v) := by
    conv_lhs => rw [← D.lm_fix v]
    exact D.form_d _ _
  rw [← D.iso, D.lm_root ha ha' hr]
  unfold kap osum
  by_cases e : dV D.δ a = a
  · rw [if_pos e, if_pos e, one_smul, one_mul]
  · rw [if_neg e, if_neg e, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, h1, smul_eq_mul]
    have := sq2
    linear_combination (-2 * β D.Q.M a (D.Lm v)) * this

/-! ### the labels -/

theorem dn_ex (a : Lbl D.Q.cs) : ∃! a' : D.Q'.B →₀ ℝ, a' ∈ aPos D.Q'.cs ∧ OnRay D.δ D.Lm a' a.1 := fold_root D.Q D.δ D.hδ D.hδ2 D.hδ1 D.Q' D.orb D.Lm D.ψ D.hF a.1 a.2

/-- the label of the folded group under a label -/
noncomputable def dn (a : Lbl D.Q.cs) : Lbl D.Q'.cs := ⟨(D.dn_ex a).choose, (D.dn_ex a).choose_spec.1.1⟩

theorem dn_ray (a : Lbl D.Q.cs) : OnRay D.δ D.Lm (D.dn a).1 a.1 := (D.dn_ex a).choose_spec.1.2

theorem dn_eq {a : Lbl D.Q.cs} {a' : Lbl D.Q'.cs} (h : OnRay D.δ D.Lm a'.1 a.1) : D.dn a = a' :=
  Subtype.ext ((D.dn_ex a).unique ⟨(D.dn a).2, D.dn_ray a⟩ ⟨a'.2, h⟩)

/-- the label `δ a` -/
noncomputable def dl (a : Lbl D.Q.cs) : Lbl D.Q.cs := ⟨dV D.δ a.1, D.dmem a.2⟩

theorem dn_dl (a : Lbl D.Q.cs) : D.dn (D.dl a) = D.dn a := D.dn_eq (fold_isoAux.ray_diagram D.hδ2 (D.dn_ray a))

theorem dn_surj (a' : Lbl D.Q'.cs) : ∃ a, D.dn a = a' := by
  obtain ⟨a, ha, hr⟩ := fold_onto D.Q D.δ D.hδ D.hδ2 D.hδ1 D.Q' D.orb D.Lm D.ψ D.hF a'.1 a'.2
  exact ⟨⟨a, ha⟩, D.dn_eq hr⟩

theorem dn_orb {a b : Lbl D.Q.cs} (h : D.dn a = D.dn b) : b = a ∨ b = D.dl a := by
  have h1 := D.dn_ray b
  rw [← h] at h1
  exact (fold_orb D.Q D.δ D.hδ D.hδ2 D.hδ1 D.Q' D.orb D.Lm D.ψ D.hF a.1 b.1 a.2 b.2 _ (D.dn_ray a) h1).imp Subtype.ext Subtype.ext

/-- the sum over the labels over `a'`, for a linear map of the root -/
theorem fib_sum {X : Type} [AddCommGroup X] [Module ℝ X] (F : (D.Q.B →₀ ℝ) →ₗ[ℝ] X) (a' : Lbl D.Q'.cs) :
    ∑ a : Lbl D.Q.cs, (if D.dn a = a' then D.kap a.1 • F a.1 else 0) = F (D.Lm a'.1) := by
  classical
  obtain ⟨a, rfl⟩ := D.dn_surj a'
  rw [D.lm_root a.2 (D.dn a).2 (D.dn_ray a)]
  have hsup : ∀ b : Lbl D.Q.cs, b ∉ ({a, D.dl a} : Finset (Lbl D.Q.cs)) → (if D.dn b = D.dn a then D.kap b.1 • F b.1 else 0) = 0 := fun b hb => by
    rw [if_neg]
    intro h
    rcases D.dn_orb h.symm with e | e <;> exact hb (by simp [e])
  rw [← Finset.sum_subset (Finset.subset_univ _) fun b _ hb => hsup b hb]
  unfold osum
  by_cases e : dV D.δ a.1 = a.1
  · have e' : D.dl a = a := Subtype.ext e
    rw [e', Finset.pair_eq_singleton, Finset.sum_singleton, if_pos rfl, if_pos e, map_smul]
  · have e' : a ≠ D.dl a := fun h => e (congrArg Subtype.val h).symm
    rw [Finset.sum_pair e', if_pos rfl, if_pos (D.dn_dl a), if_neg e]
    show _ + D.kap (dV D.δ a.1) • F (dV D.δ a.1) = _
    rw [D.kap_d, map_smul, map_add, smul_add]

/-! ### the lift of the tropical points -/

/-- `φ` is the lift of `f`: `φ(a) = κ_a f(a')` for the label `a'` under `a` -/
def IsUp (φ : Lbl D.Q.cs → ℝ) (f : Lbl D.Q'.cs → ℝ) : Prop := ∀ a, φ a = D.kap a.1 * f (D.dn a)

theorem compat_iff {a b : Lbl D.Q.cs} : (D.dn a = D.dn b ∨ Compat D.Q'.chi (D.dn a).1 (D.dn b).1) ↔
    (a = b ∨ Compat D.Q.chi a.1 b.1) ∧ (D.dl a = b ∨ Compat D.Q.chi (D.dl a).1 b.1) := by
  have h := compatible_fibre D.hF D.hδ D.hδ2 D.hδ1 a.2 b.2 (D.dn a).2 (D.dn b).2 (D.dn_ray a) (D.dn_ray b)
  unfold compatibleEq at h
  simpa only [Subtype.ext_iff, dl] using h

/-- the lift of a tropical point -/
noncomputable def up0 (f : Lbl D.Q'.cs → ℝ) : Lbl D.Q.cs → ℝ := fun a => D.kap a.1 * f (D.dn a)

theorem up0_mem {f : Lbl D.Q'.cs → ℝ} (hf : f ∈ TT D.Q'.chi) : D.up0 f ∈ TT D.Q.chi := by
  refine ⟨fun a => mul_nonneg (D.kap_pos _).le (hf.1 _), fun a b ha hb hab => ?_⟩
  have h1 : f (D.dn a) ≠ 0 := fun h => ha (by simp [up0, h])
  have h2 : f (D.dn b) ≠ 0 := fun h => hb (by simp [up0, h])
  refine (D.compat_iff.1 ?_).1.resolve_left hab
  by_cases e : D.dn a = D.dn b
  · exact Or.inl e
  · exact Or.inr (hf.2 _ _ h1 h2 e)

/-- the lift `ι : X(W') → X(W)` -/
noncomputable def io (f : TT D.Q'.chi) : TT D.Q.chi := ⟨D.up0 f.1, D.up0_mem f.2⟩

theorem io_inj : Function.Injective D.io := fun f g h => Subtype.ext (funext fun a' => by
  obtain ⟨a, rfl⟩ := D.dn_surj a'
  have h1 := congrFun (congrArg Subtype.val h) a
  exact mul_left_cancel₀ (D.kap_pos a.1).ne' h1)

theorem io_range (φ : TT D.Q.chi) : (∃ f, D.io f = φ) ↔ ∀ a, φ.1 (D.dl a) = φ.1 a := by
  constructor
  · rintro ⟨f, rfl⟩ a
    show D.kap (dV D.δ a.1) * f.1 (D.dn (D.dl a)) = D.kap a.1 * f.1 (D.dn a)
    rw [D.kap_d, D.dn_dl]
  · intro h
    choose s hs using D.dn_surj
    have hval : ∀ a, φ.1 (s (D.dn a)) = φ.1 a := fun a => by
      rcases D.dn_orb (hs (D.dn a)) with e | e
      · exact congrArg φ.1 e.symm
      · exact (h _).symm.trans (congrArg φ.1 e.symm)
    have hk : ∀ a, D.kap (s (D.dn a)).1 = D.kap a.1 := fun a => by
      rcases D.dn_orb (hs (D.dn a)) with e | e
      · exact congrArg (fun b : Lbl D.Q.cs => D.kap b.1) e.symm
      · exact (D.kap_d _).symm.trans (congrArg (fun b : Lbl D.Q.cs => D.kap b.1) e.symm)
    refine ⟨⟨fun a' => (D.kap (s a').1)⁻¹ * φ.1 (s a'), fun a' => mul_nonneg (inv_nonneg.2 (D.kap_pos _).le) (φ.2.1 _), fun a' b' ha hb hab => ?_⟩, ?_⟩
    · have h1 : φ.1 (s a') ≠ 0 := fun e => ha (by simp [e])
      have h2 : φ.1 (s b') ≠ 0 := fun e => hb (by simp [e])
      have h3 : D.dn (s a') = D.dn (s b') ∨ Compat D.Q'.chi (D.dn (s a')).1 (D.dn (s b')).1 := D.compat_iff.2
        ⟨or_iff_not_imp_left.2 fun e => φ.2.2 _ _ h1 h2 e, or_iff_not_imp_left.2 fun e => φ.2.2 _ _ (by rw [h]; exact h1) h2 e⟩
      rw [hs, hs] at h3
      exact h3.resolve_left hab
    · refine Subtype.ext (funext fun a => ?_)
      show D.kap a.1 * ((D.kap (s (D.dn a)).1)⁻¹ * φ.1 (s (D.dn a))) = φ.1 a
      rw [hk, hval, mul_inv_cancel_left₀ (D.kap_pos _).ne']

/-! ### the clusters over a cluster, and the charts -/

/-- `c` is a list of the labels over the list `c'`, with the map `π` of the positions -/
structure Over (c : D.Q.B → D.Q.B →₀ ℝ) (c' : D.Q'.B → D.Q'.B →₀ ℝ) (π : D.Q.B → D.Q'.B) : Prop where
  up : Lists D.Q.chi c
  lo : Lists D.Q'.chi c'
  ray : ∀ i, OnRay D.δ D.Lm (c' (π i)) (c i)
  all : ∀ (j : D.Q'.B) (a : D.Q.B →₀ ℝ), a ∈ aPos D.Q.cs → OnRay D.δ D.Lm (c' j) a → ∃ i, c i = a

theorem over_ex {c' : D.Q'.B → D.Q'.B →₀ ℝ} (hc' : Lists D.Q'.chi c') : ∃ c π, D.Over c c' π := by
  classical
  obtain ⟨c, hc, him⟩ := list_of_cluster D.Q.cs D.Q.chi (LFOLD.clus_up D.hδ D.hδ2 D.hδ1 D.hF hc'.2)
  have hmem : ∀ a, (∃ i, c i = a) ↔ a ∈ aPos D.Q.cs ∧ ∃ j, OnRay D.δ D.Lm (c' j) a := fun a => by
    have h : a ∈ Finset.univ.image c ↔ a ∈ LFOLD.upS D.Q D.δ D.Q' D.Lm (Finset.univ.image c') := by rw [him]
    rw [LFOLD.mem_upS] at h
    simpa using h
  choose π hπ using fun i => ((hmem (c i)).1 ⟨i, rfl⟩).2
  exact ⟨c, π, hc, hc', hπ, fun j a ha hr => (hmem a).2 ⟨ha, j, hr⟩⟩

/-- the sum over the positions over `j`, for a linear map of the root -/
theorem Over.sum {D : FD} {c c' π} (h : D.Over c c' π) {X : Type} [AddCommGroup X] [Module ℝ X] (F : (D.Q.B →₀ ℝ) →ₗ[ℝ] X) (j : D.Q'.B) :
    ∑ i, (if π i = j then D.kap (c i) • F (c i) else 0) = F (D.Lm (c' j)) := by
  classical
  let l : D.Q.B → Lbl D.Q.cs := fun i => ⟨c i, mem_ap D.Q.cs D.Q.chi h.up i⟩
  let l' : D.Q'.B → Lbl D.Q'.cs := fun i => ⟨c' i, mem_ap D.Q'.cs D.Q'.chi h.lo i⟩
  have hl : Function.Injective l := fun i k e => h.up.1 (congrArg Subtype.val e)
  have hdn : ∀ i, D.dn (l i) = l' (π i) := fun i => D.dn_eq (h.ray i)
  have hiff : ∀ i, D.dn (l i) = l' j ↔ π i = j := fun i => by
    rw [hdn]; exact ⟨fun e => h.lo.1 (congrArg Subtype.val e), fun e => by rw [e]⟩
  rw [← D.fib_sum F (l' j)]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image l)) fun b _ hb => ?_]
  · rw [Finset.sum_image hl.injOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hiff]
    rfl
  · rw [if_neg]
    intro e
    have h1 := D.dn_ray b
    rw [e] at h1
    obtain ⟨i, hi⟩ := h.all j b.1 b.2 h1
    exact hb (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)

end FD
end CLFOLDOPP

namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FD
variable (D : FD)

theorem lev_eq {a : D.Q.B →₀ ℝ} {a' : D.Q'.B →₀ ℝ} (ha : a ∈ aPos D.Q.cs) (ha' : a' ∈ aPos D.Q'.cs) (hr : OnRay D.δ D.Lm a' a) :
    levIdx D.Q.chi a = levIdx D.Q'.chi a' := LFOLD.level_up D.hδ D.hδ2 D.hδ1 D.hF ha ha' hr

theorem ord_eq : D.Q'.chi.order = D.Q.chi.order := LFOLD.order_up D.hδ D.hF

theorem cox_eq : D.ψ (D.Q'.chi.prod true * D.Q'.chi.prod false) = D.Q.chi.prod true * D.Q.chi.prod false := LFOLD.cox_up D.hδ D.hF

/-- the operator of the window lift for a root of the level `l` -/
noncomputable def WL (P : CoxFactor) (θ l : ℕ) : (P.B →₀ ℝ) →ₗ[ℝ] (P.B →₀ ℝ) :=
  if l ≤ θ then LinearMap.id else -sig P ((P.chi.prod true * P.chi.prod false)⁻¹)

theorem WL_eq (P : CoxFactor) (θ : ℕ) (a : P.B →₀ ℝ) : F79.winLift P.chi θ a = WL P θ (levIdx P.chi a) a := by
  unfold F79.winLift WL; split_ifs <;> rfl

theorem WL_lm (θ l : ℕ) (v : D.Q'.B →₀ ℝ) : D.Lm (WL D.Q' θ l v) = WL D.Q θ l (D.Lm v) := by
  unfold WL
  split_ifs
  · rfl
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, D.hF.equivar, map_inv, D.cox_eq]

/-- the chart numbers of a cluster over a cluster -/
theorem col_up {c c' π} (h : D.Over c c' π) (b' : Lbl D.Q'.cs) (i : D.Q.B) :
    ∑ b : Lbl D.Q.cs, (if D.dn b = b' then D.kap b.1 * col D.Q.cs D.Q.chi c b.1 i else 0) = D.kap (c i) * col D.Q'.cs D.Q'.chi c' b'.1 (π i) := by
  classical
  obtain ⟨b0, hb0⟩ := D.dn_surj b'
  have hlb : ∀ b : Lbl D.Q.cs, D.dn b = b' → levIdx D.Q.chi b.1 = levIdx D.Q'.chi b'.1 := fun b e => by
    have := D.lev_eq b.2 (D.dn b).2 (D.dn_ray b)
    rwa [e] at this
  set θ := levIdx D.Q'.chi b'.1 + 1 with hθ
  have hind : ∀ d : D.Q.B → ℝ, ∑ i, d i • F79.winLift D.Q.chi θ (c i) = 0 → d = 0 := fun d hd => by
    have h1 := col_spec D.Q.cs D.Q.chi D.Q.irr h.up b0.1
    have h2 : b0.1 = ∑ i, (col D.Q.cs D.Q.chi c b0.1 i + d i) • F79.winLift D.Q.chi (levIdx D.Q.chi b0.1 + 1) (c i) := by
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← h1, hlb b0 hb0, hd, add_zero]
    have h3 := col_unique D.Q.cs D.Q.chi D.Q.irr h.up h2
    funext i
    have := congrFun h3 i
    simp only [Pi.zero_apply]
    linarith
  have e1 : D.Lm b'.1 = ∑ i, (D.kap (c i) * col D.Q'.cs D.Q'.chi c' b'.1 (π i)) • F79.winLift D.Q.chi θ (c i) := by
    conv_lhs => rw [col_spec D.Q'.cs D.Q'.chi D.Q'.irr h.lo b'.1]
    rw [map_sum]
    have hj : ∀ j, D.Lm (col D.Q'.cs D.Q'.chi c' b'.1 j • F79.winLift D.Q'.chi θ (c' j)) =
        ∑ i, (if π i = j then (D.kap (c i) * col D.Q'.cs D.Q'.chi c' b'.1 (π i)) • F79.winLift D.Q.chi θ (c i) else 0) := fun j => by
      rw [map_smul, WL_eq, WL_lm, ← h.sum (WL D.Q θ (levIdx D.Q'.chi (c' j))) j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases e : π i = j
      · subst e
        rw [if_pos rfl, if_pos rfl, WL_eq, D.lev_eq (mem_ap _ _ h.up i) (mem_ap _ _ h.lo _) (h.ray i), smul_smul, mul_comm]
      · rw [if_neg e, if_neg e, smul_zero]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  have e2 : D.Lm b'.1 = ∑ i, (∑ b : Lbl D.Q.cs, (if D.dn b = b' then D.kap b.1 * col D.Q.cs D.Q.chi c b.1 i else 0)) • F79.winLift D.Q.chi θ (c i) := by
    have h0 := D.fib_sum LinearMap.id b'
    simp only [LinearMap.id_apply] at h0
    rw [← h0]
    have hb : ∀ b : Lbl D.Q.cs, (if D.dn b = b' then D.kap b.1 • b.1 else 0) =
        ∑ i, (if D.dn b = b' then D.kap b.1 * col D.Q.cs D.Q.chi c b.1 i else 0) • F79.winLift D.Q.chi θ (c i) := fun b => by
      by_cases e : D.dn b = b'
      · simp only [if_pos e]
        have h1 := col_spec D.Q.cs D.Q.chi D.Q.irr h.up b.1
        rw [hlb b e] at h1
        have h2 := congrArg (fun v => D.kap b.1 • v) h1
        refine h2.trans ?_
        show D.kap b.1 • ∑ i, _ = _
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      · simp only [if_neg e, zero_smul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
  have h3 := hind (fun i => (∑ b : Lbl D.Q.cs, (if D.dn b = b' then D.kap b.1 * col D.Q.cs D.Q.chi c b.1 i else 0)) - D.kap (c i) * col D.Q'.cs D.Q'.chi c' b'.1 (π i))
    (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← e1, ← e2, sub_self])
  exact sub_eq_zero.1 (congrFun h3 i)

/-- **the chart rule**: `q_C(ι f)_i = κ_i q'_{C'}(f)_{π i}` for the cluster `C` over `C'` -/
theorem q_up {c c' π} (h : D.Over c c' π) {φ : Lbl D.Q.cs → ℝ} {f : Lbl D.Q'.cs → ℝ} (hφ : D.IsUp φ f) (i : D.Q.B) :
    q D.Q.chi c φ i = D.kap (c i) * q D.Q'.chi c' f (π i) := by
  classical
  show ∑ b, col D.Q.cs D.Q.chi c b.1 i * φ b = D.kap (c i) * ∑ b', col D.Q'.cs D.Q'.chi c' b'.1 (π i) * f b'
  rw [Finset.mul_sum]
  have h1 : ∀ b', D.kap (c i) * (col D.Q'.cs D.Q'.chi c' b'.1 (π i) * f b') =
      ∑ b : Lbl D.Q.cs, (if D.dn b = b' then col D.Q.cs D.Q.chi c b.1 i * φ b else 0) := fun b' => by
    rw [← mul_assoc, ← D.col_up h b' i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : D.dn b = b'
    · rw [if_pos e, if_pos e, hφ b, e]; ring
    · rw [if_neg e, if_neg e, zero_mul]
  rw [Finset.sum_congr rfl fun b' _ => h1 b', Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp

theorem io_up (f : TT D.Q'.chi) : D.IsUp (D.io f).1 f.1 := fun _ => rfl

/-! ### the opposite colouring -/

/-- the same factor with the opposite colouring -/
def opF (P : CoxFactor) : CoxFactor := { P with chi := QGFan.op P.chi }

/-- the same folding with the opposite colourings -/
def op : FD where
  Q := opF D.Q
  δ := D.δ
  Q' := opF D.Q'
  orb := D.orb
  Lm := D.Lm
  ψ := D.ψ
  hδ := ⟨D.hδ.1, fun i => congrArg not (D.hδ.2 i)⟩
  hδ2 := D.hδ2
  hδ1 := D.hδ1
  hF :=
    { orb_cover := D.hF.orb_cover
      orb_ne := D.hF.orb_ne
      orb_eq := D.hF.orb_eq
      orb_inj := D.hF.orb_inj
      lm_inj := D.hF.lm_inj
      lm_range := D.hF.lm_range
      lm_simple := D.hF.lm_simple
      psi_inj := D.hF.psi_inj
      psi_range := D.hF.psi_range
      equivar := D.hF.equivar
      colour := fun b i hi => congrArg not (D.hF.colour b i hi) }

theorem op_isUp {φ : Lbl D.Q.cs → ℝ} {f : Lbl D.Q'.cs → ℝ} (h : D.IsUp φ f) : D.op.IsUp φ f := fun a => by
  have : D.op.dn a = D.dn a := D.op.dn_eq (D.dn_ray a)
  rw [this]
  exact h a

theorem op_over {c c' π} (h : D.Over c c' π) : D.op.Over c c' π :=
  ⟨(lists_op D.Q.cs D.Q.chi).2 h.up, (lists_op D.Q'.cs D.Q'.chi).2 h.lo, h.ray, h.all⟩

/-- the chart rule for the opposite colouring -/
theorem q_op {c c' π} (h : D.Over c c' π) {φ : Lbl D.Q.cs → ℝ} {f : Lbl D.Q'.cs → ℝ} (hφ : D.IsUp φ f) (i : D.Q.B) :
    q (QGFan.op D.Q.chi) c φ i = D.kap (c i) * q (QGFan.op D.Q'.chi) c' f (π i) :=
  D.op.q_up (D.op_over h) (D.op_isUp hφ) i

/-- the name of the chart over a chart -/
noncomputable def ov {c c' π} (h : D.Over c c' π) (s : Finset D.Q'.B) : CLHALF.Idx D.Q.chi := (⟨c, h.up⟩, Finset.univ.filter fun i => π i ∈ s)

/-- **the flat charts**: `w_C(ι x, ι y)_i = κ_i w'_{C'}(x, y)_{π i}` -/
theorem wm_up {c c' π} (h : D.Over c c' π) (s : Finset D.Q'.B) (z : TT D.Q'.chi × TT D.Q'.chi) (i : D.Q.B) :
    wm D.Q.chi (D.ov h s) (D.io z.1, D.io z.2) i = (D.kap (c i) : ℂ) * wm D.Q'.chi (⟨c', h.lo⟩, s) z (π i) := by
  show ((q D.Q.chi c (D.io z.1).1 i : ℝ) : ℂ) + ((q (QGFan.op D.Q.chi) c (D.io z.2).1 i : ℝ) : ℂ) * Complex.I =
    (D.kap (c i) : ℂ) * (((q D.Q'.chi c' z.1.1 (π i) : ℝ) : ℂ) + ((q (QGFan.op D.Q'.chi) c' z.2.1 (π i) : ℝ) : ℂ) * Complex.I)
  rw [D.q_up h (D.io_up z.1), D.q_op h (D.io_up z.2)]
  push_cast; ring

theorem Ut_up {c c' π} (h : D.Over c c' π) (s : Finset D.Q'.B) {z : TT D.Q'.chi × TT D.Q'.chi} (hz : z ∈ Ut D.Q'.chi (⟨c', h.lo⟩, s)) :
    (D.io z.1, D.io z.2) ∈ Ut D.Q.chi (D.ov h s) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 : π i ∈ s := (Finset.mem_filter.1 hi).2
    have h2 : D.dn (lab h.up i) = lab h.lo (π i) := D.dn_eq (h.ray i)
    show 0 < D.kap (c i) * z.2.1 (D.dn (lab h.up i))
    rw [h2]
    exact mul_pos (D.kap_pos _) (hz.1 _ h1)
  · have h1 : π i ∉ s := fun e => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
    show 0 < q D.Q.chi c (D.io z.1).1 i
    rw [D.q_up h (D.io_up z.1)]
    exact mul_pos (D.kap_pos _) (hz.2 _ h1)

/-! ### the projection -/

/-- the embedding `V'_ℂ → V_ℂ` -/
noncomputable def LC : VC D.Q'.cs →ₗ[ℝ] VC D.Q.cs := (toVC D.Q.cs).toLinearMap ∘ₗ D.Lm.prodMap D.Lm ∘ₗ (toVC D.Q'.cs).symm.toLinearMap

theorem LC_to (v : (D.Q'.B →₀ ℝ) × (D.Q'.B →₀ ℝ)) : D.LC (toVC D.Q'.cs v) = toVC D.Q.cs (D.Lm v.1, D.Lm v.2) := by
  unfold LC; simp

theorem lm_xv (a : D.Q'.B →₀ ℝ) : D.Lm (xv D.Q'.chi a) = xv D.Q.chi (D.Lm a) := by
  have h1 := (F44.Bridge.xv_eq_iff D.Q'.cs D.Q'.chi a (xv D.Q'.chi a)).1 rfl
  refine ((F44.Bridge.xv_eq_iff D.Q.cs D.Q.chi _ _).2 ?_).symm
  have h2 := D.hF.equivar (D.Q'.chi.prod true * D.Q'.chi.prod false) (xv D.Q'.chi a)
  rw [D.cox_eq] at h2
  have h3 := congrArg D.Lm h1
  rw [map_sub] at h3
  exact (congrArg (fun v => D.Lm (xv D.Q'.chi a) - v) h2.symm).trans h3

variable {k : (D.Q.B →₀ ℝ) → ZMod (2 * (D.Q.chi.order + 2))} {ω : D.Q.B → D.Q.B →₀ ℝ} (hω : IsFundamentalWeights D.Q.M ω) (hk : IsDecoration D.Q.cs D.Q.chi k)
variable {k' : (D.Q'.B →₀ ℝ) → ZMod (2 * (D.Q'.chi.order + 2))} {ω' : D.Q'.B → D.Q'.B →₀ ℝ} (hω' : IsFundamentalWeights D.Q'.M ω') (hk' : IsDecoration D.Q'.cs D.Q'.chi k')

include hk hk' in
/-- the image of a ray is the weighted sum of the rays over it -/
theorem ray_sum {c c' π} (h : D.Over c c' π) (e : Bool) (r : D.Q'.G) (j : D.Q'.B) :
    (D.Lm.prodMap D.Lm) (xiRay D.Q'.chi k' ⟨e, ⟨c' j, sig D.Q' r (xv D.Q'.chi (c' j))⟩⟩) =
      ∑ i, (if π i = j then D.kap (c i) • xiRay D.Q.chi k ⟨e, ⟨c i, sig D.Q (D.ψ r) (xv D.Q.chi (c i))⟩⟩ else 0) := by
  classical
  have a' := F79.Rays.xiAngle_of_isDecoration D.Q'.cs D.Q'.irr D.Q'.chi k' hk' e ⟨c' j, sig D.Q' r (xv D.Q'.chi (c' j))⟩ (mem_ap _ _ h.lo j)
  set A := xiAngle D.Q'.chi k' ⟨e, ⟨c' j, sig D.Q' r (xv D.Q'.chi (c' j))⟩⟩ with hA
  let F0 : (D.Q.B →₀ ℝ) →ₗ[ℝ] (D.Q.B →₀ ℝ) := sig D.Q (D.ψ r) ∘ₗ CLJUMP.X D.Q.cs D.Q.chi
  let F : (D.Q.B →₀ ℝ) →ₗ[ℝ] (D.Q.B →₀ ℝ) × (D.Q.B →₀ ℝ) := (Real.cos A • F0).prod (Real.sin A • F0)
  have hs := h.sum F j
  have h1 : (D.Lm.prodMap D.Lm) (xiRay D.Q'.chi k' ⟨e, ⟨c' j, sig D.Q' r (xv D.Q'.chi (c' j))⟩⟩) = F (D.Lm (c' j)) := by
    unfold xiRay
    rw [LinearMap.prodMap_apply, map_smul, map_smul, D.hF.equivar, D.lm_xv]
    rfl
  rw [h1, ← hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e1 : π i = j
  · rw [if_pos e1, if_pos e1]
    have a1 := F79.Rays.xiAngle_of_isDecoration D.Q.cs D.Q.irr D.Q.chi k hk e ⟨c i, sig D.Q (D.ψ r) (xv D.Q.chi (c i))⟩ (mem_ap _ _ h.up i)
    have h2 : levIdx D.Q.chi (c i) = levIdx D.Q'.chi (c' j) := by
      rw [← e1]; exact D.lev_eq (mem_ap _ _ h.up i) (mem_ap _ _ h.lo _) (h.ray i)
    have h3 : xiAngle D.Q.chi k ⟨e, ⟨c i, sig D.Q (D.ψ r) (xv D.Q.chi (c i))⟩⟩ = A := by
      rw [a1, a', ← D.ord_eq]
      simp only [h2]
    unfold xiRay
    rw [h3]
    rfl
  · rw [if_neg e1, if_neg e1]

include hω hk hω' hk' in
theorem trans_up {a a' πa b b' πb} (ha : D.Over a a' πa) (hb : D.Over b b' πb) {r : D.Q'.G} (hr : IsTrans D.Q'.chi a' b' r) :
    IsTrans D.Q.chi a b (D.ψ r) := by
  classical
  obtain ⟨r', hr'⟩ := ROTCM.u1e D.Q'.B D.Q'.G D.Q'.M D.Q'.cs D.Q'.irr D.Q'.chi ω' hω' k' hk' _ _ ha.lo.2 hb.lo.2
  have e := trans_uniq D.Q'.cs D.Q'.chi D.Q'.irr ha.lo hb.lo hr (sheet_trans D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' ha.lo hb.lo hr')
  subst e
  refine sheet_trans D.Q.cs D.Q.chi D.Q.irr hω hk ha.up hb.up fun x hx y hy => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  exact LFOLD.mix_up D.hδ D.hδ2 D.hδ1 D.hF hω hk hω' hk' (mem_ap _ _ ha.up i) (mem_ap _ _ ha.lo _) (ha.ray i) (mem_ap _ _ hb.up j) (mem_ap _ _ hb.lo _) (hb.ray j) r
    (hr' _ (Finset.mem_image_of_mem a' (Finset.mem_univ (πa i))) _ (Finset.mem_image_of_mem b' (Finset.mem_univ (πb j))))

include hk hk' in
theorem pt_up {a a' πa b b' πb} (ha : D.Over a a' πa) (hb : D.Over b b' πb) (g r : D.Q'.G) (y x : D.Q'.B → ℝ) :
    (D.Lm.prodMap D.Lm) (CLSTAB.act D.Q'.cs g (pt D.Q'.cs D.Q'.chi k' a' b' r y x)) =
      CLSTAB.act D.Q.cs (D.ψ g) (pt D.Q.cs D.Q.chi k a b (D.ψ r) (fun i => D.kap (a i) * y (πa i)) (fun i => D.kap (b i) * x (πb i))) := by
  classical
  have key : ∀ {c c' π} (h : D.Over c c' π) (e : Bool) (s : D.Q'.G) (t : D.Q'.B → ℝ),
      ∑ j, t j • (D.Lm.prodMap D.Lm) (xiRay D.Q'.chi k' ⟨e, ⟨c' j, sig D.Q' s (xv D.Q'.chi (c' j))⟩⟩) =
        ∑ i, (D.kap (c i) * t (π i)) • xiRay D.Q.chi k ⟨e, ⟨c i, sig D.Q (D.ψ s) (xv D.Q.chi (c i))⟩⟩ := fun {c c' π} h e s t => by
    simp only [D.ray_sum hk hk' h e s, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (π i)]
    · rw [if_pos rfl, smul_smul, mul_comm]
    · intro j _ hj; rw [if_neg fun e => hj e.symm, smul_zero]
    · simp
  rw [act_pt, act_pt, map_add, map_sum, map_sum]
  simp only [map_smul]
  have h1 := key ha false g y
  have h2 := key hb true (g * r) x
  rw [map_mul] at h2
  exact congrArg₂ (· + ·) h1 h2

theorem toT_up {b b' πb} (hb : D.Over b b' πb) (x : D.Q'.B → ℝ) :
    D.IsUp (toT D.Q.cs (vec b fun i => D.kap (b i) * x (πb i))) (toT D.Q'.cs (vec b' x)) := fun l => by
  show vec b _ l.1 = D.kap l.1 * vec b' x (D.dn l).1
  by_cases h : ∃ i, b i = l.1
  · obtain ⟨i, hi⟩ := h
    have h1 : (D.dn l).1 = b' (πb i) := congrArg Subtype.val (D.dn_eq (a := l) (a' := ⟨b' (πb i), mem_ap _ _ hb.lo _⟩) (by rw [← hi]; exact hb.ray i))
    rw [h1, ← hi, vec_apply hb.up.1, vec_apply hb.lo.1]
  · push Not at h
    rw [vec_out _ h, vec_out, mul_zero]
    intro j hj
    have h1 := D.dn_ray l
    rw [← hj] at h1
    obtain ⟨i, hi⟩ := hb.all j l.1 l.2 h1
    exact h i hi

variable {p : VC D.Q.cs → (D.Q.B → ℝ) × (D.Q.B → ℝ)} (hp : IsForget D.Q.cs D.Q.chi k p)
variable {p' : VC D.Q'.cs → (D.Q'.B → ℝ) × (D.Q'.B → ℝ)} (hp' : IsForget D.Q'.cs D.Q'.chi k' p')

/-- the lift of the pairs -/
noncomputable def io2 (z : TT D.Q'.chi × TT D.Q'.chi) : TT D.Q.chi × TT D.Q.chi := (D.io z.1, D.io z.2)

include hω hk hω' hk' hp hp' in
/-- **the projections agree**: `Π(z) = (ι × ι)(Π'(z))` for `z` in `V'_ℂ` -/
theorem PP_up (e : VC D.Q'.cs) : PP D.Q.cs D.Q.chi D.Q.irr p (D.LC e) = D.io2 (PP D.Q'.cs D.Q'.chi D.Q'.irr p' e) := by
  obtain ⟨g, a', b', r, y, x, ha', hb', hr, hy, hx, rfl⟩ := cover D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' e
  obtain ⟨a, πa, ha⟩ := D.over_ex ha'
  obtain ⟨b, πb, hb⟩ := D.over_ex hb'
  have hy2 : ∀ i, 0 ≤ D.kap (a i) * y (πa i) := fun i => mul_nonneg (D.kap_pos _).le (hy _)
  have hx2 : ∀ i, 0 ≤ D.kap (b i) * x (πb i) := fun i => mul_nonneg (D.kap_pos _).le (hx _)
  have e1 := forget_eq D.Q'.cs D.Q'.chi D.Q'.irr hp' ha' hb' hr hy hx (g := g)
  have e2 := forget_eq D.Q.cs D.Q.chi D.Q.irr hp ha.up hb.up (D.trans_up hω hk hω' hk' ha hb hr) hy2 hx2 (g := D.ψ g)
  have e3 : D.LC (toVC D.Q'.cs (CLSTAB.act D.Q'.cs g (pt D.Q'.cs D.Q'.chi k' a' b' r y x))) =
      toVC D.Q.cs (CLSTAB.act D.Q.cs (D.ψ g) (pt D.Q.cs D.Q.chi k a b (D.ψ r) (fun i => D.kap (a i) * y (πa i)) (fun i => D.kap (b i) * x (πb i)))) := by
    rw [D.LC_to, ← D.pt_up hk hk' ha hb]; rfl
  rw [e3]
  rw [PP_eq D.Q'.cs D.Q'.chi D.Q'.irr p', ← q_toT D.Q'.cs D.Q'.chi hb', ← q_toT D.Q'.cs D.Q'.chi ha'] at e1
  rw [PP_eq D.Q.cs D.Q.chi D.Q.irr p, ← q_toT D.Q.cs D.Q.chi hb.up, ← q_toT D.Q.cs D.Q.chi ha.up] at e2
  have l1 := q_inj D.Q'.cs D.Q'.chi D.Q'.irr (lists_O D.Q'.cs D.Q'.chi) (ψ := ⟨_, (toT_mem D.Q'.cs D.Q'.chi hb' hx).1⟩) (congrArg Prod.fst e1)
  have l2 := q_inj D.Q'.cs D.Q'.chi D.Q'.irr (lists_O D.Q'.cs D.Q'.chi) (ψ := ⟨_, (toT_mem D.Q'.cs D.Q'.chi ha' hy).1⟩) (congrArg Prod.snd e1)
  have l3 := q_inj D.Q.cs D.Q.chi D.Q.irr (lists_O D.Q.cs D.Q.chi) (ψ := ⟨_, (toT_mem D.Q.cs D.Q.chi hb.up hx2).1⟩) (congrArg Prod.fst e2)
  have l4 := q_inj D.Q.cs D.Q.chi D.Q.irr (lists_O D.Q.cs D.Q.chi) (ψ := ⟨_, (toT_mem D.Q.cs D.Q.chi ha.up hy2).1⟩) (congrArg Prod.snd e2)
  unfold io2
  refine Prod.ext ?_ ?_
  · rw [l1, l3]; exact Subtype.ext (funext fun l => D.toT_up hb x l)
  · rw [l2, l4]; exact Subtype.ext (funext fun l => D.toT_up ha y l)

end FD
end CLFOLDOPP

open Topology Filter
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem pr_apply (u : B →₀ ℝ) (z : B → ℂ) : pr M u z = ∑ i, ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ) * z i := by
  simp [pr]

theorem form_sum (u v : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M u v = ∑ i, F16.CoxeterMatrix.geometricForm M u (simpleRoot i) * v i := by
  have h : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
    ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem pr_vc (u : B →₀ ℝ) (v : (B →₀ ℝ) × (B →₀ ℝ)) :
    pr M u (vc cs (toVC cs v)) = ((F16.CoxeterMatrix.geometricForm M u v.1 : ℝ) : ℂ) + ((F16.CoxeterMatrix.geometricForm M u v.2 : ℝ) : ℂ) * Complex.I := by
  rw [pr_apply, form_sum u v.1, form_sum u v.2]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ * ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I) = _
  ring

/-- the coordinates as a homeomorphism -/
noncomputable def vcH : VC cs ≃ₜ (B → ℂ) := (cxH : (B → ℝ) × (B → ℝ) ≃ₜ (B → ℂ))

theorem vcH_apply (e : VC cs) : vcH cs e = vc cs e := rfl

/-- a root form does not vanish at a regular point -/
theorem pr_ne {u : B →₀ ℝ} (hu : u ∈ roots cs) {e : VC cs} (he : e ∈ Reg cs) : pr M u (vc cs e) ≠ 0 := by
  obtain ⟨g, i, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [pr_vc]
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have key : ∀ y : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (σ g (simpleRoot i)) y = 0 → σ (g * cs.simple i * g⁻¹) y = y := fun y hy => by
    have h3 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (σ g⁻¹ y) = 0 := by
      rw [← hy, ← F16.Glue.geometricForm_geometricRepresentation cs g (simpleRoot i) (σ g⁻¹ y), ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
    have h4 : σ (cs.simple i) (σ g⁻¹ y) = σ g⁻¹ y := by
      rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, h3]; simp
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h4, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
  refine he (g * cs.simple i * g⁻¹) ((cs.isReflection_simple i).conj g) ?_
  rw [smul_toVC]
  congr 1
  exact Prod.ext (key _ h1) (key _ h2)

theorem isOpen_reg : IsOpen (Reg cs) := by
  have h : Reg cs = ⋂ t : W, {e | cs.IsReflection t → t • e ≠ e} := by ext e; simp [Reg]
  rw [h]
  refine isOpen_iInter_of_finite fun t => ?_
  by_cases ht : cs.IsReflection t
  · have : {e : VC cs | cs.IsReflection t → t • e ≠ e} = {e | t • e ≠ e} := by ext e; simp [ht]
    rw [this]
    exact isOpen_ne_fun (cont_smul cs t) continuous_id
  · have : {e : VC cs | cs.IsReflection t → t • e ≠ e} = Set.univ := by ext e; simp [ht]
    rw [this]; exact isOpen_univ

/-! ### a solution with the gradient 0 at a point is 0 near the point -/

theorem fd_expand (f : (B → ℂ) → ℂ) (z w : B → ℂ) : fderiv ℂ f z w = ∑ k, w k * fderiv ℂ f z (Pi.single k 1) := by
  have h : w = ∑ k, w k • (Pi.single k 1 : B → ℂ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem sol_zero {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f z₀) (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z₀ ≠ 0) (h0 : fderiv ℂ f z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  classical
  have ha : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f z := hf.1.eventually_analyticAt
  have hb : ∀ᶠ z in 𝓝 z₀, ∀ u : Lbl cs, IsNonneg u.1 → ‖pr M u.1 z₀‖ / 2 ≤ ‖pr M u.1 z‖ := by
    rw [eventually_all]
    intro u
    by_cases hu : IsNonneg u.1
    · have h1 : Tendsto (fun z => ‖pr M u.1 z‖) (𝓝 z₀) (𝓝 ‖pr M u.1 z₀‖) := ((pr M u.1).continuous.norm).tendsto _
      have h2 : ‖pr M u.1 z₀‖ / 2 < ‖pr M u.1 z₀‖ := half_lt_self (norm_pos_iff.2 (hz u hu))
      exact (h1.eventually (lt_mem_nhds h2)).mono fun z h _ => h.le
    · exact Eventually.of_forall fun z h => absurd h hu
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ha.and (hb.and hf.2))
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun z hzb => ?_⟩
  set v := z - z₀ with hv
  let γ : ℝ → B → ℂ := fun t => z₀ + (t : ℂ) • v
  have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z₀ ε := fun t ht => by
    rw [mem_ball_iff_norm] at hzb ⊢
    show ‖z₀ + (t : ℂ) • v - z₀‖ < ε
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hzb
  let y : ℝ → B → ℂ := fun t i => fderiv ℂ f (γ t) (Pi.single i 1)
  let y' : ℝ → B → ℂ := fun t i => fderiv ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) v
  have hγd : ∀ t, HasDerivAt γ v t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.smul_const v).const_add z₀
    rw [one_smul] at h2
    exact h2
  have hyd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (y' t) t := fun t ht => hasDerivAt_pi.2 fun i => by
    have h1 : AnalyticAt ℂ f (γ t) := (hball _ (hγ t ht)).1
    have h2 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) := (h1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    exact (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγd t)
  let K : ℝ := ∑ i : B, ∑ u : Lbl cs, ‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖y' t‖ ≤ K * ‖y t‖ + 0 := fun t ht => by
    have hsum0 : ∀ i : B, 0 ≤ ∑ u : Lbl cs, ‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖ := fun i =>
      Finset.sum_nonneg fun u _ => by positivity
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hsum0 i
    rw [add_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := ((hball _ (hγ t ht)).2.2).1 v (Pi.single i 1)
    show ‖fderiv ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) v‖ ≤ _
    rw [h1]
    have h2 : ∀ u : Lbl cs, ‖(if IsNonneg u.1 then pr M u.1 v * pr M u.1 (Pi.single i 1) / pr M u.1 (γ t) * fderiv ℂ f (γ t) (cv u.1) else 0)‖ ≤
        (‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖) * ‖y t‖ := fun u => by
      by_cases hu : IsNonneg u.1
      · rw [if_pos hu, norm_mul, norm_div, norm_mul, div_eq_mul_inv, mul_assoc (_ * _ * _) _ ‖y t‖]
        have h3 : ‖fderiv ℂ f (γ t) (cv u.1)‖ ≤ (∑ k, ‖cv u.1 k‖) * ‖y t‖ := by
          rw [fd_expand, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y t) k) (norm_nonneg _)
        have h4 : ‖pr M u.1 (γ t)‖⁻¹ ≤ (‖pr M u.1 z₀‖ / 2)⁻¹ := inv_anti₀ (half_pos (norm_pos_iff.2 (hz u hu))) ((hball _ (hγ t ht)).2.1 u hu)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h3 (norm_nonneg _) (by positivity)
      · rw [if_neg hu, norm_zero]; positivity
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => h2 u).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i : B => ∑ u : Lbl cs, ‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖) (fun i _ => hsum0 i) (Finset.mem_univ i)) (norm_nonneg _)
  have hy0 : y 0 = 0 := funext fun i => by
    show fderiv ℂ f (γ 0) (Pi.single i 1) = 0
    have : γ 0 = z₀ := by simp [γ]
    rw [this, h0]; rfl
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := y') (δ := 0) (K := K) (ε := 0) (a := 0) (b := 1)
    (fun t ht => (hyd t ht).continuousAt.continuousWithinAt) (fun t ht => (hyd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by rw [hy0, norm_zero])
    (fun t ht => hK t ⟨ht.1, ht.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hg
  have hy1 : y 1 = 0 := norm_le_zero_iff.1 hg
  have hγ1 : γ 1 = z := by simp [γ, hv]
  have hfz : fderiv ℂ f z = 0 := by
    ext w
    rw [fd_expand]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hy1 k
    simp only [y, hγ1] at this
    rw [this]; simp
  have h5 := (hball z hzb).2.2.2
  rw [hfz] at h5
  have h6 : ((χ.order : ℂ) + 2) / 2 ≠ 0 := by
    have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))
    exact div_ne_zero this two_ne_zero
  exact (mul_eq_zero.1 h5.symm).resolve_left h6

/-- a linear combination of solutions is a solution -/
theorem sol_comb {f : (B → ℂ) → ℂ} {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f z₀) (hG : ∀ i, IsSol cs χ (fun z => G z i) z₀) (c : B → ℂ) :
    IsSol cs χ (fun z => f z - ∑ i, c i * G z i) z₀ ∧ ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f z - ∑ i, c i * G z i) z = fderiv ℂ f z - ∑ i, c i • fderiv ℂ (fun z => G z i) z := by
  have hd : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f z - ∑ i, c i * G z i) z = fderiv ℂ f z - ∑ i, c i • fderiv ℂ (fun z => G z i) z := by
    filter_upwards [hf.1.eventually_analyticAt, eventually_all.2 fun i => (hG i).1.eventually_analyticAt] with z h1 h2
    have h3 : HasFDerivAt (fun z => ∑ i, c i * G z i) (∑ i, c i • fderiv ℂ (fun z => G z i) z) z :=
      HasFDerivAt.fun_sum fun i _ => (h2 i).differentiableAt.hasFDerivAt.const_mul (c i)
    exact (h1.differentiableAt.hasFDerivAt.sub h3).fderiv
  refine ⟨⟨hf.1.sub (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hG i).1), ?_⟩, hd⟩
  filter_upwards [hd.eventually_nhds, hf.1.eventually_analyticAt, eventually_all.2 fun i => (hG i).1.eventually_analyticAt, hf.2, eventually_all.2 fun i => (hG i).2] with z h1 h2 h3 h4 h5
  have h1z := h1.self_of_nhds
  constructor
  · intro ξ η
    have h6 : (fun w => fderiv ℂ (fun z => f z - ∑ i, c i * G z i) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f w η - ∑ i, c i * fderiv ℂ (fun z => G z i) w η := by
      filter_upwards [h1] with w hw
      rw [hw]; simp
    have h7 : HasFDerivAt (fun w => fderiv ℂ f w η - ∑ i, c i * fderiv ℂ (fun z => G z i) w η)
        (fderiv ℂ (fun w => fderiv ℂ f w η) z - ∑ i, c i • fderiv ℂ (fun w => fderiv ℂ (fun z => G z i) w η) z) z := by
      refine HasFDerivAt.sub ?_ (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.const_mul ?_ (c i))
      · exact ((h2.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt
      · exact (((h3 i).fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt
    rw [h6.fderiv_eq, h7.fderiv, h1z]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h4.1 ξ η]
    simp only [(h5 _).1 ξ η, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsNonneg u.1
    · simp only [if_pos hu]; rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [if_neg hu]; simp
  · rw [h1z]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h4.2]
    simp only [(h5 _).2]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- the derivative of a map to `B → ℂ`, by coordinates -/
theorem fd_coord {A : Type} [Fintype A] {G : (A → ℂ) → B → ℂ} {z : A → ℂ} (hG : ∀ i, DifferentiableAt ℂ (fun z => G z i) z) (w : A → ℂ) (i : B) :
    fderiv ℂ G z w i = fderiv ℂ (fun z => G z i) z w := by
  have h1 : HasFDerivAt G (ContinuousLinearMap.pi fun i => fderiv ℂ (fun z => G z i) z) z := hasFDerivAt_pi.2 fun i => (hG i).hasFDerivAt
  rw [h1.fderiv]; rfl

/-- **the solutions near a regular point are the combinations of `|B|` solutions with independent gradients** -/
theorem sol_span {f : (B → ℂ) → ℂ} {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z₀ ≠ 0) (hf : IsSol cs χ f z₀) (hG : ∀ i, IsSol cs χ (fun z => G z i) z₀)
    (hinv : (fderiv ℂ G z₀).IsInvertible) : ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * G z i := by
  obtain ⟨E, hE⟩ := hinv
  let c : B → ℂ := fun i => fderiv ℂ f z₀ (E.symm (Pi.single i 1))
  obtain ⟨h1, h2⟩ := sol_comb cs χ hf hG c
  refine ⟨c, (sol_zero cs χ h1 hz ?_).mono fun z h => sub_eq_zero.1 h⟩
  rw [h2.self_of_nhds]
  ext w
  have h3 : w = ∑ i, (E w i) • E.symm (Pi.single i 1) := by
    apply E.injective
    rw [map_sum]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have h4 : ∀ i, fderiv ℂ (fun z => G z i) z₀ w = E w i := fun i => by
    rw [← fd_coord (fun i => (hG i).1.differentiableAt) w i, ← hE]; rfl
  have h5 : fderiv ℂ f z₀ w = ∑ i, c i * E w i := by
    have h6 := congrArg (fderiv ℂ f z₀) h3
    rw [map_sum] at h6
    refine h6.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
  rw [h5, sub_self]; rfl

end Gen
end CLFOLDOPP

open Topology Filter
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

section Flow
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- multiplication by `e^s` on `V_ℂ` -/
noncomputable def mv (s : ℂ) (e : VC cs) : VC cs := Real.exp s.re • zc cs s.im e

theorem vc_mv (s : ℂ) (e : VC cs) : vc cs (mv cs s e) = Complex.exp s • vc cs e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  funext i
  have h1 : mv cs s (toVC cs v) = toVC cs (Real.exp s.re • ROTCM.rotL B s.im v) := by
    unfold mv zc; rw [LinearEquiv.symm_apply_apply, map_smul]
  rw [h1, ROTCM.rotL_apply, Complex.exp_eq_exp_re_mul_sin_add_cos]
  show ((Real.exp s.re * (_ : ℝ) : ℝ) : ℂ) + ((Real.exp s.re * (_ : ℝ) : ℝ) : ℂ) * Complex.I = _ * ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I)
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(Complex.exp (s.re : ℂ)) * Complex.sin (s.im : ℂ) * (v.2 i : ℂ)) * Complex.I_mul_I

theorem mv_smul (g : W) (s : ℂ) (e : VC cs) : g • mv cs s e = mv cs s (g • e) := by
  unfold mv
  rw [CLCHART.smul_eq, map_smul, ← CLCHART.smul_eq, smul_zc]

theorem vc_inj {e e' : VC cs} (h : vc cs e = vc cs e') : e = e' := (vcH cs).injective h

theorem mv_inj {s : ℂ} {e e' : VC cs} (h : mv cs s e = mv cs s e') : e = e' := vc_inj cs (by
  have h1 := congrArg (vc cs) h
  rw [vc_mv, vc_mv] at h1
  exact smul_right_injective _ (Complex.exp_ne_zero s) h1)

theorem reg_mv {s : ℂ} {e : VC cs} (h : e ∈ Reg cs) : mv cs s e ∈ Reg cs := fun t ht he =>
  h t ht (mv_inj cs (by rw [← mv_smul, he]))

theorem mv_zero (e : VC cs) : mv cs 0 e = e := vc_inj cs (by rw [vc_mv]; simp)

theorem mv_add (s t : ℂ) (e : VC cs) : mv cs (s + t) e = mv cs s (mv cs t e) := vc_inj cs (by
  rw [vc_mv, vc_mv, vc_mv, Complex.exp_add, mul_smul])

theorem mv_pi (e : VC cs) : mv cs (Real.pi * Complex.I) e = -e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  unfold mv
  have h1 : ((Real.pi : ℂ) * Complex.I).re = 0 := by simp
  have h2 : ((Real.pi : ℂ) * Complex.I).im = Real.pi := by simp
  rw [h1, h2, Real.exp_zero, one_smul, zc_neg cs v Real.cos_pi Real.sin_pi, map_neg]

theorem mv_cont : Continuous fun z : ℂ × VC cs => mv cs z.1 z.2 := by
  have h : (fun z : ℂ × VC cs => mv cs z.1 z.2) = fun z => (vcH cs).symm (Complex.exp z.1 • vcH cs z.2) := by
    funext z
    rw [Homeomorph.eq_symm_apply]
    exact vc_mv cs z.1 z.2
  rw [h]
  exact (vcH cs).symm.continuous.comp ((Complex.continuous_exp.comp continuous_fst).smul ((vcH cs).continuous.comp continuous_snd))

/-- multiplication by `e^s` on the orbit space -/
noncomputable def mo (s : ℂ) : Orb cs → Orb cs := Quotient.map' (fun e : Reg cs => ⟨mv cs s e.1, reg_mv cs e.2⟩) fun a b h => by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, Subtype.ext ((mv_smul cs g s b.1).trans (congrArg (mv cs s) (congrArg Subtype.val hg)))⟩

theorem mo_oc (s : ℂ) (e : Reg cs) : mo cs s (oc cs e) = oc cs ⟨mv cs s e.1, reg_mv cs e.2⟩ := rfl

theorem oc_surj (x : Orb cs) : ∃ e, oc cs e = x := Quotient.exists_rep x

theorem oc_eq {e e' : Reg cs} : oc cs e = oc cs e' ↔ ∃ g : W, g • e'.1 = e.1 := by
  unfold oc
  rw [Quotient.eq'']
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩

instance : ContinuousConstSMul W (Reg cs) := ⟨fun g => ((cont_smul cs g).comp continuous_subtype_val).subtype_mk _⟩

theorem oc_quot : IsOpenQuotientMap (oc cs) := MulAction.isOpenQuotientMap_quotientMk

theorem oc_cont : Continuous (oc cs) := (oc_quot cs).continuous

theorem mo_cont : Continuous fun z : ℂ × Orb cs => mo cs z.1 z.2 := by
  have h := (IsOpenQuotientMap.id (X := ℂ)).prodMap (oc_quot cs)
  rw [h.isQuotientMap.continuous_iff]
  refine (oc_cont cs).comp ?_
  exact ((mv_cont cs).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable (Φ : Orb cs ≃ₜ CS χ)

/-- the flow of the Euler field, carried over by `Φ` -/
noncomputable def fl (s : ℂ) (p : CS χ) : CS χ := Φ (mo cs (2 / ((χ.order : ℂ) + 2) * s) (Φ.symm p))

theorem hh : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))

/-- **the flow of `Φ` is the flow of the Euler field** -/
theorem fl_flow (hΦ : IsPer cs χ Φ) : IsFlow (Ut χ) (wm χ) (CS χ) (fl cs χ Φ) where
  zero p := by
    unfold fl
    obtain ⟨e, he⟩ := oc_surj cs (Φ.symm p)
    rw [← he, mul_zero, mo_oc]
    have : (⟨mv cs 0 e.1, reg_mv cs e.2⟩ : Reg cs) = e := Subtype.ext (mv_zero cs _)
    rw [this, he, Homeomorph.apply_symm_apply]
  add s t p := by
    unfold fl
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨e, he⟩ := oc_surj cs (Φ.symm p)
    rw [← he, mo_oc, mo_oc, mo_oc]
    congr 2
    refine Subtype.ext ?_
    show mv cs _ e.1 = mv cs _ (mv cs _ e.1)
    rw [mul_add, mv_add]
  cont := Φ.continuous.comp ((mo_cont cs).comp ((continuous_const.mul continuous_fst).prodMk (Φ.symm.continuous.comp continuous_snd)))
  deriv a s p h := by
    obtain ⟨e, he⟩ := oc_surj cs (Φ.symm p)
    set lam : ℂ := 2 / ((χ.order : ℂ) + 2) with hlam
    have hfl : ∀ s', fl cs χ Φ s' p = Φ (oc cs ⟨mv cs (lam * s') e.1, reg_mv cs e.2⟩) := fun s' => by unfold fl; rw [← he, mo_oc]
    rw [hfl] at h
    set e1 : Reg cs := ⟨mv cs (lam * s) e.1, reg_mv cs e.2⟩ with he1
    obtain ⟨G, h1, h2, -, -⟩ := hΦ e1 a h
    have hc : Tendsto (fun s' : ℂ => (⟨mv cs (lam * s') e.1, reg_mv cs e.2⟩ : Reg cs)) (𝓝 s) (𝓝 e1) := by
      have : Continuous fun s' : ℂ => (⟨mv cs (lam * s') e.1, reg_mv cs e.2⟩ : Reg cs) :=
        ((mv_cont cs).comp ((continuous_const.mul continuous_id).prodMk continuous_const)).subtype_mk _
      exact this.tendsto s
    have h3 : (fun s' => wm χ a (fl cs χ Φ s' p).1) =ᶠ[𝓝 s] fun s' => G (Complex.exp (lam * s') • vc cs e.1) := by
      filter_upwards [hc.eventually h1] with s' hs'
      rw [hfl, hs', vc_mv]
    have hv1 : vc cs e1.1 = Complex.exp (lam * s) • vc cs e.1 := vc_mv cs _ _
    have h4 : HasDerivAt (fun s' : ℂ => Complex.exp (lam * s') • vc cs e.1) (lam • vc cs e1.1) s := by
      have h5 : HasDerivAt (fun s' : ℂ => Complex.exp (lam * s')) (Complex.exp (lam * s) * lam) s := by
        have := ((hasDerivAt_id s).const_mul lam).cexp
        simpa using this
      have h6 := h5.smul_const (vc cs e.1)
      rw [hv1, smul_smul, mul_comm lam]
      exact h6
    have hG : DifferentiableAt ℂ G (vc cs e1.1) := differentiableAt_pi.2 fun i => (h2 i).1.differentiableAt
    have h7 : HasDerivAt (fun s' => G (Complex.exp (lam * s') • vc cs e.1)) (fderiv ℂ G (vc cs e1.1) (lam • vc cs e1.1)) s := by
      have h8 := hG.hasFDerivAt
      rw [hv1] at h8 ⊢
      rw [hv1] at h4
      exact h8.comp_hasDerivAt s h4
    refine (h7.congr_of_eventuallyEq h3).congr_deriv ?_
    rw [hfl, h1.self_of_nhds]
    funext i
    rw [map_smul, Pi.smul_apply, fd_coord (fun i => (h2 i).1.differentiableAt), (h2 i).2.self_of_nhds.2, smul_eq_mul, hlam, ← mul_assoc]
    have := hh cs χ
    have e2 : 2 / ((χ.order : ℂ) + 2) * (((χ.order : ℂ) + 2) / 2) = 1 := by field_simp
    rw [e2, one_mul]

theorem reg_neg {e : VC cs} (h : e ∈ Reg cs) : -e ∈ Reg cs := by
  have := reg_mv cs (s := Real.pi * Complex.I) h
  rwa [mv_pi] at this

include hM in
/-- **`Φ[-z]` is the shift of `Φ[z]`** by the map with `(φ, ψ) ↦ (φ ∘ up^n, ψ ∘ up^n)`, for `h + 2 = 2 n` -/
theorem per_neg (hΦ : IsPer cs χ Φ) {n : ℕ} (hn : χ.order + 2 = 2 * n) (e : Reg cs) (b : Lbl cs) :
    (Φ (oc cs ⟨-e.1, reg_neg cs e.2⟩)).1.1.1 b = (Φ (oc cs e)).1.1.1 ((up χ)^[n] b) ∧
    (Φ (oc cs ⟨-e.1, reg_neg cs e.2⟩)).1.2.1 b = (Φ (oc cs e)).1.2.1 ((up χ)^[n] b) := by
  obtain ⟨T, J, hT, -, -, -, -, -, -, -, -, -, act, hact, huniq, -, -, -, hpi, -⟩ := unitProof_CLHALF B W M cs hM χ
  have hfl := huniq _ (fl_flow cs χ Φ hΦ)
  have hnat : ∀ (m : ℕ) (p : CS χ) (b : Lbl cs), (act ((m : ℂ) * ((Real.pi : ℂ) * Complex.I)) p).1.1.1 b = p.1.1.1 ((up χ)^[m] b) ∧
      (act ((m : ℂ) * ((Real.pi : ℂ) * Complex.I)) p).1.2.1 b = p.1.2.1 ((up χ)^[m] b) := fun m p => by
    induction m with
    | zero => intro b; rw [Nat.cast_zero, zero_mul, hact.zero]; exact ⟨rfl, rfl⟩
    | succ m ih =>
      intro b
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, hact.add, hpi]
      rw [hT, hT, (ih _).1, (ih _).2, Function.iterate_succ_apply]
      exact ⟨rfl, rfl⟩
  have h1 := hnat n (Φ (oc cs e)) b
  rw [← hfl] at h1
  have h2 : fl cs χ Φ ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) (Φ (oc cs e)) = Φ (oc cs ⟨-e.1, reg_neg cs e.2⟩) := by
    unfold fl
    rw [Homeomorph.symm_apply_apply, mo_oc]
    congr 2
    refine Subtype.ext ?_
    have h3 : 2 / ((χ.order : ℂ) + 2) * ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (Real.pi : ℂ) * Complex.I := by
      have h4 : ((χ.order : ℂ) + 2) = 2 * n := by exact_mod_cast hn
      have h5 := hh cs χ
      rw [h4] at h5 ⊢
      have h6 : (n : ℂ) ≠ 0 := fun h => h5 (by rw [h, mul_zero])
      field_simp
    show mv cs _ e.1 = -e.1
    rw [h3, mv_pi]
  rw [h2] at h1
  exact h1

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)
variable {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p)

include hω hk hp in
/-- the projection has the same rule -/
theorem PP_neg {n : ℕ} (hn : χ.order + 2 = 2 * n) (e : VC cs) (b : Lbl cs) :
    (PP cs χ hM p (-e)).1.1 b = (PP cs χ hM p e).1.1 ((up χ)^[n] b) ∧ (PP cs χ hM p (-e)).2.1 b = (PP cs χ hM p e).2.1 ((up χ)^[n] b) := by
  have h1 := J_pow cs χ hM hω hk hp (2 * n) e
  have h2 : zc cs (-(((2 * n : ℕ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)))) e = -e := by
    obtain ⟨v, rfl⟩ := (toVC cs).surjective e
    have h3 : -(((2 * n : ℕ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) = -Real.pi := by
      have h4 : ((χ.order : ℝ) + 2) = ((2 * n : ℕ) : ℝ) := by exact_mod_cast hn
      have h5 : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
      rw [← h4]; field_simp
    rw [h3, zc_neg cs v (by rw [Real.cos_neg, Real.cos_pi]) (by rw [Real.sin_neg, Real.sin_pi, neg_zero]), map_neg]
  rw [h2] at h1
  rw [h1]
  have hnat : ∀ (m : ℕ) (z : TT χ × TT χ) (b : Lbl cs), (((JH cs χ hM).toEquiv ^ (2 * m) : Equiv.Perm (TT χ × TT χ)) z).1.1 b = z.1.1 ((up χ)^[m] b) ∧
      (((JH cs χ hM).toEquiv ^ (2 * m) : Equiv.Perm (TT χ × TT χ)) z).2.1 b = z.2.1 ((up χ)^[m] b) := fun m z => by
    induction m with
    | zero => intro b; exact ⟨rfl, rfl⟩
    | succ m ih =>
      intro b
      have h3 : 2 * (m + 1) = 1 + 1 + 2 * m := by ring
      rw [h3, pow_add, pow_add, pow_one, Function.iterate_succ_apply]
      exact ⟨(ih (up χ b)).1, (ih (up χ b)).2⟩
  exact hnat n _ b

include hω hk hp in
/-- the projection as a homeomorphism of the orbit space of the regular points to `S` -/
theorem PP_homeo : ∃ Ψ : Orb cs ≃ₜ CS χ, ∀ e : Reg cs, (Ψ (oc cs e)).1 = PP cs χ hM p e.1 := by
  have hq0 : Topology.IsQuotientMap (PP cs χ hM p) := by
    obtain ⟨h1, h2, h3⟩ := main_top cs χ hM hω hk hp
    have h4 : Topology.IsQuotientMap p := h2.isClosedMap.isQuotientMap h1 h3
    exact ((hq cs χ hM (lists_O cs χ)).symm.prodCongr (hq cs χ hM (lists_O cs χ)).symm).isQuotientMap.comp h4
  have hopen : IsOpen (CS χ) := by
    have h : CS χ = ⋃ α, Ut χ α := by ext z; rw [CS_iff cs χ hM, Set.mem_iUnion]
    rw [h]; exact isOpen_iUnion fun α => Ut_open cs χ α
  have hpre : PP cs χ hM p ⁻¹' CS χ = Reg cs := by ext e; exact PP_reg cs χ hM hω hk hp e
  have h5 : Topology.IsQuotientMap ((CS χ).restrictPreimage (PP cs χ hM p)) := hq0.restrictPreimage_isOpen hopen
  let f0 : Reg cs → CS χ := fun e => ⟨PP cs χ hM p e.1, (PP_reg cs χ hM hω hk hp e.1).2 e.2⟩
  have hf0 : Topology.IsQuotientMap f0 := by
    have h6 : f0 = (CS χ).restrictPreimage (PP cs χ hM p) ∘ Homeomorph.setCongr hpre.symm := rfl
    rw [h6]
    exact h5.comp (Homeomorph.setCongr hpre.symm).isQuotientMap
  have hrel : ∀ a b : Reg cs, f0 a = f0 b ↔ oc cs a = oc cs b := fun a b => by
    rw [oc_eq, ← PP_fibre cs χ hM hω hk hp]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let F0 : Orb cs → CS χ := Quotient.lift f0 fun a b h => (hrel a b).2 (Quotient.sound h)
  have hF0 : ∀ e, F0 (oc cs e) = f0 e := fun e => rfl
  have hinj : Function.Injective F0 := fun x y h => by
    obtain ⟨a, rfl⟩ := oc_surj cs x
    obtain ⟨b, rfl⟩ := oc_surj cs y
    exact (hrel a b).1 h
  have hquot : Topology.IsQuotientMap F0 := Topology.IsQuotientMap.of_comp (oc_cont cs) ((oc_quot cs).isQuotientMap.continuous_iff.2 hf0.continuous) hf0
  exact ⟨(Equiv.ofBijective F0 ⟨hinj, hquot.surjective⟩).toHomeomorphOfIsInducing ⟨by
    refine le_antisymm hquot.continuous.le_induced fun U hU => ?_
    exact ⟨F0 '' U, hquot.isOpen_preimage.1 (by rwa [Set.preimage_image_eq _ hinj]), Set.preimage_image_eq _ hinj⟩⟩, fun e => rfl⟩

end Flow
end CLFOLDOPP

open Topology Filter
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FD
variable (D : FD)

/-! ### the solutions of the differential system -/

/-- the embedding `V'_ℂ → V_ℂ` in complex coordinates -/
noncomputable def Lc : (D.Q'.B → ℂ) →L[ℂ] (D.Q.B → ℂ) := ∑ j, (ContinuousLinearMap.proj j : (D.Q'.B → ℂ) →L[ℂ] ℂ).smulRight (cv (D.Lm (simpleRoot j)))

theorem Lc_apply (z : D.Q'.B → ℂ) (i : D.Q.B) : D.Lc z i = ∑ j, z j * (D.Lm (simpleRoot j) i : ℂ) := by
  simp [Lc, cv]

theorem lm_sum (v : D.Q'.B →₀ ℝ) (i : D.Q.B) : D.Lm v i = ∑ j, v j * D.Lm (simpleRoot j) i := by
  have h : v = ∑ j, v j • (simpleRoot j : D.Q'.B →₀ ℝ) := by
    ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

theorem Lc_cv (v : D.Q'.B →₀ ℝ) : D.Lc (cv v) = cv (D.Lm v) := funext fun i => by
  rw [Lc_apply]; unfold cv; rw [D.lm_sum v i]; push_cast; rfl

theorem Lc_vc (e : VC D.Q'.cs) : D.Lc (vc D.Q'.cs e) = vc D.Q.cs (D.LC e) := by
  obtain ⟨v, rfl⟩ := (toVC D.Q'.cs).surjective e
  rw [D.LC_to]
  funext i
  rw [Lc_apply]
  show ∑ j, ((v.1 j : ℂ) + (v.2 j : ℂ) * Complex.I) * (D.Lm (simpleRoot j) i : ℂ) = (D.Lm v.1 i : ℂ) + (D.Lm v.2 i : ℂ) * Complex.I
  rw [D.lm_sum v.1 i, D.lm_sum v.2 i]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pr_Lc (a : Lbl D.Q.cs) (z : D.Q'.B → ℂ) : pr D.Q.M a.1 (D.Lc z) = (D.kap a.1 : ℂ) * pr D.Q'.M (D.dn a).1 z := by
  have h1 : ∀ j : D.Q'.B, ∑ i, ((F16.CoxeterMatrix.geometricForm D.Q.M a.1 (simpleRoot i) : ℝ) : ℂ) * (D.Lm (simpleRoot j) i : ℂ) =
      (D.kap a.1 : ℂ) * ((F16.CoxeterMatrix.geometricForm D.Q'.M (D.dn a).1 (simpleRoot j) : ℝ) : ℂ) := fun j => by
    have h2 := D.form_root a.2 (D.dn a).2 (D.dn_ray a) (simpleRoot j)
    rw [form_sum a.1 (D.Lm (simpleRoot j))] at h2
    exact_mod_cast h2
  rw [pr_apply, pr_apply, Finset.mul_sum]
  simp only [Lc_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← h1 j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem nonneg_iff (a : Lbl D.Q.cs) : IsNonneg a.1 ↔ IsNonneg (D.dn a).1 := by
  constructor
  · intro h j
    obtain ⟨t, ht, he⟩ := D.dn_ray a
    obtain ⟨i, hi⟩ := D.hF.orb_ne j
    have h1 := DFunLike.congr_fun he i
    rw [fold_ontoAux.coord_lm D.hF hi, Finsupp.smul_apply, smul_eq_mul, fold_ontoAux.proj_coord] at h1
    have h2 : 0 ≤ t * ((1 / 2 : ℝ) * (a.1 i + a.1 (D.δ.symm i))) := mul_nonneg ht.le (mul_nonneg (by norm_num) (add_nonneg (h _) (h _)))
    by_contra hc
    push Not at hc
    have h3 := mul_neg_of_pos_of_neg (fold_ontoAux.coeff_pos D.hF j) hc
    have h4 : 0 ≤ t * piD D.δ a.1 i := mul_nonneg ht.le (by rw [fold_ontoAux.proj_coord]; have := h i; have := h (D.δ.symm i); linarith)
    rw [fold_ontoAux.proj_coord] at h4
    linarith
  · intro h
    refine D.nonneg_of_ray ?_ h (D.dn_ray a)
    rcases (fold_ontoAux.mem_parts D.Q a.1).1 a.2 with ⟨h1, -⟩ | ⟨i, hi⟩
    · exact h1
    · rw [← hi]
      refine ⟨D.Q.cs.simple i, i, ?_⟩
      rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, F16.Glue.geometricForm_simpleRoot_self]
      rw [mul_one, two_smul]; abel

/-- **a solution on `V_ℂ` restricts to a solution on `V'_ℂ`** -/
theorem sol_res {f : (D.Q.B → ℂ) → ℂ} {z₀ : D.Q'.B → ℂ} (hf : IsSol D.Q.cs D.Q.chi f (D.Lc z₀)) : IsSol D.Q'.cs D.Q'.chi (fun z => f (D.Lc z)) z₀ := by
  have hL : Tendsto D.Lc (𝓝 z₀) (𝓝 (D.Lc z₀)) := D.Lc.continuous.tendsto _
  refine ⟨hf.1.comp (D.Lc.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (D.Lc z)) z = (fderiv ℂ f (D.Lc z)).comp D.Lc := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z D.Lc.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (D.Lc z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (D.Lc w) (D.Lc η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (D.Lc η)) (D.Lc z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (D.Lc w) (D.Lc η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (D.Lc η)) (D.Lc z)).comp D.Lc := (h6.hasFDerivAt.comp z D.Lc.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    -- the sum over the labels, by the labels under them
    let A : (D.Q.B →₀ ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun v => fderiv ℂ f (D.Lc z) (cv v)
        map_add' := fun v w => by rw [← map_add]; congr 1; funext i; simp [cv]
        map_smul' := fun r v => by
          have : cv (r • v) = (r : ℂ) • cv v := by funext i; simp [cv]
          rw [this, map_smul]; simp }
    have h8 : ∀ a' : Lbl D.Q'.cs, ((fderiv ℂ f (D.Lc z)).comp D.Lc) (cv a'.1) = ∑ a : Lbl D.Q.cs, (if D.dn a = a' then D.kap a.1 • A a.1 else 0) := fun a' => by
      rw [D.fib_sum A a', ContinuousLinearMap.comp_apply, D.Lc_cv]; rfl
    have h9 : ∀ a' : Lbl D.Q'.cs, (open Classical in if IsNonneg a'.1 then pr D.Q'.M a'.1 ξ * pr D.Q'.M a'.1 η / pr D.Q'.M a'.1 z * ((fderiv ℂ f (D.Lc z)).comp D.Lc) (cv a'.1) else 0) =
        ∑ a : Lbl D.Q.cs, (if D.dn a = a' then (open Classical in if IsNonneg a.1 then pr D.Q.M a.1 (D.Lc ξ) * pr D.Q.M a.1 (D.Lc η) / pr D.Q.M a.1 (D.Lc z) * fderiv ℂ f (D.Lc z) (cv a.1) else 0) else 0) := fun a' => by
      by_cases hn : IsNonneg a'.1
      · rw [if_pos hn, h8, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases e : D.dn a = a'
        · rw [if_pos e, if_pos e, if_pos ((D.nonneg_iff a).2 (by rw [e]; exact hn)), D.pr_Lc, D.pr_Lc, D.pr_Lc, e]
          have hk : (D.kap a.1 : ℂ) ≠ 0 := by exact_mod_cast (D.kap_pos a.1).ne'
          show _ * (D.kap a.1 • fderiv ℂ f (D.Lc z) (cv a.1)) = _
          rw [Complex.real_smul]
          by_cases h0 : pr D.Q'.M a'.1 z = 0
          · rw [h0]; simp
          · field_simp
        · rw [if_neg e, if_neg e, mul_zero]
      · rw [if_neg hn]
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        by_cases e : D.dn a = a'
        · rw [if_pos e, if_neg fun h => hn (by rw [← e]; exact (D.nonneg_iff a).1 h)]
        · rw [if_neg e]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun a' _ => h9 a').symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by simp
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2, D.ord_eq]

/-! ### the regular points -/

theorem LC_smul (g : D.Q'.G) (e : VC D.Q'.cs) : D.LC (g • e) = D.ψ g • D.LC e := by
  obtain ⟨v, rfl⟩ := (toVC D.Q'.cs).surjective e
  rw [smul_toVC, D.LC_to, D.LC_to, smul_toVC]
  congr 1
  exact Prod.ext (D.hF.equivar g v.1) (D.hF.equivar g v.2)

theorem LC_cont : Continuous D.LC := D.LC.continuous_of_finiteDimensional

theorem io2_CS {z : TT D.Q'.chi × TT D.Q'.chi} (h : z ∈ CS D.Q'.chi) : D.io2 z ∈ CS D.Q.chi := by
  obtain ⟨⟨⟨c', hc'⟩, s⟩, hα⟩ := (CS_iff D.Q'.cs D.Q'.chi D.Q'.irr z).1 h
  obtain ⟨c, π, ho⟩ := D.over_ex hc'
  exact (CS_iff D.Q.cs D.Q.chi D.Q.irr _).2 ⟨_, D.Ut_up ho s hα⟩

theorem reg_iff (e : VC D.Q'.cs) : D.LC e ∈ Reg D.Q.cs ↔ e ∈ Reg D.Q'.cs := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget D.Q.cs D.Q.chi D.Q.irr
  obtain ⟨ω', k', p', hω', hk', hp'⟩ := ex_forget D.Q'.cs D.Q'.chi D.Q'.irr
  constructor
  · intro h
    refine (preimage_S D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp' e).2.2 fun w hw => ?_
    have h1 := (preimage_S D.Q.cs D.Q.chi D.Q.irr hω hk hp (D.LC e)).2.1 h (D.ψ w) (by rw [← D.LC_smul, hw])
    exact D.hF.psi_inj (by rw [h1, map_one])
  · intro h
    rw [← PP_reg D.Q.cs D.Q.chi D.Q.irr hω hk hp, D.PP_up hω hk hω' hk' hp hp']
    exact D.io2_CS ((PP_reg D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp' e).2 h)

/-- the embedding of the regular points -/
noncomputable def LR (e : Reg D.Q'.cs) : Reg D.Q.cs := ⟨D.LC e.1, (D.reg_iff e.1).2 e.2⟩

theorem LR_cont : Continuous D.LR := (D.LC_cont.comp continuous_subtype_val).subtype_mk _

theorem io_cont : Continuous D.io := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  show Continuous fun f : TT D.Q'.chi => D.kap a.1 * f.1 (D.dn a)
  exact continuous_const.mul ((continuous_apply (D.dn a)).comp continuous_subtype_val)

theorem io2_cont : Continuous D.io2 := (D.io_cont.comp continuous_fst).prodMk (D.io_cont.comp continuous_snd)

theorem io_ind : IsInducing D.io := by
  choose s hs using D.dn_surj
  let r : TT D.Q.chi → (Lbl D.Q'.cs → ℝ) := fun φ a' => (D.kap (s a').1)⁻¹ * φ.1 (s a')
  have hr : Continuous r := continuous_pi fun a' => continuous_const.mul ((continuous_apply (s a')).comp continuous_subtype_val)
  have h1 : r ∘ D.io = Subtype.val := funext fun f => funext fun a' => by
    show (D.kap (s a').1)⁻¹ * (D.kap (s a').1 * f.1 (D.dn (s a'))) = f.1 a'
    rw [inv_mul_cancel_left₀ (D.kap_pos _).ne', hs]
  exact IsInducing.of_comp D.io_cont hr (by rw [h1]; exact IsInducing.subtypeVal)

theorem io2_ind : IsInducing D.io2 := D.io_ind.prodMap D.io_ind

theorem io2_inj : Function.Injective D.io2 := fun x y h => Prod.ext (D.io_inj (congrArg Prod.fst h)) (D.io_inj (congrArg Prod.snd h))

/-! ### the restriction of a period map, from the rule for the image -/

/-- **the fixed space of the shift is the lifted space, for the opposition involution** -/
theorem io2_fix (heven : Even D.Q.chi.order) (hop : D.δ = HXRF.U01Aux.oppPerm D.Q) (z : TT D.Q.chi × TT D.Q.chi) :
    (∃ y, D.io2 y = z) ↔ ∀ a, z.1.1 ((up D.Q.chi)^[(D.Q.chi.order + 2) / 2] a) = z.1.1 a ∧ z.2.1 ((up D.Q.chi)^[(D.Q.chi.order + 2) / 2] a) = z.2.1 a := by
  have hit : ∀ (m : ℕ) (a : Lbl D.Q.cs), ((up D.Q.chi)^[m] a).1 = (Rphi D.Q.chi)^[m] a.1 := fun m => by
    induction m with
    | zero => intro a; rfl
    | succ m ih => intro a; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  have hdl : ∀ a : Lbl D.Q.cs, (up D.Q.chi)^[(D.Q.chi.order + 2) / 2] a = D.dl a := fun a => Subtype.ext (by
    rw [hit, HXRF.U01Aux.Rphi_pow_half_succ D.Q heven a.2, ← hop]; rfl)
  simp only [hdl]
  constructor
  · rintro ⟨y, rfl⟩ a
    exact ⟨(D.io_range _).1 ⟨y.1, rfl⟩ a, (D.io_range _).1 ⟨y.2, rfl⟩ a⟩
  · intro h
    obtain ⟨f, hf⟩ := (D.io_range z.1).2 fun a => (h a).1
    obtain ⟨g, hg⟩ := (D.io_range z.2).2 fun a => (h a).2
    exact ⟨(f, g), Prod.ext hf hg⟩

/-- `Φ` sends the orbits of the points of `V'` onto the lifted points of `S` -/
def Im (Φ : Orb D.Q.cs ≃ₜ CS D.Q.chi) : Prop := ∀ z : CS D.Q.chi, (∃ e : Reg D.Q'.cs, Φ (oc D.Q.cs (D.LR e)) = z) ↔ ∃ y, D.io2 y = z.1

/-- **the image rule holds for each period map when the folding is by the opposition involution** -/
theorem im_opp (heven : Even D.Q.chi.order) (hop : D.δ = HXRF.U01Aux.oppPerm D.Q) {Φ : Orb D.Q.cs ≃ₜ CS D.Q.chi} (hΦ : IsPer D.Q.cs D.Q.chi Φ) : D.Im Φ := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget D.Q.cs D.Q.chi D.Q.irr
  obtain ⟨ω', k', p', hω', hk', hp'⟩ := ex_forget D.Q'.cs D.Q'.chi D.Q'.irr
  have hn : D.Q.chi.order + 2 = 2 * ((D.Q.chi.order + 2) / 2) := by obtain ⟨m, hm⟩ := heven; omega
  -- both maps change the sign into the shift, so they have the same points with `[-z] = [z]`
  have hA : ∀ e : Reg D.Q.cs, (∃ y, D.io2 y = (Φ (oc D.Q.cs e)).1) ↔ oc D.Q.cs ⟨-e.1, reg_neg D.Q.cs e.2⟩ = oc D.Q.cs e := fun e => by
    rw [D.io2_fix heven hop]
    constructor
    · intro h
      refine Φ.injective (Subtype.ext (Prod.ext (Subtype.ext (funext fun b => ?_)) (Subtype.ext (funext fun b => ?_))))
      · rw [(per_neg D.Q.cs D.Q.chi D.Q.irr Φ hΦ hn e b).1, (h b).1]
      · rw [(per_neg D.Q.cs D.Q.chi D.Q.irr Φ hΦ hn e b).2, (h b).2]
    · intro h a
      have h1 := per_neg D.Q.cs D.Q.chi D.Q.irr Φ hΦ hn e a
      rw [h] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
  have hB : ∀ e : Reg D.Q.cs, (∃ y, D.io2 y = PP D.Q.cs D.Q.chi D.Q.irr p e.1) ↔ oc D.Q.cs ⟨-e.1, reg_neg D.Q.cs e.2⟩ = oc D.Q.cs e := fun e => by
    rw [D.io2_fix heven hop, oc_eq, ← PP_fibre D.Q.cs D.Q.chi D.Q.irr hω hk hp]
    constructor
    · intro h
      refine Prod.ext (Subtype.ext (funext fun b => ?_)) (Subtype.ext (funext fun b => ?_))
      · rw [(PP_neg D.Q.cs D.Q.chi D.Q.irr hω hk hp hn e.1 b).1, (h b).1]
      · rw [(PP_neg D.Q.cs D.Q.chi D.Q.irr hω hk hp hn e.1 b).2, (h b).2]
    · intro h a
      have h1 := PP_neg D.Q.cs D.Q.chi D.Q.irr hω hk hp hn e.1 a
      rw [show PP D.Q.cs D.Q.chi D.Q.irr p (-e.1) = PP D.Q.cs D.Q.chi D.Q.irr p e.1 from h] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
  intro z
  constructor
  · rintro ⟨e, rfl⟩
    refine (hA _).2 ((hB _).1 ⟨PP D.Q'.cs D.Q'.chi D.Q'.irr p' e.1, ?_⟩)
    exact (D.PP_up hω hk hω' hk' hp hp' e.1).symm
  · intro h
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨e, rfl⟩ := oc_surj D.Q.cs x
    obtain ⟨y, hy⟩ := (hB e).2 ((hA e).1 h)
    obtain ⟨e', he'⟩ := PP_surj D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp' y
    have h1 : PP D.Q.cs D.Q.chi D.Q.irr p (D.LC e') = PP D.Q.cs D.Q.chi D.Q.irr p e.1 := by
      rw [D.PP_up hω hk hω' hk' hp hp', he', hy]
    have h2 : D.LC e' ∈ Reg D.Q.cs := by
      rw [← PP_reg D.Q.cs D.Q.chi D.Q.irr hω hk hp, h1, PP_reg D.Q.cs D.Q.chi D.Q.irr hω hk hp]; exact e.2
    refine ⟨⟨e', (D.reg_iff e').1 h2⟩, congrArg Φ ?_⟩
    exact (oc_eq D.Q.cs).2 ((PP_fibre D.Q.cs D.Q.chi D.Q.irr hω hk hp _ _).1 h1)

/-- **the restriction of a period map is a period map**, when the image is the lifted space -/
theorem per_res {Φ : Orb D.Q.cs ≃ₜ CS D.Q.chi} (hΦ : IsPer D.Q.cs D.Q.chi Φ) (hI : D.Im Φ) :
    ∃ Φ' : Orb D.Q'.cs ≃ₜ CS D.Q'.chi, IsPer D.Q'.cs D.Q'.chi Φ' ∧ ∀ e, D.io2 (Φ' (oc D.Q'.cs e)).1 = (Φ (oc D.Q.cs (D.LR e))).1 := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget D.Q.cs D.Q.chi D.Q.irr
  obtain ⟨ω', k', p', hω', hk', hp'⟩ := ex_forget D.Q'.cs D.Q'.chi D.Q'.irr
  obtain ⟨Ψ, hΨ⟩ := PP_homeo D.Q.cs D.Q.chi D.Q.irr hω hk hp
  obtain ⟨Ψ', hΨ'⟩ := PP_homeo D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp'
  -- the orbits
  have horb : ∀ a b : Reg D.Q'.cs, oc D.Q.cs (D.LR a) = oc D.Q.cs (D.LR b) ↔ oc D.Q'.cs a = oc D.Q'.cs b := fun a b => by
    rw [oc_eq, oc_eq, ← PP_fibre D.Q.cs D.Q.chi D.Q.irr hω hk hp, ← PP_fibre D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp']
    show PP D.Q.cs D.Q.chi D.Q.irr p (D.LC a.1) = PP D.Q.cs D.Q.chi D.Q.irr p (D.LC b.1) ↔ _
    rw [D.PP_up hω hk hω' hk' hp hp', D.PP_up hω hk hω' hk' hp hp']
    exact D.io2_inj.eq_iff
  have hCS : ∀ y, D.io2 y ∈ CS D.Q.chi → y ∈ CS D.Q'.chi := fun y hy => by
    obtain ⟨e', rfl⟩ := PP_surj D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp' y
    rw [← D.PP_up hω hk hω' hk' hp hp', PP_reg D.Q.cs D.Q.chi D.Q.irr hω hk hp, D.reg_iff] at hy
    exact (PP_reg D.Q'.cs D.Q'.chi D.Q'.irr hω' hk' hp' e').2 hy
  have hex : ∀ e : Reg D.Q'.cs, ∃ y : CS D.Q'.chi, D.io2 y.1 = (Φ (oc D.Q.cs (D.LR e))).1 := fun e => by
    obtain ⟨y, hy⟩ := (hI _).1 ⟨e, rfl⟩
    exact ⟨⟨y, hCS y (by rw [hy]; exact (Φ _).2)⟩, hy⟩
  choose f hf using hex
  have hff : ∀ a b, f a = f b ↔ oc D.Q'.cs a = oc D.Q'.cs b := fun a b => by
    rw [← horb, ← Φ.injective.eq_iff, Subtype.ext_iff, Subtype.ext_iff, ← hf, ← hf]
    exact D.io2_inj.eq_iff.symm
  let F0 : Orb D.Q'.cs → CS D.Q'.chi := Quotient.lift f fun a b h => (hff a b).2 (Quotient.sound h)
  have hF0 : ∀ e, F0 (oc D.Q'.cs e) = f e := fun e => rfl
  have hcf : Continuous f := by
    have h1 : IsInducing fun y : CS D.Q'.chi => D.io2 y.1 := D.io2_ind.comp IsInducing.subtypeVal
    rw [h1.continuous_iff]
    have h2 : (fun y : CS D.Q'.chi => D.io2 y.1) ∘ f = fun e => (Φ (oc D.Q.cs (D.LR e))).1 := funext hf
    rw [h2]
    exact continuous_subtype_val.comp (Φ.continuous.comp ((oc_cont D.Q.cs).comp D.LR_cont))
  have hcF : Continuous F0 := (oc_quot D.Q'.cs).isQuotientMap.continuous_iff.2 hcf
  -- the inverse map
  let io' : CS D.Q'.chi → CS D.Q.chi := fun y => ⟨D.io2 y.1, D.io2_CS y.2⟩
  have hio' : Continuous io' := (D.io2_cont.comp continuous_subtype_val).subtype_mk _
  have hinv : ∀ y : CS D.Q'.chi, ∃ e : Reg D.Q'.cs, F0 (oc D.Q'.cs e) = y ∧ (Ψ (Φ.symm (io' y))).1 = D.io2 (Ψ' (oc D.Q'.cs e)).1 := fun y => by
    obtain ⟨e, he⟩ := (hI (io' y)).2 ⟨y.1, rfl⟩
    refine ⟨e, Subtype.ext (D.io2_inj ?_), ?_⟩
    · rw [hF0, hf, he]
    · rw [← he, Homeomorph.symm_apply_apply, hΨ, hΨ']
      exact D.PP_up hω hk hω' hk' hp hp' e.1
  have hmem : ∀ y : CS D.Q'.chi, ∃ y' : CS D.Q'.chi, D.io2 y'.1 = (Ψ (Φ.symm (io' y))).1 := fun y => by
    obtain ⟨e, -, h⟩ := hinv y; exact ⟨_, h.symm⟩
  choose r hr using hmem
  have hcr : Continuous r := by
    have h1 : IsInducing fun y : CS D.Q'.chi => D.io2 y.1 := D.io2_ind.comp IsInducing.subtypeVal
    rw [h1.continuous_iff]
    have h2 : (fun y : CS D.Q'.chi => D.io2 y.1) ∘ r = fun y => (Ψ (Φ.symm (io' y))).1 := funext hr
    rw [h2]
    exact continuous_subtype_val.comp (Ψ.continuous.comp (Φ.symm.continuous.comp hio'))
  have hinj : Function.Injective F0 := fun x y h => by
    obtain ⟨a, rfl⟩ := oc_surj D.Q'.cs x
    obtain ⟨b, rfl⟩ := oc_surj D.Q'.cs y
    exact (hff a b).1 h
  have hright : ∀ y, F0 (Ψ'.symm (r y)) = y := fun y => by
    obtain ⟨e, h1, h2⟩ := hinv y
    have h3 : r y = Ψ' (oc D.Q'.cs e) := Subtype.ext (D.io2_inj (by rw [hr, h2]))
    rw [h3, Homeomorph.symm_apply_apply, h1]
  let Φ' : Orb D.Q'.cs ≃ₜ CS D.Q'.chi :=
    { toFun := F0
      invFun := fun y => Ψ'.symm (r y)
      left_inv := fun x => hinj (hright _)
      right_inv := hright
      continuous_toFun := hcF
      continuous_invFun := Ψ'.symm.continuous.comp hcr }
  have hΦ' : ∀ e, D.io2 (Φ' (oc D.Q'.cs e)).1 = (Φ (oc D.Q.cs (D.LR e))).1 := hf
  refine ⟨Φ', ?_, hΦ'⟩
  -- the charts
  rintro e ⟨⟨c', hc'⟩, s⟩ hα
  obtain ⟨c, π, ho⟩ := D.over_ex hc'
  have hα2 := D.Ut_up ho s hα
  have hα3 : (Φ (oc D.Q.cs (D.LR e))).1 ∈ Ut D.Q.chi (D.ov ho s) := by rw [← hΦ' e]; exact hα2
  obtain ⟨G, hG1, hG2, hG3, -⟩ := hΦ (D.LR e) _ hα3
  have hπ : ∀ j, ∃ i, π i = j := fun j => by
    obtain ⟨a, ha⟩ := D.dn_surj ⟨c' j, mem_ap _ _ hc' j⟩
    have h1 := D.dn_ray a
    rw [ha] at h1
    obtain ⟨i, hi⟩ := ho.all j a.1 a.2 h1
    refine ⟨i, hc'.1 ?_⟩
    have h2 := ho.ray i
    rw [hi] at h2
    have h3 : D.dn a = ⟨c' (π i), mem_ap _ _ hc' _⟩ := D.dn_eq h2
    exact (congrArg Subtype.val (h3.symm.trans ha))
  choose t ht using hπ
  have hvLR : vc D.Q.cs (D.LR e).1 = D.Lc (vc D.Q'.cs e.1) := (D.Lc_vc e.1).symm
  rw [hvLR] at hG2 hG3
  let G' : (D.Q'.B → ℂ) → D.Q'.B → ℂ := fun z j => (D.kap (c (t j)) : ℂ)⁻¹ * G (D.Lc z) (t j)
  have hk0 : ∀ i, (D.kap (c i) : ℂ) ≠ 0 := fun i => by exact_mod_cast (D.kap_pos (c i)).ne'
  have hev : ∀ᶠ e' in 𝓝 e, ∀ i, (D.kap (c i) : ℂ) * wm D.Q'.chi (⟨c', hc'⟩, s) (Φ' (oc D.Q'.cs e')).1 (π i) = G (D.Lc (vc D.Q'.cs e'.1)) i := by
    filter_upwards [(D.LR_cont.tendsto e).eventually hG1] with e' he' i
    have h1 := congrFun he' i
    rw [← hΦ' e'] at h1
    rw [D.Lc_vc]
    exact (D.wm_up ho s _ i).symm.trans h1
  have hev' : ∀ᶠ e' in 𝓝 e, wm D.Q'.chi (⟨c', hc'⟩, s) (Φ' (oc D.Q'.cs e')).1 = G' (vc D.Q'.cs e'.1) := by
    filter_upwards [hev] with e' he'
    funext j
    have h1 := he' (t j)
    rw [ht] at h1
    show _ = (D.kap (c (t j)) : ℂ)⁻¹ * G (D.Lc (vc D.Q'.cs e'.1)) (t j)
    rw [← h1, inv_mul_cancel_left₀ (hk0 _)]
  -- the relation of `G` and `G'` near the point
  have hopen : IsOpen (vc D.Q'.cs '' Reg D.Q'.cs) := (vcH D.Q'.cs).isOpenMap _ (isOpen_reg D.Q'.cs)
  have hGG : ∀ᶠ z in 𝓝 (vc D.Q'.cs e.1), ∀ i, G (D.Lc z) i = (D.kap (c i) : ℂ) * G' z (π i) := by
    have h1 : ∀ᶠ x in 𝓝 e.1, x ∈ Reg D.Q'.cs → ∀ i, G (D.Lc (vc D.Q'.cs x)) i = (D.kap (c i) : ℂ) * G' (vc D.Q'.cs x) (π i) := by
      have h2 := hev.and hev'
      rw [nhds_subtype_eq_comap, eventually_comap] at h2
      filter_upwards [h2] with x hx hxr i
      obtain ⟨h3, h4⟩ := hx ⟨x, hxr⟩ rfl
      rw [← h3 i, h4]
    have h5 : ∀ᶠ x in 𝓝 e.1, ∀ i, G (D.Lc (vc D.Q'.cs x)) i = (D.kap (c i) : ℂ) * G' (vc D.Q'.cs x) (π i) := by
      filter_upwards [h1, (isOpen_reg D.Q'.cs).mem_nhds e.2] with x hx hxr using hx hxr
    have h6 : Tendsto (vcH D.Q'.cs).symm (𝓝 (vc D.Q'.cs e.1)) (𝓝 e.1) := by
      have := (vcH D.Q'.cs).symm.continuous.tendsto (vc D.Q'.cs e.1)
      rwa [← vcH_apply, Homeomorph.symm_apply_apply] at this
    filter_upwards [h6.eventually h5] with z hz i
    have h7 : vc D.Q'.cs ((vcH D.Q'.cs).symm z) = z := (vcH D.Q'.cs).apply_symm_apply z
    have h8 := hz i
    rwa [h7] at h8
  have hS : ∀ j, IsSol D.Q'.cs D.Q'.chi (fun z => G' z j) (vc D.Q'.cs e.1) := fun j => by
    have h0 : IsSol D.Q'.cs D.Q'.chi (fun _ => (0 : ℂ)) (vc D.Q'.cs e.1) := by
      refine ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => ?_, ?_⟩⟩ <;> simp
    have h1 := (sol_comb D.Q'.cs D.Q'.chi h0 (G := fun z _ => G (D.Lc z) (t j)) (fun _ => D.sol_res (hG2 (t j)))
      (fun i => if i = j then -(D.kap (c (t j)) : ℂ)⁻¹ else 0)).1
    have h2 : (fun z => (0 : ℂ) - ∑ i : D.Q'.B, (if i = j then -(D.kap (c (t j)) : ℂ)⁻¹ else 0) * G (D.Lc z) (t j)) = fun z => G' z j := by
      funext z; simp [G']
    rwa [h2] at h1
  have hGd : ∀ i, DifferentiableAt ℂ (fun z => G z i) (D.Lc (vc D.Q'.cs e.1)) := fun i => (hG2 i).1.differentiableAt
  have hinv' : (fderiv ℂ G' (vc D.Q'.cs e.1)).IsInvertible := by
    have hi : Function.Injective (fderiv ℂ G' (vc D.Q'.cs e.1)) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have h1 : fderiv ℂ G (D.Lc (vc D.Q'.cs e.1)) (D.Lc w) = 0 := funext fun i => by
        rw [fd_coord hGd]
        have h2 : fderiv ℂ (fun z => G (D.Lc z) i) (vc D.Q'.cs e.1) = (fderiv ℂ (fun z => G z i) (D.Lc (vc D.Q'.cs e.1))).comp D.Lc :=
          ((hGd i).hasFDerivAt.comp _ D.Lc.hasFDerivAt).fderiv
        have h3 : (fun z => G (D.Lc z) i) =ᶠ[𝓝 (vc D.Q'.cs e.1)] fun z => (D.kap (c i) : ℂ) * G' z (π i) := hGG.mono fun z hz => hz i
        have h4 := congrArg (fun T : (D.Q'.B → ℂ) →L[ℂ] ℂ => T w) (h2.symm.trans h3.fderiv_eq)
        have h5 : fderiv ℂ (fun z => (D.kap (c i) : ℂ) * G' z (π i)) (vc D.Q'.cs e.1) = (D.kap (c i) : ℂ) • fderiv ℂ (fun z => G' z (π i)) (vc D.Q'.cs e.1) :=
          ((hS (π i)).1.differentiableAt.hasFDerivAt.const_mul _).fderiv
        rw [h5] at h4
        have h6 : fderiv ℂ (fun z => G' z (π i)) (vc D.Q'.cs e.1) w = 0 := by
          rw [← fd_coord (fun j => (hS j).1.differentiableAt), hw]; rfl
        refine h4.trans ?_
        show (D.kap (c i) : ℂ) • (fderiv ℂ (fun z => G' z (π i)) (vc D.Q'.cs e.1) w) = 0
        rw [h6, smul_zero]
      obtain ⟨E, hE⟩ := hG3
      have h7 : D.Lc w = 0 := by
        rw [← hE] at h1
        exact E.injective (h1.trans (map_zero E).symm)
      have h8 : D.LC ((vcH D.Q'.cs).symm w) = D.LC 0 := vc_inj D.Q.cs (by
        rw [← D.Lc_vc, ← D.Lc_vc]
        have h9 : vc D.Q'.cs ((vcH D.Q'.cs).symm w) = w := (vcH D.Q'.cs).apply_symm_apply w
        have h10 : vc D.Q'.cs 0 = 0 := by funext i; show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0; simp
        rw [h9, h10, h7, map_zero])
      have h11 : (vcH D.Q'.cs).symm w = 0 := by
        obtain ⟨v, hv⟩ := (toVC D.Q'.cs).surjective ((vcH D.Q'.cs).symm w)
        rw [← hv, D.LC_to, map_zero] at h8
        have h12 := (LinearEquiv.map_eq_zero_iff _).1 h8
        have h13 : v = 0 := Prod.ext (D.hF.lm_inj ((congrArg Prod.fst h12).trans (map_zero D.Lm).symm)) (D.hF.lm_inj ((congrArg Prod.snd h12).trans (map_zero D.Lm).symm))
        rw [← hv, h13, map_zero]
      have h14 : vc D.Q'.cs ((vcH D.Q'.cs).symm w) = w := (vcH D.Q'.cs).apply_symm_apply w
      rw [← h14, h11]
      funext i; show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0; simp
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ G' (vc D.Q'.cs e.1)).toLinearMap hi).toContinuousLinearEquiv, by ext1 w; rfl⟩
  exact ⟨G', hev', hS, hinv', fun f hf => sol_span D.Q'.cs D.Q'.chi (fun u hu => pr_ne D.Q'.cs (by
    rcases (fold_ontoAux.mem_parts D.Q' u.1).1 u.2 with ⟨h1, -⟩ | ⟨i, hi⟩
    · exact h1
    · exfalso
      have := hu i
      rw [← hi] at this
      simp [simpleRoot] at this
      linarith) e.2) hf hS hinv'⟩

/-- **the folding theorem for the opposition involution**: each period map of `W` restricts to a period map of `W'` -/
theorem fold_opp (heven : Even D.Q.chi.order) (hop : D.δ = HXRF.U01Aux.oppPerm D.Q) {Φ : Orb D.Q.cs ≃ₜ CS D.Q.chi} (hΦ : IsPer D.Q.cs D.Q.chi Φ) :
    ∃ Φ' : Orb D.Q'.cs ≃ₜ CS D.Q'.chi, IsPer D.Q'.cs D.Q'.chi Φ' ∧ ∀ e, D.io2 (Φ' (oc D.Q'.cs e)).1 = (Φ (oc D.Q.cs (D.LR e))).1 :=
  D.per_res hΦ (D.im_opp heven hop hΦ)

end FD
end CLFOLDOPP

open Topology Filter
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ### the path of type A -/
section TypeA
variable {m : ℕ}

local notation "bf" => F16.CoxeterMatrix.geometricForm

theorem cos_inj {a b : ℕ} (hb : 1 ≤ b) (h : Real.cos (Real.pi / a) = Real.cos (Real.pi / b)) : a = b := by
  have hm : ∀ c : ℕ, Real.pi / (c : ℝ) ∈ Set.Icc 0 Real.pi := fun c => ⟨by positivity, by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h]; simp [Real.pi_pos.le]
    · exact div_le_self Real.pi_pos.le (by exact_mod_cast h)⟩
  have h1 := Real.injOn_cos (hm a) (hm b) h
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have ha' : (a : ℝ) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at h1
    exact (div_ne_zero Real.pi_ne_zero hb') h1.symm
  rw [div_eq_div_iff ha' hb'] at h1
  exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero h1).symm

theorem fA (i j : Fin m) : bf (CoxeterMatrix.A m) (simpleRoot i) (simpleRoot j) = if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -(1 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  show -Real.cos (Real.pi / ((if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 : ℕ) : ℝ)) = _
  split_ifs <;> norm_num

/-- a vector with the coordinates `y 0, …, y (m - 1)` -/
noncomputable def vA (m : ℕ) (y : ℕ → ℝ) : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => y i

theorem vA_apply (y : ℕ → ℝ) (i : Fin m) : vA m y i = y i := rfl

theorem form_vA (y : ℕ → ℝ) (i : Fin m) : bf (CoxeterMatrix.A m) (simpleRoot i) (vA m y) =
    y i - (if (i : ℕ) = 0 then 0 else y (i - 1)) / 2 - (if (i : ℕ) + 1 < m then y (i + 1) else 0) / 2 := by
  rw [form_sum]
  have h1 : ∀ k : Fin m, bf (CoxeterMatrix.A m) (simpleRoot i) (simpleRoot k) * vA m y k =
      (if k = i then y k else 0) - (if (k : ℕ) + 1 = i then y k else 0) / 2 - (if (i : ℕ) + 1 = k then y k else 0) / 2 := fun k => by
    rw [fA, vA_apply]
    by_cases e1 : i = k
    · subst e1; simp
    · have e1' : ¬ k = i := fun h => e1 h.symm
      by_cases e2 : (k : ℕ) + 1 = i
      · have e3 : ¬ (i : ℕ) + 1 = k := by omega
        simp [e1, e1', e2, e3]; ring
      · by_cases e3 : (i : ℕ) + 1 = k
        · simp [e1, e1', e2, e3]; ring
        · simp [e1, e1', e2, e3]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have h2 : ∑ k : Fin m, (if k = i then y k else 0) = y i := by simp
  have h3 : ∑ k : Fin m, (if (k : ℕ) + 1 = i then y k else 0) = if (i : ℕ) = 0 then 0 else y (i - 1) := by
    split_ifs with h
    · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    · have hi := i.2
      rw [Fintype.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin m)]
      · rw [if_pos (by show (i : ℕ) - 1 + 1 = i; omega)]
      · intro k hk; exact if_neg fun e => hk (Fin.ext (by show (k : ℕ) = i - 1; omega))
  have h4 : ∑ k : Fin m, (if (i : ℕ) + 1 = k then y k else 0) = if (i : ℕ) + 1 < m then y (i + 1) else 0 := by
    split_ifs with h
    · rw [Fintype.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin m)]
      · exact if_pos rfl
      · intro k hk; exact if_neg fun e => hk (Fin.ext e.symm)
    · exact Finset.sum_eq_zero fun k _ => if_neg (by have := k.2; omega)
  rw [h2, h3, h4]

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A m) W) (χ : Bicolouring cs)

theorem col_succ {i j : Fin m} (h : (i : ℕ) + 1 = j) : χ.colour i ≠ χ.colour j := fun e => by
  have hne : i ≠ j := fun h' => by rw [h'] at h; omega
  have h1 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne e
  rw [fA, if_neg hne, if_pos (Or.inr h)] at h1
  norm_num at h1

theorem col_par (hm : 0 < m) : ∀ (k : ℕ) (hk : k < m), χ.colour ⟨k, hk⟩ = if Even k then χ.colour ⟨0, hm⟩ else !χ.colour ⟨0, hm⟩ := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := col_succ cs χ (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl
    by_cases he : Even k
    · have he' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
      rw [if_pos he] at h1; rw [if_neg he', ← h1]
      exact (Bool.eq_not_of_ne h2.symm)
    · have he' : Even (k + 1) := by rw [Nat.even_add_one]; exact he
      rw [if_neg he] at h1; rw [if_pos he']
      rw [h1] at h2
      have := Bool.eq_not_of_ne h2.symm
      rw [this, Bool.not_not]

/-- **the Coxeter number of the path with `2 n - 1` vertices is even**: the Coxeter element has the eigenvalue `-1` -/
theorem even_A {n : ℕ} (hn : 1 ≤ n) (hmn : m = 2 * n - 1) : Even χ.order := by
  have hm : 0 < m := by omega
  let y : ℕ → ℝ := fun k => if Even k then (-1) ^ (k / 2) else 0
  set x := vA m y with hx
  set c0 := χ.colour ⟨0, hm⟩ with hc0
  have hc : ∀ i : Fin m, χ.colour i = c0 ↔ Even (i : ℕ) := fun i => by
    have := col_par cs χ hm i i.2
    rw [Fin.eta] at this
    rw [this]
    by_cases he : Even (i : ℕ)
    · simp [he, hc0]
    · simp [he, hc0]
  have hf1 : ∀ i : Fin m, Even (i : ℕ) → bf (CoxeterMatrix.A m) (simpleRoot i) x = y i := fun i he => by
    rw [hx, form_vA]
    have h1 : (if (i : ℕ) = 0 then (0 : ℝ) else y (i - 1)) = 0 := by
      split_ifs with h
      · rfl
      · have : ¬ Even ((i : ℕ) - 1) := by obtain ⟨r, hr⟩ := he; rintro ⟨s, hs⟩; omega
        simp [y, this]
    have h2 : (if (i : ℕ) + 1 < m then y (i + 1) else 0) = 0 := by
      split_ifs with h
      · have : ¬ Even ((i : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
        simp [y, this]
      · rfl
    rw [h1, h2]; ring
  have hf2 : ∀ i : Fin m, ¬ Even (i : ℕ) → bf (CoxeterMatrix.A m) (simpleRoot i) x = 0 := fun i he => by
    rw [hx, form_vA]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 he
    have hi := i.2
    rw [if_neg (by omega), if_pos (by omega)]
    have h1 : y i = 0 := by simp [y, he]
    have h2 : y ((i : ℕ) - 1) = (-1) ^ r := by
      have h3 : (i : ℕ) - 1 = 2 * r := by omega
      rw [h3]; simp [y]
    have h4 : y ((i : ℕ) + 1) = (-1) ^ (r + 1) := by
      have h3 : (i : ℕ) + 1 = 2 * (r + 1) := by omega
      rw [h3]; simp only [y]; rw [if_pos (even_two_mul _), Nat.mul_div_cancel_left _ two_pos]
    rw [h1, h2, h4, pow_succ]; ring
  have hp1 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod c0) x = -x := by
    rw [F44.Bridge.prod_apply]
    ext j
    rw [Finsupp.sub_apply, Finset.sum_apply', Finsupp.neg_apply]
    have h1 : ∀ i ∈ Finset.univ.filter (fun i => χ.colour i = c0), ((2 * bf (CoxeterMatrix.A m) (simpleRoot i) x) • (simpleRoot i : Fin m →₀ ℝ)) j = if i = j then 2 * y i else 0 := fun i hi => by
      rw [hf1 i ((hc i).1 (Finset.mem_filter.1 hi).2)]
      by_cases hij : i = j
      · subst hij; simp [simpleRoot]
      · simp [simpleRoot, Finsupp.single_apply, hij]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    show y j - _ = -y j
    have hmem : j ∈ Finset.univ.filter (fun i => χ.colour i = c0) ↔ Even (j : ℕ) := by rw [Finset.mem_filter, ← hc j]; simp
    by_cases he : Even (j : ℕ)
    · rw [if_pos (hmem.2 he)]; ring
    · rw [if_neg fun h => he (hmem.1 h)]
      have : y j = 0 := by simp [y, he]
      rw [this]; ring
  have hp2 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod !c0) x = x := by
    rw [F44.Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
    intro i hi
    have h1 : ¬ Even (i : ℕ) := fun h => by
      have h2 := (hc i).2 h
      have h3 := (Finset.mem_filter.1 hi).2
      rw [h2] at h3
      cases hcc : c0 <;> simp [hcc] at h3
    rw [hf2 i h1, mul_zero, zero_smul]
  have hcx : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = -x := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    cases hcc : c0
    · rw [hcc] at hp1 hp2
      rw [hp1, map_neg]; exact congrArg Neg.neg hp2
    · rw [hcc] at hp1 hp2
      have h2 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) x = x := hp2
      rw [h2, hp1]
  have hpow : ∀ k : ℕ, F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) x = (-1 : ℝ) ^ k • x := fun k => by
    induction k with
    | zero => rw [pow_zero, map_one, pow_zero, one_smul]; rfl
    | succ k ih => rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply, ih, map_smul, hcx, pow_succ, mul_neg_one, smul_neg, neg_smul]
  by_contra hodd
  have h1 := hpow χ.order
  have h2 : (χ.prod true * χ.prod false) ^ χ.order = 1 := pow_orderOf_eq_one _
  rw [h2, map_one, (Nat.not_even_iff_odd.1 hodd).neg_one_pow, neg_one_smul] at h1
  have h3 := DFunLike.congr_fun h1 (⟨0, hm⟩ : Fin m)
  have h4 : x ⟨0, hm⟩ = 1 := by show y 0 = 1; simp [y]
  rw [Finsupp.neg_apply, h4] at h3
  have h5 : (1 : (Fin m →₀ ℝ) →ₗ[ℝ] (Fin m →₀ ℝ)) x ⟨0, hm⟩ = 1 := h4
  rw [h5] at h3
  norm_num at h3

/-- `-1` is not in the group of the path with at least two vertices: `g ω - ω` is an integral combination of the simple roots -/
theorem neg_A (hm : 2 ≤ m) (g : W) (hg : ∀ v, F16.CoxeterSystem.geometricRepresentation cs g v = -v) : False := by
  let y : ℕ → ℝ := fun k => ((m : ℝ) - k) / (m + 1)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  set o := vA m y with ho
  have hint : ∀ i : Fin m, ∃ z : ℤ, 2 * bf (CoxeterMatrix.A m) (simpleRoot i) o = z := fun i => by
    have hi := i.2
    have h1 : (if (i : ℕ) + 1 < m then y (i + 1) else 0) = ((m : ℝ) - ((i : ℕ) + 1)) / (m + 1) := by
      split_ifs with h
      · simp [y]
      · have : (m : ℝ) = (i : ℕ) + 1 := by exact_mod_cast (by omega : m = (i : ℕ) + 1)
        rw [this]; simp
    rw [ho, form_vA, h1]
    by_cases h0 : (i : ℕ) = 0
    · refine ⟨1, ?_⟩
      rw [if_pos h0]; simp only [y, h0]; push_cast; field_simp; ring
    · refine ⟨0, ?_⟩
      rw [if_neg h0]
      have : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℕ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [y, this]; push_cast; field_simp; ring
  have hint2 : ∀ i j : Fin m, ∃ z : ℤ, 2 * bf (CoxeterMatrix.A m) (simpleRoot i) (simpleRoot j) = z := fun i j => by
    rw [fA]
    split_ifs
    · exact ⟨2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hP : ∀ g : W, ∀ k : Fin m, ∃ z : ℤ, F16.CoxeterSystem.geometricRepresentation cs g o k - o k = z := fun g => by
    induction g using cs.simple_induction_left with
    | one => intro k; exact ⟨0, by rw [map_one]; simp⟩
    | mul_simple_left g i ih =>
      intro k
      choose z hz using ih
      choose c hc using hint2 i
      obtain ⟨r, hr⟩ := hint i
      set v := F16.CoxeterSystem.geometricRepresentation cs g o with hv
      have h1 : 2 * bf (CoxeterMatrix.A m) (simpleRoot i) v = r + ∑ j, (c j : ℝ) * z j := by
        have h2 : v = o + (v - o) := by abel
        rw [h2, map_add, mul_add, hr, form_sum _ (v - o), Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hc, Finsupp.sub_apply, hz]
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, h1, Finsupp.sub_apply, Finsupp.smul_apply]
      by_cases hik : i = k
      · refine ⟨z k - (r + ∑ j, c j * z j), ?_⟩
        have h3 : (simpleRoot i : Fin m →₀ ℝ) k = 1 := by simp [simpleRoot, hik]
        rw [h3]; push_cast; rw [← hz k, smul_eq_mul]; ring
      · refine ⟨z k, ?_⟩
        have h3 : (simpleRoot i : Fin m →₀ ℝ) k = 0 := by simp [simpleRoot, Finsupp.single_apply, hik]
        rw [h3, ← hz k, smul_eq_mul]; ring
  obtain ⟨z, hz⟩ := hP g ⟨m - 1, by omega⟩
  rw [hg, Finsupp.neg_apply, ho, vA_apply] at hz
  have h1 : y (((⟨m - 1, by omega⟩ : Fin m) : ℕ)) = 1 / (m + 1) := by
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    simp only [y, this]; congr 1; ring
  rw [h1] at hz
  have hm2 : (2 : ℝ) < (m : ℝ) + 1 := by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
                                         linarith
  have h2 : (z : ℝ) * (m + 1) = -2 := by rw [← hz]; field_simp; ring
  have h3 : z * ((m : ℤ) + 1) = -2 := by exact_mod_cast h2
  have h4 : ((m : ℤ) + 1) ∣ 2 := ⟨-z, by linarith⟩
  have h5 := Int.le_of_dvd two_pos h4
  omega

/-- a symmetry of the path is the identity or the flip -/
theorem flip_A (δ : Equiv.Perm (Fin m)) (hδ : ∀ i j, CoxeterMatrix.A m (δ i) (δ j) = CoxeterMatrix.A m i j) (h1 : δ ≠ 1) (i : Fin m) : ((δ i : Fin m) : ℕ) = m - 1 - i := by
  have hadj : ∀ i j : Fin m, ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) ↔ ((δ j : Fin m) : ℕ) + 1 = δ i ∨ ((δ i : Fin m) : ℕ) + 1 = δ j := fun i j => by
    have key : ∀ i j : Fin m, CoxeterMatrix.A m i j = 3 ↔ ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) := fun i j => by
      show (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 3 ↔ _
      split_ifs with a b
      · subst a; simp
      · simp [b]
      · simp only [b, iff_false]; norm_num
    rw [← key, ← key, hδ]
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hd0 := (δ ⟨0, hm⟩).2
  have hstep : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a + 1 = b → ((δ ⟨b, hb⟩ : Fin m) : ℕ) + 1 = δ ⟨a, ha⟩ ∨ ((δ ⟨a, ha⟩ : Fin m) : ℕ) + 1 = δ ⟨b, hb⟩ := fun a b ha hb h =>
    (hadj ⟨a, ha⟩ ⟨b, hb⟩).1 (Or.inr h)
  have hne : ∀ (k : ℕ) (hk : k + 2 < m), ((δ ⟨k + 2, hk⟩ : Fin m) : ℕ) ≠ δ ⟨k, by omega⟩ := fun k hk h => by
    have := congrArg Fin.val (δ.injective (Fin.ext h))
    simp at this
  rcases Nat.eq_zero_or_pos ((δ ⟨0, hm⟩ : Fin m) : ℕ) with h0 | h0
  · exfalso
    apply h1
    have hall : ∀ k (hk : k < m), ((δ ⟨k, hk⟩ : Fin m) : ℕ) = k := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k, ih, hk with
        | 0, _, _ => exact h0
        | 1, _, hk => have := hstep 0 1 hm hk rfl; omega
        | k + 2, ih, hk =>
          have h2 := hstep (k + 1) (k + 2) (by omega) hk rfl
          have h3 := ih (k + 1) (by omega) (by omega)
          have h4 := ih k (by omega) (by omega)
          have h5 := hne k hk
          omega
    exact Equiv.ext fun i => Fin.ext (hall i i.2)
  · by_cases hl : ((δ ⟨0, hm⟩ : Fin m) : ℕ) = m - 1
    · have hall : ∀ k (hk : k < m), ((δ ⟨k, hk⟩ : Fin m) : ℕ) = m - 1 - k := fun k => by
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          match k, ih, hk with
          | 0, _, _ => simpa using hl
          | 1, _, hk => have := hstep 0 1 hm hk rfl; have := (δ ⟨1, hk⟩).2; omega
          | k + 2, ih, hk =>
            have h2 := hstep (k + 1) (k + 2) (by omega) hk rfl
            have h3 := ih (k + 1) (by omega) (by omega)
            have h4 := ih k (by omega) (by omega)
            have h5 := hne k hk
            have h6 := (δ ⟨k + 2, hk⟩).2
            omega
      exact hall i i.2
    · exfalso
      have a1 := hadj ⟨0, hm⟩ (δ.symm ⟨((δ ⟨0, hm⟩ : Fin m) : ℕ) - 1, by omega⟩)
      have a2 := hadj ⟨0, hm⟩ (δ.symm ⟨((δ ⟨0, hm⟩ : Fin m) : ℕ) + 1, by omega⟩)
      rw [Equiv.apply_symm_apply] at a1 a2
      have b1 := a1.2 (Or.inl (by show ((δ ⟨0, hm⟩ : Fin m) : ℕ) - 1 + 1 = _; omega))
      have b2 := a2.2 (Or.inr rfl)
      have b3 : δ.symm ⟨((δ ⟨0, hm⟩ : Fin m) : ℕ) - 1, by omega⟩ = δ.symm ⟨((δ ⟨0, hm⟩ : Fin m) : ℕ) + 1, by omega⟩ := Fin.ext (by
        have b4 : ((⟨0, hm⟩ : Fin m) : ℕ) = 0 := rfl
        rw [b4] at b1 b2; omega)
      have b5 := congrArg Fin.val (δ.symm.injective b3)
      simp only at b5
      omega

end TypeA
end CLFOLDOPP

open Topology Filter
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

local notation "bf" => F16.CoxeterMatrix.geometricForm

/-- a folding with other names of the simple reflections of the folded group -/
theorem fold_re {Q Q'' Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q''.B → Finset Q.B} {Lm : (Q''.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q''.G →* Q.G} (hF : IsFold Q δ Q'' orb Lm ψ)
    (e : Q'.B ≃ Q''.B) (hM : ∀ b c, Q'.M b c = Q''.M (e b) (e c)) (hcol : ∀ b, Q'.chi.colour b = Q''.chi.colour (e b)) :
    ∃ (orb' : Q'.B → Finset Q.B) (Lm' : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ' : Q'.G →* Q.G), IsFold Q δ Q' orb' Lm' ψ' := by
  let R : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q''.B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ e
  have hR : ∀ b, R (simpleRoot b) = simpleRoot (e b) := fun b => by simp [R, simpleRoot, Finsupp.mapDomain_single]
  have hRi : Function.Injective R := Finsupp.mapDomain_injective e.injective
  have hRs : Function.Surjective R := Finsupp.mapDomain_surjective e.surjective
  have hl : Q'.M.IsLiftable fun b => Q''.cs.simple (e b) := fun b c => by rw [hM]; exact Q''.cs.simple_mul_simple_pow _ _
  let θ : Q'.G →* Q''.G := Q'.cs.lift ⟨_, hl⟩
  have hθ : ∀ b, θ (Q'.cs.simple b) = Q''.cs.simple (e b) := fun b => Q'.cs.lift_apply_simple hl b
  have hform : ∀ (b : Q'.B) (y : Q'.B →₀ ℝ), bf Q'.M (simpleRoot b) y = bf Q''.M (simpleRoot (e b)) (R y) := fun b y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single j r =>
      have h1 : (Finsupp.single j r : Q'.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
      rw [h1, map_smul, map_smul, map_smul, hR, F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  have heq : ∀ g y, R (sig Q' g y) = sig Q'' (θ g) (R y) := fun g => by
    induction g using Q'.cs.simple_induction_left with
    | one => intro y; rw [map_one]; simp [sig]
    | mul_simple_left g b ih =>
      intro y
      have h1 : sig Q' (Q'.cs.simple b * g) y = sig Q' (Q'.cs.simple b) (sig Q' g y) := F16.Glue.geometricRepresentation_mul_apply _ _ _ _
      have h2 : sig Q'' (θ (Q'.cs.simple b * g)) (R y) = sig Q'' (θ (Q'.cs.simple b)) (sig Q'' (θ g) (R y)) := by
        rw [map_mul]; exact F16.Glue.geometricRepresentation_mul_apply _ _ _ _
      rw [h1, h2, ← ih, hθ]
      unfold sig
      rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, F16.Glue.geometricReflection_apply, map_sub, map_smul, hR, hform]
  have hθi : Function.Injective θ := fun g g' h => F16.Glue.geometricRepresentation_injective Q'.cs (LinearMap.ext fun y => hRi (by
    have h1 := heq g y
    rw [h, ← heq g' y] at h1
    exact h1))
  have hθs : Function.Surjective θ := fun g => by
    induction g using Q''.cs.simple_induction_left with
    | one => exact ⟨1, map_one _⟩
    | mul_simple_left g b ih =>
      obtain ⟨g', rfl⟩ := ih
      exact ⟨Q'.cs.simple (e.symm b) * g', by rw [map_mul, hθ, Equiv.apply_symm_apply]⟩
  refine ⟨fun b => orb (e b), Lm ∘ₗ R, ψ.comp θ, ?_⟩
  exact
    { orb_cover := fun i => by obtain ⟨b, hb⟩ := hF.orb_cover i; exact ⟨e.symm b, by simpa using hb⟩
      orb_ne := fun b => hF.orb_ne _
      orb_eq := fun b i hi => hF.orb_eq _ i hi
      orb_inj := hF.orb_inj.comp e.injective
      lm_inj := hF.lm_inj.comp hRi
      lm_range := fun y => by
        rw [← hF.lm_range y]
        constructor
        · rintro ⟨v, rfl⟩; exact ⟨R v, rfl⟩
        · rintro ⟨v, rfl⟩; obtain ⟨u, rfl⟩ := hRs v; exact ⟨u, rfl⟩
      lm_simple := fun b => by rw [LinearMap.comp_apply, hR]; exact hF.lm_simple _
      psi_inj := hF.psi_inj.comp hθi
      psi_range := fun g => by
        rw [← hF.psi_range g]
        constructor
        · rintro ⟨v, rfl⟩; exact ⟨θ v, rfl⟩
        · rintro ⟨v, rfl⟩; obtain ⟨u, rfl⟩ := hθs v; exact ⟨u, rfl⟩
      equivar := fun g y => by rw [LinearMap.comp_apply, heq, hF.equivar]; rfl
      colour := fun b i hi => (hcol b).trans (hF.colour _ i hi) }

theorem irr_path {m : ℕ} (hm : 0 < m) (M : CoxeterMatrix (Fin m)) (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → M i j ≠ 2) : IsIrreducible M := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨this, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, hm⟩, ?_⟩⟩
  have hall : ∀ k (hk : k < m), (coxeterGraph M).Reachable ⟨0, hm⟩ ⟨k, hk⟩ := fun k => by
    induction k with
    | zero => intro hk; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      have h1 := h ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      have h2 : (⟨k, by omega⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := fun e => by have := congrArg Fin.val e; simp at this
      unfold coxeterGraph; simp [h1, h2]
  exact fun k => hall k k.2

theorem fA' {m : ℕ} (i j : Fin m) : bf (CoxeterMatrix.A m) (simpleRoot i) (simpleRoot j) = if (i : ℕ) = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -(1 / 2) else 0 := by
  rw [fA]; simp only [Fin.ext_iff]

theorem fB {n : ℕ} (b c : Fin n) : CoxeterMatrix.B n b c = if (b : ℕ) = c then 1 else if ((b : ℕ) = n - 1 ∧ (c : ℕ) = n - 2) ∨ ((c : ℕ) = n - 1 ∧ (b : ℕ) = n - 2) then 4 else if (c : ℕ) + 1 = b ∨ (b : ℕ) + 1 = c then 3 else 2 := by
  show (if b = c then 1 else _) = _
  simp only [Fin.ext_iff]

/-- **type B from type A**: `(I)` for the group of type `A_(2n-1)` gives `(I)` for the group of type `B_n`, for each `n ≥ 2` -/
theorem type_B {n : ℕ} (hn : 2 ≤ n) {W W' : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A (2 * n - 1)) W) (hA : ∀ χ : Bicolouring cs, HolForm cs χ)
    [Group W'] [Finite W'] (cs' : CoxeterSystem (CoxeterMatrix.B n) W') (χ' : Bicolouring cs') : HolForm cs' χ' := by
  have hdiff : ∀ b c : Fin n, (b : ℕ) + 1 = c → χ'.colour b ≠ χ'.colour c := fun b c h e => by
    have hne : b ≠ c := fun h' => by rw [h'] at h; omega
    have h1 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ' hne e
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, fB, if_neg (by omega)] at h1
    split_ifs at h1 with h2 h3
    · norm_num at h1
    · norm_num at h1
    · exact h3 (Or.inr h)
  -- the colouring of the path
  let mn : Fin (2 * n - 1) → Fin n := fun i => ⟨min i (2 * n - 2 - i), by have := i.2; omega⟩
  let χ : Bicolouring cs :=
    { colour := fun i => χ'.colour (mn i)
      comm := fun i j h => by
        by_cases hij : i = j
        · rw [hij]
        by_cases hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
        · exfalso
          have hi := i.2
          have hj := j.2
          have h1 : ((mn i : Fin n) : ℕ) + 1 = mn j ∨ ((mn j : Fin n) : ℕ) + 1 = mn i := by
            show min (i : ℕ) (2 * n - 2 - i) + 1 = min (j : ℕ) (2 * n - 2 - j) ∨ min (j : ℕ) (2 * n - 2 - j) + 1 = min (i : ℕ) (2 * n - 2 - i)
            omega
          rcases h1 with h1 | h1
          · exact hdiff _ _ h1 h
          · exact hdiff _ _ h1 h.symm
        · have h2 := cs.simple_mul_simple_pow i j
          have h3 : CoxeterMatrix.A (2 * n - 1) i j = 2 := by
            show (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 2
            rw [if_neg hij, if_neg hadj]
          rw [h3, pow_two] at h2
          have h4 := eq_inv_of_mul_eq_one_left h2
          rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4
          exact h4 }
  have irrA : IsIrreducible (CoxeterMatrix.A (2 * n - 1)) := irr_path (by omega) _ fun i j h => by
    show (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) ≠ 2
    rw [if_neg fun e => by rw [e] at h; omega, if_pos (Or.inr h)]; norm_num
  have irrB : IsIrreducible (CoxeterMatrix.B n) := irr_path (by omega) _ fun i j h => by
    rw [fB, if_neg (by omega)]; split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact absurd (Or.inr h) h2
  let Q : CoxFactor := { B := Fin (2 * n - 1), M := CoxeterMatrix.A (2 * n - 1), G := W, cs := cs, chi := χ, irr := irrA }
  let Q' : CoxFactor := { B := Fin n, M := CoxeterMatrix.B n, G := W', cs := cs', chi := χ', irr := irrB }
  have heven : Even Q.chi.order := even_A cs χ (n := n) (by omega) rfl
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  have hδ1 : HXRF.U01Aux.oppPerm Q ≠ 1 := fun h => neg_A cs (by omega) (longest cs Set.univ) fun v => by
    have h1 := LFOLD.opp_neg Q v
    rw [h] at h1
    have h2 : Finsupp.mapDomain (1 : Equiv.Perm Q.B) v = v := Finsupp.mapDomain_id
    rw [h2] at h1
    exact h1
  have hflip : ∀ i : Fin (2 * n - 1), ((HXRF.U01Aux.oppPerm Q i : Fin (2 * n - 1)) : ℕ) = 2 * n - 1 - 1 - i := flip_A (HXRF.U01Aux.oppPerm Q) hδ.1 hδ1
  obtain ⟨Q'', orb, Lm, ψ, hF⟩ := fold_exists Q (HXRF.U01Aux.oppPerm Q) hδ hδ2 hδ1
  let D : FD := ⟨Q, HXRF.U01Aux.oppPerm Q, Q'', orb, Lm, ψ, hδ, hδ2, hδ1, hF⟩
  -- the names of the orbits
  let r : Fin n → Fin (2 * n - 1) := fun b => ⟨b, by have := b.2; omega⟩
  choose e0 he0 using fun b : Fin n => hF.orb_cover (r b)
  have hinj : Function.Injective e0 := fun b c h => by
    have h1 := he0 b
    rw [h, hF.orb_eq _ _ (he0 c)] at h1
    have hb := b.2
    have hc := c.2
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · exact Fin.ext (congrArg (fun i : Fin (2 * n - 1) => (i : ℕ)) h2)
    · have h3 := congrArg Fin.val (Finset.mem_singleton.1 h2)
      rw [hflip] at h3
      have h4 : (b : ℕ) = 2 * n - 1 - 1 - c := h3
      exact Fin.ext (by omega)
  have hsurj : Function.Surjective e0 := fun x => by
    obtain ⟨i, hi⟩ : ∃ i : Fin (2 * n - 1), i ∈ orb x := hF.orb_ne x
    have hi2 := i.2
    have key : ∀ y : Q''.B, i ∈ orb y → y = x := fun y hy => hF.orb_inj (by rw [hF.orb_eq y i hy, hF.orb_eq x i hi])
    by_cases h : (i : ℕ) < n
    · exact ⟨⟨_, h⟩, key _ (he0 ⟨(i : ℕ), h⟩)⟩
    · have h1 : 2 * n - 1 - 1 - (i : ℕ) < n := by omega
      refine ⟨⟨2 * n - 1 - 1 - (i : ℕ), h1⟩, key _ ?_⟩
      rw [hF.orb_eq _ _ (he0 ⟨2 * n - 1 - 1 - (i : ℕ), h1⟩)]
      refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext ?_))
      rw [hflip]
      show (i : ℕ) = 2 * n - 1 - 1 - (2 * n - 1 - 1 - (i : ℕ))
      omega
  let e : Q'.B ≃ Q''.B := Equiv.ofBijective e0 ⟨hinj, hsurj⟩
  -- the images of the simple roots
  have hs1 : ∀ b : Fin n, (b : ℕ) = n - 1 → Lm (simpleRoot (e0 b)) = simpleRoot (r b) := fun b hb => by
    rcases D.lm_simple' (e0 b) (he0 b) with ⟨-, h⟩ | ⟨hne, -⟩
    · exact h
    · exact absurd (Fin.ext (by rw [hflip]; show 2 * n - 1 - 1 - (b : ℕ) = b; omega)) hne
  have hs2 : ∀ b : Fin n, (b : ℕ) ≠ n - 1 → Lm (simpleRoot (e0 b)) = (Real.sqrt 2)⁻¹ • (simpleRoot (r b) + simpleRoot (HXRF.U01Aux.oppPerm Q (r b))) := fun b hb => by
    rcases D.lm_simple' (e0 b) (he0 b) with ⟨h, -⟩ | ⟨-, h⟩
    · have h1 := congrArg Fin.val h
      rw [show D.δ (r b) = HXRF.U01Aux.oppPerm Q (r b) from rfl, hflip] at h1
      have h2 : 2 * n - 1 - 1 - (b : ℕ) = b := h1
      have := b.2
      omega
    · exact h
  have hvf : ∀ b : Fin n, ((r b : Fin (2 * n - 1)) : ℕ) = b := fun b => rfl
  have hM1 : ∀ b c : Fin n, (b : ℕ) < c → CoxeterMatrix.B n b c = Q''.M (e0 b) (e0 c) := fun b c hbc => by
    have hb := b.2
    have hc := c.2
    refine (cos_inj ?_ ?_).symm
    · rw [fB]; split_ifs <;> norm_num
    have h1 : bf Q''.M (simpleRoot (e0 b)) (simpleRoot (e0 c)) = -Real.cos (Real.pi / (Q''.M (e0 b) (e0 c) : ℕ)) := F16.Glue.geometricForm_simpleRoot_simpleRoot _ _
    have h2 : bf Q.M (Lm (simpleRoot (e0 b))) (Lm (simpleRoot (e0 c))) = bf Q''.M (simpleRoot (e0 b)) (simpleRoot (e0 c)) := D.iso _ _
    rw [h1] at h2
    have hv : ∀ i j : Fin (2 * n - 1), bf Q.M (simpleRoot i) (simpleRoot j) = if (i : ℕ) = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -(1 / 2) else 0 := fA'
    have hsq := FD.sq2
    rw [← neg_inj, ← h2, hs2 b (by omega), fB, if_neg (by omega)]
    have v1 := hv (r b) (r c)
    have v2 := hv (r b) (HXRF.U01Aux.oppPerm Q (r c))
    have v3 := hv (HXRF.U01Aux.oppPerm Q (r b)) (r c)
    have v4 := hv (HXRF.U01Aux.oppPerm Q (r b)) (HXRF.U01Aux.oppPerm Q (r c))
    have eb : ((r b : Fin (2 * n - 1)) : ℕ) = b := rfl
    have ec : ((r c : Fin (2 * n - 1)) : ℕ) = c := rfl
    have fb := hflip (r b)
    have fc := hflip (r c)
    rw [eb] at fb
    rw [ec] at fc
    rw [eb, ec, if_neg (by omega)] at v1
    rw [eb, fc, if_neg (by omega)] at v2
    rw [fb, ec] at v3
    rw [fb, fc, if_neg (by omega)] at v4
    by_cases hcn : (c : ℕ) = n - 1
    · rw [hs1 c hcn, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
      rw [if_neg (by omega)] at v3
      by_cases hb2 : (b : ℕ) = n - 2
      · rw [if_pos (by omega)] at v1 v3
        rw [v1, v3, if_pos (by omega)]
        push_cast
        rw [Real.cos_pi_div_four, smul_eq_mul]
        have h3 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by rw [eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ (by positivity)]; norm_num
        rw [h3]; ring
      · rw [if_neg (by omega)] at v1 v3
        rw [v1, v3, if_neg (by omega), if_neg (by omega)]
        push_cast
        rw [Real.cos_pi_div_two]; simp
    · rw [hs2 c hcn]
      rw [if_neg (by omega)] at v2 v3
      rw [if_neg (by omega)] at v3
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      rw [v2, v3, if_neg (show ¬ (((b : ℕ) = n - 1 ∧ (c : ℕ) = n - 2) ∨ ((c : ℕ) = n - 1 ∧ (b : ℕ) = n - 2)) by omega)]
      by_cases h3 : (b : ℕ) + 1 = c
      · rw [if_pos (by omega)] at v1 v4
        rw [v1, v4, if_pos (Or.inr h3)]
        push_cast
        rw [Real.cos_pi_div_three]
        linear_combination (-1) * hsq
      · rw [if_neg (by omega)] at v1 v4
        rw [v1, v4, if_neg (by omega)]
        push_cast
        rw [Real.cos_pi_div_two]; ring
  have hM : ∀ b c : Q'.B, Q'.M b c = Q''.M (e b) (e c) := fun b c => by
    show CoxeterMatrix.B n b c = Q''.M (e0 b) (e0 c)
    rcases lt_trichotomy ((show Fin n from b) : ℕ) ((show Fin n from c) : ℕ) with h | h | h
    · exact hM1 b c h
    · have h' : b = c := Fin.ext h
      rw [h', Q''.M.diagonal]; exact (CoxeterMatrix.B n).diagonal c
    · rw [Q''.M.symmetric]; exact ((CoxeterMatrix.B n).symmetric b c).trans (hM1 c b h)
  have hcol : ∀ b : Fin n, χ'.colour b = Q''.chi.colour (e0 b) := fun b => by
    have h1 : Q''.chi.colour (e0 b) = χ.colour (r b) := hF.colour _ _ (he0 b)
    have h2 : mn (r b) = b := Fin.ext (by
      have hb := b.2
      show min (b : ℕ) (2 * n - 2 - (b : ℕ)) = b
      omega)
    rw [h1]
    show χ'.colour b = χ'.colour (mn (r b))
    rw [h2]
  obtain ⟨orb', Lm', ψ', hF'⟩ := fold_re hF e hM hcol
  let D' : FD := ⟨Q, HXRF.U01Aux.oppPerm Q, Q', orb', Lm', ψ', hδ, hδ2, hδ1, hF'⟩
  obtain ⟨Φ, hΦ⟩ := hA χ
  obtain ⟨Φ', hΦ', -⟩ := D'.fold_opp heven rfl (Φ := Φ) hΦ
  exact ⟨Φ', hΦ'⟩

end CLFOLDOPP

/-! ### a period map that commutes with `δ` -/
namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- a real point with a trivial stabilizer on the line `u + t v` -/
theorem ex_line (Q : CoxFactor) (u v : Q.B →₀ ℝ) (h : ∀ g : Q.G, sig Q g u = u → sig Q g v = v → g = 1) : ∃ t : ℝ, ∀ g : Q.G, sig Q g (u + t • v) = u + t • v → g = 1 := by
  classical
  by_contra hc
  push Not at hc
  choose g hg hg1 using hc
  obtain ⟨s, t, hst, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have h1 := hg s
  have h2 := hg t
  rw [← he] at h2
  rw [map_add, map_smul] at h1 h2
  have h3 : (s - t) • (sig Q (g s) v - v) = 0 := by
    have : (s - t) • (sig Q (g s) v - v) = (sig Q (g s) u + s • sig Q (g s) v - (u + s • v)) - (sig Q (g s) u + t • sig Q (g s) v - (u + t • v)) := by module
    rw [this, h1, h2, sub_self, sub_self, sub_zero]
  have h4 : sig Q (g s) v = v := sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hst))
  rw [h4] at h1
  exact hg1 s (h _ (add_right_cancel h1) h4)

/-- if `δ z` is in the orbit of a point `z = (u, v)` with a trivial stabilizer, then the orbit of `z` has a point that `δ` fixes -/
theorem ex_fixed (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (u v : Q.B →₀ ℝ) (h : ∀ g : Q.G, sig Q g u = u → sig Q g v = v → g = 1) (g : Q.G) (hu : dV δ u = sig Q g u) (hv : dV δ v = sig Q g v) :
    ∃ w : Q.G, dV δ (sig Q w u) = sig Q w u ∧ dV δ (sig Q w v) = sig Q w v := by
  obtain ⟨φ, -, hφ⟩ := HXT487Aux.exists_dhom Q δ hδ
  have hφ' : ∀ (s : Q.G) (x : Q.B →₀ ℝ), dV δ (sig Q s x) = sig Q (φ s) (dV δ x) := fun s x => hφ s x
  obtain ⟨t, ht⟩ := ex_line Q u v h
  set x := u + t • v with hx
  have hdx : dV δ x = sig Q g x := by
    have h1 : dV δ x = dV δ u + t • dV δ v := by
      show Finsupp.lmapDomain ℝ ℝ δ (u + t • v) = Finsupp.lmapDomain ℝ ℝ δ u + t • Finsupp.lmapDomain ℝ ℝ δ v
      rw [map_add, map_smul]
    rw [h1, hu, hv, hx, map_add, map_smul]
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber Q.cs x
  have hw' : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (sig Q w x) := hw
  have hmul : ∀ (a b : Q.G) (y : Q.B →₀ ℝ), sig Q (a * b) y = sig Q a (sig Q b y) := fold_invfAux.sig_mul Q
  have h1 : dV δ (sig Q w x) = sig Q (φ w * g * w⁻¹) (sig Q w x) := by
    rw [hφ', hdx, ← hmul, ← hmul, inv_mul_cancel_right]
  have h2 : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (sig Q (φ w * g * w⁻¹) (sig Q w x)) := fun i => by
    rw [← h1]
    have h3 := fold_isoAux.diagram_form hδ (δ.symm i) (sig Q w x)
    rw [Equiv.apply_symm_apply] at h3
    exact h3.symm ▸ hw' _
  have h3 : sig Q (φ w * g * w⁻¹) (sig Q w x) = sig Q w x := F9.Glue.eq_of_mem_closedChamber Q.cs hw h2
  have h4 : w⁻¹ * (φ w * g) = 1 := ht _ (by
    rw [hmul]
    rw [← hmul, inv_mul_cancel_right] at h3
    rw [h3, ← hmul, inv_mul_cancel]
    show sig Q 1 x = x
    unfold sig; rw [map_one]; rfl)
  have h5 : φ w * g = w := by rw [inv_mul_eq_one] at h4; exact h4.symm
  exact ⟨w, by rw [hφ', hu, ← hmul, h5], by rw [hφ', hv, ← hmul, h5]⟩

/-- **a period map that commutes with `δ` has the image rule** -/
theorem comm_image (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (Φ : Orb Q.cs ≃ₜ CS Q.chi)
    (hc : ∀ e e' : Reg Q.cs, e'.1 = dC δ e.1 → ∀ a b : Lbl Q.cs, b.1 = dV δ a.1 → (Φ (oc Q.cs e')).1.1.1 b = (Φ (oc Q.cs e)).1.1.1 a ∧ (Φ (oc Q.cs e')).1.2.1 b = (Φ (oc Q.cs e)).1.2.1 a) (z : CS Q.chi) :
    (∃ (e' : Reg Q'.cs) (e : Reg Q.cs), e.1 = LV Lm e'.1 ∧ Φ (oc Q.cs e) = z) ↔ ∀ a b : Lbl Q.cs, b.1 = dV δ a.1 → z.1.1.1 b = z.1.1.1 a ∧ z.1.2.1 b = z.1.2.1 a := by
  let D : FD := ⟨Q, δ, Q', orb, Lm, ψ, hδ, hδ2, hδ1, hF⟩
  constructor
  · rintro ⟨e', e, he, rfl⟩ a b hab
    refine hc e e ?_ a b hab
    rw [he]
    unfold dC LV
    rw [LinearEquiv.symm_apply_apply]
    congr 1
    exact Prod.ext ((hF.lm_range _).1 ⟨_, rfl⟩).symm ((hF.lm_range _).1 ⟨_, rfl⟩).symm
  · intro h
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨e, rfl⟩ := oc_surj Q.cs x
    obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget Q.cs Q.chi Q.irr
    obtain ⟨φ, -, hφ⟩ := HXT487Aux.exists_dhom Q δ hδ
    have hst : ∀ g : Q.G, g • e.1 = e.1 → g = 1 := (preimage_S Q.cs Q.chi Q.irr hω hk hp e.1).2.1 e.2
    have hsm : ∀ (g : Q.G) (f : VC Q.cs), g • f = toVC Q.cs (sig Q g ((toVC Q.cs).symm f).1, sig Q g ((toVC Q.cs).symm f).2) := fun g f => rfl
    set u := ((toVC Q.cs).symm e.1).1 with hu
    set v := ((toVC Q.cs).symm e.1).2 with hv
    have he0 : e.1 = toVC Q.cs (u, v) := ((toVC Q.cs).apply_symm_apply e.1).symm
    have hst' : ∀ g : Q.G, sig Q g u = u → sig Q g v = v → g = 1 := fun g h1 h2 => hst g (by rw [hsm, ← hu, ← hv, h1, h2, ← he0])
    have hdd : ∀ x, dV δ (dV δ x) = x := fold_invfAux.delta_twice Q δ hδ2
    have hr : dC δ e.1 ∈ Reg Q.cs := by
      refine (preimage_S Q.cs Q.chi Q.irr hω hk hp _).2.2 fun g hg => ?_
      rw [hsm] at hg
      unfold dC at hg
      rw [LinearEquiv.symm_apply_apply] at hg
      have h1 := (toVC Q.cs).injective hg
      have key : ∀ x, sig Q g (dV δ x) = dV δ x → sig Q (φ g) x = x := fun x hx => by
        have h2 : dV δ (sig Q g (dV δ x)) = sig Q (φ g) (dV δ (dV δ x)) := hφ g _
        rw [hx, hdd] at h2; exact h2.symm
      have h2 : φ g = 1 := hst' _ (key _ (congrArg Prod.fst h1)) (key _ (congrArg Prod.snd h1))
      apply F16.Glue.geometricRepresentation_injective Q.cs
      refine LinearMap.ext fun x => ?_
      have h3 : dV δ (sig Q g (dV δ (dV δ x))) = sig Q (φ g) (dV δ (dV δ (dV δ x))) := hφ g _
      rw [h2, hdd] at h3
      have h4 : sig Q 1 (dV δ x) = dV δ x := by unfold sig; rw [map_one]; rfl
      rw [h4] at h3
      have h5 := congrArg (dV δ) h3
      rw [hdd, hdd] at h5
      rw [map_one]; exact h5
    have h1 : Φ (oc Q.cs ⟨dC δ e.1, hr⟩) = Φ (oc Q.cs e) := by
      refine Subtype.ext (Prod.ext (Subtype.ext (funext fun b => ?_)) (Subtype.ext (funext fun b => ?_)))
      · have h2 : b.1 = dV δ (D.dl b).1 := (hdd b.1).symm
        rw [(hc e ⟨dC δ e.1, hr⟩ rfl (D.dl b) b h2).1]; exact (h b (D.dl b) rfl).1
      · have h2 : b.1 = dV δ (D.dl b).1 := (hdd b.1).symm
        rw [(hc e ⟨dC δ e.1, hr⟩ rfl (D.dl b) b h2).2]; exact (h b (D.dl b) rfl).2
    obtain ⟨g, hg⟩ := (oc_eq Q.cs).1 (Φ.injective h1)
    have h2 : (sig Q g u, sig Q g v) = (dV δ u, dV δ v) := (toVC Q.cs).injective hg
    obtain ⟨w, h3, h4⟩ := ex_fixed Q δ hδ u v hst' g (congrArg Prod.fst h2).symm (congrArg Prod.snd h2).symm
    obtain ⟨u', hu'⟩ := (hF.lm_range _).2 h3
    obtain ⟨v', hv'⟩ := (hF.lm_range _).2 h4
    have h5 : LV Lm (toVC Q'.cs (u', v')) = w • e.1 := by
      unfold LV; rw [LinearEquiv.symm_apply_apply, hsm, ← hu, ← hv, hu', hv']
    have h6 : toVC Q'.cs (u', v') ∈ Reg Q'.cs := (D.reg_iff _).1 (by
      show LV Lm (toVC Q'.cs (u', v')) ∈ Reg Q.cs
      rw [h5]; exact reg_smul Q.cs w e.2)
    refine ⟨⟨_, h6⟩, ⟨w • e.1, reg_smul Q.cs w e.2⟩, h5.symm, congrArg Φ ?_⟩
    exact (oc_eq Q.cs).2 ⟨w, rfl⟩

end CLFOLDOPP

namespace CLFOLDOPP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem FD.res_of (D : FD) {Φ : Orb D.Q.cs ≃ₜ CS D.Q.chi} {Φ' : Orb D.Q'.cs ≃ₜ CS D.Q'.chi} (h : ∀ e, D.io2 (Φ' (oc D.Q'.cs e)).1 = (Φ (oc D.Q.cs (D.LR e))).1) : IsRes D.Q D.δ D.Q' D.Lm Φ Φ' := by
  refine ⟨fun e => D.reg_iff e, fun e' e he a a' hr => ?_⟩
  have h1 : e = D.LR e' := Subtype.ext he
  have h2 : D.dn a = a' := D.dn_eq hr
  rw [h1, ← h e', ← h2]
  have h3 : ∀ f : TT D.Q'.chi, (D.io f).1 a = wt D.δ a.1 * f.1 (D.dn a) := fun f => by
    have h4 : D.kap a.1 = wt D.δ a.1 := by
      unfold FD.kap wt
      by_cases h5 : dV D.δ a.1 = a.1
      · rw [if_pos h5, if_pos h5]
      · rw [if_neg h5, if_neg h5]
    rw [← h4]; rfl
  exact ⟨h3 (Φ' (oc D.Q'.cs e')).1.1, h3 (Φ' (oc D.Q'.cs e')).1.2⟩

/-- the image rule in the words of the statement gives the image rule `Im` -/
theorem FD.im_of (D : FD) {Φ : Orb D.Q.cs ≃ₜ CS D.Q.chi} (hI : ∀ z : CS D.Q.chi, (∃ (e' : Reg D.Q'.cs) (e : Reg D.Q.cs), e.1 = LV D.Lm e'.1 ∧ Φ (oc D.Q.cs e) = z) ↔
    ∀ a b : Lbl D.Q.cs, b.1 = dV D.δ a.1 → z.1.1.1 b = z.1.1.1 a ∧ z.1.2.1 b = z.1.2.1 a) : D.Im Φ := fun z => by
  constructor
  · rintro ⟨e, he⟩
    have h1 := (hI z).1 ⟨e, D.LR e, rfl, he⟩
    obtain ⟨f, hf⟩ := (D.io_range z.1.1).2 fun a => (h1 a (D.dl a) rfl).1
    obtain ⟨g, hg⟩ := (D.io_range z.1.2).2 fun a => (h1 a (D.dl a) rfl).2
    exact ⟨(f, g), Prod.ext hf hg⟩
  · rintro ⟨y, hy⟩
    obtain ⟨e', e, he, h1⟩ := (hI z).2 fun a b hb => by
      have h2 : b = D.dl a := Subtype.ext hb
      rw [h2, ← hy]
      exact ⟨(D.io_range _).1 ⟨y.1, rfl⟩ a, (D.io_range _).1 ⟨y.2, rfl⟩ a⟩
    have h3 : e = D.LR e' := Subtype.ext he
    exact ⟨e', by rw [← h3]; exact h1⟩

/-- **The theorem.** -/
theorem unitProof_CLFOLDOPP : UNIT_CLFOLDOPP := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B W _ _ M _ _ cs hM χ Φ hΦ act hact s e e' he
    obtain ⟨T, J, -, -, -, -, -, -, -, -, -, -, act0, h0, huniq, -⟩ := unitProof_CLHALF B W M cs hM χ
    have h1 : act = fl cs χ Φ := (huniq _ hact).trans (huniq _ (fl_flow cs χ Φ hΦ)).symm
    rw [h1]
    unfold fl
    rw [Homeomorph.symm_apply_apply, mo_oc]
    congr 2
    exact Subtype.ext (vc_inj cs (by rw [vc_mv, he]))
  · intro Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF Φ hΦ hI
    let D : FD := ⟨Q, δ, Q', orb, Lm, ψ, hδ, hδ2, hδ1, hF⟩
    have hI' : D.Im Φ := D.im_of hI
    obtain ⟨Φ', h1, h2⟩ := D.per_res (Φ := Φ) hΦ hI'
    exact ⟨Φ', h1, D.res_of h2⟩
  · intro Q heven hne Q' orb Lm ψ hF Φ hΦ
    obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
    let D : FD := ⟨Q, HXRF.U01Aux.oppPerm Q, Q', orb, Lm, ψ, hδ, hδ2, hne, hF⟩
    obtain ⟨Φ', h1, h2⟩ := D.fold_opp heven rfl (Φ := Φ) hΦ
    exact ⟨Φ', h1, D.res_of h2⟩
  · intro n hn hA W' _ _ cs' χ'
    obtain ⟨W, i1, i2, cs, h⟩ := hA
    exact type_B hn cs h cs' χ'
  · intro Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF Φ hΦ hc
    let D : FD := ⟨Q, δ, Q', orb, Lm, ψ, hδ, hδ2, hδ1, hF⟩
    obtain ⟨Φ', h1, h2⟩ := D.per_res (Φ := Φ) hΦ (D.im_of (comm_image Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF Φ hc))
    exact ⟨Φ', h1, D.res_of h2⟩

end CLFOLDOPP
