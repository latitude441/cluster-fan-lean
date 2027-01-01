/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fliso1
public import Library.Steps.Clslice2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

section Statement
open Topology Filter Set
namespace FLISO7
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1

section Clauses
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- **Proposition VI.22**, the whole statement: a continuous family of maps to `Ũ_A` on the boundary of `K` that extends to `K` for one parameter `x₀` extends for all parameters, in exactly one way -/
def ClJoinE : Prop :=
  ∀ (χ : Bicolouring cs) (A : Type) [Fintype A] (X : Type) [TopologicalSpace X] [PreconnectedSpace X] (K : Set ℂ), IsCompact K → closure (interior K) = K →
    ∀ Q : X × ℂ → A → ℂ, ContinuousOn Q (univ ×ˢ K) → (∀ x, DifferentiableOn ℂ (fun l => Q (x, l)) (interior K)) →
    ∀ F : X × ℂ → UT cs χ A, ContinuousOn F (univ ×ˢ frontier K) → (∀ x, ∀ l ∈ frontier K, UT.val cs χ (F (x, l)) = Q (x, l)) →
    (∃ (x₀ : X) (E : ℂ → UT cs χ A), ContinuousOn E K ∧ (∀ l ∈ K, UT.val cs χ (E l) = Q (x₀, l)) ∧ ∀ l ∈ frontier K, E l = F (x₀, l)) →
    ∃ G : X × ℂ → UT cs χ A, (ContinuousOn G (univ ×ˢ K) ∧ (∀ x, ∀ l ∈ K, UT.val cs χ (G (x, l)) = Q (x, l)) ∧ ∀ x, ∀ l ∈ frontier K, G (x, l) = F (x, l)) ∧
      ∀ G' : X × ℂ → UT cs χ A, ContinuousOn G' (univ ×ˢ K) → (∀ x, ∀ l ∈ K, UT.val cs χ (G' (x, l)) = Q (x, l)) → (∀ x, ∀ l ∈ frontier K, G' (x, l) = F (x, l)) → EqOn G' G (univ ×ˢ K)

/-- **Lemma VI.27**, for the functions `p_j` of Proposition VI.8 with any positive factors `c_j` -/
def ClSlice : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ c : B → ℝ, (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p →
  ∃ v : B → ℝ, (∀ j, 0 < v j) ∧ ∃ E : ℂ → UT cs χ B, ContinuousOn E {l | 0 ≤ l.re ∧ l ≠ 0} ∧
    (∀ l : ℂ, 0 ≤ l.re → l ≠ 0 → UT.val cs χ (E l) = fun j => if χ.colour j = true then (v j : ℂ) else l * v j) ∧
    ∀ s : ℝ, 0 < s → ∃ x : B →₀ ℝ, (∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x) ∧
      (∀ j, p j (cv x) = if χ.colour j = true then (v j : ℂ) else ((s * v j : ℝ) : ℂ)) ∧
      ∃ (e : Reg cs) (h : IsFr cs χ (fun z j => (if χ.colour j = true then 1 else Complex.I) * p j z) e), vc cs e.1 = cv x ∧
        E (s * Complex.I) = mkU cs χ e (fun z j => (if χ.colour j = true then 1 else Complex.I) * p j z) h

/-- the text after **Proposition VI.15**: at each regular point there is a real frame, and each real frame is a basis of the real vector space `R e`; so the real dimension of `R e` is `n` -/
def ClDim : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ c : B → ℝ, (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R →
  ∀ (A : Type) [Fintype A], Fintype.card A = Fintype.card B → ∀ e : Reg cs, (∃ f : (B → ℂ) → A → ℂ, IsFr cs χ f e ∧ ∀ a, (fun z => f z a) ∈ R e) ∧
    ∀ f : (B → ℂ) → A → ℂ, IsFr cs χ f e → (∀ a, (fun z => f z a) ∈ R e) → ∀ g, g ∈ R e ↔ ∃! r : A → ℝ, g =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, (r a : ℂ) * f z a

/-- the text before **Lemma VI.29**: an invertible linear map `L : ℂ^A → ℂ^A'` acts on the framed points of both spaces, by `L · (x, f) = (x, L f)` on the pairs and by `L · [x, f] = [x, L f]` on the classes, and on the values as `L`; if its matrix is real, it maps real frames to real frames -/
def ClMat : Prop :=
  ∀ (χ : Bicolouring cs) (A A' : Type) [Fintype A] [Fintype A'] (L : (A → ℂ) ≃ₗ[ℂ] (A' → ℂ)), ∃ (actT : UT cs χ A → UT cs χ A') (act : UA cs χ A → UA cs χ A'),
    Continuous actT ∧ (∀ e f h, ∃ h', actT (mkU cs χ e f h) = mkU cs χ e (fun z => L (f z)) h') ∧ (∀ m, UT.val cs χ (actT m) = L (UT.val cs χ m)) ∧
    (∀ (g : W) m, actT (g • m) = g • actT m) ∧ (∀ m, act (cl cs χ m) = cl cs χ (actT m)) ∧ Continuous act ∧
    (∀ e f h, ∃ h', act (cl cs χ (mkU cs χ e f h)) = cl cs χ (mkU cs χ e (fun z => L (f z)) h')) ∧ (∀ u, UA.val cs χ (act u) = L (UA.val cs χ u)) ∧
    ((∃ P : Matrix A' A ℝ, ∀ v a', L v a' = ∑ a, (P a' a : ℂ) * v a) →
      ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ c : B → ℝ, (∀ j, 0 < c j) → ∀ p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R →
        (∀ e f h h', (∀ a, (fun z => f z a) ∈ R e) → ReP cs R (mkU cs χ e f h) ∧ (∀ a', (fun z => L (f z) a') ∈ R e) ∧ ReP cs R (mkU cs χ e (fun z => L (f z)) h')) ∧
        (∀ m, ReP cs R m → ReP cs R (actT m)) ∧ ∀ u, ReU cs R u → ReU cs R (act u))
end Clauses

def UNIT_FLISO7 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ClJoinE cs ∧ ClMat cs ∧ (2 ≤ Fintype.card B → ClSlice cs ∧ ClDim cs)

end FLISO7
end Statement

section PartA
open Topology Filter Set
namespace FLISO7P
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ FLISO1
open FLISO1P (isFr_of_inv isFr_frame join_uniq)
open CLJOIN (IsLift IsFlatStr Good prodF_iff prodF_diff prodF_reg)

section Lift
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {A : Type} [Fintype A]

/-- `g` is a frame, with the index set `A`, at the point `z` of `ℂ^B` -/
def FrA (A : Type) [Fintype A] (z : B → ℂ) (g : (B → ℂ) → A → ℂ) : Prop :=
  CLSOL.prodF cs z ≠ 0 ∧ (∀ a, IsSol cs χ (fun w => g w a) z) ∧ (fderiv ℂ g z).IsInvertible

variable {χ}
theorem frA_iff (hM : IsIrreducible M) (e : Reg cs) (g : (B → ℂ) → A → ℂ) : FrA cs χ A (vc cs e.1) g ↔ IsFr cs χ g e :=
  ⟨fun h => isFr_of_inv cs h.2.1 h.2.2, fun h => ⟨(prodF_reg cs e.1).2 e.2, h.1, isFr_inv cs hM h⟩⟩

theorem frA_pt {z : B → ℂ} (h : CLSOL.prodF cs z ≠ 0) : ∃ e : Reg cs, vc cs e.1 = z := by
  refine (CLFLOW.Rg_iff cs).1 fun b hb => ?_
  have h1 := (mem_PR cs).1 hb
  obtain ⟨e, he⟩ := (vcH cs).surjective z
  have h2 : vc cs e = z := he
  rw [← h2] at h ⊢
  exact pr_ne cs h1.1 ((prodF_reg cs e).1 h)

/-- a linear bijection of the values maps frames to frames -/
theorem isFr_L (hM : IsIrreducible M) {A' : Type} [Fintype A'] (L : (A → ℂ) ≃L[ℂ] (A' → ℂ)) {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : IsFr cs χ (fun z => L (f z)) e := by
  classical
  have hd : DifferentiableAt ℂ f (vc cs e.1) := (AnalyticAt.pi fun a => (h.1 a).1).differentiableAt
  refine isFr_of_inv cs (fun a => ?_) ?_
  · refine CLSOL.isSol_congr cs χ (.of_forall fun z => ?_) (sol_sum cs χ Finset.univ h.1 fun b => L (Pi.single b 1) a)
    show _ = L (f z) a
    conv_rhs => rw [show f z = ∑ b, f z b • (Pi.single b (1 : ℂ) : A → ℂ) from (by funext c; simp [Finset.sum_apply, Pi.single_apply])]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨T, hT⟩ := isFr_inv cs hM h
    refine ⟨T.trans L, ?_⟩
    have := (L.hasFDerivAt.comp (vc cs e.1) hd.hasFDerivAt).fderiv
    rw [← hT] at this
    exact this.symm

/-- the period frames with the index set `A` are a flat structure, if there is one frame -/
theorem flatA (hM : IsIrreducible M) {e₁ : Reg cs} {f₁ : (B → ℂ) → A → ℂ} (h₁ : IsFr cs χ f₁ e₁) : IsFlatStr {z : B → ℂ | CLSOL.prodF cs z ≠ 0} (FrA cs χ A) := by
  obtain ⟨S, -⟩ := isFr_inv cs hM h₁
  refine ⟨fun z g h => h.1, fun z₀ hz₀ => ?_⟩
  obtain ⟨g₀, h0⟩ := (CLJOIN.flatW cs χ hM).2 z₀ hz₀
  refine ⟨fun z => S (g₀ z), h0.mono fun z ⟨h1, h2, h3, h4⟩ => ⟨h1, S.toContinuousLinearMap.analyticAt _ |>.comp h2, ?_, fun g => ?_⟩⟩
  · obtain ⟨T, hT⟩ := h3
    refine ⟨T.trans S, ?_⟩
    have := (S.hasFDerivAt.comp z h2.differentiableAt.hasFDerivAt).fderiv
    rw [← hT] at this
    exact this.symm
  · obtain ⟨e, rfl⟩ := frA_pt cs h1
    have h5 : FrA cs χ A (vc cs e.1) g ↔ CLJOIN.FrW cs χ (vc cs e.1) (fun z => S.symm (g z)) := by
      rw [frA_iff cs hM, CLJOIN.frW_iff, ← isFr_frame cs hM]
      refine ⟨fun h => isFr_L cs hM S.symm h, fun h => ?_⟩
      have := isFr_L cs hM S h
      simpa using this
    rw [h5, h4]
    constructor
    · rintro ⟨T, hT⟩
      refine ⟨(S.symm.trans T).trans S, hT.mono fun z hz => ?_⟩
      have : S.symm (g z) = T (g₀ z) := hz
      show g z = S (T (S.symm (S (g₀ z))))
      rw [S.symm_apply_apply, ← this, S.apply_symm_apply]
    · rintro ⟨T, hT⟩
      refine ⟨(S.trans T).trans S.symm, hT.mono fun z hz => ?_⟩
      show S.symm (g z) = S.symm (T (S (g₀ z)))
      rw [show g z = T (S (g₀ z)) from hz]

/-- the derivative of the frame at the point -/
noncomputable def dv : UT cs χ A → (B → ℂ) →L[ℂ] (A → ℂ) := Quotient.lift (fun q => fderiv ℂ q.1.2 (vc cs q.1.1.1)) fun q q' h => by
  obtain ⟨⟨e, f⟩, hf⟩ := q
  obtain ⟨⟨e', f'⟩, hf'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2 ⊢
  subst h1
  exact Filter.EventuallyEq.fderiv_eq h2

theorem dv_mk (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : dv cs (mkU cs χ e f h) = fderiv ℂ f (vc cs e.1) := rfl

/-- a point of `Ũ_A` is given by its place and the derivative of its frame -/
theorem dv_inj {m m' : UT cs χ A} (h : UT.pt cs χ m = UT.pt cs χ m') (hd : dv cs m = dv cs m') : m = m' := by
  obtain ⟨e, f, hf, rfl⟩ := mkU_surj cs m
  obtain ⟨e', f', hf', rfl⟩ := mkU_surj cs m'
  obtain rfl : e = e' := h
  rw [dv_mk, dv_mk] at hd
  have hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (vc cs e.1) ≠ 0 := (prodF_iff cs _).1 ((prodF_reg cs e.1).2 e.2)
  have hd1 : ∀ (f : (B → ℂ) → A → ℂ), IsFr cs χ f e → ∀ a v, fderiv ℂ (fun z => f z a) (vc cs e.1) v = fderiv ℂ f (vc cs e.1) v a := fun f hf a v => by
    rw [fderiv_apply (differentiableAt_pi.2 fun a => (hf.1 a).1.differentiableAt)]; rfl
  have h2 : ∀ a, ∀ᶠ z in 𝓝 (vc cs e.1), f z a = f' z a := fun a => by
    have h3 := (CLSOL.isSol_lin cs χ (hf.1 a) (hf'.1 a) 1 (-1)).1
    refine (sol_zero cs χ h3 hz ?_).mono fun z hz => by linear_combination hz
    have h4 := (((hf.1 a).1.differentiableAt.hasFDerivAt.const_mul (1 : ℂ)).add ((hf'.1 a).1.differentiableAt.hasFDerivAt.const_mul (-1 : ℂ))).fderiv
    refine h4.trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    show (1 : ℂ) * fderiv ℂ (fun z => f z a) (vc cs e.1) v + (-1 : ℂ) * fderiv ℂ (fun z => f' z a) (vc cs e.1) v = 0
    rw [hd1 f hf a v, hd1 f' hf' a v, hd]; ring
  exact (mkU_eq cs).2 ⟨rfl, (eventually_all.2 h2).mono fun z hz => funext hz⟩

/-- a continuous map to `Ũ_A` is a flat lift of its value -/
theorem lift_of_cont (hM : IsIrreducible M) {P : Type*} [TopologicalSpace P] {Q : P → A → ℂ} {S : Set P} {φ : P → UT cs χ A} (hφ : ContinuousOn φ S) (hv : ∀ p ∈ S, UT.val cs χ (φ p) = Q p) :
    IsLift (FrA cs χ A) Q S (fun p => vc cs (UT.pt cs χ (φ p)).1) fun p => dv cs (φ p) := by
  intro p hp
  refine ⟨((CLRFUNIQ.vc_cont cs).comp (pt_cont cs)).continuousAt.comp_continuousWithinAt (hφ p hp), ?_⟩
  obtain ⟨e, f, h, he⟩ := mkU_surj cs (φ p)
  refine ⟨f, ?_, ?_⟩
  · show FrA cs χ A (vc cs (UT.pt cs χ (φ p)).1) f
    rw [he]; exact (frA_iff cs hM e f).2 h
  · have h1 := (hφ p hp).eventually (by rw [he]; exact val_near cs hM h)
    filter_upwards [h1, self_mem_nhdsWithin] with p' ⟨h2, h3, h4⟩ hp'
    exact ⟨by rw [← h2]; exact hv p' hp', by conv_rhs => rw [h4, dv_mk]⟩

/-- a flat lift is a continuous map to `Ũ_A` with the value `Q` -/
theorem cont_of_lift (hM : IsIrreducible M) {P : Type*} [TopologicalSpace P] {Q : P → A → ℂ} {S : Set P} {x : P → B → ℂ} {N : P → (B → ℂ) →L[ℂ] (A → ℂ)} (h : IsLift (FrA cs χ A) Q S x N) (φ₀ : P → UT cs χ A) :
    ∃ φ : P → UT cs χ A, ContinuousOn φ S ∧ ∀ p ∈ S, vc cs (UT.pt cs χ (φ p)).1 = x p ∧ dv cs (φ p) = N p ∧ UT.val cs χ (φ p) = Q p := by
  classical
  have h1 : ∀ p : P, ∃ m : UT cs χ A, p ∈ S → vc cs (UT.pt cs χ m).1 = x p ∧ dv cs m = N p ∧ UT.val cs χ m = Q p := fun p => by
    by_cases hp : p ∈ S
    · obtain ⟨-, g, hg, h2⟩ := h p hp
      obtain ⟨e, he⟩ := frA_pt cs hg.1
      have h3 := h2.self_of_nhdsWithin hp
      rw [← he] at hg h3
      have h4 := (frA_iff cs hM e g).1 hg
      exact ⟨mkU cs χ e g h4, fun _ => ⟨he, (dv_mk cs e g h4).trans h3.2, h3.1⟩⟩
    · exact ⟨φ₀ p, fun h => absurd h hp⟩
  choose φ hφ using h1
  refine ⟨φ, continuousOn_iff_continuous_domRestrict.2 ?_, hφ⟩
  have hc : Continuous fun t : S => UT.pt cs χ (φ t.1) := (vc_open cs).isInducing.continuous_iff.2 (by
    have : ((fun e : Reg cs => vc cs e.1) ∘ fun t : S => UT.pt cs χ (φ t.1)) = fun t : S => x t.1 := funext fun t => (hφ t.1 t.2).1
    rw [this]
    exact continuousOn_iff_continuous_domRestrict.1 fun p hp => (h p hp).1)
  refine cont_iff cs hc fun t => ?_
  obtain ⟨-, g, hg, h2⟩ := h t.1 t.2
  rw [← (hφ t.1 t.2).1] at hg
  have h4 := (frA_iff cs hM _ g).1 hg
  refine ⟨g, ?_⟩
  have h5 : ∀ᶠ t' : S in 𝓝 t, g (x t'.1) = Q t'.1 ∧ fderiv ℂ g (x t'.1) = N t'.1 := by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact h2.comap _
  filter_upwards [hc.continuousAt.eventually (isFr_ev cs hM h4), h5] with t' h6 h7
  refine ⟨h6, dv_inj cs rfl ?_⟩
  show dv cs (φ t'.1) = fderiv ℂ g (vc cs (UT.pt cs χ (φ t'.1)).1)
  rw [(hφ t'.1 t'.2).1, h7.2, (hφ t'.1 t'.2).2.1]
end Lift
end FLISO7P
end PartA

section PartT
open Topology Filter Set
namespace FLISO7P
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ FLISO1 FLISO7
open FLISO1P (isFr_of_inv isFr_frame join_uniq rc_form)
open CLJOIN (IsLift IsFlatStr Good)
open CLORTH (IsEdgeBasis QQ kc PP)

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the uniqueness: each component of `K` meets the frontier of `K` -/
theorem uniqK (hM : IsIrreducible M) {χ : Bicolouring cs} {A : Type} [Fintype A] {X : Type} [TopologicalSpace X] {K : Set ℂ} (hK : IsCompact K) {Q : X × ℂ → A → ℂ} {G G' : X × ℂ → UT cs χ A}
    (h : ContinuousOn G (univ ×ˢ K)) (h' : ContinuousOn G' (univ ×ˢ K)) (hv : ∀ x, ∀ l ∈ K, UT.val cs χ (G (x, l)) = Q (x, l)) (hv' : ∀ x, ∀ l ∈ K, UT.val cs χ (G' (x, l)) = Q (x, l))
    (he : ∀ x, ∀ l ∈ frontier K, G' (x, l) = G (x, l)) : EqOn G' G (univ ×ˢ K) := by
  rintro ⟨x, l⟩ ⟨-, hl⟩
  have hl : l ∈ K := hl
  set C := connectedComponentIn K l with hC
  have h1 : C ⊆ K := connectedComponentIn_subset K l
  have h2 : l ∈ C := mem_connectedComponentIn hl
  have h3 : IsPreconnected C := isPreconnected_connectedComponentIn
  have h4 : IsClosed C := isClosed_of_closure_subset (h3.closure.subset_connectedComponentIn (subset_closure h2) (closure_minimal h1 hK.isClosed))
  have h5 : frontier C ⊆ frontier K := fun z hz => by
    have hzC : z ∈ C := h4.frontier_subset hz
    rw [hK.isClosed.frontier_eq]
    refine ⟨h1 hzC, fun hi => ?_⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior z hi
    have h6 : Metric.ball z r ⊆ C := by
      have := (convex_ball z r).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr) (hb.trans interior_subset)
      rwa [← connectedComponentIn_eq hzC] at this
    exact (h4.frontier_eq ▸ hz).2 (mem_interior.2 ⟨_, h6, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  have h6 : (frontier C).Nonempty := nonempty_frontier_iff.2 ⟨⟨l, h2⟩, fun h => (hK.of_isClosed_subset h4 h1).ne_univ h⟩
  exact join_uniq cs hM (X := X) (Q := fun x l => Q (x, l)) h3 h6 h4.frontier_subset (h'.mono (prod_mono_right h1)) (h.mono (prod_mono_right h1)) (fun x l hl => hv' x l (h1 hl)) (fun x l hl => hv x l (h1 hl))
    (fun x l hl => he x l (h5 hl)) ⟨mem_univ x, h2⟩

theorem clJoinE (hM : IsIrreducible M) : ClJoinE cs := by
  intro χ A _ X _ _ K hK hKi Q hQ hQd F hF hFv ⟨x₀, E, hE, hEv, hEF⟩
  suffices H : ∃ G : X × ℂ → UT cs χ A, ContinuousOn G (univ ×ˢ K) ∧ (∀ x, ∀ l ∈ K, UT.val cs χ (G (x, l)) = Q (x, l)) ∧ ∀ x, ∀ l ∈ frontier K, G (x, l) = F (x, l) by
    obtain ⟨G, h1, h2, h3⟩ := H
    exact ⟨G, ⟨h1, h2, h3⟩, fun G' h1' h2' h3' => uniqK cs hM hK h1 h1' h2 h2' fun x l hl => (h3' x l hl).trans (h3 x l hl).symm⟩
  obtain ⟨e₁, f₁, hf₁, -⟩ := mkU_surj cs (E 0)
  have hfr : frontier (interior K) = frontier K := by rw [hK.isClosed.frontier_eq, frontier, interior_interior, hKi]
  have hS := flatA cs hM hf₁
  have hL := lift_of_cont cs hM (Q := Q) (S := univ ×ˢ frontier K) hF fun q hq => hFv q.1 q.2 hq.2
  obtain ⟨hcl, X₁, N₁, hX, hX'⟩ := CLJOIN.unitProof_CLJOIN.1 (B → ℂ) (A → ℂ) ℂ X (CLSOL.prodF cs) (FrA cs χ A) (CLJOIN.prodF_diff cs) hS (interior K) Q _ _ isOpen_interior (by rw [hKi]; exact hK) (by rw [hKi]; exact hQ) hQd (by rw [hfr]; exact hL)
  rw [hfr] at hX'
  have hgood : Good (FrA cs χ A) Q (interior K) (fun p => vc cs (UT.pt cs χ (F p)).1) (fun p => dv cs (F p)) = univ := by
    refine hcl.eq_univ ⟨x₀, fun l => vc cs (UT.pt cs χ (E l)).1, fun l => dv cs (E l), ?_, fun l hl => ?_⟩
    · rw [hKi]; exact lift_of_cont cs hM hE hEv
    · rw [hfr] at hl; exact ⟨congrArg (fun m => vc cs (UT.pt cs χ m).1) (hEF l hl), congrArg (dv cs) (hEF l hl)⟩
  rw [hgood, hKi] at hX
  obtain ⟨G, h1, h2⟩ := cont_of_lift cs hM hX F
  refine ⟨G, h1, fun x l hl => (h2 (x, l) ⟨mem_univ x, hl⟩).2.2, fun x l hl => ?_⟩
  have h3 := h2 (x, l) ⟨mem_univ x, hK.isClosed.frontier_subset hl⟩
  have h4 := hX' x (by rw [hgood]; exact mem_univ x) l hl
  exact dv_inj cs (CLFOLDOPP.vc_inj cs |> fun hi => Subtype.ext (hi (h3.1.trans h4.1))) (h3.2.1.trans h4.2)

theorem clSlice (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClSlice cs := by
  intro ω hω c hc χ p hp
  have hc0 : ∀ j, (c j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hc j).ne'
  let p₀ : B → (B → ℂ) → ℂ := fun j z => (c j : ℂ)⁻¹ * p j z + 0 * p j z
  have hp0 : ∀ j z, p j z = c j * p₀ j z := fun j z => by show _ = (c j : ℂ) * ((c j : ℂ)⁻¹ * p j z + 0 * p j z); field_simp [hc0 j]; ring
  have E₀ : IsEdgeBasis cs χ ω p₀ := ⟨fun j => CLBOUND.BV.lin cs χ (hp.1 j) (hp.1 j) _ _, fun i j => by
    show (c j : ℂ)⁻¹ * p j (cv (ω i)) + 0 * p j (cv (ω i)) = _
    rw [hp.2]; split_ifs <;> simp [hc0 j]⟩
  obtain ⟨⟨v, x, N, hv, hx, hs⟩, -⟩ := (CLSLICE.unitProof_CLSLICE2 B W M cs hM h2 χ).2.2 ω p₀ hω E₀
  have hx' : IsLift (FrA cs χ B) (fun l => CLSLICE.Qb χ (v, l)) Complex.slitPlane (fun l => vc cs (x l).1) N := fun l hl => by
    obtain ⟨h3, g, h4, h5⟩ := hx l hl
    exact ⟨(CLRFUNIQ.vc_cont cs).continuousAt.comp_continuousWithinAt h3, g, (frA_iff cs hM _ g).2 ((isFr_frame cs hM).2 h4), h5⟩
  obtain ⟨g₀, h3, -⟩ := (hx 1 (by simp [Complex.slitPlane])).2
  obtain ⟨φ, hφ, hφ'⟩ := cont_of_lift cs hM hx' fun _ => mkU cs χ (x 1) g₀ ((isFr_frame cs hM).2 h3)
  let D : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.piCongrRight fun j => ContinuousLinearEquiv.smulLeft (Units.mk0 (c j : ℂ) (hc0 j))
  have hD : ∀ w j, D w j = c j * w j := fun w j => rfl
  have hslit : {l : ℂ | 0 ≤ l.re ∧ l ≠ 0} ⊆ Complex.slitPlane := fun l ⟨h4, h5⟩ => by
    rw [Complex.mem_slitPlane_iff]
    rcases h4.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun h6 => h5 (Complex.ext h.symm h6)
  refine ⟨fun j => c j * v j, fun j => mul_pos (hc j) (hv j), fun l => FLISO1P.UT.mat cs hM D (φ l), ((FLISO1P.mat_cont cs hM D).comp_continuousOn hφ).mono hslit, fun l h4 h5 => ?_, fun s hs0 => ?_⟩
  · rw [FLISO1P.val_mat, (hφ' l (hslit ⟨h4, h5⟩)).2.2]
    funext j
    rw [hD]
    show (c j : ℂ) * (if χ.colour j = true then (v j : ℂ) else l * v j) = if χ.colour j = true then ((c j * v j : ℝ) : ℂ) else l * ((c j * v j : ℝ) : ℂ)
    split_ifs <;> push_cast <;> ring
  · obtain ⟨⟨y, hy, hy1, hy2⟩, hN⟩ := hs s hs0
    have hI : (s : ℂ) * Complex.I ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; right; simp [hs0.ne']
    obtain ⟨h6, h7, -⟩ := hφ' _ hI
    let y' : B →₀ ℝ := Finsupp.equivFunOnFinite.symm y
    have hy' : cv y' = re2c y := rfl
    have hch : ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) y' := fun j => by
      have := hy j
      have h3 : prR M (simpleRoot j) (y' : B → ℝ) = F16.CoxeterMatrix.geometricForm M (simpleRoot j) y' := OBEDGE.prR_coe _ _
      rw [← h3]; exact this
    have ht : vc cs (x ((s : ℂ) * Complex.I)).1 ∈ tube M := fun j => by
      rw [hy1, ← hy', CLHREAL.pr_cv]; exact hch j
    have hcl : y ∈ cCh M := fun j => (hy j).le
    have hreal : ∀ j, p₀ j (cv y') = ((if χ.colour j = true then v j else s * v j : ℝ) : ℂ) := fun j => by
      rw [hy', CLORTH.edge_real cs hM hω E₀ hcl j, hy2 j]
    have hQ : IsFr cs χ (QQ χ (fun _ => 1) p₀) (x ((s : ℂ) * Complex.I)) := (isFr_frame cs hM).2 (CLORTH.QQ_frame cs hM hω E₀ (fun _ => one_pos) ht)
    have h8 : φ ((s : ℂ) * Complex.I) = mkU cs χ _ _ hQ := dv_inj cs (Subtype.ext (CLFOLDOPP.vc_inj cs h6)) (h7.trans hN)
    have h9 : (fun z => D (QQ χ (fun _ => 1) p₀ z)) = fun z j => (if χ.colour j = true then 1 else Complex.I) * p j z := funext fun z => funext fun j => by
      rw [hD, hp0]
      show (c j : ℂ) * ((if χ.colour j = true then 1 else Complex.I) * (((1 : ℝ) : ℂ) * p₀ j z)) = _
      push_cast; ring
    have h10 := FLISO1P.isFr_lin cs hM D hQ
    refine ⟨y', hch, fun j => ?_, x ((s : ℂ) * Complex.I), h9 ▸ h10, hy1.trans hy'.symm, ?_⟩
    · rw [hp0, hreal]; split_ifs <;> push_cast <;> ring
    · show FLISO1P.UT.mat cs hM D (φ ((s : ℂ) * Complex.I)) = _
      rw [h8, FLISO1P.mat_mk]
      exact (mkU_eq cs).2 ⟨rfl, .of_forall fun z => congrFun h9 z⟩

/-- a real linear combination of real functions is real -/
theorem real_sum {χ : Bicolouring cs} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRC cs χ p R) {A : Type} [Fintype A] {e : Reg cs} {f : (B → ℂ) → A → ℂ} (hf : ∀ a, (fun z => f z a) ∈ R e) (r : A → ℝ) :
    (fun z => ∑ a, (r a : ℂ) * f z a) ∈ R e := by
  classical
  suffices H : ∀ S : Finset A, (fun z => ∑ a ∈ S, (r a : ℂ) * f z a) ∈ R e from H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hR.zero e
  | insert a S ha ih =>
    have := hR.lin e _ (hf a) _ ih (r a) 1
    simpa [Finset.sum_insert ha] using this

theorem clDim (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClDim cs := by
  classical
  intro ω hω c hc χ p hp R hRC A _ hA e
  have hR := rc_form cs hM h2 hω hc hp hRC
  obtain ⟨q, hq, hq'⟩ := hR.1 e
  have hq' := hq'.self_of_nhds
  have hfr := (isFr_frame cs hM).2 hq
  have σ : B ≃ A := Fintype.equivOfCardEq hA.symm
  have h3 : ∀ i, (fun z => q z i) ∈ R e := fun i => (hq' _).2 ⟨Pi.single i 1, .of_forall fun z => by
    show q z i = ∑ k, ((Pi.single i (1 : ℝ) : B → ℝ) k : ℂ) * q z k
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h)]; simp⟩
  have h4 := FLISO1P.isFr_re cs σ hfr
  exact ⟨⟨fun z a => q z (σ.symm a), h4, fun a => h3 _⟩, fun f hf hfR g => ⟨fun hg => FLISO1P.real_basis cs hM hR hf hfR hg, fun ⟨r, hr, _⟩ => hRC.germ e _ (real_sum cs hRC hfR r) _ hr.symm⟩⟩

theorem reP_of {χ : Bicolouring cs} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRC cs χ p R) {A : Type} [Fintype A] {e : Reg cs} {f : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) (hf : ∀ a, (fun z => f z a) ∈ R e) :
    ReP cs R (mkU cs χ e f h) := fun e' f' h' he a => by
  obtain ⟨rfl, h2⟩ := (mkU_eq cs).1 he
  exact hR.germ e _ (hf a) _ (h2.mono fun z hz => congrFun hz a)

theorem clMat (hM : IsIrreducible M) : ClMat cs := by
  intro χ A A' _ _ L
  have σ : A ≃ A' := Fintype.equivOfCardEq (by have := L.finrank_eq; simpa using this)
  let L' : (A → ℂ) ≃L[ℂ] (A → ℂ) := (L.trans (LinearEquiv.funCongrLeft ℂ ℂ σ)).toContinuousLinearEquiv
  have hL' : ∀ v a, L' v a = L v (σ a) := fun v a => rfl
  have hre : Continuous (FLISO1P.UA.re cs (χ := χ) σ) := continuous_quot_lift _ ((cl_cont cs).comp (FLISO1P.re_cont cs hM σ))
  have hf : ∀ (f : (B → ℂ) → A → ℂ), (fun z a' => L' (f z) (σ.symm a')) = fun z => L (f z) := fun f => funext fun z => funext fun a' => by rw [hL', σ.apply_symm_apply]
  have hactT : ∀ e f h, ∃ h', FLISO1P.UT.re cs σ (FLISO1P.UT.mat cs hM L' (mkU cs χ e f h)) = mkU cs χ e (fun z => L (f z)) h' := fun e f h => by
    have h1 := FLISO1P.isFr_re cs σ (FLISO1P.isFr_lin cs hM L' h)
    refine ⟨by have := h1; rw [hf f] at this; exact this, ?_⟩
    show mkU cs χ e (fun z a' => L' (f z) (σ.symm a')) h1 = _
    exact (mkU_eq cs).2 ⟨rfl, .of_forall fun z => congrFun (hf f) z⟩
  have hact : ∀ e f h, ∃ h', FLISO1P.UA.re cs σ (FLISO1P.UA.mat cs hM L' (cl cs χ (mkU cs χ e f h))) = cl cs χ (mkU cs χ e (fun z => L (f z)) h') := fun e f h => by
    have h1 := FLISO1P.isFr_re cs σ (FLISO1P.isFr_lin cs hM L' h)
    refine ⟨by have := h1; rw [hf f] at this; exact this, ?_⟩
    show cl cs χ (mkU cs χ e (fun z a' => L' (f z) (σ.symm a')) h1) = _
    exact congrArg (cl cs χ) ((mkU_eq cs).2 ⟨rfl, .of_forall fun z => congrFun (hf f) z⟩)
  refine ⟨fun m => FLISO1P.UT.re cs σ (FLISO1P.UT.mat cs hM L' m), fun u => FLISO1P.UA.re cs σ (FLISO1P.UA.mat cs hM L' u), (FLISO1P.re_cont cs hM σ).comp (FLISO1P.mat_cont cs hM L'), hactT, fun m => ?_,
    fun g m => by beta_reduce; rw [FLISO1P.mat_smul, FLISO1P.re_smul], fun m => rfl, hre.comp (FLISO1P.umat_cont cs hM L'), hact, fun u => ?_, fun ⟨P, hP⟩ ω hω c hc p hp R hR => ?_⟩
  · obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    obtain ⟨h', h1⟩ := hactT e f h
    show UT.val cs χ (FLISO1P.UT.re cs σ (FLISO1P.UT.mat cs hM L' (mkU cs χ e f h))) = _
    rw [h1]; rfl
  · obtain ⟨m, rfl⟩ := cl_surj cs u
    obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    obtain ⟨h', h1⟩ := hact e f h
    show UA.val cs χ (FLISO1P.UA.re cs σ (FLISO1P.UA.mat cs hM L' (cl cs χ (mkU cs χ e f h)))) = _
    rw [h1]; rfl
  · have key : ∀ e (f : (B → ℂ) → A → ℂ), (∀ a, (fun z => f z a) ∈ R e) → ∀ a', (fun z => L (f z) a') ∈ R e := fun e f h a' => by
      simp only [hP]; exact real_sum cs hR h fun a => P a' a
    refine ⟨fun e f h h' h1 => ⟨reP_of cs hR h h1, key e f h1, reP_of cs hR h' (key e f h1)⟩, fun m hm => ?_, ?_⟩
    · obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
      obtain ⟨h', h1⟩ := hactT e f h
      show ReP cs R (FLISO1P.UT.re cs σ (FLISO1P.UT.mat cs hM L' (mkU cs χ e f h)))
      rw [h1]; exact reP_of cs hR h' (key e f (hm e f h rfl))
    rintro u ⟨m, rfl, hm⟩
    obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    obtain ⟨h', h1⟩ := hact e f h
    exact ⟨_, h1, reP_of cs hR h' (key e f (hm e f h rfl))⟩
end Main
end FLISO7P

namespace FLISO7

/-- Source. A step towards the geometry paper, Theorem 7.6. The four clauses are not numbered results of the present papers; they are used in the construction of the holomorphic period map.

Hand proof. A framed point is a pair (x, f) of a regular point x and a frame f of solutions at x; its value is f(x). The value map is a local homeomorphism, because a frame is a local chart.
`ClJoinE`. K is compact and the closure of its interior; Q(x, l) is a family of values, holomorphic in l inside K; F is a lift of Q over the boundary of K. Call x good if the lift over the boundary extends to K. The good set is open: a lift over the compact set K for one x extends to all x near it, and by the maximum principle two lifts that agree on the
boundary agree. It is closed: the lifts and their inverses are bounded by their values on the boundary, again by the maximum principle, so a limit of lifts is a lift; it stays in the regular set, since 1/pi(x) is bounded too, with pi the product of the roots. So one good parameter makes all of the connected space of the parameters good, and the lifts fit together to a
continuous map. For the uniqueness, each connected component of K meets the boundary of K, and two continuous lifts of one map that agree at one point of a connected set agree on it.
`ClMat`. An invertible linear map L sends a frame f to the frame L f, does not change x, commutes with W, and is continuous; so it acts on the framed points and on their classes. If the matrix of L is real, then the components of L f are real combinations of those of f, so L f is a real frame if f is one.
`ClSlice`. The rank is at least 2. For p_j(omega_i) = delta_ij there is a slice: positive numbers v_j and a lift of the values (v_j for black j, l v_j for white j) over the plane without the negative half line, which for l = i s, s > 0, is the frame of the q_j at a real point of the chamber (`unitProof_CLSLICE2`). For p_j multiplied by c_j > 0 apply the
diagonal matrix of the c_j, and restrict to Re l >= 0, l not 0.
`ClDim`. The real form has a frame q at each regular point whose real combinations are exactly the germs in R(e). Another frame with its components in R(e) is a real invertible matrix times q, so it is a basis of R(e) over the real numbers.

Fidelity. The index set A of a frame is any finite set, with |A| = n for `ClDim`. The clauses `ClSlice` and `ClDim` need rank at least 2. The lifting result is used from `unitProof_CLJOIN`, for any open set with compact closure. -/
theorem unitProof_FLISO7 : UNIT_FLISO7 := fun B W _ _ M _ _ cs hM => ⟨FLISO7P.clJoinE cs hM, FLISO7P.clMat cs hM, fun h2 => ⟨FLISO7P.clSlice cs hM h2, FLISO7P.clDim cs hM h2⟩⟩
end FLISO7
end PartT
