/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part7
public import Library.Tools486.Main
public import Library.Base040.Main
public import Library.Base044.MainOpt
public import Library.Base049.MainOpt
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.Base002.Main
public import Library.Base005.Main
public import Library.Base006.Main
public import Library.Base058.MainOpt
public import Library.Base025.Dom
public import Library.Base025.PFD
public import Library.Base047.MainOpt
public import Library.Base008.Main
public import Library.Base049.Main
public import Library.Base065.Main
public import Library.Base060.Main
public import Library.Base032.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.Base044.Main
public import Library.Base060.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.Base011.Main
public import Library.Base001.Main
public import Library.Base016.MainOpt
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.Base009.Main
public import Library.Base020.Main
public import Library.Base026.Main
public import Library.Base016.Basic
public import Library.Base018.Basic
public import Library.Base010.Glueing
public import Library.Base011.Iso
public import Library.Base015.Cite
public import Library.Base016.CpfApi
public import Library.Base016.OrbitApi
public import Library.Base039.Disj
public import Library.Base039.SxSign
public import Library.Base024.Glue
public import Library.Base017.Glue
public import Library.Base072.Main
public import Library.Base073.Main
public import Library.Base073.RootApi
public import Library.Base073.Bridge
public import Library.Base016.Glue
public import Library.Base008.PD

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.all false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06dAux

open scoped BigOperators
open F16 F18 HXRF

variable (Q : CoxFactor)
local notation "V" => (Q.B →₀ ℝ)

/-- A compatible family of labels, with repetitions allowed. -/
def fits {ι : Type*} (a : ι → V) : Prop :=
  ∃ T ∈ gammaC Q.chi, ∀ i, a i ∈ T

theorem almost {ι : Type*} {a : ι → V} (h : fits Q a) (i : ι) : a i ∈ aPos Q.cs := by
  obtain ⟨T,hT,ht⟩ := h
  exact ((F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT).1 (ht i)

theorem coord_nonneg {a : V} (ha : a ∈ aPos Q.cs) (j : Q.B) (hne : a ≠ -simpleRoot j) :
    0 ≤ a j := by
  rcases (F16.mem_aPos Q.cs a).mp ha with h | ⟨k,rfl⟩
  · exact h.2 j
  · have hk : k ≠ j := fun e => hne (e ▸ rfl)
    simp [simpleRoot, Finsupp.single_apply, hk]

theorem coord_zero {ι : Type*} {a : ι → V} (h : fits Q a) {i k : ι} {j : Q.B}
    (hi : a i = -simpleRoot j) (hk : a k ≠ -simpleRoot j) : a k j = 0 := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨hsub,hcomp⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT
  exact (F49.C1Api.compat_neg_simple Q.cs Q.chi j _ (hsub (ht k))).mp
    (hi ▸ hcomp _ (ht i) _ (ht k) (by simpa [hi] using hk.symm))

variable {ι : Type*} [Fintype ι]

noncomputable def mix (a : ι → V) (t : ι → ℝ) : V := ∑ i, t i • a i

theorem mix_coord (a : ι → V) (t : ι → ℝ) (j : Q.B) :
    mix Q a t j = ∑ i, t i * a i j := by
  simp [mix]

/-- On a face the coefficient of the negative simple root is read off from the point. -/
theorem neg_mass {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (j : Q.B) :
    (∑ i, if a i = -simpleRoot j then t i else 0) = max (-(mix Q a t j)) 0 := by
  classical
  rw [mix_coord]
  by_cases h : ∃ i, a i = -simpleRoot j
  · obtain ⟨i,hi⟩ := h
    have he : ∀ k, t k * a k j = -(if a k = -simpleRoot j then t k else 0) := by
      intro k
      split_ifs with hk
      · simp [hk, simpleRoot]
      · simp [coord_zero Q hf hi hk]
    simp only [he, Finset.sum_neg_distrib, neg_neg]
    exact (max_eq_left (Finset.sum_nonneg (fun k _ => by split <;> simp [ht]))).symm
  · simp only [not_exists] at h
    simp only [if_neg (h _), Finset.sum_const_zero]
    exact (max_eq_right (neg_nonpos.mpr (Finset.sum_nonneg fun k _ =>
      mul_nonneg (ht k) (coord_nonneg Q (almost Q hf k) j (h k))))).symm

/-- For positive coefficients, the negative half-space detects the negative simple ray in the face. -/
theorem sign_iff {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 < t i) (j : Q.B) :
    mix Q a t j < 0 ↔ ∃ i, a i = -simpleRoot j := by
  classical
  have hmass := neg_mass Q hf t (fun i => (ht i).le) j
  constructor
  · intro hn
    by_contra! h
    simp [h, max_eq_left (neg_nonneg.mpr hn.le)] at hmass
    linarith
  · rintro ⟨i, hi⟩
    have hp : 0 < ∑ k, if a k = -simpleRoot j then t k else 0 :=
      Finset.sum_pos' (fun k _ => by split <;> simp [(ht k).le])
        ⟨i, Finset.mem_univ _, by simpa [hi] using ht i⟩
    rw [hmass, lt_max_iff] at hp
    simpa using hp

open Classical in
theorem translate_mix (a : ι → V) (t : ι → ℝ) (i : ι) (s : ℝ) :
    mix Q a t + s • a i = mix Q a (fun k => t k + if k = i then s else 0) := by
  classical
  simp [mix, add_smul, Finset.sum_add_distrib, ite_smul]

theorem translate_same_face {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (j : Q.B) (hn : mix Q a t j < 0) {s : ℝ} (hs : 0 ≤ s) :
    ∃ t' : ι → ℝ, (∀ k, 0 < t' k) ∧
      mix Q a t + s • (-simpleRoot j) = mix Q a t' := by
  classical
  obtain ⟨i,hi⟩ := (sign_iff Q hf t ht j).mp hn
  refine ⟨fun k => t k + if k = i then s else 0, fun k => add_pos_of_pos_of_nonneg (ht k) (ite_nonneg hs le_rfl), ?_⟩
  rw [← hi]
  exact translate_mix Q a t i s

variable {κ : Type*} [Fintype κ]

/-- On the faces through a point the truncated colour reflection agrees with one linear map. -/
noncomputable def tauMap (b : Bool) (x : V) : V →ₗ[ℝ] V :=
  grp Q (Q.chi.prod b) +
    ∑ j ∈ Finset.univ.filter (fun j => x j < 0 ∧ Q.chi.colour j ≠ b),
      (Finsupp.lapply j).smulRight (simpleRoot j - grp Q (Q.chi.prod b) (simpleRoot j))

theorem tauMap_label {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (b : Bool) (i : ι) :
    tauMap Q b (mix Q a t) (a i) = F49.tauC Q.chi b (a i) := by
  classical
  let negs := Finset.univ.filter (fun j => mix Q a t j < 0 ∧ Q.chi.colour j ≠ b)
  unfold tauMap
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  change grp Q _ (a i) + ∑ j ∈ negs, _ = _
  simp only [LinearMap.smulRight_apply, Finsupp.lapply_apply]
  unfold F49.tauC
  split_ifs with hex
  · obtain ⟨j,hb,hij⟩ := hex
    have hj : j ∈ negs := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (sign_iff Q hf t ht j).mpr ⟨i,hij⟩, hb⟩
    rw [Finset.sum_eq_single j, hij]
    · simp [simpleRoot, neg_smul] <;> abel
    · intro k hk hkj
      simp [hij, simpleRoot, Finsupp.single_apply, hkj.symm]
    · exact fun h => (h hj).elim
  · rw [Finset.sum_eq_zero, add_zero]
    · rfl
    intro j hj
    obtain ⟨_, hn, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨k,hk⟩ := (sign_iff Q hf t ht j).mp hn
    rw [coord_zero Q hf hk (fun hi => hex ⟨j,hc,hi⟩), zero_smul]

theorem fits_tau {a : ι → V} (hf : fits Q a) (b : Bool) :
    fits Q (fun i => F49.tauC Q.chi b (a i)) := by
  classical
  obtain ⟨T,hT,hf⟩ := hf
  refine ⟨T.image (F49.tauC Q.chi b), ?_, fun i => Finset.mem_image_of_mem _ (hf i)⟩
  obtain ⟨hsub,hcomp⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT
  apply (F16.CpfApi.mem_gammaC_iff _ _).mpr
  constructor
  · rintro _ hx
    obtain ⟨x,hxT,rfl⟩ := Finset.mem_image.mp hx
    exact (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1 b _ (hsub hxT)
  · intro _ hx _ hy hne
    obtain ⟨x,hxT,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyT,rfl⟩ := Finset.mem_image.mp hy
    have hxy : x ≠ y := fun h => hne (congrArg _ h)
    have hC := hcomp _ hxT _ hyT hxy
    have hTau := F49.BaseApi.tau_eq16 Q.cs Q.chi
    cases b
    · rw [← hTau.2.2.1 x (hsub hxT), ← hTau.2.2.1 y (hsub hyT)]
      exact (F44.Bridge.compat_srphi Q.cs Q.irr Q.chi (hsub hxT) (hsub hyT) hxy).mpr hC
    · rw [← hTau.1 x, ← hTau.1 y]
      exact (F44.Bridge.compat_sphi Q.cs Q.irr Q.chi (hsub hxT) (hsub hyT) hxy).mpr hC

theorem tau_mix_eq {a : ι → V} {a' : κ → V} (ha : fits Q a) (ha' : fits Q a')
    {t : ι → ℝ} {u : κ → ℝ} (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (he : mix Q a t = mix Q a' u) (b : Bool) :
    mix Q (fun i => F49.tauC Q.chi b (a i)) t = mix Q (fun i => F49.tauC Q.chi b (a' i)) u := by
  let L := tauMap Q b (mix Q a t)
  have h1 : ∀ i, L (a i) = F49.tauC Q.chi b (a i) := tauMap_label Q ha t ht b
  have h2 : ∀ i, L (a' i) = F49.tauC Q.chi b (a' i) := by
    dsimp [L]
    rw [he]
    exact tauMap_label Q ha' u hu b
  simpa only [mix, map_sum, map_smul, h1, h2] using congrArg L he

theorem rot_faces_eq {a : ι → V} {a' : κ → V} (ha : fits Q a) (ha' : fits Q a')
    {t : ι → ℝ} {u : κ → ℝ} (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (he : mix Q a t = mix Q a' u) (k : ℕ) :
    let r := (Rphi Q.chi)^[k]
    fits Q (fun i => r (a i)) ∧ fits Q (fun i => r (a' i)) ∧
      mix Q (fun i => r (a i)) t = mix Q (fun i => r (a' i)) u := by
  induction k with
  | zero => exact ⟨ha,ha',he⟩
  | succ k ih =>
    obtain ⟨hf,hg,heq⟩ := ih
    have hf' := fits_tau Q hf false
    have hg' := fits_tau Q hg false
    have heq' := tau_mix_eq Q hf hg ht hu heq false
    simpa only [Function.iterate_succ_apply', (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1] using
      And.intro (fits_tau Q hf' true) (And.intro (fits_tau Q hg' true) (tau_mix_eq Q hf' hg' ht hu heq' true))

/-- Two positive face decompositions of the same vector have the same carrier labels. -/
theorem carrier_subset {a : ι → V} {a' : κ → V} (ha : fits Q a) (ha' : fits Q a')
    {t : ι → ℝ} {u : κ → ℝ} (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (he : mix Q a t = mix Q a' u) (i : ι) : ∃ j, a' j = a i := by
  obtain ⟨k,j,hk⟩ := (F49.rot_neg Q.cs Q.chi).1 _ (almost Q ha i)
  obtain ⟨hf,hg,hh⟩ := rot_faces_eq Q ha ha' ht hu he k
  have hn := (sign_iff Q hf t ht j).mpr ⟨i,hk⟩
  rw [hh] at hn
  obtain ⟨l,hl⟩ := (sign_iff Q hg u hu j).mp hn
  exact ⟨l, F49.C1Api.iterate_injOn Q.cs Q.chi k (almost Q ha' l) (almost Q ha i) (hl.trans hk.symm)⟩

noncomputable def lamE : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective
    ({ toFun := lam Q
       map_add' := fun a b => by simp [HXRF.lam, F44.Orth.xv_add Q.cs]
       map_smul' := fun s a => by simp [HXRF.lam, F44.Orth.xv_smul Q.cs] } : V →ₗ[ℝ] V) (by
    constructor
    · intro a b h
      have he := F16.Glue.geometricRepresentation_apply_injective Q.cs (cw Q) h
      change xv Q.chi a = xv Q.chi b at he
      rw [← F44.Bridge.xv_sub Q.cs Q.chi a, he, F44.Bridge.xv_sub]
    · intro y
      let v := grp Q (cw Q)⁻¹ y
      refine ⟨v - grp Q (Q.chi.prod true * Q.chi.prod false) v, ?_⟩
      change grp Q (cw Q) (xv Q.chi _) = y
      have hv : xv Q.chi (v - grp Q (Q.chi.prod true * Q.chi.prod false) v) = v :=
        (F44.Bridge.xv_eq_iff Q.cs Q.chi _ v).mpr rfl
      rw [hv]
      exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs _ y)

noncomputable abbrev toPi := Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B

noncomputable def lamHomeo : (Q.B → ℝ) ≃L[ℝ] (Q.B → ℝ) :=
  (((toPi Q).symm.trans (lamE Q)).trans (toPi Q)).toContinuousLinearEquiv

@[simp] theorem lamHomeo_coe (x : V) : lamHomeo Q (⇑x) = ⇑(lam Q x) := by
  change toPi Q (lamE Q ((toPi Q).symm (toPi Q x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem mix_subtype (T : Finset V) (t : V → ℝ) :
    mix Q (fun a : T => a.val) (fun a => t a.val) = ∑ a ∈ T, t a • a := by
  exact Finset.sum_attach T (fun a => t a • a)

theorem fits_subtype {T : Finset V} (hT : T ∈ gammaC Q.chi) :
    fits Q (fun a : T => a.val) := ⟨T,hT,Subtype.prop⟩

open Classical in
theorem sum_pos_filter (T : Finset V) (t : V → ℝ) (ht : ∀ a ∈ T, 0 ≤ t a) :
    ∑ a ∈ T.filter (fun a => 0 < t a), t a • a = ∑ a ∈ T, t a • a := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hn
  have h := ht a ha
  have he : t a = 0 := by
    by_contra! hne
    exact hn (Finset.mem_filter.mpr ⟨ha,lt_of_le_of_ne h hne.symm⟩)
  simp [he]

/-- An arrangement point written in label coordinates with its positive support. -/
def Bad (N : Set V) : Set (Q.B → ℝ) :=
  {x | ∃ r ∈ N, ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, gf Q r (lam Q a) = 0) ∧
    ∃ t : T → ℝ, (∀ a, 0 < t a) ∧ x = ⇑(mix Q (fun a : T => a.val) t)}

theorem bad_iff (N : Set V) (x : Q.B → ℝ) :
    x ∈ Bad Q N ↔ lamHomeo Q x ∈ ZN Q N := by
  classical
  constructor
  · rintro ⟨r,hr,T,hT,hperp,t,ht,rfl⟩
    refine ⟨r,hr,T,hT,hperp,?_,?_,?_⟩
    · exact fun v => if h : (lamE Q).symm v ∈ T then t ⟨_,h⟩ else 0
    · intro v
      split <;> first | exact (ht _).le | rfl
    · rw [lamHomeo_coe]
      apply congrArg DFunLike.coe
      rw [Finset.sum_image (g := lam Q) (fun a _ b _ h => (lamE Q).injective h)]
      change lamE Q (∑ a : T, t a • a.val) = _
      rw [map_sum]
      simp only [map_smul]
      rw [← Finset.sum_attach T]
      apply Finset.sum_congr rfl
      intro a _
      have ha : (lamE Q).symm (lam Q a.val) = a.val := (lamE Q).symm_apply_apply _
      simp [ha, a.prop]
      rfl
  · rintro ⟨r,hr,T,hT,hperp,t,ht,he⟩
    let u := fun a => t (lam Q a)
    let S := T.filter (fun a => 0 < u a)
    have hsub : S ⊆ T := Finset.filter_subset _ _
    refine ⟨r,hr,S,(F16.gammaC_isComplex Q.cs Q.chi).2 T hT S hsub, fun a ha => hperp a (hsub ha),
      fun a => u a.val, fun a => (Finset.mem_filter.mp a.prop).2, ?_⟩
    apply (lamHomeo Q).injective
    rw [lamHomeo_coe, mix_subtype, sum_pos_filter Q T u (fun a _ => ht _)]
    rw [Finset.sum_image (g := lam Q) (fun a _ b _ h => (lamE Q).injective h)] at he
    rw [he]
    apply congrArg DFunLike.coe
    change _ = lamE Q _
    rw [map_sum]
    simp [u]
    rfl

/-- Weights in a compatible expansion are unique on each face. -/
theorem mix_inj {T : Finset V} (hT : T ∈ gammaC Q.chi) :
    Function.Injective (mix Q (fun a : T => a.val)) := by
  classical
  intro t u h
  let v := fun a => |t a| + |u a| + 1
  have ht : ∀ a, 0 < (t + v) a := fun a => by
    dsimp [v]; linarith [neg_abs_le (t a), abs_nonneg (u a)]
  have hu : ∀ a, 0 < (u + v) a := fun a => by
    dsimp [v]; linarith [neg_abs_le (u a), abs_nonneg (t a)]
  have hadd (w : T → ℝ) : mix Q (fun a : T => a.val) (w + v) =
      mix Q (fun a : T => a.val) w + mix Q (fun a : T => a.val) v := by
    simp [mix, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have he := (hadd t).trans ((congrArg (· + mix Q (fun a : T => a.val) v) h).trans (hadd u).symm)
  funext a
  obtain ⟨k,j,hk⟩ := (F49.rot_neg Q.cs Q.chi).1 a.val (almost Q (fits_subtype Q hT) a)
  obtain ⟨hf,_,he'⟩ := rot_faces_eq Q (fits_subtype Q hT) (fits_subtype Q hT) ht hu he k
  have h1 := neg_mass Q hf (t+v) (fun a => (ht a).le) j
  have h2 := neg_mass Q hf (u+v) (fun a => (hu a).le) j
  rw [he', ← h2] at h1
  have hiff (b : T) : (Rphi Q.chi)^[k] b.val = -simpleRoot j ↔ b = a := by
    rw [← hk]
    exact ⟨fun e => Subtype.ext (F49.C1Api.iterate_injOn Q.cs Q.chi k
      (almost Q (fits_subtype Q hT) b) (almost Q (fits_subtype Q hT) a) e), fun e => e ▸ rfl⟩
  simpa [hiff, Pi.add_apply] using h1

noncomputable def faceMap (T : Finset V) : (T → ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
  (toPi Q).toLinearMap.comp
    ({ toFun := mix Q (fun a : T => a.val)
       map_add' := fun t u => by simp [mix, Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun s t => by simp [mix, Pi.smul_apply, Finset.smul_sum, smul_smul] } : (T → ℝ) →ₗ[ℝ] V)

theorem closed_face {T : Finset V} (hT : T ∈ gammaC Q.chi) :
    IsClosed (faceMap Q T '' {t | ∀ a, 0 ≤ t a}) := by
  have hinj : Function.Injective (faceMap Q T) := (toPi Q).injective.comp (mix_inj Q hT)
  apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isClosedMap
  have horth : {t : T → ℝ | ∀ a, 0 ≤ t a} = ⋂ a : T, {t | 0 ≤ t a} := by ext; simp
  rw [horth]
  exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)

open Classical in
noncomputable def weight {T : Finset V} (u : T → ℝ) (a : V) : ℝ := if h : a ∈ T then u ⟨a,h⟩ else 0

@[simp] theorem weight_val {T : Finset V} (u : T → ℝ) (a : T) : weight Q u a.val = u a := by
  simp [weight, a.prop]

theorem expand {T : Finset V} (u : T → ℝ) :
    mix Q (fun a : T => a.val) u = ∑ a ∈ T, weight Q u a • a := by
  rw [← mix_subtype]
  simp

theorem mem_bad_of_sum {N : Set V} {r : V} (hr : r ∈ N) {T : Finset V}
    (hT : T ∈ gammaC Q.chi) (hp : ∀ a ∈ T, gf Q r (lam Q a) = 0)
    (t : V → ℝ) (ht : ∀ a ∈ T, 0 ≤ t a) :
    (⇑(∑ a ∈ T, t a • a) : Q.B → ℝ) ∈ Bad Q N := by
  classical
  let S := T.filter (fun a => 0 < t a)
  have hs : S ⊆ T := Finset.filter_subset _ _
  exact ⟨r,hr,S,(F16.gammaC_isComplex Q.cs Q.chi).2 _ hT _ hs,fun a ha => hp a (hs ha),
    fun a => t a.val,fun a => (Finset.mem_filter.mp a.prop).2,congrArg DFunLike.coe
      ((sum_pos_filter Q T t ht).symm.trans (mix_subtype Q S t).symm)⟩

theorem bad_closed (N : Set V) : IsClosed (Bad Q N) := by
  classical
  let S := (gammaC Q.chi).filter (fun T => ∃ r ∈ N, ∀ a ∈ T, gf Q r (lam Q a) = 0)
  have he : Bad Q N = ⋃ T ∈ S, faceMap Q T '' {t | ∀ a, 0 ≤ t a} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r,hr,T,hT,hp,t,ht,rfl⟩
      exact ⟨T,Finset.mem_filter.mpr ⟨hT,r,hr,hp⟩,t,fun a => (ht a).le,rfl⟩
    · rintro ⟨T,hT,t,ht,rfl⟩
      obtain ⟨hface,r,hr,hp⟩ := Finset.mem_filter.mp hT
      change (⇑(mix Q (fun a : T => a.val) t) : Q.B → ℝ) ∈ Bad Q N
      rw [expand Q t]
      exact mem_bad_of_sum Q hr hface hp _ (fun a ha => by simpa [weight, ha] using ht ⟨a,ha⟩)
  rw [he]
  exact S.finite_toSet.isClosed_biUnion fun T hT => closed_face Q (Finset.mem_filter.mp hT).1

theorem bad_zero {N : Set V} (hN : N.Nonempty) : (0 : Q.B → ℝ) ∈ Bad Q N := by
  obtain ⟨r,hr⟩ := hN
  simpa using mem_bad_of_sum Q hr (F16.gammaC_isComplex Q.cs Q.chi).1
    (by simp) (fun _ => (0:ℝ)) (by simp)

theorem bad_smul {N : Set V} {x : Q.B → ℝ} (hx : x ∈ Bad Q N) {s : ℝ} (hs : 0 < s) :
    s • x ∈ Bad Q N := by
  obtain ⟨r,hr,T,hT,hp,t,ht,rfl⟩ := hx
  refine ⟨r,hr,T,hT,hp,fun a => s*t a,fun a => mul_pos hs (ht a),?_⟩
  change toPi Q (s • _) = toPi Q _
  simp [mix, Finset.smul_sum, smul_smul]

theorem bad_ray {N : Set V} {x : Q.B → ℝ} {j : Q.B} (hx : x ∉ Bad Q N) (hz : x j = 0)
    {s : ℝ} (hs : 0 ≤ s) : x + s • (⇑(-simpleRoot j : V) : Q.B → ℝ) ∉ Bad Q N := by
  classical
  rcases hs.eq_or_lt with rfl | hs
  · simpa using hx
  rintro ⟨r,hr,T,hT,hp,t,ht,he⟩
  have hn : mix Q (fun a : T => a.val) t j = -s := by
    have hh := congrFun he j
    simpa [hz, simpleRoot] using hh.symm
  obtain ⟨i,hi⟩ := (sign_iff Q (fits_subtype Q hT) t ht j).mp (hn.trans_lt (neg_lt_zero.mpr hs))
  have hm := neg_mass Q (fits_subtype Q hT) t (fun a => (ht a).le) j
  have hiff (k : T) : k.val = -simpleRoot j ↔ k = i := by rw [← hi]; exact Subtype.val_inj
  simp [hiff, hn, hs.le] at hm
  let u := fun a : V => if a = i.val then 0 else weight Q t a
  apply hx
  have hu := mem_bad_of_sum Q hr hT hp u (fun a ha => by
    dsimp [u]; split <;> first | exact le_rfl | simpa [weight,ha] using (ht ⟨a,ha⟩).le)
  have hu' : (∑ a ∈ T, u a • a) + s • i.val = mix Q (fun a : T => a.val) t := by
    rw [← mix_subtype, translate_mix Q _ _ i]
    congr 1
    funext a
    by_cases hai : a = i
    · subst a; simp [u,hm]
    · simp [u, hai, Subtype.val_inj, weight_val]
  have hsum : x = ⇑(∑ a ∈ T, u a • a) := by
    apply add_right_cancel (b := s • (⇑(-simpleRoot j : V) : Q.B → ℝ))
    rw [he, ← hu', ← hi]
    rfl
  rwa [hsum]

theorem root_image (w : Q.G) {r : V} (hr : r ∈ roots Q.cs) : grp Q w r ∈ roots Q.cs := by
  obtain ⟨u,i,rfl⟩ := hr
  exact ⟨w*u,i,F16.Glue.geometricRepresentation_mul_apply Q.cs w u _⟩

theorem inv_Nq (q : V) : IsInvSet Q (Nq Q q) := by
  classical
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let d := ∑ i, ω i
  have hd (r : V) (hr : r ∈ positiveRoots Q.cs) : 0 < gf Q r d := by
    have hform : gf Q r d = ∑ i, r i := by simp only [d, gf, map_sum, F44.Orth.form_weight hω]
    rw [hform]
    apply Finset.sum_pos' (fun i _ => hr.2 i)
    have hsg := F8.root_nonneg_or_nonpos Q.cs r hr.1
    by_contra! hn
    apply hsg.2
    exact ⟨hr.2,fun i => hn i (Finset.mem_univ _)⟩
  let cost := fun r : V => max 0 (gf Q r d / (-gf Q r q))
  let m := 1 + ∑ r ∈ aPos Q.cs, cost r
  have hm : 0 < m := by
    have hsum : 0 ≤ ∑ r ∈ aPos Q.cs, cost r := Finset.sum_nonneg (fun r _ => le_max_left 0 _)
    dsimp only [m]; linarith
  let z := m • q + d
  have hneg (r : V) (hr : r ∈ positiveRoots Q.cs) (h : gf Q r q < 0) : gf Q r z < 0 := by
    have hmem := (F16.mem_aPos Q.cs r).mpr (Or.inl hr)
    have hlt : gf Q r d / (-gf Q r q) < m := by
      have hle := Finset.single_le_sum (f := cost) (fun a _ => le_max_left 0 _) hmem
      have hle' : gf Q r d / (-gf Q r q) ≤ cost r := le_max_right _ _
      dsimp only [m]; linarith
    have hprod := (div_lt_iff₀ (neg_pos.mpr h)).mp hlt
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith
  have hpos (r : V) (hr : r ∈ positiveRoots Q.cs) (h : 0 ≤ gf Q r q) : 0 < gf Q r z := by
    simp only [z, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le h) (hd r hr)
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs z
  refine ⟨w,fun r => ?_⟩
  change (r ∈ positiveRoots Q.cs ∧ gf Q r q < 0) ↔ _
  constructor
  · rintro ⟨hr,hn⟩
    refine ⟨hr,fun hplus => ?_⟩
    have hnegv : F8.IsNonpos (-grp Q w r) := fun i => by simpa using neg_nonpos.mpr (hplus i)
    have h := F8.CH.form_nonpos_of_isNonpos hnegv hw
    change gf Q (-grp Q w r) (grp Q w z) ≤ 0 at h
    rw [map_neg, LinearMap.neg_apply] at h
    have hi : gf Q (grp Q w r) (grp Q w z) = gf Q r z := F16.Glue.geometricForm_geometricRepresentation Q.cs w _ _
    rw [hi] at h
    linarith [hneg r hr hn]
  · rintro ⟨hr,hs⟩
    refine ⟨hr, lt_of_not_ge (fun h => ?_)⟩
    have hn := (F8.root_nonneg_or_nonpos Q.cs _ (root_image Q w hr.1)).1.resolve_left hs
    have hp := F8.CH.form_nonpos_of_isNonpos hn hw
    change gf Q (grp Q w r) (grp Q w z) ≤ 0 at hp
    have hi : gf Q (grp Q w r) (grp Q w z) = gf Q r z := F16.Glue.geometricForm_geometricRepresentation Q.cs w _ _
    rw [hi] at hp
    exact (hpos r hr h).not_ge hp

theorem colorJ (F : F16.Refl) (j : Q.B) : InJ Q F j ↔ Q.chi.colour j = jcol F := by
  cases F <;> rfl

noncomputable abbrev actCol (b : Bool) := grp Q (Q.chi.prod b)

theorem actCol_twice (b : Bool) (x : V) : actCol Q b (actCol Q b x) = x :=
  F20.TauApi.TauInt.prod_prod_apply Q.cs (F20.Glue.ofF16 Q.chi) b x

theorem actCol_coord (b : Bool) (x : V) (j : Q.B) (hj : Q.chi.colour j ≠ b) :
    actCol Q b x j = x j := by
  change (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod b) x) j = _
  rw [F44.Bridge.prod_apply]
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [Finset.sum_eq_zero, sub_zero]
  intro k hk
  have hne : k ≠ j := fun e => hj (e ▸ (Finset.mem_filter.mp hk).2)
  simp [simpleRoot, hne]

theorem actCol_simple (j : Q.B) (b : Bool) (hj : Q.chi.colour j = b) :
    actCol Q b (simpleRoot j) = -simpleRoot j :=
  F20.TauApi.TauInt.prod_simpleRoot_self Q.cs (F20.Glue.ofF16 Q.chi) hj

theorem actCol_q {F : F16.Refl} {q : V} (h : IsRDatum Q F q) :
    actCol Q (jcol F) q = q := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [F44.Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hh := h.1 i ((colorJ Q F i).mpr (Finset.mem_filter.mp hi).2)
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) q = 0 at hh
  simp [hh]

theorem Nq_stable {F : F16.Refl} {q r : V} (hq : IsRDatum Q F q) (hr : r ∈ Nq Q q) :
    actCol Q (jcol F) r ∈ Nq Q q := by
  refine ⟨F20.TauApi.prod_mem_positiveRoots Q.cs (F20.Glue.ofF16 Q.chi) _ _ hr.1 ?_, ?_⟩
  · intro j hj eq
    have hz := hq.1 j ((colorJ Q F j).mpr hj)
    exact hr.2.ne (eq ▸ hz)
  · have hi : gf Q (actCol Q (jcol F) r) (actCol Q (jcol F) q) = gf Q r q :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs _ r q
    rw [actCol_q Q hq] at hi
    exact hi.trans_lt hr.2

theorem lam_actCol (b : Bool) (a : V) :
    lam Q (actCol Q (!b) a) = -actCol Q b (lam Q a) := by
  cases b
  · change grp Q _ (xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) a)) = _
    rw [(F44.Bridge.x_comm Q.cs Q.chi a).1, map_neg]
    rfl
  · change grp Q _ (xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) a)) = _
    rw [(F44.Bridge.x_comm Q.cs Q.chi a).2, map_neg]
    simp only [F16.Glue.geometricRepresentation_mul_apply]
    change -actCol Q false (actCol Q false _) = _
    rw [actCol_twice]
    rfl

/-- The signed geometric coordinate of a λ-vector is the label coordinate. -/
theorem pair_lam (a : V) (j : Q.B) :
    (if Q.chi.colour j then (2:ℝ) else -2) * gf Q (simpleRoot j) (lam Q a) = a j := by
  have hadj : gf Q (simpleRoot j) (lam Q a) =
      gf Q (actCol Q false (simpleRoot j)) (xv Q.chi a) :=
    (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) _ _).symm
  rw [hadj]
  cases hj : Q.chi.colour j
  · rw [actCol_simple Q j false hj, map_neg, LinearMap.neg_apply]
    have h : gf Q (simpleRoot j) (xv Q.chi a) = a j / 2 := (F44.form_xv Q.cs Q.chi a).1 j hj
    simp [h]
    <;> ring
  · have h : gf Q (actCol Q false (simpleRoot j)) (xv Q.chi a) = a j / 2 :=
      (F44.form_xv Q.cs Q.chi a).2 j hj
    simp [h]
    <;> ring

/-- Lemma 3.1(b) on a positive λ-face expansion, including persistence of its carrier. -/
theorem lambda_face_translation {a : ι → V} (ha : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 < t i) (j : Q.B) :
    let y := lam Q (mix Q a t)
    let h := (if Q.chi.colour j then (2:ℝ) else -2) * gf Q (simpleRoot j) y < 0
    (h ↔ ∃ i, a i = -simpleRoot j) ∧
    (h → ∀ s : ℝ, 0 ≤ s → ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧
      y + s • lam Q (-simpleRoot j) = lam Q (mix Q a u)) := by
  dsimp only
  rw [pair_lam]
  refine ⟨sign_iff Q ha t ht j,?_⟩
  intro hn s hs
  obtain ⟨u,hu,he⟩ := translate_same_face Q ha t ht j hn hs
  refine ⟨u,hu,?_⟩
  change lamE Q _ + s • lamE Q _ = lamE Q _
  rw [← map_smul, ← map_add, he]

variable (F : F16.Refl)

noncomputable abbrev kAct := actCol Q (!(jcol F))

theorem inJ_ne_k {j : Q.B} (h : InJ Q F j) : Q.chi.colour j ≠ !(jcol F) := by
  rw [(colorJ Q F j).mp h]
  cases jcol F <;> decide

theorem kcoord (x : V) (j : {j : Q.B // InJ Q F j}) : kAct Q F x j.val = x j.val :=
  actCol_coord Q _ x _ (inJ_ne_k Q F j.prop)

theorem notJ_col {j : Q.B} (h : ¬ InJ Q F j) : Q.chi.colour j = !(jcol F) := by
  rw [colorJ] at h
  cases hc : Q.chi.colour j <;> cases hb : jcol F <;> simp_all

noncomputable def avgL : V →ₗ[ℝ] V := (1/2 : ℝ) • (LinearMap.id + kAct Q F)

theorem avg_eval (x : V) : avgL Q F x = (1/2 : ℝ) • (x + kAct Q F x) := rfl

theorem kavg (x : V) : kAct Q F (avgL Q F x) = avgL Q F x := by
  rw [avg_eval, map_smul, map_add, actCol_twice, add_comm]

theorem avg_fixed {x : V} (h : kAct Q F x = x) : avgL Q F x = x := by
  rw [avg_eval,h, ← two_smul ℝ x, smul_smul]; norm_num

theorem avg_coord (x : V) (j : {j : Q.B // InJ Q F j}) : avgL Q F x j.val = x j.val := by
  rw [avg_eval, Finsupp.smul_apply, Finsupp.add_apply, kcoord Q F x j, smul_eq_mul]; ring

theorem avg_vanish {x : V} (hx : ∀ j, InJ Q F j → x j = 0) : avgL Q F x = 0 := by
  classical
  have he : (∑ j : Q.B, x j • simpleRoot j) = x := by
    ext i; simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply]
  conv_lhs => rw [← he, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases hj : InJ Q F j
  · simp [hx j hj]
  · simp [avg_eval, kAct, actCol_simple Q j _ (notJ_col Q F hj)]

noncomputable def extendL : EJ Q F →ₗ[ℝ] (Q.B → ℝ) := by
  classical
  exact { toFun := fun p j => if h : InJ Q F j then p ⟨j,h⟩ else 0
          map_add' := fun p q => by ext j; by_cases h : InJ Q F j <;> simp [h]
          map_smul' := fun s p => by ext j; by_cases h : InJ Q F j <;> simp [h] }

noncomputable def liftV : EJ Q F →ₗ[ℝ] V :=
  (avgL Q F).comp ((toPi Q).symm.toLinearMap.comp (extendL Q F))

noncomputable def liftL : EJ Q F →ₗ[ℝ] (Q.B → ℝ) := (toPi Q).toLinearMap.comp (liftV Q F)

noncomputable def sigmaL : (Q.B → ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
  (toPi Q).toLinearMap.comp ((kAct Q F).comp (toPi Q).symm.toLinearMap)

theorem sigma_coe (x : V) : sigmaL Q F (⇑x) = ⇑(kAct Q F x) := by
  change toPi Q (kAct Q F ((toPi Q).symm (toPi Q x))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

theorem lift_coord (p : EJ Q F) (j : {j : Q.B // InJ Q F j}) :
    liftV Q F p j.val = p j := by
  change avgL Q F _ j.val = _
  rw [avg_coord Q F _ j]
  change (toPi Q ((toPi Q).symm (extendL Q F p))) j.val = _
  rw [LinearEquiv.apply_symm_apply]
  simp [extendL, j.prop]

theorem lift_avg (x : V) : liftV Q F (jpos Q F x) = avgL Q F x := by
  change avgL Q F _ = avgL Q F x
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply avg_vanish
  intro j hj
  rw [Finsupp.sub_apply]
  change toPi Q ((toPi Q).symm (extendL Q F (jpos Q F x))) j - x j = 0
  rw [LinearEquiv.apply_symm_apply]
  simp [extendL, hj, jpos]

theorem sigma_fixed (p : EJ Q F) : sigmaL Q F (liftL Q F p) = liftL Q F p := by
  change sigmaL Q F (⇑(liftV Q F p)) = _
  rw [sigma_coe]
  exact congrArg DFunLike.coe (kavg Q F _)

def sector : Set (Q.B → ℝ) := {x | ∀ j, InJ Q F j → 0 ≤ x j}

theorem klabel {T : Finset V} (hT : T ∈ gammaC Q.chi) {t : T → ℝ}
    (ht : ∀ a, 0 < t a) (hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F) (a : T) :
    F49.tauC Q.chi (!(jcol F)) a.val = kAct Q F a.val := by
  classical
  unfold F49.tauC
  split_ifs with hex
  · obtain ⟨j,hcol,hj⟩ := hex
    have hj' : InJ Q F j := by
      by_contra hn
      exact hcol (notJ_col Q F hn)
    have hneg := (sign_iff Q (fits_subtype Q hT) t ht j).mpr ⟨a,hj⟩
    exact False.elim (hneg.not_ge (hR j hj'))
  · rfl

theorem rot_support {T : Finset V} (hT : T ∈ gammaC Q.chi) {t : T → ℝ} (ht : ∀ a, 0 < t a)
    (hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F) : T.image (kAct Q F) ∈ gammaC Q.chi := by
  obtain ⟨S,hS,hmem⟩ := fits_tau Q (fits_subtype Q hT) (!(jcol F))
  apply (F16.gammaC_isComplex Q.cs Q.chi).2 S hS
  intro v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  rw [← klabel Q F hT ht hR ⟨a,ha⟩]
  exact hmem ⟨a,ha⟩

theorem bad_sigma {q : V} (hq : IsRDatum Q F q) {x : Q.B → ℝ}
    (hR : x ∈ sector Q F) (hx : x ∈ Bad Q (Nq Q q)) : sigmaL Q F x ∈ Bad Q (Nq Q q) := by
  classical
  obtain ⟨r,hr,T,hT,hp,t,ht,rfl⟩ := hx
  let S := T.image (kAct Q F)
  have hS := rot_support Q F hT ht hR
  have hinj : Function.Injective (kAct Q F) := F16.Glue.geometricRepresentation_apply_injective Q.cs _
  let u := fun b : V => weight Q t (kAct Q F b)
  have he : kAct Q F (mix Q (fun a : T => a.val) t) = ∑ b ∈ S, u b • b := by
    rw [expand, map_sum, Finset.sum_image hinj.injOn]
    simp only [u,map_smul,actCol_twice,kAct]
  rw [sigma_coe,he]
  apply mem_bad_of_sum Q (Nq_stable Q hq hr) hS
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    change gf Q (actCol Q (jcol F) r) (lam Q (actCol Q (!(jcol F)) a)) = 0
    rw [lam_actCol, map_neg]
    have hi : gf Q (actCol Q (jcol F) r) (actCol Q (jcol F) (lam Q a)) = gf Q r (lam Q a) :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs _ _ _
    rw [hi, hp a ha, neg_zero]
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa [u, kAct, actCol_twice, weight,ha] using (ht ⟨a,ha⟩).le

theorem image_closed {T : Finset V} (h : T.image (kAct Q F) = T) {a : V} (ha : a ∈ T) :
    kAct Q F a ∈ T := h ▸ Finset.mem_image_of_mem _ ha

theorem atom_union {T : Finset V} (h : T.image (kAct Q F) = T) :
    (T.image (atomOf Q F)).biUnion (fun A => A.val) = T := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hA
    change a ∈ ({b, kAct Q F b} : Finset V) at ha
    rcases Finset.mem_insert.mp ha with rfl | h'
    · exact hb
    · rw [Finset.mem_singleton] at h'
      exact h' ▸ image_closed Q F h hb
  · intro ha
    exact Finset.mem_biUnion.mpr ⟨atomOf Q F a,Finset.mem_image_of_mem _ ha,Finset.mem_insert_self ..⟩

theorem old_iff (q : V) (p : EJ Q F) : p ∈ realOf Q F (Oq Q F q) ↔
    ∃ r ∈ Nq Q q, ∃ T, IsOmFace Q F T ∧ (∀ a ∈ T, gf Q r (lam Q a) = 0) ∧
      ∃ t : V → ℝ, (∀ a, 0 ≤ t a) ∧ p = ∑ a ∈ T, t a • jpos Q F a := by
  classical
  constructor
  · rintro ⟨S,hS,t,ht,he⟩
    obtain ⟨hOm,r,hr,hp⟩ := Finset.mem_filter.mp hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hOm
    have hface := (Finset.mem_filter.mp hT).2
    refine ⟨r,hr,T,hface,?_,t,ht,?_⟩
    · intro a ha
      rw [show gf Q r (lam Q a) = gf Q (lam Q a) r from F16.Glue.geometricForm_comm _ _]
      exact (Finset.mem_filter.mp hp).2 _ (Finset.mem_image_of_mem _ ha) a (Finset.mem_insert_self ..)
    · rwa [atom_union Q F hface.2.2] at he
  · rintro ⟨r,hr,T,hT,hp,t,ht,he⟩
    let S := T.image (atomOf Q F)
    have hS : S ∈ Omega Q F := Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT.1,hT⟩,rfl⟩
    refine ⟨S,Finset.mem_filter.mpr ⟨hS,r,hr,Finset.mem_filter.mpr ⟨hS,?_⟩⟩,t,ht,?_⟩
    · intro A hA a ha
      have hm : a ∈ S.biUnion (fun A => A.val) := Finset.mem_biUnion.mpr ⟨A,hA,ha⟩
      rw [show S.biUnion (fun A => A.val) = T from atom_union Q F hT.2.2] at hm
      exact (F16.Glue.geometricForm_comm _ _).trans (hp a hm)
    · change p = ∑ a ∈ (T.image _).biUnion _, _
      rwa [atom_union Q F hT.2.2]

noncomputable def posL : V →ₗ[ℝ] EJ Q F where
  toFun := jpos Q F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem posL_apply (x : V) : posL Q F x = jpos Q F x := rfl

theorem old_bad {q : V} {p : EJ Q F} (h : p ∈ realOf Q F (Oq Q F q)) :
    liftL Q F p ∈ Bad Q (Nq Q q) := by
  classical
  obtain ⟨r,hr,T,hT,hp,t,ht,he⟩ := (old_iff Q F q p).mp h
  let x := ∑ a ∈ T, t a • a
  have hpx : p = jpos Q F x := by
    change p = posL Q F x
    simpa only [x,map_sum,map_smul,posL_apply] using he
  change ⇑(liftV Q F p) ∈ Bad Q _
  rw [hpx,lift_avg,avg_eval]
  have hinj : Function.Injective (kAct Q F) := F16.Glue.geometricRepresentation_apply_injective Q.cs _
  have hx' : kAct Q F x = ∑ a ∈ T, t (kAct Q F a) • a := by
    calc
      _ = ∑ a ∈ T.image (kAct Q F), t (kAct Q F a) • a := by
        rw [Finset.sum_image hinj.injOn]
        simp only [x,map_sum,map_smul,kAct,actCol_twice]
      _ = _ := by rw [show T.image (kAct Q F) = T from hT.2.2]
  rw [hx']
  change ⇑((1/2:ℝ) • ((∑ a ∈ T, t a • a) + ∑ a ∈ T, t (kAct Q F a) • a)) ∈ _
  simp only [← Finset.sum_add_distrib, ← add_smul, Finset.smul_sum, smul_smul]
  apply mem_bad_of_sum Q hr hT.1 hp
  intro a ha
  exact mul_nonneg (by norm_num) (add_nonneg (ht a) (ht _))

theorem fixed_face {T : Finset V} (hT : T ∈ gammaC Q.chi) {t : T → ℝ} (ht : ∀ a, 0 < t a)
    (hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F)
    (hfix : kAct Q F (mix Q (fun a : T => a.val) t) = mix Q (fun a : T => a.val) t) :
    IsOmFace Q F T := by
  classical
  have hf := fits_subtype Q hT
  have hrot := rot_support Q F hT ht hR
  have hg : fits Q (fun a : T => kAct Q F a.val) :=
    ⟨_,hrot,fun i => Finset.mem_image_of_mem _ i.prop⟩
  have he : mix Q (fun a : T => kAct Q F a.val) t = mix Q (fun a : T => a.val) t := by
    simpa only [mix,map_sum,map_smul] using hfix
  have hc {a : V} (ha : a ∈ T) : kAct Q F a ∈ T := by
    obtain ⟨i,hi⟩ := carrier_subset Q hg hf ht ht he ⟨a,ha⟩
    exact hi ▸ i.prop
  have hneg {a : V} (ha : a ∈ T) (j : Q.B) : a ≠ -simpleRoot j := by
    intro hj
    by_cases hJ : InJ Q F j
    · have hh := (sign_iff Q hf t ht j).mpr ⟨⟨a,ha⟩,hj⟩
      exact hh.not_ge (hR j hJ)
    · subst a
      have hpos := hc ha
      rw [map_neg,actCol_simple Q j _ (notJ_col Q F hJ),neg_neg] at hpos
      have hne : (simpleRoot j : V) ≠ -simpleRoot j := by
        intro e
        have he := congrArg (fun a : V => a j) e
        norm_num [simpleRoot] at he
      have hz := coord_zero Q hf (i := ⟨_,ha⟩) (k := ⟨_,hpos⟩) rfl hne
      simpa [simpleRoot] using hz
  refine ⟨hT,?_,Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    refine ⟨((F16.mem_aPos Q.cs a).mp (almost Q hf ⟨a,ha⟩)).resolve_right (by
      rintro ⟨k,hk⟩; exact hneg ha k hk),?_⟩
    intro k hk eq
    subst a
    have hbad := hc ha
    rw [actCol_simple Q k _ (notJ_col Q F hk)] at hbad
    exact hneg hbad k rfl
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact hc ha
  · intro a ha
    exact Finset.mem_image.mpr ⟨kAct Q F a,hc ha,actCol_twice Q _ _⟩

theorem bad_old {q : V} {p : EJ Q F} (hP : ∀ j, 0 ≤ p j)
    (hb : liftL Q F p ∈ Bad Q (Nq Q q)) : p ∈ realOf Q F (Oq Q F q) := by
  classical
  obtain ⟨r,hr,T,hT,hp,t,ht,he⟩ := hb
  have hv : liftV Q F p = mix Q (fun a : T => a.val) t := DFunLike.coe_injective he
  have hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F := by
    intro j hj
    rw [← hv,lift_coord Q F p ⟨j,hj⟩]
    exact hP _
  have hfix : kAct Q F (mix Q (fun a : T => a.val) t) = mix Q (fun a : T => a.val) t := by
    rw [← hv]; exact kavg Q F _
  apply (old_iff Q F q p).mpr
  refine ⟨r,hr,T,fixed_face Q F hT ht hR hfix,hp,weight Q t,?_,?_⟩
  · intro a; unfold weight; split <;> first | exact (ht _).le | rfl
  · have he' := congrArg (posL Q F) (hv.trans (expand Q t))
    calc
      p = posL Q F (liftV Q F p) := funext (fun j => (lift_coord Q F p j).symm)
      _ = _ := by simpa only [map_sum,map_smul,posL_apply] using he'

theorem new_iff {q : V} (hN : (Nq Q q).Nonempty) (p : EJ Q F) :
    p ∈ Nplus Q F q ↔ (∀ j, 0 ≤ p j) ∧ liftL Q F p ∉ Bad Q (Nq Q q) := by
  constructor
  · rintro ⟨h,_,hn⟩; exact ⟨h,fun hb => hn (bad_old Q F h hb)⟩
  · rintro ⟨h,hb⟩
    exact ⟨h,fun he => hb (by rw [he,map_zero]; exact bad_zero Q hN), fun ho => hb (old_bad Q F ho)⟩

theorem convex_component (hs : ShardConv) {q : V} {w : Q.B → ℝ} (hw : w ∉ Bad Q (Nq Q q)) :
    Convex ℝ (connectedComponentIn (Bad Q (Nq Q q))ᶜ w) := by
  let e := lamHomeo Q
  let B := Bad Q (Nq Q q)
  let Z := ZN Q (Nq Q q)
  have hpre : e ⁻¹' Zᶜ = Bᶜ := Set.ext fun x => not_congr (bad_iff Q _ x).symm
  have him : e '' Bᶜ = Zᶜ := by rw [← hpre]; exact Set.image_preimage_eq _ e.surjective
  have hC := e.toHomeomorph.image_connectedComponentIn (s := Bᶜ) (x := w) hw
  change e '' connectedComponentIn Bᶜ w = connectedComponentIn (e '' Bᶜ) (e w) at hC
  rw [him] at hC
  have hK := hs Q _ (inv_Nq Q q) (e w) (fun h => hw ((bad_iff Q _ w).mpr h))
  have hcv := hK.linear_preimage e.toLinearEquiv.toLinearMap
  change Convex ℝ (e ⁻¹' connectedComponentIn Zᶜ (e w)) at hcv
  rwa [← hC, Set.preimage_image_eq _ e.injective] at hcv

theorem map_to_component {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A : Set X} {B : Set Y} {a : X}
    (hc : Continuous f) (hm : Set.MapsTo f A B) (ha : a ∈ A) :
    Set.MapsTo f (connectedComponentIn A a) (connectedComponentIn B (f a)) := by
  intro x hx
  have hp := (isPreconnected_connectedComponentIn (F := A) (x := a)).image f hc.continuousOn
  apply hp.subset_connectedComponentIn ⟨a,mem_connectedComponentIn ha,rfl⟩ _ ⟨x,hx,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  exact hm (connectedComponentIn_subset A a hb)

theorem ray_component {A : Set (Q.B → ℝ)} {a z v : Q.B → ℝ}
    (hz : z ∈ connectedComponentIn A a) (hray : ∀ s : ℝ, 0 ≤ s → z + s • v ∈ A)
    (s : ℝ) (hs : 0 ≤ s) : z + s • v ∈ connectedComponentIn A a := by
  have hc : Continuous (fun s : ℝ => z + s • v) := by fun_prop
  have hp := (isPreconnected_Ici (a := (0:ℝ))).image _ hc.continuousOn
  have hbase : z ∈ (fun s : ℝ => z + s • v) '' Set.Ici 0 := ⟨(0 : ℝ),show (0:ℝ) ≤ 0 from le_refl 0,by simp⟩
  have hsub : (fun s : ℝ => z + s • v) '' Set.Ici 0 ⊆ A := by
    rintro _ ⟨s,hs,rfl⟩; exact hray s hs
  have hmem := hp.subset_connectedComponentIn hbase hsub ⟨s,hs,rfl⟩
  rwa [← connectedComponentIn_eq hz] at hmem

/-- A ray inside an open convex component supplies a translation direction at every point. -/
theorem translate_open {K : Set (Q.B → ℝ)} (ho : IsOpen K) (hc : Convex ℝ K)
    {x z v : Q.B → ℝ} (hx : x ∈ K) (hr : ∀ s : ℝ, 0 ≤ s → z + s • v ∈ K) (s : ℝ) (hs : 0 ≤ s) :
    x + s • v ∈ K := by
  let f := fun e : ℝ => x + e • (x-z)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he0 : f 0 ∈ K := by simpa [f] using hx
  obtain ⟨d,hd,hdK⟩ := Metric.isOpen_iff.mp (ho.preimage hf) 0 he0
  let e := d / 2
  have he : 0 < e := half_pos hd
  have hmem : f e ∈ K := hdK (by simpa [Real.dist_eq,abs_of_pos hd,e] using half_lt_self hd)
  have he1 : 0 < 1+e := by linarith
  have hz := hr (s*(1+e)/e) (by positivity)
  let r := z + (s*(1+e)/e) • v
  have hnear : r + (f e - r) ∈ interior K := by rwa [add_sub_cancel, ho.interior_eq]
  have ht : (1 / (1+e)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one he1).mpr (by linarith)⟩
  have hmix := interior_subset (hc.add_smul_mem_interior hz hnear ht)
  convert hmix using 1
  ext i
  simp only [r,f,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  <;> ring

theorem component_down (hs : ShardConv) (q : V) (hq : OrthDatum Q F q) :
    DownClosureAt Q F q := by
  classical
  intro a ha j hy x hx
  let B := Bad Q (Nq Q q)
  let L := liftL Q F
  let K := connectedComponentIn Bᶜ (L a)
  let P : Set (EJ Q F) := {p | ∀ i, 0 ≤ p i}
  have hsect := new_iff Q F hq.2.2
  have hLa := ((hsect a).mp ha).2
  have hKc : Convex ℝ K := convex_component Q hs hLa
  have hKo : IsOpen K := (bad_closed Q _).isOpen_compl.connectedComponentIn
  have hKsub : K ⊆ Bᶜ := connectedComponentIn_subset _ _
  have hmap : Set.MapsTo L (connectedComponentIn (Nplus Q F q) a) K :=
    map_to_component L.continuous_of_finiteDimensional (fun p hp => ((hsect p).mp hp).2) ha
  have hP : Convex ℝ P := by
    intro p hp p' hp' u v hu hv huv i
    exact add_nonneg (mul_nonneg hu (hp i)) (mul_nonneg hv (hp' i))
  have hback : (L ⁻¹' K) ∩ P ⊆ connectedComponentIn (Nplus Q F q) a := by
    apply ((hKc.linear_preimage L).inter hP).isPreconnected.subset_connectedComponentIn
    · exact ⟨mem_connectedComponentIn hLa, ((hsect a).mp ha).1⟩
    · intro p h; exact (hsect p).mpr ⟨h.2,hKsub h.1⟩
  obtain ⟨y,hy,hy0⟩ := hy
  let z := L y
  let v : Q.B → ℝ := ⇑(-simpleRoot j.val : V)
  have hz : z ∈ K := hmap hy
  have hz0 : z j.val = 0 := (lift_coord Q F y j).trans hy0
  have hr (s : ℝ) (hs : 0 ≤ s) : z + s • v ∈ K :=
    ray_component Q hz (fun _ ht => bad_ray Q (hKsub hz) hz0 ht) s hs
  have hxpos := ((hsect x).mp (connectedComponentIn_subset _ _ hx)).1
  let w := L x + (x j) • v
  have hw : w ∈ K := translate_open Q hKo hKc (hmap hx) hr _ (hxpos j)
  have hcoord (i : {i : Q.B // InJ Q F i}) : w i.val = Function.update x j 0 i := by
    change liftV Q F x i.val + x j * (-simpleRoot j.val : V) i.val = _
    rw [lift_coord]
    by_cases hi : i = j
    · subst i; simp [simpleRoot]
    · simp [simpleRoot, Function.update_of_ne hi, Ne.symm (fun h : i.val = j.val => hi (Subtype.ext h))]
  have hwp : Function.update x j 0 ∈ P := by
    intro i; by_cases h : i = j
    · subst i; simp
    · simpa [Function.update_of_ne h] using hxpos i
  have hwR : w ∈ sector Q F := fun i hi => (hcoord ⟨i,hi⟩).symm ▸ hwp ⟨i,hi⟩
  have hR : Convex ℝ (sector Q F) := by
    intro u hu v hv b c hb hc hbc i hi
    exact add_nonneg (mul_nonneg hb (hu i hi)) (mul_nonneg hc (hv i hi))
  have hsig2 (u : Q.B → ℝ) : sigmaL Q F (sigmaL Q F u) = u := by
    obtain ⟨v,rfl⟩ := (toPi Q).surjective u
    rw [show toPi Q v = ⇑v from rfl,sigma_coe,sigma_coe,actCol_twice]
  have hsigR {u : Q.B → ℝ} (hu : u ∈ sector Q F) : sigmaL Q F u ∈ sector Q F := by
    obtain ⟨v,rfl⟩ := (toPi Q).surjective u
    change sigmaL Q F (⇑v) ∈ _
    rw [sigma_coe]
    intro i hi
    change 0 ≤ kAct Q F v i
    rw [kcoord Q F v ⟨i,hi⟩]; exact hu i hi
  have hsigK : sigmaL Q F w ∈ K := by
    have him := (hKc.inter hR).isPreconnected.image (sigmaL Q F)
      (sigmaL Q F).continuous_of_finiteDimensional.continuousOn
    have hfixed : L a ∈ sigmaL Q F '' (K ∩ sector Q F) := ⟨L a,⟨mem_connectedComponentIn hLa,
      fun i hi => by change 0 ≤ liftV Q F a i; rw [lift_coord Q F a ⟨i,hi⟩]; exact ((hsect a).mp ha).1 _⟩,sigma_fixed Q F a⟩
    apply him.subset_connectedComponentIn hfixed _ ⟨w,⟨hw,hwR⟩,rfl⟩
    rintro _ ⟨u,⟨huk,hur⟩,rfl⟩ hub
    have hb := bad_sigma Q F hq.2.1 (hsigR hur) hub
    rw [hsig2] at hb
    exact hKsub huk hb
  apply hback
  refine ⟨?_,hwp⟩
  have hmid := hKc hw hsigK (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  obtain ⟨v',hv'⟩ := (toPi Q).surjective w
  have hp' : Function.update x j 0 = jpos Q F v' := by
    funext i
    exact (hcoord i).symm.trans (congrFun hv'.symm i.val)
  change L (Function.update x j 0) ∈ K
  rw [hp']
  change ⇑(liftV Q F (jpos Q F v')) ∈ K
  rw [lift_avg,avg_eval,smul_add]
  rw [← hv'] at hmid
  change (1/2 : ℝ) • (⇑v' : Q.B → ℝ) + (1/2 : ℝ) • sigmaL Q F (⇑v') ∈ K at hmid
  rwa [sigma_coe] at hmid

end U06dAux

theorem unitProof_DownClosure : DownClosure_rel := by
  intro hs Q F q ht
  exact U06dAux.component_down Q F hs q ht

end HXU06

namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06rAux

section Unfold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℝ

omit [Fintype ι] in
theorem lower_one {C : Set V} (hC : Convex ℝ C) {v : V} (hv : v ∈ C)
    (j : ι) (hzero : Function.update v j 0 ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (htv : t ≤ v j) : Function.update v j t ∈ C := by
  by_cases he : t = v j
  · simpa [he] using hv
  have hp : 0 < v j := lt_of_le_of_lt ht (lt_of_le_of_ne htv he)
  let a := t / v j
  have ha : 0 ≤ a := div_nonneg ht hp.le
  have h1 : a ≤ 1 := (div_le_one hp).2 htv
  have hav : a * v j = t := div_mul_cancel₀ t hp.ne'
  have h := hC hv hzero ha (sub_nonneg.mpr h1) (show a + (1 - a) = 1 by ring)
  convert h using 1
  ext i
  by_cases hi : i = j
  · subst i
    simpa [Pi.add_apply, Pi.smul_apply] using hav.symm
  · simp [Function.update_of_ne hi, Pi.add_apply, Pi.smul_apply]
    ring

theorem lower_coords {C : Set V} (hC : Convex ℝ C) {T : Set ι}
    (hz : ∀ j ∈ T, ∀ v ∈ C, Function.update v j 0 ∈ C)
    {v w : V} (hv : v ∈ C) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ v j)
    (he : ∀ j ∉ T, w j = v j) : w ∈ C := by
  classical
  let mix (s : Finset ι) : V := fun j => if j ∈ s then w j else v j
  have hm (s : Finset ι) : mix s ∈ C := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using hv
    | @insert j s hjs ih =>
      have hid : mix (insert j s) = Function.update (mix s) j (w j) := by
        funext k
        by_cases hk : k = j
        · subst k
          simp [mix]
        · simp [mix, hk]
      rw [hid]
      by_cases hj : j ∈ T
      · exact lower_one hC ih j (hz j hj _ ih) (hw j).1 (by simpa [mix, hjs] using (hw j).2)
      · have : w j = mix s j := by simpa [mix, hjs] using he j hj
        simpa [this] using ih
  simpa [mix] using hm Finset.univ

def branch (side : ι → Bool) (T : Set ι) (C : Set V) : Set V :=
  {p | (fun j => |p j|) ∈ C ∧ ∀ j ∉ T, if side j then 0 ≤ p j else p j ≤ 0}

theorem convex_branch {C : Set V} (hC : Convex ℝ C) {T : Set ι}
    (hz : ∀ j ∈ T, ∀ v ∈ C, Function.update v j 0 ∈ C) (side : ι → Bool) :
    Convex ℝ (branch side T C) := by
  intro x hx y hy a b ha hb hab
  let v : V := a • (fun j => |x j|) + b • (fun j => |y j|)
  have hv : v ∈ C := hC hx.1 hy.1 ha hb hab
  have hr (j : ι) (hj : j ∉ T) :
      (if side j then 0 ≤ a * x j + b * y j else a * x j + b * y j ≤ 0) ∧
      |a * x j + b * y j| = v j := by
    have h₁ := hx.2 j hj
    have h₂ := hy.2 j hj
    cases hs : side j <;> simp [hs] at h₁ h₂ ⊢
    · have h := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h₁)
          (mul_nonpos_of_nonneg_of_nonpos hb h₂)
      refine ⟨h, ?_⟩
      simp [v, abs_of_nonpos h, abs_of_nonpos h₁, abs_of_nonpos h₂, add_comm]
    · have h := add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
      exact ⟨h, by simp [v, abs_of_nonneg h, abs_of_nonneg h₁, abs_of_nonneg h₂]⟩
  refine ⟨lower_coords hC hz hv (fun j => ⟨abs_nonneg _, ?_⟩) (fun j hj => (hr j hj).2),
    fun j hj => (hr j hj).1⟩
  change |a * x j + b * y j| ≤ a * |x j| + b * |y j|
  simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x j) (b * y j)

theorem convex_unfold_component {N : Set V} {x : V}
    (hx : (fun j => |x j|) ∈ N)
    (hC : Convex ℝ (connectedComponentIn N (fun j => |x j|)))
    (hz : ∀ j : ι, (∃ v ∈ connectedComponentIn N (fun k => |x k|), v j = 0) →
        ∀ v ∈ connectedComponentIn N (fun k => |x k|),
          Function.update v j 0 ∈ connectedComponentIn N (fun k => |x k|)) :
    Convex ℝ (connectedComponentIn ((fun (v : V) j => |v j|) ⁻¹' N) x) := by
  classical
  let f (v : V) : V := fun j => |v j|
  let C := connectedComponentIn N (f x)
  let D := connectedComponentIn (f ⁻¹' N) x
  let T : Set ι := {j | ∃ v ∈ C, v j = 0}
  let side (j : ι) := decide (0 ≤ x j)
  have hcont : Continuous f := continuous_pi fun j => (continuous_apply j).abs
  have hD : IsPreconnected D := isPreconnected_connectedComponentIn
  have hDx : x ∈ D := mem_connectedComponentIn hx
  have hDC : Set.MapsTo f D C := by
    have h := (hD.image f hcont.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem f hDx) (show f '' D ⊆ N by
        rintro _ ⟨v, hv, rfl⟩
        exact connectedComponentIn_subset (f ⁻¹' N) x hv)
    exact fun v hv => h (Set.mem_image_of_mem f hv)
  have hc : Convex ℝ (branch side T C) := convex_branch hC hz side
  have hsub : D ⊆ branch side T C := by
    intro v hv
    refine ⟨hDC hv, ?_⟩
    intro j hj
    have nonzero : ∀ w ∈ D, w j ≠ 0 := by
      intro w hw he
      exact hj ⟨f w, hDC hw, by simp [f, he]⟩
    have iv (u w : V) (hu : u ∈ D) (hw : w ∈ D) (hu0 : u j ≤ 0) (hw0 : 0 ≤ w j) : False := by
      obtain ⟨v', hv', hvj⟩ := hD.intermediate_value hu hw (continuous_apply j).continuousOn
        (show (0 : ℝ) ∈ Set.Icc (u j) (w j) from ⟨hu0, hw0⟩)
      exact nonzero v' hv' hvj
    by_cases hs : 0 ≤ x j
    · simp only [side, hs, decide_true, ↓reduceIte]
      exact le_of_not_gt fun hv0 => iv v x hv hDx hv0.le hs
    · simp only [side, hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact le_of_not_gt fun hv0 => iv x v hDx hv (le_of_not_ge hs) hv0.le
  have hback : branch side T C ⊆ D := hc.isPreconnected.subset_connectedComponentIn
    (hsub hDx) (fun v hv => connectedComponentIn_subset N (f x) hv.1)
  change Convex ℝ D
  rw [Set.Subset.antisymm hsub hback]
  exact hc

end Unfold

theorem convex_section {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (e : V →ₗ[ℝ] W) (he : Continuous e) {A : Set V} (hA : Convex ℝ A) {B : Set W}
    {x : V} (hx : x ∈ A ∩ e ⁻¹' B) (hB : Convex ℝ (connectedComponentIn B (e x))) :
    Convex ℝ (connectedComponentIn (A ∩ e ⁻¹' B) x) := by
  let D := connectedComponentIn (A ∩ e ⁻¹' B) x
  let C := connectedComponentIn B (e x)
  have hxD : x ∈ D := mem_connectedComponentIn hx
  have hDA : D ⊆ A ∩ e ⁻¹' B := connectedComponentIn_subset _ _
  have hD : IsPreconnected D := isPreconnected_connectedComponentIn
  have hDC : e '' D ⊆ C :=
    (hD.image _ he.continuousOn).subset_connectedComponentIn (Set.mem_image_of_mem _ hxD)
      (by rintro _ ⟨v, hv, rfl⟩; exact (hDA hv).2)
  have hf : D ⊆ A ∩ e ⁻¹' C := fun v hv => ⟨(hDA hv).1, hDC (Set.mem_image_of_mem _ hv)⟩
  have hc : Convex ℝ (A ∩ e ⁻¹' C) := hA.inter (hB.linear_preimage e)
  have hb : A ∩ e ⁻¹' C ⊆ D := hc.isPreconnected.subset_connectedComponentIn (hf hxD)
    (fun v hv => ⟨hv.1, connectedComponentIn_subset B (e x) hv.2⟩)
  change Convex ℝ D
  rw [Set.Subset.antisymm hf hb]
  exact hc

theorem sc_of_section (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ)
    (hs : ShardConv) (hd : DownClosureAt Q F q) (hN : IsInvSet Q (Nq Q q))
    (e : EJ Q F →ₗ[ℝ] (Q.B → ℝ)) (he : Continuous e)
    (hsec : Nplus Q F q = {v | ∀ j, 0 ≤ v j} ∩ e ⁻¹' (ZN Q (Nq Q q))ᶜ) : SC Q F q := by
  classical
  intro x hx
  have hx' : fold Q F x ∈ Nplus Q F q := hx
  have hsecx := hsec ▸ hx'
  have horth : Convex ℝ ({v : EJ Q F | ∀ j, 0 ≤ v j}) := by
    intro u hu v hv a b ha hb hab j
    exact add_nonneg (mul_nonneg ha (hu j)) (mul_nonneg hb (hv j))
  have hc : Convex ℝ (connectedComponentIn (Nplus Q F q) (fold Q F x)) := by
    rw [hsec]
    exact convex_section e he horth hsecx (hs Q _ hN _ hsecx.2)
  exact convex_unfold_component hx' hc (hd _ hx')

theorem exists_pos_pairing (Q : CoxFactor) :
    ∃ ρ : Q.B →₀ ℝ, ∀ r ∈ positiveRoots Q.cs, 0 < gf Q r ρ := by
  classical
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  unfold F8.IsFundamentalWeights at hω
  refine ⟨∑ i, ω i, ?_⟩
  intro r hr
  have hsimple (k : Q.B) : F8.CoxeterMatrix.geometricForm Q.M (F8.simpleRoot k) (∑ i, ω i) = 1 := by
    simp [map_sum, hω]
  change 0 < F8.CoxeterMatrix.geometricForm Q.M r _
  rw [F8.CH.form_eq_sum]
  simp only [hsimple, mul_one]
  have hn : r ≠ 0 := by
    have h := F8.Roots.form_self_of_mem_roots Q.cs hr.1
    rintro rfl
    simp at h
  exact Finset.sum_pos (fun i hi => lt_of_le_of_ne (hr.2 i)
    (Ne.symm (Finsupp.mem_support_iff.mp hi))) (Finsupp.support_nonempty_iff.mpr hn)

theorem Nq_inv (Q : CoxFactor) (q : Q.B →₀ ℝ) (hne : (Nq Q q).Nonempty) :
    IsInvSet Q (Nq Q q) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_pos_pairing Q
  let S := (aPos Q.cs).filter (fun r => r ∈ Nq Q q)
  have hS (r : Q.B →₀ ℝ) : r ∈ S ↔ r ∈ Nq Q q := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
    exact Finset.mem_filter.mpr ⟨(F16.mem_aPos Q.cs r).mpr (Or.inl h.1), h⟩
  obtain ⟨r₀, hr₀⟩ := hne
  let b (r : Q.B →₀ ℝ) := -(gf Q r q) / gf Q r ρ
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image S b ⟨r₀, (hS _).mpr hr₀⟩
  have hu' := (hS _).mp hu
  have hb : 0 < b u := div_pos (neg_pos.mpr hu'.2) (hρ _ hu'.1)
  let ε := b u / 2
  have hε : 0 < ε := half_pos hb
  let z := q + ε • ρ
  have hneg (r) (hr : r ∈ Nq Q q) : gf Q r z < 0 := by
    have hlt : ε < b r := (half_lt_self hb).trans_le (hmin _ ((hS _).mpr hr))
    have hmul := (lt_div_iff₀ (hρ _ hr.1)).mp hlt
    change gf Q r (q + ε • ρ) < 0
    rw [map_add, map_smul, smul_eq_mul]
    linarith
  have hpos (r) (hr : r ∈ positiveRoots Q.cs) (hh : r ∉ Nq Q q) : 0 < gf Q r z := by
    have hq : 0 ≤ gf Q r q := le_of_not_gt fun h => hh ⟨hr, h⟩
    exact (by simpa [z, map_add, map_smul] using add_pos_of_nonneg_of_pos hq (mul_pos hε (hρ _ hr)))
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber Q.cs z
  refine ⟨w, fun r => ⟨fun hr => ⟨hr.1, ?_⟩, fun ⟨hr, hnr⟩ => ?_⟩⟩
  · intro hn
    have hpair : 0 ≤ F8.CoxeterMatrix.geometricForm Q.M (grp Q w r) (grp Q w z) := by
      rw [F8.CH.form_eq_sum]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (hw i)
    have hinv := F8.Bridge.geometricForm_geometricRepresentation Q.cs w r z
    exact (not_lt_of_ge hpair) (hinv.trans_lt (hneg r hr))
  · by_contra hh
    have hroot : grp Q w r ∈ F8.roots Q.cs := by
      obtain ⟨a, i, hi⟩ := hr.1
      refine ⟨w * a, i, ?_⟩
      rw [F8.Bridge.geometricRepresentation_mul_apply]
      exact congrArg (grp Q w) hi
    have hnp := ((F8.root_nonneg_or_nonpos Q.cs _ hroot).1.resolve_left hnr)
    have hpair := F8.CH.form_nonpos_of_isNonpos hnp hw
    have hinv := F8.Bridge.geometricForm_geometricRepresentation Q.cs w r z
    exact (not_lt_of_ge hpair) ((hpos r hr hh).trans_eq hinv.symm)

section RootCone

abbrev Label (Q : CoxFactor) := {a : Q.B →₀ ℝ // a ∈ aPos Q.cs}
abbrev Weights (Q : CoxFactor) := Label Q → ℝ

noncomputable def value (Q : CoxFactor) (t : Weights Q) : Q.B →₀ ℝ :=
  ∑ a, t a • a.val

def CompatibleWeights (Q : CoxFactor) (t : Weights Q) : Prop :=
  (∀ a, 0 ≤ t a) ∧ ∀ a b, t a ≠ 0 → t b ≠ 0 → a ≠ b → Compat Q.chi a.val b.val

noncomputable def negLabel (Q : CoxFactor) (i : Q.B) : Label Q :=
  ⟨-simpleRoot i, (F16.mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)⟩

theorem label_coord_nonneg (Q : CoxFactor) {a : Label Q} (j : Q.B) (ha : a ≠ negLabel Q j) :
    0 ≤ a.val j := by
  rcases (F16.mem_aPos Q.cs _).1 a.prop with h | ⟨k, hk⟩
  · exact h.2 j
  · have hne : j ≠ k := by rintro rfl; exact ha (Subtype.ext hk)
    rw [hk]
    simp [simpleRoot, Ne.symm hne]

theorem negative_weight (Q : CoxFactor) {t : Weights Q} (ht : CompatibleWeights Q t) (i : Q.B) :
    t (negLabel Q i) = max (-(value Q t i)) 0 := by
  classical
  by_cases hz : t (negLabel Q i) = 0
  · have h : 0 ≤ value Q t i := by
      simp only [value, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun a _ => ?_
      by_cases ha : a = negLabel Q i
      · simp [ha, hz]
      · exact mul_nonneg (ht.1 a) (label_coord_nonneg Q i ha)
    rw [hz, max_eq_right (neg_nonpos.mpr h)]
  · have h : value Q t i = -(t (negLabel Q i)) := by
      simp only [value, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (negLabel Q i)]
      · simp [negLabel, simpleRoot]
      · intro b _ hb
        by_cases htb : t b = 0
        · simp [htb]
        · have hc := ht.2 _ b hz htb (Ne.symm hb)
          have h0 := (F49.C1Api.compat_neg_simple Q.cs Q.chi i b.val b.prop).mp hc
          simp [h0]
      · simp
    rw [h, neg_neg, max_eq_left (ht.1 _)]

noncomputable def tau (Q : CoxFactor) (b : Bool) : Equiv.Perm (Label Q) :=
  let f := fun a : Label Q => (⟨F49.tauC Q.chi b a.val,
    (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1 b a.val a.prop⟩ : Label Q)
  let h : Function.Involutive f := fun a =>
    Subtype.ext ((F49.BaseApi.tau_eq16 Q.cs Q.chi).2.2.2 b a.val a.prop)
  ⟨f, f, h, h⟩

@[simp] theorem tau_twice (Q : CoxFactor) (b : Bool) (a : Label Q) :
    tau Q b (tau Q b a) = a := (tau Q b).left_inv a

theorem tau_compat (Q : CoxFactor) (e : Bool) (a b : Label Q) (h : Compat Q.chi a.val b.val) :
    Compat Q.chi (tau Q e a).val (tau Q e b).val := by
  let χ : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have iffC := F49.C1Api.compat_iff_fzDC Q.cs Q.chi χ rfl
  have hab := (iffC _ a.prop _ b.prop).mp h
  apply (iffC _ (tau Q e a).prop _ (tau Q e b).prop).mpr
  refine ⟨?_, fun he => hab.2 (congrArg Subtype.val ((tau Q e).injective (Subtype.ext he)))⟩
  exact ((F26.hfz_fzDC Q.cs χ).2.2 e _ a.prop _ b.prop).trans hab.1

theorem tau_good (Q : CoxFactor) (e : Bool) {t : Weights Q} (ht : CompatibleWeights Q t) :
    CompatibleWeights Q (t ∘ tau Q e) := by
  refine ⟨fun a => ht.1 _, fun a b ha hb hab => ?_⟩
  simpa only [tau_twice] using tau_compat Q e (tau Q e a) (tau Q e b)
    (ht.2 _ _ ha hb ((tau Q e).injective.ne hab))

theorem tau_value (Q : CoxFactor) (e : Bool) (t : Weights Q) :
    value Q (t ∘ tau Q e) = ∑ a : Label Q, t a • (tau Q e a).val := by
  simpa only [value, Function.comp_apply, tau_twice] using
    (Equiv.sum_comp (tau Q e) (fun a : Label Q => t a • (tau Q e a).val))

theorem tau_value_eq (Q : CoxFactor) (e : Bool) {t u : Weights Q}
    (ht : CompatibleWeights Q t) (hu : CompatibleWeights Q u) (h : value Q t = value Q u) :
    value Q (t ∘ tau Q e) = value Q (u ∘ tau Q e) := by
  classical
  let L := grp Q (Q.chi.prod e)
  have delta (a : Label Q) : t a • ((tau Q e a).val - L a.val) =
      u a • ((tau Q e a).val - L a.val) := by
    by_cases ha : ∃ i, Q.chi.colour i ≠ e ∧ a.val = -simpleRoot i
    · obtain ⟨i, _, hi⟩ := ha
      have he : a = negLabel Q i := Subtype.ext hi
      rw [he, negative_weight Q ht, negative_weight Q hu, h]
    · have he : (tau Q e a).val = L a.val := ite_eq_right ha
      rw [he, sub_self, smul_zero, smul_zero]
  have hd := Finset.sum_congr (s₁ := (Finset.univ : Finset (Label Q))) rfl (fun a _ => delta a)
  simp only [smul_sub, Finset.sum_sub_distrib] at hd
  have hl := congrArg L h
  simp only [value, map_sum, map_smul] at hl
  rw [hl] at hd
  simpa only [tau_value] using (sub_left_inj.mp hd)

theorem weights_unique (Q : CoxFactor) {t u : Weights Q}
    (ht : CompatibleWeights Q t) (hu : CompatibleWeights Q u) (h : value Q t = value Q u) : t = u := by
  have step (k : ℕ) (a : Label Q) (i : Q.B) (hi : (Rphi Q.chi)^[k] a.val = -simpleRoot i)
      {v w : Weights Q} (hv : CompatibleWeights Q v) (hw : CompatibleWeights Q w)
      (he : value Q v = value Q w) : v a = w a := by
    induction k generalizing a v w with
    | zero =>
      have ha : a = negLabel Q i := Subtype.ext hi
      rw [ha, negative_weight Q hv, negative_weight Q hw, he]
    | succ k ih =>
      let d := tau Q true (tau Q false a)
      have hd : d.val = Rphi Q.chi a.val := ((F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1 a.val).symm
      rw [Function.iterate_succ_apply, ← hd] at hi
      have hv' := tau_good Q false hv
      have hw' := tau_good Q false hw
      have hnext := ih d hi (tau_good Q true hv') (tau_good Q true hw')
        (tau_value_eq Q true hv' hw' (tau_value_eq Q false hv hw he))
      simpa only [Function.comp_apply, d, tau_twice] using hnext
  funext a
  obtain ⟨k, i, hi⟩ := F49.C1Api.iterate_neg Q.cs Q.chi _ a.prop
  exact step k a i hi ht hu h

end RootCone

section SectionMap

theorem inJ_iff (Q : CoxFactor) (F : F16.Refl) (j : Q.B) :
    InJ Q F j ↔ Q.chi.colour j = jcol F := by cases F <;> rfl

theorem kcol_iff (Q : CoxFactor) (F : F16.Refl) (j : Q.B) :
    Q.chi.colour j = !(jcol F) ↔ ¬ InJ Q F j := by
  rw [inJ_iff]
  cases Q.chi.colour j <;> cases jcol F <;> decide

noncomputable abbrev Kmap (Q : CoxFactor) (F : F16.Refl) := grp Q (cK Q F)

theorem kmap_coord (Q : CoxFactor) (F : F16.Refl) (v : Q.B →₀ ℝ)
    (j : {j : Q.B // InJ Q F j}) : Kmap Q F v j.val = v j.val :=
  F20.TauApi.TauInt.prod_apply_of_colour_ne Q.cs (F20.Glue.ofF16 Q.chi) _ v
    (fun h => (kcol_iff Q F _).mp h j.prop)

theorem kmap_simple (Q : CoxFactor) (F : F16.Refl) (i : Q.B) (hi : ¬ InJ Q F i) :
    Kmap Q F (simpleRoot i) = -simpleRoot i :=
  F20.TauApi.TauInt.prod_simpleRoot_self Q.cs (F20.Glue.ofF16 Q.chi) ((kcol_iff Q F i).mpr hi)

theorem kmap_twice (Q : CoxFactor) (F : F16.Refl) (v : Q.B →₀ ℝ) :
    Kmap Q F (Kmap Q F v) = v := F53.WtApi.prod_apply_apply Q.cs Q.chi _ v

noncomputable def avg (Q : CoxFactor) (F : F16.Refl) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (2 : ℝ)⁻¹ • (LinearMap.id + Kmap Q F)

noncomputable def jlin (Q : CoxFactor) (F : F16.Refl) : (Q.B →₀ ℝ) →ₗ[ℝ] EJ Q F where
  toFun := jpos Q F
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

noncomputable def insertJ (Q : CoxFactor) (F : F16.Refl) : EJ Q F →ₗ[ℝ] (Q.B →₀ ℝ) := by
  classical
  refine (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap.comp
    ({ toFun := fun p i => if hi : InJ Q F i then p ⟨i, hi⟩ else 0,
       map_add' := ?_, map_smul' := ?_ } : EJ Q F →ₗ[ℝ] (Q.B → ℝ))
  · intro a b
    ext i
    by_cases hi : InJ Q F i <;> simp [hi]
  · intro c a
    ext i
    by_cases hi : InJ Q F i <;> simp [hi]

theorem insertJ_apply (Q : CoxFactor) (F : F16.Refl) (p : EJ Q F) (i : Q.B) :
    insertJ Q F p i = (open Classical in if h : InJ Q F i then p ⟨i, h⟩ else 0) := by
  classical
  simp [insertJ]

noncomputable def liftJ (Q : CoxFactor) (F : F16.Refl) := (avg Q F).comp (insertJ Q F)

theorem lift_fixed (Q : CoxFactor) (F : F16.Refl) (p : EJ Q F) :
    Kmap Q F (liftJ Q F p) = liftJ Q F p := by
  simp [liftJ, avg, map_smul, map_add, kmap_twice, add_comm]

theorem lift_coord (Q : CoxFactor) (F : F16.Refl) (p : EJ Q F) :
    jpos Q F (liftJ Q F p) = p := by
  funext j
  change (2 : ℝ)⁻¹ * (insertJ Q F p j.val + Kmap Q F (insertJ Q F p) j.val) = p j
  rw [kmap_coord, insertJ_apply, dite_eq_left j.prop]
  ring

theorem lift_jpos (Q : CoxFactor) (F : F16.Refl) (v : Q.B →₀ ℝ) :
    liftJ Q F (jpos Q F v) = avg Q F v := by
  classical
  have hs (i : Q.B) :
      liftJ Q F (jlin Q F (simpleRoot i)) = avg Q F (simpleRoot i) := by
    by_cases h : InJ Q F i
    · have he : insertJ Q F (jlin Q F (simpleRoot i)) = simpleRoot i := by
        ext j
        rw [insertJ_apply]
        by_cases hj : InJ Q F j
        · rw [dite_eq_left hj]; rfl
        · rw [dite_eq_right hj]
          have hne : i ≠ j := fun he => hj (he ▸ h)
          simp [simpleRoot, hne]
      exact congrArg (avg Q F) he
    · have he : jlin Q F (simpleRoot i) = 0 := by
        funext j
        have hne : i ≠ j.val := fun he => h (he ▸ j.prop)
        change simpleRoot i j.val = 0
        simp [simpleRoot, hne]
      simp [he, avg, kmap_simple Q F i h]
  have hsum : ∑ i, v i • (simpleRoot i : Q.B →₀ ℝ) = v := by
    ext j
    simp [simpleRoot]
  change liftJ Q F (jlin Q F v) = avg Q F v
  conv_lhs => rw [← hsum]
  conv_rhs => rw [← hsum]
  simp only [map_sum, map_smul, hs]

noncomputable def lamMap (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (grp Q (cw Q)).comp (LinearEquiv.ofBijective _ (F16.one_sub_cox_bijective Q.cs Q.chi).1).symm.toLinearMap

theorem lamMap_apply (Q : CoxFactor) (a : Q.B →₀ ℝ) : lamMap Q a = HXRF.lam Q a := by
  apply congrArg (grp Q (cw Q))
  symm
  apply (F49.BaseApi.xv_eq_iff16 Q.cs Q.chi _ _).mpr
  exact (LinearEquiv.ofBijective _ (F16.one_sub_cox_bijective Q.cs Q.chi).1).apply_symm_apply a

theorem lamMap_injective (Q : CoxFactor) : Function.Injective (lamMap Q) := by
  intro a b h
  apply (LinearEquiv.ofBijective _ (F16.one_sub_cox_bijective Q.cs Q.chi).1).symm.injective
  simpa [lamMap, cw, grp, F53.WtApi.prod_apply_apply] using congrArg (grp Q (cw Q)) h

noncomputable def sectionLin (Q : CoxFactor) (F : F16.Refl) : EJ Q F →ₗ[ℝ] (Q.B → ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap.comp ((lamMap Q).comp (liftJ Q F))

theorem sectionLin_continuous (Q : CoxFactor) (F : F16.Refl) : Continuous (sectionLin Q F) :=
  LinearMap.continuous_of_finiteDimensional _

end SectionMap

section Carriers

open Classical in
noncomputable def faceWeight (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (s : (Q.B →₀ ℝ) → ℝ) :
    Weights Q := fun a => if a.val ∈ T then s a.val else 0

theorem faceWeight_good (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    {s : (Q.B →₀ ℝ) → ℝ} (hs : ∀ a, 0 ≤ s a) : CompatibleWeights Q (faceWeight Q T s) := by
  classical
  constructor
  · intro a
    by_cases ha : a.val ∈ T <;> simp [faceWeight, ha, hs]
  · intro a b ha hb hab
    have am : a.val ∈ T := by by_contra hn; exact ha (by simp [faceWeight, hn])
    have bm : b.val ∈ T := by by_contra hn; exact hb (by simp [faceWeight, hn])
    exact ((F16.CpfApi.mem_gammaC_iff _ _).mp hT).2 _ am _ bm (fun h => hab (Subtype.ext h))

theorem value_faceWeight (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ⊆ aPos Q.cs)
    (s : (Q.B →₀ ℝ) → ℝ) : value Q (faceWeight Q T s) = ∑ a ∈ T, s a • a := by
  classical
  let L := Finset.univ.filter (fun a : Label Q => a.val ∈ T)
  calc
    _ = ∑ a ∈ L, s a.val • a.val := by
      rw [value, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val ∈ T <;> simp [faceWeight, ha]
    _ = _ := by
      apply Finset.sum_bij (fun (a : Label Q) _ => a.val)
      · exact fun a ha => (Finset.mem_filter.mp ha).2
      · exact fun _ _ _ _ => Subtype.ext
      · intro b hb
        exact ⟨⟨b, hT hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
      · intros; rfl

theorem atom_union (Q : CoxFactor) (F : F16.Refl) {T : Finset (Q.B →₀ ℝ)}
    (hinv : T.image (Kmap Q F) = T) :
    (T.image (atomOf Q F)).biUnion (fun A => A.val) = T := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨A, hA, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hA
    change a ∈ ({b, Kmap Q F b} : Finset _) at ha
    rcases Finset.mem_insert.mp ha with he | he
    · exact he ▸ hb
    · rw [Finset.mem_singleton.mp he, ← hinv]
      exact Finset.mem_image_of_mem _ hb
  · intro ha
    refine Finset.mem_biUnion.mpr ⟨atomOf Q F a, Finset.mem_image_of_mem _ ha, ?_⟩
    exact Finset.mem_insert_self ..

theorem old_iff (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (p : EJ Q F) :
    p ∈ realOf Q F (Oq Q F q) ↔ ∃ r ∈ Nq Q q, ∃ T, IsOmFace Q F T ∧
      (∀ a ∈ T, gf Q r (HXRF.lam Q a) = 0) ∧ ∃ s : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ s a) ∧
        p = ∑ a ∈ T, s a • jpos Q F a := by
  classical
  constructor
  · rintro ⟨σ, hσ, s, hs, hp⟩
    obtain ⟨hm, r, hr, hσr⟩ := Finset.mem_filter.mp hσ
    obtain ⟨T, hT, hIm⟩ := Finset.mem_image.mp hm
    have ho := (Finset.mem_filter.mp hT).2
    subst σ
    have hwall := (Finset.mem_filter.mp hσr).2
    refine ⟨r, hr, T, ho, ?_, s, hs, ?_⟩
    · intro a ha
      exact (F8.Bridge.geometricForm_comm (M := Q.M) _ _).trans
        (hwall _ (Finset.mem_image_of_mem _ ha) a (Finset.mem_insert_self ..))
    · rwa [atom_union Q F ho.2.2] at hp
  · rintro ⟨r, hr, T, ho, hwall, s, hs, hp⟩
    let σ := T.image (atomOf Q F)
    have hσ : σ ∈ Omega Q F := Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨ho.1, ho⟩, rfl⟩
    have hun : σ.biUnion (fun A => A.val) = T := atom_union Q F ho.2.2
    refine ⟨σ, Finset.mem_filter.mpr ⟨hσ, r, hr, Finset.mem_filter.mpr ⟨hσ, ?_⟩⟩, s, hs, ?_⟩
    · intro A hA a ha
      have ham : a ∈ T := hun ▸ (Finset.mem_biUnion.mpr ⟨A, hA, ha⟩)
      exact (F8.Bridge.geometricForm_comm (M := Q.M) _ _).trans (hwall _ ham)
    · rwa [hun]

theorem shard_iff (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (p : EJ Q F) :
    sectionLin Q F p ∈ ZN Q (Nq Q q) ↔ ∃ r ∈ Nq Q q, ∃ T ∈ gammaC Q.chi,
      (∀ a ∈ T, gf Q r (HXRF.lam Q a) = 0) ∧ ∃ s : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ s a) ∧
        liftJ Q F p = ∑ a ∈ T, s a • a := by
  classical
  have hinj : Function.Injective (HXRF.lam Q) := by
    intro a b h
    apply lamMap_injective Q
    simpa only [lamMap_apply] using h
  constructor
  · rintro ⟨r, hr, T, hT, hw, t, ht, he⟩
    refine ⟨r, hr, T, hT, hw, t ∘ HXRF.lam Q, fun a => ht _, (lamMap_injective Q) ?_⟩
    have h : lamMap Q (liftJ Q F p) = ∑ v ∈ T.image (HXRF.lam Q), t v • v := DFunLike.coe_injective he
    rw [h, Finset.sum_image (fun a _ b _ hab => hinj hab), map_sum]
    simp only [map_smul, Function.comp_apply, lamMap_apply]
  · rintro ⟨r, hr, T, hT, hw, s, hs, he⟩
    let t := s ∘ Function.invFun (HXRF.lam Q)
    refine ⟨r, hr, T, hT, hw, t, fun v => hs _, ?_⟩
    change (⇑(lamMap Q (liftJ Q F p)) : Q.B → ℝ) = _
    rw [he, map_sum, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have left (a : Q.B →₀ ℝ) : Function.invFun (HXRF.lam Q) (HXRF.lam Q a) = a :=
      Function.leftInverse_invFun hinj a
    simp only [map_smul, lamMap_apply, t, Function.comp_apply, left]

end Carriers

theorem fixed_face (Q : CoxFactor) (F : F16.Refl) {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) {s : (Q.B →₀ ℝ) → ℝ} (hs : ∀ r, 0 ≤ s r)
    (hpos : ∀ r ∈ T, s r ≠ 0) (p : EJ Q F) (hp : ∀ j, 0 ≤ p j)
    (hrep : liftJ Q F p = ∑ a ∈ T, s a • a) : IsOmFace Q F T := by
  classical
  let w := faceWeight Q T s
  have hw : CompatibleWeights Q w := faceWeight_good Q hT hs
  have hsub := ((F16.CpfApi.mem_gammaC_iff _ _).mp hT).1
  have hv : value Q w = liftJ Q F p := (value_faceWeight Q hsub s).trans hrep.symm
  have hm (a : Label Q) : a.val ∈ T ↔ w a ≠ 0 := by
    by_cases ha : a.val ∈ T <;> simp [w, faceWeight, ha, hpos]
  let b := !(jcol F)
  have hnegJ (i : Q.B) (hi : InJ Q F i) : w (negLabel Q i) = 0 := by
    have h := congrFun (lift_coord Q F p) ⟨i, hi⟩
    change liftJ Q F p i = p ⟨i, hi⟩ at h
    rw [negative_weight Q hw, hv, h, max_eq_right (neg_nonpos.mpr (hp _))]
  have heq (a : Label Q) (ha : w a ≠ 0) : (tau Q b a).val = Kmap Q F a.val := by
    have hn : ¬ ∃ i, Q.chi.colour i ≠ b ∧ a.val = -simpleRoot i := by
      rintro ⟨i, hi, hai⟩
      have hj : InJ Q F i := by by_contra hj; exact hi ((kcol_iff Q F i).mpr hj)
      exact ha ((congrArg w (Subtype.ext hai : a = negLabel Q i)).trans (hnegJ i hj))
    exact ite_eq_right hn
  have hval : value Q (w ∘ tau Q b) = value Q w := by
    calc
      _ = ∑ a : Label Q, w a • (tau Q b a).val := tau_value Q b w
      _ = ∑ a : Label Q, w a • Kmap Q F a.val := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : w a = 0
        · simp [ha]
        · rw [heq a ha]
      _ = Kmap Q F (value Q w) := by simp [value]
      _ = value Q w := by rw [hv, lift_fixed]
  have hweights := weights_unique Q (tau_good Q b hw) hw hval
  have hK (a) (ha : a ∈ T) : Kmap Q F a ∈ T := by
    let l : Label Q := ⟨a, hsub ha⟩
    have hl := (hm l).mp ha
    rw [← heq l hl]
    apply (hm _).mpr
    exact (congrFun hweights l : w (tau Q b l) = w l).trans_ne hl
  have hneg (i : Q.B) : (-simpleRoot i : Q.B →₀ ℝ) ∉ T := by
    intro ha
    by_cases hi : InJ Q F i
    · exact (hm (negLabel Q i)).mp ha (hnegJ i hi)
    · have hb := hK _ ha
      rw [map_neg, kmap_simple Q F i hi, neg_neg] at hb
      have hne : (-simpleRoot i : Q.B →₀ ℝ) ≠ simpleRoot i := by
        intro he
        have := DFunLike.congr_fun he i
        norm_num [simpleRoot] at this
      have hc := ((F16.CpfApi.mem_gammaC_iff _ _).mp hT).2 _ ha _ hb hne
      have hz := (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ (hsub hb)).mp hc
      simp [simpleRoot] at hz
  refine ⟨hT, ?_, Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    constructor
    · rcases (F16.mem_aPos Q.cs a).mp (hsub ha) with h | ⟨i, rfl⟩
      · exact h
      · exact (hneg i ha).elim
    · rintro k hk rfl
      exact hneg k (kmap_simple Q F k hk ▸ hK _ ha)
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact hK _ ha
  · intro v hv
    exact Finset.mem_image.mpr ⟨Kmap Q F v, hK _ hv, kmap_twice Q F v⟩

theorem section_old (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (p : EJ Q F) (hp : ∀ j, 0 ≤ p j) :
    sectionLin Q F p ∈ ZN Q (Nq Q q) ↔ p ∈ realOf Q F (Oq Q F q) := by
  classical
  rw [old_iff, shard_iff]
  constructor
  · rintro ⟨r, hr, T, hT, hw, s, hs, hrep⟩
    let S := T.filter (fun a => s a ≠ 0)
    have hST : S ⊆ T := Finset.filter_subset ..
    have he : ∑ a ∈ S, s a • a = ∑ a ∈ T, s a • a := by
      apply Finset.sum_subset hST
      intro a ha hn
      have hz : s a = 0 := by by_contra hh; exact hn (Finset.mem_filter.mpr ⟨ha, hh⟩)
      simp [hz]
    rw [← he] at hrep
    refine ⟨r, hr, S, fixed_face Q F ((F16.gammaC_isComplex Q.cs Q.chi).2 T hT S hST)
        hs (fun a ha => (Finset.mem_filter.mp ha).2) p hp hrep,
      fun a ha => hw a (hST ha), s, hs, ?_⟩
    calc
      p = jlin Q F (liftJ Q F p) := (lift_coord Q F p).symm
      _ = _ := by rw [hrep, map_sum]; simp only [map_smul]; rfl
  · rintro ⟨r, hr, T, hT, hw, t, ht, hrep⟩
    let s (a : Q.B →₀ ℝ) := (t a + t (Kmap Q F a)) / 2
    refine ⟨r, hr, T, hT.1, hw, s, fun a => div_nonneg (add_nonneg (ht _) (ht _)) (by norm_num), ?_⟩
    have hperm : ∑ a ∈ T, t (Kmap Q F a) • a = ∑ a ∈ T, t a • Kmap Q F a := by
      calc
        _ = ∑ a ∈ T.image (Kmap Q F), t (Kmap Q F a) • a := by rw [hT.2.2]
        _ = _ := by
          rw [Finset.sum_image]
          · simp only [kmap_twice]
          · intro a _ b _ he
            simpa only [kmap_twice] using congrArg (Kmap Q F) he
    have key (a : Q.B →₀ ℝ) :
        t a • avg Q F a = (2 : ℝ)⁻¹ • (t a • a + t a • Kmap Q F a) := by
      change t a • ((2 : ℝ)⁻¹ • (a + Kmap Q F a)) = _
      rw [smul_comm (t a), smul_add]
    rw [hrep, map_sum]
    simp only [map_smul, lift_jpos, key, ← Finset.smul_sum, Finset.sum_add_distrib, ← hperm]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← add_smul, smul_smul]
    congr 1
    dsimp [s]
    ring

theorem zero_in_shards (Q : CoxFactor) {N : Set (Q.B →₀ ℝ)} (hn : N.Nonempty) :
    0 ∈ ZN Q N := by
  classical
  obtain ⟨r, hr⟩ := hn
  exact ⟨r, hr, ∅, (F16.gammaC_isComplex Q.cs Q.chi).1, by simp, fun _ => 0, by simp, by simp⟩

theorem nplus_section (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (hn : (Nq Q q).Nonempty) :
    Nplus Q F q = {v | ∀ j, 0 ≤ v j} ∩ sectionLin Q F ⁻¹' (ZN Q (Nq Q q))ᶜ := by
  ext p
  constructor
  · intro h
    exact ⟨h.1, fun hz => h.2.2 ((section_old Q F q p h.1).mp hz)⟩
  · rintro ⟨hp, hz⟩
    refine ⟨hp, ?_, fun ho => hz ((section_old Q F q p hp).mpr ho)⟩
    rintro rfl
    exact hz (by simpa using zero_in_shards Q hn)

end U06rAux

theorem unitProof_ThmR : ThmR_rel := by
  intro hs hd Q F q hq
  exact U06rAux.sc_of_section Q F q hs (hd Q F q hq) (U06rAux.Nq_inv Q q hq.2.2)
    (U06rAux.sectionLin Q F) (U06rAux.sectionLin_continuous Q F) (U06rAux.nplus_section Q F q hq.2.2)

end HXU06

namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06cAux

theorem colour_prod_square (Q : CoxFactor) (b : Bool) : Q.chi.prod b * Q.chi.prod b = 1 := by
  classical
  let S := Finset.univ.filter (fun i => Q.chi.colour i = b)
  have hc : (↑S : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) := by
    intro i hi j hj _
    exact Q.chi.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  apply (Finset.noncommProd_mul_distrib (s := S) Q.cs.simple Q.cs.simple hc hc hc).symm.trans
  apply Finset.noncommProd_induction S (Q.cs.simple * Q.cs.simple) _ (fun u => u = 1)
  · intro a b ha hb
    simp [ha, hb]
  · rfl
  · intro i _
    change Q.cs.simple i * Q.cs.simple i = 1
    simp

/-- Removing coordinate hyperplanes cuts each convex component into convex sign regions. -/
theorem convex_components_cut {ι : Type*} (U : Set (ι → ℝ)) (J : Set ι)
    (hU : ∀ x ∈ U, Convex ℝ (connectedComponentIn U x)) :
    ∀ x ∈ U ∩ {y | ∀ j ∈ J, y j ≠ 0},
      Convex ℝ (connectedComponentIn (U ∩ {y | ∀ j ∈ J, y j ≠ 0}) x) := by
  let W := U ∩ {y | ∀ j ∈ J, y j ≠ 0}
  intro x hx
  let P : Set (ι → ℝ) := {y | ∀ j ∈ J, 0 < x j * y j}
  have hP : Convex ℝ P := by
    intro u hu v hv a b ha hb hab j hj
    change 0 < x j * (a * u j + b * v j)
    rw [mul_add, mul_left_comm (x j) a, mul_left_comm (x j) b]
    have hu' := hu j hj
    have hv' := hv j hj
    rcases eq_or_lt_of_le ha with he | hp
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu'.le) (mul_pos hb' hv')
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hu') (mul_nonneg hb hv'.le)
  have hc := (hU x hx.1).inter hP
  suffices h : connectedComponentIn W x = connectedComponentIn U x ∩ P by
    change Convex ℝ (connectedComponentIn W x)
    rwa [h]
  apply Set.Subset.antisymm
  · intro y hy
    refine ⟨connectedComponentIn_mono x Set.inter_subset_left hy, ?_⟩
    intro j hj
    have noCross {u v : ι → ℝ} (hu : u ∈ connectedComponentIn W x)
        (hv : v ∈ connectedComponentIn W x) (hu' : u j ≤ 0) (hv' : 0 ≤ v j) : False := by
      obtain ⟨z, hz, hzero⟩ := isPreconnected_connectedComponentIn.intermediate_value hu hv
        (continuous_apply j).continuousOn (show (0 : ℝ) ∈ Set.Icc (u j) (v j) from ⟨hu', hv'⟩)
      exact (connectedComponentIn_subset W x hz).2 j hj hzero
    have hx' : x ∈ connectedComponentIn W x := mem_connectedComponentIn hx
    rcases lt_or_gt_of_ne (hx.2 j hj) with hn | hp
    · exact mul_pos_of_neg_of_neg hn (lt_of_not_ge (noCross hx' hy hn.le))
    · exact mul_pos hp (lt_of_not_ge (fun hy' => noCross hy hx' hy' hp.le))
  · apply hc.isPreconnected.subset_connectedComponentIn
    · exact ⟨mem_connectedComponentIn hx.1, fun j hj => mul_self_pos.mpr (hx.2 j hj)⟩
    · intro y hy
      refine ⟨connectedComponentIn_subset U x hy.1, ?_⟩
      intro j hj hzero
      have hh := hy.2 j hj
      simp [hzero] at hh

/-- In at least two dimensions a folded obstacle with convex complementary
components must contain a nonzero point. -/
theorem obstacle_has_nonzero {ι : Type*} [Fintype ι] (hm : 1 < Fintype.card ι)
    (A : Set (ι → ℝ))
    (hconv : ∀ x ∈ {x : ι → ℝ | x ≠ 0 ∧ (fun j => |x j|) ∉ A},
      Convex ℝ (connectedComponentIn {x : ι → ℝ | x ≠ 0 ∧ (fun j => |x j|) ∉ A} x)) :
    ∃ x ∈ A, x ≠ 0 := by
  by_contra! hA
  have heq : {x : ι → ℝ | x ≠ 0 ∧ (fun j => |x j|) ∉ A} = ({0} : Set (ι → ℝ))ᶜ := by
    ext x
    change (x ≠ 0 ∧ _) ↔ x ≠ 0
    refine ⟨And.left, fun hx => ⟨hx, fun hmem => hx ?_⟩⟩
    funext j
    have hfold := congrFun (hA _ hmem) j
    exact abs_eq_zero.mp hfold
  rw [heq] at hconv
  have hr : 1 < Module.rank ℝ (ι → ℝ) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Module.finrank_pi] using hm)
  have hc := isPathConnected_compl_singleton_of_one_lt_rank hr (0 : ι → ℝ)
  obtain ⟨x, hx⟩ := hc.nonempty
  have h := hconv x hx
  rw [hc.isConnected.isPreconnected.connectedComponentIn hx] at h
  have hx' : x ≠ 0 := hx
  have hneg : -x ∈ ({0} : Set (ι → ℝ))ᶜ := neg_ne_zero.mpr hx'
  have hmid := h.midpoint_mem hneg hx
  rw [midpoint_neg_self] at hmid
  exact hmid rfl

variable (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ)

theorem involutive_rep {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E]
    (ρ : Representation ℝ G E) (u : G) (h : u * u = 1) : Function.Involutive (ρ u) := by
  intro a
  calc
    ρ u (ρ u a) = ρ (u*u) a := congrArg (fun L : Module.End ℝ E => L a) (map_mul ρ u u).symm
    _ = a := by rw [h, map_one]; rfl

theorem omega_complex : IsComplex (Omega Q F) := by
  classical
  let g := grp Q (cK Q F)
  let atom := atomOf Q F
  have hg : Function.Involutive g := involutive_rep (F16.CoxeterSystem.geometricRepresentation Q.cs)
    (cK Q F) (colour_prod_square Q _)
  have hflip (a : Q.B →₀ ℝ) : atom (g a) = atom a := by
    apply congrArg AtomOf.mk
    change ({g a, g (g a)} : Finset _) = {a, g a}
    ext x
    simp only [hg a, Finset.mem_insert, Finset.mem_singleton]
    exact or_comm
  have hΔ := F16.gammaC_isComplex Q.cs Q.chi
  constructor
  · exact Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨hΔ.1, hΔ.1, by simp⟩, by simp⟩
  · intro σ hσ τ hτ
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hS, _, hP, hinv⟩ := Finset.mem_filter.mp hS
    have hstable {a} (ha : a ∈ S) : g a ∈ S := hinv ▸ Finset.mem_image_of_mem g ha
    let B := S.filter (fun a => atom a ∈ τ)
    have hsub : B ⊆ S := Finset.filter_subset _ _
    have hB {a} (ha : a ∈ B) : g a ∈ B :=
      Finset.mem_filter.mpr ⟨hstable (hsub ha), hflip a ▸ (Finset.mem_filter.mp ha).2⟩
    apply Finset.mem_image.mpr
    refine ⟨B, Finset.mem_filter.mpr ⟨hΔ.2 S hS B hsub, hΔ.2 S hS B hsub, fun a ha => hP a (hsub ha), ?_⟩, ?_⟩
    · ext a
      constructor
      · rintro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact hB hb
      · exact fun ha => Finset.mem_image.mpr ⟨g a, hB ha, hg a⟩
    · change B.image atom = τ
      ext A
      constructor
      · intro h
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp ha).2
      · intro h
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hτ h)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩, rfl⟩

theorem piece_complex (r : Q.B →₀ ℝ) : IsComplex (OmPiece Q F r) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨(omega_complex Q F).1, by simp⟩, ?_⟩
  intro s hs t ht
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(omega_complex Q F).2 s hs t ht, fun a ha => hp a (ht ha)⟩

theorem old_complex (hd : OrthDatum Q F q) : IsComplex (Oq Q F q) := by
  classical
  obtain ⟨r, hr⟩ := hd.2.2
  refine ⟨Finset.mem_filter.mpr ⟨(omega_complex Q F).1, r, hr, (piece_complex Q F r).1⟩, ?_⟩
  intro s hs t ht
  obtain ⟨hs, r, hr, hp⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(omega_complex Q F).2 s hs t ht,
    r, hr, (piece_complex Q F r).2 s hp t ht⟩

theorem old_subset_AT (T : Finset Q.B) : Oq Q F q ⊆ AT Q F q T := by
  classical
  intro s hs
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, Or.inl hs⟩

theorem AT_complex (hd : OrthDatum Q F q) (T : Finset Q.B) : IsComplex (AT Q F q T) := by
  classical
  refine ⟨old_subset_AT Q F q T (old_complex Q F q hd).1, ?_⟩
  intro s hs t ht
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨(omega_complex Q F).2 s hs t ht, ?_⟩
  rcases hp with ho | ⟨j, hj, hp⟩
  · exact Or.inl ((old_complex Q F q hd).2 s ho t ht)
  · exact Or.inr ⟨j, hj, (piece_complex Q F _).2 s hp t ht⟩

theorem old_has_nonzero (hd : OrthDatum Q F q) (hsc : SC Q F q) :
    ∃ x ∈ realOf Q F (Oq Q F q), x ≠ 0 := by
  classical
  have hcard : 1 < Fintype.card {j : Q.B // InJ Q F j} := by
    rw [Fintype.card_subtype]
    exact hd.1
  have hfold (x : EJ Q F) : fold Q F x = 0 ↔ x = 0 := by
    constructor
    · intro h
      funext j
      exact abs_eq_zero.mp (congrFun h j)
    · rintro rfl
      ext j
      simp [fold]
  have heq : fold Q F ⁻¹' Nplus Q F q =
      {x : EJ Q F | x ≠ 0 ∧ (fun j => |x j|) ∉ realOf Q F (Oq Q F q)} := by
    ext x
    change ((∀ j, 0 ≤ |x j|) ∧ fold Q F x ≠ 0 ∧ fold Q F x ∉ _) ↔ x ≠ 0 ∧ fold Q F x ∉ _
    simp [hfold]
  unfold SC at hsc
  rw [heq] at hsc
  exact obstacle_has_nonzero hcard _ hsc

theorem AT_has_vertex (hd : OrthDatum Q F q) (hsc : SC Q F q) (T : Finset Q.B) :
    ∃ A, ({A} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ AT Q F q T := by
  classical
  obtain ⟨x, hx, hne⟩ := old_has_nonzero Q F q hd hsc
  obtain ⟨s, hs, t, _, hxt⟩ := hx
  have hsn : s.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hne (by simpa [he] using hxt)
  obtain ⟨a, ha⟩ := hsn
  exact ⟨a, old_subset_AT Q F q T ((old_complex Q F q hd).2 _ hs _ (Finset.singleton_subset_iff.mpr ha))⟩

open F1 F6

section LemmaT

variable {V : Type} [LinearOrder V] {A B : Finset (Finset V)}

omit [LinearOrder V] in
theorem noFacesAbove {K : Finset (Finset V)} {n : ℤ} (hn : dim K < n) :
    IsEmpty ↥(faces K n) := by
  constructor
  rintro ⟨s, hs⟩
  obtain ⟨hsK, hcard⟩ := Finset.mem_filter.mp hs
  have hbound : s.card ≤ K.sup Finset.card := Finset.le_sup hsK
  unfold dim at hn
  omega

theorem dim_sdiff_le : dim (B \ A) ≤ dim B := by
  have h : (B \ A).sup Finset.card ≤ B.sup Finset.card :=
    Finset.sup_le (fun t ht => Finset.le_sup (Finset.mem_sdiff.mp ht).1)
  unfold dim
  omega

theorem range_eq_bot_of_subsingleton {M N : Type*}
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    [Subsingleton M] (f : M →ₗ[ℤ] N) : LinearMap.range f = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  ext x
  rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

theorem homology_free_of_dim_le {K : Finset (Finset V)} {n : ℤ}
    (hn : dim K ≤ n) : Module.Free ℤ (homology K n) := by
  have := noFacesAbove (K := K) (n := n+1) (by omega)
  let Z := LinearMap.ker (bd K n (n - 1))
  let D := (LinearMap.range (bd K (n+1) n)).comap Z.subtype
  have hD : D = ⊥ := by
    dsimp only [D]
    rw [range_eq_bot_of_subsingleton, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have : Module.Free ℤ ↥Z :=
    Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ ↥(faces K n)) Z).2
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot D hD).symm

theorem exact_at_base_of_succ (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (k n : ℤ) (h : k = n+1) : (connHom B A k n).range = (inclHom A B n).ker := by
  subst k
  exact exact_at_base A B hA hB hAB n

/-- The top two conclusions of Lemma T for a subcomplex of an acyclic complex. -/
theorem lemmaT (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (d : ℤ) (hd : dim B ≤ d) (hacyc : ∀ i : ℤ, Subsingleton (homology B i)) :
    (∀ i : ℤ, d ≤ i → Subsingleton (homology A i)) ∧ Module.Free ℤ (homology A (d-1)) := by
  have hrel : dim (B \ A) ≤ d := dim_sdiff_le.trans hd
  constructor
  · intro i hi
    have := hacyc i
    have := noFacesAbove (K := B \ A) (n := i+1) (by omega)
    have : Subsingleton (F6.relHomology B A (i+1)) := by
      change Subsingleton (homology (B \ A) (i+1))
      infer_instance
    have hinj : Function.Injective (inclHom A B i) := by
      apply LinearMap.ker_eq_bot.mp
      exact (exact_at_base A B hA hB hAB i).symm.trans
        (range_eq_bot_of_subsingleton (connHom B A (i+1) i))
    exact ⟨fun x y => hinj (Subsingleton.elim _ _)⟩
  · have := hacyc d
    have := hacyc (d-1)
    have : Module.Free ℤ (F6.relHomology B A d) := homology_free_of_dim_le hrel
    let f := connHom B A d (d-1)
    have hinj : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      exact (exact_at_rel A B hA hB hAB d).symm.trans
        (range_eq_bot_of_subsingleton (relProjHom B A d))
    have hsurj : Function.Surjective f := by
      apply LinearMap.range_eq_top.mp
      exact (exact_at_base_of_succ hA hB hAB d (d-1) (by omega)).trans
        (LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _))
    exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)

end LemmaT

theorem real_AT_mem_iff (T : Finset Q.B) (p : EJ Q F) :
    p ∈ realOf Q F (AT Q F q T) ↔
      p ∈ realOf Q F (Oq Q F q) ∨ ∃ j ∈ T, p ∈ realOf Q F (OmPiece Q F (simpleRoot j)) := by
  classical
  constructor
  · rintro ⟨s, hs, ht⟩
    rcases (Finset.mem_filter.mp hs).2 with ho | ⟨j, hj, hp⟩
    · exact Or.inl ⟨s, ho, ht⟩
    · exact Or.inr ⟨j, hj, s, hp, ht⟩
  · rintro (⟨s, hs, ht⟩ | ⟨j, hj, s, hs, ht⟩)
    · exact ⟨s, old_subset_AT Q F q T hs, ht⟩
    · exact ⟨s, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, Or.inr ⟨j, hj, hs⟩⟩, ht⟩

/-- Identifying the simple-root pieces with the coordinate walls is sufficient to apply
the convex coordinate-cut lemma to the actual old part. -/
theorem convex_AT_complement (hsc : SC Q F q) (T : Finset Q.B)
    (hT : ∀ j ∈ T, InJ Q F j)
    (hwall : ∀ (x : EJ Q F) (j : Q.B) (hj : j ∈ T),
      fold Q F x ∈ realOf Q F (OmPiece Q F (simpleRoot j)) ↔ x ⟨j, hT j hj⟩ = 0) :
    ∀ x ∈ {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F (AT Q F q T)},
      Convex ℝ (connectedComponentIn
        {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F (AT Q F q T)} x) := by
  let U := fold Q F ⁻¹' Nplus Q F q
  let J : Set {j : Q.B // InJ Q F j} := {j | j.val ∈ T}
  have heq : {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F (AT Q F q T)} =
      U ∩ {x | ∀ j ∈ J, x j ≠ 0} := by
    ext x
    change (_ ∧ _) ↔ ((∀ j, 0 ≤ |x j|) ∧ _ ∧ _) ∧ _
    rw [real_AT_mem_iff]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨⟨fun j => abs_nonneg _, hx, fun ho => hn (Or.inl ho)⟩, ?_⟩
      exact fun j hj hz => hn (Or.inr ⟨j.val, hj, (hwall x j.val hj).mpr hz⟩)
    · rintro ⟨⟨_, hx, ho⟩, hcut⟩
      refine ⟨hx, ?_⟩
      rintro (hp | ⟨j, hj, hp⟩)
      · exact ho hp
      · exact hcut ⟨j, hT j hj⟩ hj ((hwall x j hj).mp hp)
  rw [heq]
  exact convex_components_cut U J hsc

theorem AT_negative_homology (hd : OrthDatum Q F q) (hsc : SC Q F q) (T : Finset Q.B)
    (i : ℤ) (hneg : i < 0) : Subsingleton (homology (AT Q F q T) i) := by
  by_cases he : i = -1
  · subst i
    exact F16.IsoCM.homology_neg_one_subsingleton _ (AT_complex Q F q hd T)
      (AT_has_vertex Q F q hd hsc T)
  · have : IsEmpty ↥(faces (AT Q F q T) i) := by
      constructor
      rintro ⟨s, hs⟩
      have hc := (Finset.mem_filter.mp hs).2
      change (s.card : ℤ) = i + 1 at hc
      omega
    infer_instance

/-- Applies combinatorial Alexander duality to a finite sphere model of the doubled
old part and transfers its lower vanishing along an injection on homology. -/
theorem CPT_of_dual_model (hd : OrthDatum Q F q) (hsc : SC Q F q) (T : Finset Q.B)
    (hDim : dim (Omega Q F) ≤ (mJ Q F : ℤ) - 1)
    (hAcyclic : ∀ i : ℤ, Subsingleton (homology (Omega Q F) i))
    (hModel : ∃ (k : ℕ) (Δ : Finset (Finset (Fin k))) (S : Finset (Fin k)),
      IsHomologySphere Δ ((mJ Q F : ℤ) - 1) ∧
      (∀ i : ℤ, 0 ≤ i → i < (mJ Q F : ℤ) - 2 →
        ∃ f : homology (AT Q F q T) i →ₗ[ℤ] homology (induced Δ S) i,
          Function.Injective f) ∧
      ∀ n : ℤ, 0 < n → Subsingleton (cohomology (induced Δ Sᶜ) n)) :
    CPT Q F q T := by
  classical
  obtain ⟨k, Δ, S, hsphere, hinc, hcomplement⟩ := hModel
  have hsub : AT Q F q T ⊆ Omega Q F := Finset.filter_subset _ _
  obtain ⟨hhigh, hfree⟩ := lemmaT (AT_complex Q F q hd T) (omega_complex Q F)
    hsub ((mJ Q F : ℤ) - 1) hDim hAcyclic
  refine ⟨AT_has_vertex Q F q hd hsc T, ?_, ?_⟩
  · intro i hi
    by_cases hneg : i < 0
    · exact AT_negative_homology Q F q hd hsc T i hneg
    by_cases hlo : i < (mJ Q F : ℤ) - 2
    · obtain ⟨f, hf⟩ := hinc i (le_of_not_gt hneg) hlo
      obtain ⟨e⟩ := alexander_duality Δ _ hsphere S i
      have := hcomplement ((mJ Q F : ℤ) - 1 - 1 - i) (by omega)
      exact ⟨fun a b => hf (e.injective (Subsingleton.elim _ _))⟩
    · exact hhigh i (by omega)
  · have e : (mJ Q F : ℤ) - 1 - 1 = (mJ Q F : ℤ) - 2 := by omega
    exact e ▸ hfree

section FoldChain

variable {V W : Type} [LinearOrder V] [LinearOrder W]

theorem basis_boundary (X : Finset (Finset V)) (hX : IsComplex X)
    (m n : ℤ) (hm : m = n+1) (s : faces X m) :
    ∃ a : (v : (s : Finset V)) → faces X n,
      (∀ v, (a v).val = s.val.erase v.val) ∧
      bd X m n (Pi.single s 1) = ∑ v, sign s.val v.val • Pi.single (a v) 1 := by
  classical
  have hs := Finset.mem_filter.mp s.2
  let a (v : (s : Finset V)) : faces X n :=
    ⟨s.val.erase v, Finset.mem_filter.mpr ⟨hX.2 _ hs.1 _ (Finset.erase_subset _ _), by
      have hc := Finset.card_erase_add_one v.2
      have hdim : (s.val.card : ℤ) = m + 1 := hs.2
      omega⟩⟩
  refine ⟨a, fun _ => rfl, ?_⟩
  funext y
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, bdMatrix,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro v _
  have he : y = a v ↔ s.val.erase v.val = y.val := by
    change y = a v ↔ (a v).val = y.val
    exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩
  by_cases hy : y = a v
  · simp [hy, he.mp hy]
  · have hne : s.val.erase v.val ≠ y.val := fun h => hy (he.mpr h)
    simp [hy, hne]

theorem sign_image_on {f : V → W} {s : Finset V}
    (hf : StrictMonoOn f (s : Set V)) {v : V} (hv : v ∈ s) :
    sign (s.image f) (f v) = sign s v := by
  classical
  have he : (s.image f).filter (· < f v) = (s.filter (· < v)).image f := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, (hf.lt_iff_lt hu hv).mp hlt⟩, rfl⟩
    · intro hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hu, hlt⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hu, hf hu hv hlt⟩
  unfold sign
  rw [he, Finset.card_image_of_injOn]
  exact hf.injOn.mono (Finset.filter_subset _ _)

theorem image_erase_on {f : V → W} {s : Finset V}
    (hf : Set.InjOn f (s : Set V)) {v : V} (hv : v ∈ s) :
    (s.erase v).image f = (s.image f).erase (f v) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_erase.mpr ⟨fun hh => hne (hf hu hv hh), Finset.mem_image_of_mem f hu⟩
  · intro hw
    obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨fun h => hne (congrArg f h), hu⟩, rfl⟩

theorem face_chain_map (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hX : IsComplex X) (hY : IsComplex Y) (f : V → W)
    (hf : ∀ s ∈ X, s.image f ∈ Y ∧ StrictMonoOn f (s : Set V)) :
    ∃ u : (i : ℤ) → Chains X i →ₗ[ℤ] Chains Y i,
      (∀ i (s : faces X i) (t : faces Y i), t.val = s.val.image f →
        u i (Pi.single s 1) = Pi.single t 1) ∧
      ∀ m n : ℤ, m = n+1 → ∀ c, u n (bd X m n c) = bd Y m n (u m c) := by
  classical
  let g (i : ℤ) (s : faces X i) : faces Y i :=
    ⟨s.val.image f, Finset.mem_filter.mpr ⟨(hf _ (Finset.mem_filter.mp s.2).1).1, by
      rw [Finset.card_image_of_injOn (hf _ (Finset.mem_filter.mp s.2).1).2.injOn]
      exact (Finset.mem_filter.mp s.2).2⟩⟩
  let b (i : ℤ) := Pi.basisFun ℤ (faces X i)
  let u (i : ℤ) : Chains X i →ₗ[ℤ] Chains Y i :=
    (b i).constr ℤ (fun s => Pi.single (g i s) 1)
  have hu (i : ℤ) (s : faces X i) : u i (Pi.single s 1) = Pi.single (g i s) 1 := by
    simpa [u, b, Pi.basisFun_apply] using (b i).constr_basis ℤ (fun t => (Pi.single (g i t) 1 : Chains Y i)) s
  refine ⟨u, ?_, ?_⟩
  · intro i s t ht
    have h : g i s = t := Subtype.ext ht.symm
    simpa [h] using hu i s
  · intro m n hm
    suffices e : (u n).comp (bd X m n) = (bd Y m n).comp (u m) from LinearMap.congr_fun e
    apply (b m).ext
    intro s
    change u n (bd X m n (b m s)) = bd Y m n (u m (b m s))
    change u n (bd X m n ((Pi.basisFun ℤ _) s)) = bd Y m n (u m ((Pi.basisFun ℤ _) s))
    rw [Pi.basisFun_apply, hu]
    obtain ⟨a, ha, hba⟩ := basis_boundary X hX m n hm s
    obtain ⟨d, hd, hbd⟩ := basis_boundary Y hY m n hm (g m s)
    rw [hba, hbd, map_sum]
    have hmono := (hf s.val (Finset.mem_filter.mp s.2).1).2
    let e : ↥s.val ≃ ↥(g m s).val := Equiv.ofBijective
      (fun v => (⟨f v.val, Finset.mem_image_of_mem f v.prop⟩ : ↥(g m s).val))
      ⟨fun v w h => Subtype.ext (hmono.injOn v.prop w.prop (congrArg Subtype.val h)),
        fun w => by
          obtain ⟨v, hv, he⟩ := Finset.mem_image.mp w.prop
          exact ⟨⟨v, hv⟩, Subtype.ext he⟩⟩
    rw [← e.sum_comp (fun w => sign (g m s).val w.val • (Pi.single (d w) 1 : Chains Y n))]
    apply Finset.sum_congr rfl
    intro v _
    have hv : (e v).val = f v.val := rfl
    have hs : sign (g m s).val (e v).val = sign s.val v.val := sign_image_on hmono v.prop
    have ht : g n (a v) = d (e v) := by
      apply Subtype.ext
      change (a v).val.image f = _
      rw [ha, hd, hv]
      exact image_erase_on hmono.injOn v.prop
    rw [map_smul, hu, ht, hs]

theorem homology_map_of_chains (X : Finset (Finset V)) (Y : Finset (Finset W))
    (u : ∀ i : ℤ, Chains X i →ₗ[ℤ] Chains Y i)
    (hu : ∀ m n : ℤ, m = n+1 → ∀ c, u n (bd X m n c) = bd Y m n (u m c))
    (i : ℤ) :
    ∃ f : homology X i →ₗ[ℤ] homology Y i,
     ∀ c : (bd X i (i-1)).ker, ∃ k : (bd Y i (i-1)).ker,
       k.val = u i c.val ∧ f (Submodule.Quotient.mk c) = Submodule.Quotient.mk k := by
  let Z := (bd X i (i-1)).ker
  let Z' := (bd Y i (i-1)).ker
  let D := (bd X (i+1) i).range.comap Z.subtype
  let D' := (bd Y (i+1) i).range.comap Z'.subtype
  have hz (c : Z) : u i c.val ∈ Z' := by
    change bd Y i (i-1) (u i c.val) = 0
    rw [← hu i (i-1) (by omega), show bd X i (i-1) c.val = 0 from c.prop, map_zero]
  let g : Z →ₗ[ℤ] Z' := ((u i).comp Z.subtype).codRestrict Z' hz
  have hd : D ≤ D'.comap g := by
    intro c hc
    obtain ⟨t, ht⟩ := hc
    refine ⟨u (i+1) t, ?_⟩
    change bd Y (i+1) i (u (i+1) t) = u i c.val
    rw [← hu (i+1) i rfl t]
    exact congrArg (u i) ht
  exact ⟨D.mapQ D' g hd, fun c => ⟨g c, rfl, rfl⟩⟩

theorem homology_retract_of_face_maps (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hX : IsComplex X) (hY : IsComplex Y) (s : V → W) (r : W → V)
    (hs : ∀ t ∈ X, t.image s ∈ Y ∧ StrictMonoOn s (t : Set V))
    (hr : ∀ t ∈ Y, t.image r ∈ X ∧ StrictMonoOn r (t : Set W))
    (hrs : ∀ t ∈ X, ∀ v ∈ t, r (s v) = v) (i : ℤ) :
    ∃ f : homology X i →ₗ[ℤ] homology Y i,
      ∃ g : homology Y i →ₗ[ℤ] homology X i, Function.LeftInverse g f := by
  classical
  obtain ⟨u, hu, hbu⟩ := face_chain_map X Y hX hY s hs
  obtain ⟨v, hv, hbv⟩ := face_chain_map Y X hY hX r hr
  have hcomp : (v i).comp (u i) = LinearMap.id := by
    apply (Pi.basisFun ℤ (faces X i)).ext
    intro t
    have htx := (Finset.mem_filter.mp t.2).1
    have hcard : (t.val.image s).card = t.val.card := Finset.card_image_of_injOn (hs _ htx).2.injOn
    let tt : faces Y i := ⟨t.val.image s, Finset.mem_filter.mpr
      ⟨(hs _ htx).1, by rw [hcard]; exact (Finset.mem_filter.mp t.2).2⟩⟩
    have he : t.val = tt.val.image r := by
      change t.val = (t.val.image s).image r
      rw [Finset.image_image]
      calc
        t.val = t.val.image id := Finset.image_id.symm
        _ = _ := Finset.image_congr (fun a ha => (hrs _ htx a ha).symm)
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.id_apply, hu i t tt rfl, hv i tt t he]
  obtain ⟨f, hf⟩ := homology_map_of_chains X Y u hbu i
  obtain ⟨g, hg⟩ := homology_map_of_chains Y X v hbv i
  refine ⟨f, g, ?_⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ c =>
    obtain ⟨d, hd, hfd⟩ := hf c
    obtain ⟨e, he, hge⟩ := hg d
    rw [hfd, hge]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    rw [he, hd]
    exact LinearMap.congr_fun hcomp c.val

end FoldChain
section Point
variable {W : Type} [LinearOrder W]

theorem cohomology_point (v : W) (i : ℤ) :
    Subsingleton (cohomology ({v} : Finset W).powerset i) := by
  classical
  let P := ({v} : Finset W).powerset
  let e : faces P (-1) := ⟨∅, by simp [P, faces]⟩
  let p : faces P 0 := ⟨{v}, by simp [P, faces]⟩
  have hem (y : faces P (-1)) : y = e := by
    apply Subtype.ext
    apply Finset.card_eq_zero.mp
    have h := (Finset.mem_filter.mp y.prop).2
    omega
  have hvtx (y : faces P 0) : y = p := by
    apply Subtype.ext
    have hs : y.val ⊆ {v} := Finset.mem_powerset.mp (Finset.mem_filter.mp y.2).1
    have hc := (Finset.mem_filter.mp y.2).2
    apply Finset.eq_of_subset_of_card_le hs
    simp only [Finset.card_singleton]
    omega
  have hbd (x : Chains P 0) : bd P 0 (-1) x e = x p := by
    classical
    unfold bd
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single p]
    · have hz : ({v} : Finset W).filter (· < v) = ∅ := by ext a; simp; rintro rfl; exact le_rfl
      simp [bdMatrix, sign, p, e, hz]
    · exact fun b _ hn => False.elim (hn (hvtx b))
    · simp
  have hbij : Function.Bijective (bd P 0 (-1)) := by
    constructor
    · intro x y h
      funext w
      rw [hvtx w, ← hbd x, h, hbd y]
    · intro x
      refine ⟨fun _ => x e, ?_⟩
      funext w
      rw [hem w, hbd]
  let E := LinearEquiv.ofBijective (bd P 0 (-1)) hbij
  have hco : Function.Bijective (cobd P (-1) 0) := E.dualMap.bijective
  by_cases he : i = -1
  · subst i
    have : Subsingleton ↥(LinearMap.ker (cobd P (-1) 0)) :=
      ⟨fun x y => Subtype.ext (hco.1 ((LinearMap.mem_ker.mp x.2).trans (LinearMap.mem_ker.mp y.2).symm))⟩
    let Z := LinearMap.ker (cobd P (-1) 0)
    let D := (LinearMap.range (cobd P (-2) (-1))).comap Z.subtype
    change Subsingleton (Z ⧸ D)
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := D.mkQ_surjective x
    obtain ⟨b, rfl⟩ := D.mkQ_surjective y
    exact congrArg D.mkQ (Subsingleton.elim a b)
  by_cases he : i = 0
  · subst i
    let Z := LinearMap.ker (cobd P 0 1)
    let D := (LinearMap.range (cobd P (-1) 0)).comap Z.subtype
    have hD (c : Z) : c ∈ D := hco.2 c.val
    change Subsingleton (Z ⧸ D)
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := D.mkQ_surjective x
    obtain ⟨b, rfl⟩ := D.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero D).mpr (hD a) |>.trans
      ((Submodule.Quotient.mk_eq_zero D).mpr (hD b)).symm
  · have : IsEmpty ↥(faces P i) := by
      constructor
      rintro ⟨t, ht⟩
      obtain ⟨ht, hc⟩ := Finset.mem_filter.mp ht
      have hs : t ⊆ {v} := Finset.mem_powerset.mp ht
      have hb := Finset.card_le_card hs
      simp only [Finset.card_singleton] at hb
      change (t.card : ℤ) = i+1 at hc
      omega
    exact F1.Glue.cohomology_subsingleton_of_isEmpty P i

theorem sphere_deletion_acyclic [Fintype W] (Δ : Finset (Finset W)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) (v : W) (hv : {v} ∈ Δ) (i : ℤ) :
    Subsingleton (homology (induced Δ {v}ᶜ) i) := by
  classical
  obtain ⟨e⟩ := alexander_duality Δ d hΔ {v}ᶜ i
  have hpt : induced Δ {v} = ({v} : Finset W).powerset := by
    ext t
    simp only [induced, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun ht => ⟨hΔ.1.2 _ hv _ ht, ht⟩⟩
  have : Subsingleton (cohomology (induced Δ ({v}ᶜ : Finset W)ᶜ) (d-1-i)) := by
    rw [compl_compl, hpt]
    exact cohomology_point v _
  exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩

end Point

section PL
variable {V : Type} [LinearOrder V]

theorem union_complex {A B : Finset (Finset V)} (hA : IsComplex A) (hB : IsComplex B) :
    IsComplex (A ∪ B) := by
  refine ⟨Finset.mem_union_left _ hA.1, ?_⟩
  intro s hs t ht
  rcases Finset.mem_union.mp hs with h | h
  · exact Finset.mem_union_left _ (hA.2 _ h _ ht)
  · exact Finset.mem_union_right _ (hB.2 _ h _ ht)

theorem inter_complex {A B : Finset (Finset V)} (hA : IsComplex A) (hB : IsComplex B) :
    IsComplex (A ∩ B) := by
  refine ⟨Finset.mem_inter.mpr ⟨hA.1, hB.1⟩, ?_⟩
  intro s hs t ht
  exact Finset.mem_inter.mpr ⟨hA.2 _ (Finset.mem_inter.mp hs).1 _ ht,
    hB.2 _ (Finset.mem_inter.mp hs).2 _ ht⟩

theorem pair_shift_of_acyclic {A B : Finset (Finset V)}
    (hA : IsComplex A) (hB : IsComplex B) (hsub : A ⊆ B)
    (hb : ∀ i : ℤ, Subsingleton (homology B i)) (i : ℤ) :
    Nonempty (F6.relHomology B A i ≃ₗ[ℤ] homology A (i-1)) := by
  have := hb i
  have := hb (i-1)
  let f := F6.connHom B A i (i-1)
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp
    ((F6.exact_at_rel A B hA hB hsub i).symm.trans (range_eq_bot_of_subsingleton _))
  have hbase (m n : ℤ) (he : m = n+1) :
      (F6.connHom B A m n).range = (F6.inclHom A B n).ker := by
    subst m
    exact F6.exact_at_base A B hA hB hsub n
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp
    ((hbase i (i-1) (by omega)).trans (LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)))
  exact ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩⟩

/-- The reduced Mayer–Vietoris isomorphism for a union of two acyclic subcomplexes. -/
theorem mayer_vietoris_acyclic_union {A B : Finset (Finset V)} (hA : IsComplex A) (hB : IsComplex B)
    (ha : ∀ i : ℤ, Subsingleton (homology A i)) (hb : ∀ i : ℤ, Subsingleton (homology B i)) (i : ℤ) :
    Nonempty (homology (A ∪ B) i ≃ₗ[ℤ] homology (A ∩ B) (i-1)) := by
  have := ha i
  have := ha (i-1)
  have hu := union_complex hA hB
  have hsub : A ⊆ A ∪ B := Finset.subset_union_left
  let f := F6.relProjHom (A ∪ B) A i
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp
    ((F6.exact_at_total A (A ∪ B) hA hu hsub i).symm.trans (range_eq_bot_of_subsingleton _))
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp
    ((F6.exact_at_rel A (A ∪ B) hA hu hsub i).trans (LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)))
  have he : (A ∪ B) \ A = B \ (A ∩ B) := by ext t; simp; tauto
  have ex : Nonempty (F6.relHomology (A ∪ B) A i ≃ₗ[ℤ] F6.relHomology B (A ∩ B) i) := by
    change Nonempty (homology ((A ∪ B) \ A) i ≃ₗ[ℤ] homology (B \ (A ∩ B)) i)
    rw [he]
    exact ⟨LinearEquiv.refl _ _⟩
  obtain ⟨e⟩ := ex
  obtain ⟨g⟩ := pair_shift_of_acyclic (inter_complex hA hB) hB Finset.inter_subset_right hb i
  exact ⟨((LinearEquiv.ofBijective f ⟨hi, hs⟩).trans e).trans g⟩

theorem matching_pair_acyclic (a : Finset V) (v : V) (hv : v ∉ a) (i : ℤ) :
    Subsingleton (homology {a, insert v a} i) := by
  classical
  let K : Finset (Finset V) := {a, insert v a}
  let n : ℤ := a.card - (1 : ℤ)
  let lo : faces K n := ⟨a, by simp [faces, K, n]⟩
  let hi : faces K (n+1) := ⟨insert v a, by simp [faces, K, n, Finset.card_insert_of_notMem hv]⟩
  have cards : (insert v a).card = a.card + 1 := Finset.card_insert_of_notMem hv
  have unique_lo (x : faces K n) : x = lo := by
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp x.2
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with he | he
    · exact Subtype.ext he
    · rw [he, cards] at hc
      dsimp [n] at hc
      omega
  have unique_hi (x : faces K (n+1)) : x = hi := by
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp x.2
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with he | he
    · rw [he] at hc
      dsimp [n] at hc
      omega
    · exact Subtype.ext he
  have hcoeff : bdMatrix K (n+1) n lo hi = sign (insert v a) v := by
    unfold bdMatrix
    change (∑ w ∈ insert v a, if (insert v a).erase w = a then sign (insert v a) w else 0) = _
    rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro w _ hne
      have hne' : (insert v a).erase w ≠ a := by
        intro he
        exact hv (he ▸ Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_insert_self ..⟩)
      simp [hne']
    · simp
  have hbd (x : Chains K (n+1)) : bd K (n+1) n x lo = sign (insert v a) v * x hi := by
    unfold bd
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single hi, hcoeff]
    · exact fun b _ h => False.elim (h (unique_hi b))
    · simp
  have hsign := F1.Chain.sign_mul_self (insert v a) v
  have hbij : Function.Bijective (bd K (n+1) n) := by
    constructor
    · intro x y h
      funext w
      rw [unique_hi w]
      have hh := congrArg (fun c : Chains K n => sign (insert v a) v * c lo) h
      simpa only [hbd, ← mul_assoc, hsign, one_mul] using hh
    · intro c
      refine ⟨fun _ => sign (insert v a) v * c lo, ?_⟩
      funext w
      rw [unique_lo w, hbd, ← mul_assoc, hsign, one_mul]
  by_cases hlow : i = n
  · subst i
    let Z := LinearMap.ker (bd K n (n-1))
    let D := (LinearMap.range (bd K (n+1) n)).comap Z.subtype
    change Subsingleton (Z ⧸ D)
    refine ⟨fun x y => ?_⟩
    obtain ⟨b, rfl⟩ := D.mkQ_surjective x
    obtain ⟨c, rfl⟩ := D.mkQ_surjective y
    exact ((Submodule.Quotient.mk_eq_zero D).mpr (hbij.2 b.val)).trans
      ((Submodule.Quotient.mk_eq_zero D).mpr (hbij.2 c.val)).symm
  by_cases hhigh : i = n+1
  · subst i
    have hi' : Function.Injective (bd K (n+1) (n+1-1)) := by
      rw [show n+1-1 = n by omega]
      exact hbij.1
    have : Subsingleton ↥(LinearMap.ker (bd K (n+1) (n+1-1))) :=
      ⟨fun x y => Subtype.ext (hi' ((LinearMap.mem_ker.mp x.2).trans (LinearMap.mem_ker.mp y.2).symm))⟩
    change Subsingleton (homology K (n+1))
    infer_instance
  · have : IsEmpty ↥(faces K i) := by
      constructor
      rintro ⟨x,hx⟩
      obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hx
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> dsimp [n] at hlow hhigh <;> omega
    change Subsingleton (homology K i)
    infer_instance

theorem equiv_of_free_pair {X Y : Finset (Finset V)} (hX : IsComplex X)
    (hY : IsComplex Y) (hXY : X ⊆ Y) {a : Finset V} {v : V} (hv : v ∉ a)
    (hdiff : Y \ X = {a, insert v a}) (i : ℤ) :
    Nonempty (homology X i ≃ₗ[ℤ] homology Y i) := by
  have hh (n : ℤ) : Subsingleton (F6.relHomology Y X n) := by
    change Subsingleton (homology (Y \ X) n)
    rw [hdiff]
    exact matching_pair_acyclic a v hv n
  exact ⟨LinearEquiv.ofBijective _ (F6.incl_bijective_of_rel X Y hX hY hXY i (hh i) (hh (i+1)))⟩

/-- If the new faces form a Boolean interval with a free vertex, they can be
attached in elementary expansion pairs. -/
theorem equiv_of_free_interval {X Y : Finset (Finset V)} (hX : IsComplex X)
    (hY : IsComplex Y) (hXY : X ⊆ Y) (l u : Finset V) (hlu : l ⊆ u)
    (v : V) (hvu : v ∈ u) (hvl : v ∉ l)
    (hdiff : ∀ t, t ∈ Y \ X ↔ l ⊆ t ∧ t ⊆ u) (i : ℤ) :
    Nonempty (homology X i ≃ₗ[ℤ] homology Y i) := by
  classical
  by_cases hall : ∀ w ∈ u, w ∉ l → w = v
  · have he : Y \ X = {l, insert v l} := by
      ext t
      rw [hdiff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlo, hhi⟩
        by_cases hvt : v ∈ t
        · right
          apply Finset.Subset.antisymm _ (Finset.insert_subset hvt hlo)
          intro w hw
          by_cases hwl : w ∈ l
          · exact Finset.mem_insert_of_mem hwl
          · exact Finset.mem_insert.mpr (Or.inl (hall w (hhi hw) hwl))
        · left
          apply Finset.Subset.antisymm _ hlo
          intro w hw
          by_contra hn
          exact hvt ((hall w (hhi hw) hn) ▸ hw)
      · rintro (rfl | rfl)
        · exact ⟨Finset.Subset.rfl, hlu⟩
        · exact ⟨Finset.subset_insert _ _, Finset.insert_subset hvu hlu⟩
    exact equiv_of_free_pair hX hY hXY hvl he i
  · push Not at hall
    obtain ⟨w, hwu, hwl, hwv⟩ := hall
    let M := X ∪ Y.filter (fun t => w ∉ t)
    have hcut : IsComplex (Y.filter (fun t => w ∉ t)) :=
      ⟨Finset.mem_filter.mpr ⟨hY.1, by simp⟩, fun s hs t ht =>
        Finset.mem_filter.mpr ⟨hY.2 s (Finset.mem_filter.mp hs).1 t ht,
          fun hw => (Finset.mem_filter.mp hs).2 (ht hw)⟩⟩
    have hM := union_complex hX hcut
    have hm (t) : t ∈ M ↔ t ∈ X ∨ t ∈ Y ∧ w ∉ t := by simp [M]
    have hMY : M ⊆ Y := by
      intro t ht
      exact ((hm t).mp ht).elim (fun h => hXY h) And.left
    have leftD (t) : t ∈ M \ X ↔ l ⊆ t ∧ t ⊆ u.erase w := by
      have ht := hdiff t
      simp only [Finset.mem_sdiff] at ht ⊢
      rw [hm, Finset.subset_erase]
      tauto
    have rightD (t) : t ∈ Y \ M ↔ insert w l ⊆ t ∧ t ⊆ u := by
      have ht := hdiff t
      simp only [Finset.mem_sdiff] at ht ⊢
      rw [hm, Finset.insert_subset_iff]
      tauto
    have h1 : u.erase w \ l = (u \ l).erase w := by ext; simp; tauto
    have h2 : u \ insert w l = (u \ l).erase w := by ext; simp; tauto
    have hlt := Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hwu,hwl⟩ : w ∈ u \ l)
    obtain ⟨e⟩ := equiv_of_free_interval hX hM Finset.subset_union_left l (u.erase w)
      (Finset.subset_erase.mpr ⟨hlu, hwl⟩) v (Finset.mem_erase.mpr ⟨hwv.symm,hvu⟩) hvl leftD i
    obtain ⟨f⟩ := equiv_of_free_interval hM hY hMY (insert w l) u (Finset.insert_subset hwu hlu)
      v hvu (by simp [hwv.symm,hvl]) rightD i
    exact ⟨e.trans f⟩
termination_by (u \ l).card
decreasing_by all_goals first | simpa only [h1] using hlt | simpa only [h2] using hlt

/-- A finite cone has trivial augmented homology, by cancelling pairs of faces from the top down. -/
theorem cone_acyclic (X : Finset (Finset V)) (hX : IsComplex X) (v : V)
    (hc : ∀ t ∈ X, insert v t ∈ X) (i : ℤ) : Subsingleton (homology X i) := by
  classical
  let B := X.filter (fun t => v ∉ t)
  by_cases hbase : ∀ t ∈ B, t = ∅
  · have he : X = {∅, insert v ∅} := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ht
        by_cases hv : v ∈ t
        · right
          have h := hbase (t.erase v) (Finset.mem_filter.mpr
            ⟨hX.2 t ht _ (Finset.erase_subset _ _), Finset.notMem_erase _ _⟩)
          calc
            t = insert v (t.erase v) := (Finset.insert_erase hv).symm
            _ = insert v ∅ := by rw [h]
        · exact Or.inl (hbase _ (Finset.mem_filter.mpr ⟨ht,hv⟩))
      · rintro (rfl | rfl)
        · exact hX.1
        · exact hc _ hX.1
    rw [he]
    exact matching_pair_acyclic ∅ v (by simp) i
  · push Not at hbase
    obtain ⟨s, hs, hsne⟩ := hbase
    obtain ⟨a, ha, hsa, hmax⟩ := F1.Sphere.exists_maximal B s hs
    obtain ⟨haX, hva⟩ := Finset.mem_filter.mp ha
    have hane : a ≠ ∅ := by intro h; exact hsne.ne_empty (Finset.subset_empty.mp (h ▸ hsa))
    let Y := X.filter (fun t => ¬ a ⊆ t)
    have hY : IsComplex Y := ⟨Finset.mem_filter.mpr ⟨hX.1, fun h => hane (Finset.subset_empty.mp h)⟩,
      fun t ht u hu => Finset.mem_filter.mpr ⟨hX.2 t (Finset.mem_filter.mp ht).1 u hu,
        fun h => (Finset.mem_filter.mp ht).2 (h.trans hu)⟩⟩
    have hcone (t) (ht : t ∈ Y) : insert v t ∈ Y := by
      refine Finset.mem_filter.mpr ⟨hc _ (Finset.mem_filter.mp ht).1, ?_⟩
      intro h
      apply (Finset.mem_filter.mp ht).2
      intro x hx
      exact (Finset.mem_insert.mp (h hx)).resolve_left (fun hh => hva (hh ▸ hx))
    have hdiff : X \ Y = {a, insert v a} := by
      ext t
      simp only [Y, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, h⟩
        have hat := h ht
        by_cases hv : v ∈ t
        · right
          have ha' : a ⊆ t.erase v := Finset.subset_erase.mpr ⟨hat, hva⟩
          have he := hmax (t.erase v) (Finset.mem_filter.mpr
            ⟨hX.2 t ht _ (Finset.erase_subset _ _), Finset.notMem_erase _ _⟩) ha'
          calc
            t = insert v (t.erase v) := (Finset.insert_erase hv).symm
            _ = insert v a := by rw [he]
        · left
          exact hmax t (Finset.mem_filter.mpr ⟨ht,hv⟩) hat
      · rintro (rfl | rfl)
        · exact ⟨haX, fun _ => Finset.Subset.rfl⟩
        · exact ⟨hc a haX, fun _ => Finset.subset_insert _ _⟩
    have hlt : Y.card < X.card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨a, haX, by simp⟩)
    obtain ⟨e⟩ := equiv_of_free_pair hY hX (Finset.filter_subset _ _) hva hdiff i
    have := cone_acyclic Y hY v hcone i
    exact ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩
termination_by X.card

omit [LinearOrder V] in
theorem simplex_complex (u : Finset V) : IsComplex u.powerset :=
  ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ hs _ ht =>
    Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))⟩

theorem boundary_groups (u : Finset V) (hu : u.Nonempty) (i : ℤ) :
    (i = (u.card : ℤ) - 2 → Nonempty (homology (u.powerset.erase u) i ≃ₗ[ℤ] ℤ)) ∧
    (i ≠ (u.card : ℤ) - 2 → Subsingleton (homology (u.powerset.erase u) i)) := by
  classical
  induction u using Finset.induction_on generalizing i with
  | empty => simp at hu
  | @insert v u hv ih =>
    by_cases hn : u.Nonempty
    · let K := u.powerset
      let H := (insert v u).powerset.filter (fun s => ¬ u ⊆ s)
      have hK := simplex_complex u
      have hH : IsComplex H :=
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          fun h => hn.ne_empty (Finset.subset_empty.mp h)⟩, fun s hs t ht =>
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp
            (Finset.mem_filter.mp hs).1)), fun h => (Finset.mem_filter.mp hs).2 (h.trans ht)⟩⟩
      have hcup : (insert v u).powerset.erase (insert v u) = K ∪ H := by
        ext t
        simp only [K,H,Finset.mem_erase,Finset.mem_union,Finset.mem_filter,Finset.mem_powerset]
        constructor
        · rintro ⟨hne, ht⟩
          by_cases h : u ⊆ t
          · left
            intro w hw
            exact (Finset.mem_insert.mp (ht hw)).resolve_left (fun e =>
              hne (Finset.Subset.antisymm ht (Finset.insert_subset (e ▸ hw) h)))
          · exact Or.inr ⟨ht,h⟩
        · rintro (h | ⟨ht,h⟩)
          · exact ⟨fun e => hv (h (e.symm ▸ Finset.mem_insert_self ..)), h.trans (Finset.subset_insert ..)⟩
          · exact ⟨fun e => h (e.symm ▸ Finset.subset_insert ..), ht⟩
      have hcap : K ∩ H = u.powerset.erase u := by
        ext t
        simp only [K,H,Finset.mem_inter,Finset.mem_filter,Finset.mem_powerset,Finset.mem_erase]
        exact ⟨fun ⟨h,_,hn⟩ => ⟨fun e => hn (e ▸ Finset.Subset.rfl), h⟩,
          fun ⟨hn,h⟩ => ⟨h, h.trans (Finset.subset_insert ..),
            fun h' => hn (Finset.Subset.antisymm h h')⟩⟩
      have hk (n : ℤ) : Subsingleton (homology K n) := by
        obtain ⟨w, hw⟩ := hn
        exact cone_acyclic K hK w (fun t ht => Finset.mem_powerset.mpr
          (Finset.insert_subset hw (Finset.mem_powerset.mp ht))) n
      have hh (n : ℤ) : Subsingleton (homology H n) := by
        apply cone_acyclic H hH v _ n
        intro t ht
        obtain ⟨ht,hnot⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset (Finset.mem_insert_self ..) (Finset.mem_powerset.mp ht)),
          fun h => hnot (fun w hw => (Finset.mem_insert.mp (h hw)).resolve_left (fun he => hv (he ▸ hw)))⟩
      have he := mayer_vietoris_acyclic_union hK hH hk hh i
      rw [hcap, ← hcup] at he
      obtain ⟨e⟩ := he
      have hc := Finset.card_insert_of_notMem hv
      constructor
      · intro hi
        obtain ⟨g⟩ := (ih hn (i-1)).1 (by omega)
        exact ⟨e.trans g⟩
      · intro hi
        have := (ih hn (i-1)).2 (by omega)
        exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
      subst u
      have h : (({v} : Finset V).powerset.erase {v}) = {∅} := by
        ext t
        simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_powerset]
        constructor
        · rintro ⟨hne,hsub⟩
          rcases Finset.subset_singleton_iff.mp hsub with h | h
          · exact h
          · exact False.elim (hne h)
        · rintro rfl; simp
      change (i = (({v} : Finset V).card : ℤ) - 2 → Nonempty (homology (({v} : Finset V).powerset.erase {v}) i ≃ₗ[ℤ] ℤ)) ∧ _
      change (i = (({v} : Finset V).card : ℤ) - 2 → _) ∧ (i ≠ (({v} : Finset V).card : ℤ) - 2 → Subsingleton (homology (({v} : Finset V).powerset.erase {v}) i))
      rw [h, Finset.card_singleton]
      norm_num only [Nat.cast_one]
      constructor
      · rintro rfl; exact F1.Sphere.homology_empty_neg1
      · intro hne
        have : IsEmpty ↥(faces ({∅} : Finset (Finset V)) i) := by
          constructor
          rintro ⟨s,hs⟩
          obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hs
          have hse := Finset.mem_singleton.mp hs
          rw [hse, Finset.card_empty] at hc
          omega
        infer_instance

theorem link_mem_union {K : Finset (Finset V)} (hK : IsComplex K) {s t : Finset V} :
    t ∈ link K s ↔ Disjoint t s ∧ t ∪ s ∈ K := by
  rw [F1.Sphere.mem_link]
  exact ⟨And.right, fun h => ⟨hK.2 _ h.2 _ Finset.subset_union_left, h⟩⟩

theorem link_interval_equiv {X Z : Finset (Finset V)} (hX : IsComplex X) (hZ : IsComplex Z)
    (hXZ : X ⊆ Z) (l u s : Finset V) (hlu : l ⊆ u) (hs : s ∈ X)
    (hdiff : ∀ t, t ∈ Z \ X ↔ l ⊆ t ∧ t ⊆ u)
    (hopt : s ⊆ u → ∃ v ∈ u, v ∉ s ∧ v ∉ l) (i : ℤ) :
    Nonempty (homology (link X s) i ≃ₗ[ℤ] homology (link Z s) i) := by
  classical
  have hsub : link X s ⊆ link Z s := by
    intro t ht
    obtain ⟨hdis,hu⟩ := (link_mem_union hX).mp ht
    exact (link_mem_union hZ).mpr ⟨hdis, hXZ hu⟩
  have hd (t) : t ∈ link Z s \ link X s ↔ Disjoint t s ∧ (l ⊆ t ∪ s ∧ t ∪ s ⊆ u) := by
    rw [← hdiff, Finset.mem_sdiff, link_mem_union hX, link_mem_union hZ, Finset.mem_sdiff]
    tauto
  by_cases hsu : s ⊆ u
  · obtain ⟨v, hvu, hvs, hvl⟩ := hopt hsu
    apply equiv_of_free_interval (F1.Sphere.isComplex_link X s hX hs)
      (F1.Sphere.isComplex_link Z s hZ (hXZ hs)) hsub (l \ s) (u \ s)
      (Finset.sdiff_subset_sdiff hlu (by rfl)) v (Finset.mem_sdiff.mpr ⟨hvu,hvs⟩)
      (fun h => hvl (Finset.mem_sdiff.mp h).1) _ i
    intro t
    rw [hd]
    constructor
    · rintro ⟨hdis,hlo,hhi⟩
      constructor
      · intro v hv
        have h := Finset.mem_sdiff.mp hv
        exact (Finset.mem_union.mp (hlo h.1)).resolve_right h.2
      · intro v hv
        exact Finset.mem_sdiff.mpr ⟨hhi (Finset.mem_union_left _ hv), Finset.disjoint_left.mp hdis hv⟩
    · rintro ⟨hlo,hhi⟩
      refine ⟨Finset.disjoint_left.mpr (fun _ hv => (Finset.mem_sdiff.mp (hhi hv)).2), ?_,
        Finset.union_subset (hhi.trans Finset.sdiff_subset) hsu⟩
      intro v hv
      by_cases hvs : v ∈ s
      · exact Finset.mem_union_right _ hvs
      · exact Finset.mem_union_left _ (hlo (Finset.mem_sdiff.mpr ⟨hv,hvs⟩))
  · have he : link X s = link Z s := Finset.Subset.antisymm hsub (by
      intro t ht
      by_contra hn
      have hh := (hd t).mp (Finset.mem_sdiff.mpr ⟨ht,hn⟩)
      exact hsu (Finset.subset_union_right.trans hh.2.2))
    rw [he]
    exact ⟨LinearEquiv.refl _ _⟩

/-- A bistellar replacement preserves the integer homology-sphere condition on every face link. -/
theorem bistellar_sphere {X Y : Finset (Finset V)} {d : ℤ}
    (hX : IsHomologySphere X d) (hY : IsComplex Y) (a b : Finset V) (hab : Disjoint a b)
    (hd : ((a ∪ b).card : ℤ) = d+2)
    (hZeq : X ∪ (a ∪ b).powerset = Y ∪ (a ∪ b).powerset)
    (hx : ∀ t, t ∈ (X ∪ (a ∪ b).powerset) \ X ↔ b ⊆ t ∧ t ⊆ a ∪ b)
    (hy : ∀ t, t ∈ (X ∪ (a ∪ b).powerset) \ Y ↔ a ⊆ t ∧ t ⊆ a ∪ b) :
    IsHomologySphere Y d := by
  classical
  let u := a ∪ b
  let Z := X ∪ u.powerset
  have hZ := union_complex hX.1 (simplex_complex u)
  have hXZ : X ⊆ Z := Finset.subset_union_left
  have hYZ : Y ⊆ Z := by
    change Y ⊆ X ∪ (a ∪ b).powerset
    rw [hZeq]
    exact Finset.subset_union_left
  have huZ {t} (ht : t ⊆ u) : t ∈ Z := Finset.mem_union_right _ (Finset.mem_powerset.mpr ht)
  refine ⟨hY, ?_⟩
  intro s hs i
  by_cases hxs : s ∈ X
  · have hopt {t : Finset V} (hsu : s ⊆ u) (H : t ⊆ u)
        (hnot : ¬ t ⊆ s) : ∃ v ∈ u, v ∉ s ∧ v ∈ t := by
      obtain ⟨v,hv,hvs⟩ := Finset.not_subset.mp hnot
      exact ⟨v,H hv,hvs,hv⟩
    obtain ⟨ex⟩ := link_interval_equiv hX.1 hZ hXZ b u s Finset.subset_union_right hxs hx (by
      intro hsu
      obtain ⟨v,hvu,hvs,hva⟩ := hopt hsu (Finset.subset_union_left : a ⊆ u)
        (fun h => (Finset.mem_sdiff.mp ((hy s).mpr ⟨h,hsu⟩)).2 hs)
      exact ⟨v,hvu,hvs,Finset.disjoint_left.mp hab hva⟩) i
    obtain ⟨ey⟩ := link_interval_equiv hY hZ hYZ a u s Finset.subset_union_left hs hy (by
      intro hsu
      obtain ⟨v,hvu,hvs,hvb⟩ := hopt hsu (Finset.subset_union_right : b ⊆ u)
        (fun h => (Finset.mem_sdiff.mp ((hx s).mpr ⟨h,hsu⟩)).2 hxs)
      exact ⟨v,hvu,hvs,Finset.disjoint_right.mp hab hvb⟩) i
    let e := ey.trans ex.symm
    have hold := hX.2 s hxs i
    constructor
    · intro hi
      obtain ⟨h⟩ := hold.1 hi
      exact ⟨e.trans h⟩
    · intro hi
      have := hold.2 hi
      exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
  · obtain ⟨hbs, hsu⟩ := (hx s).mp (Finset.mem_sdiff.mpr ⟨hYZ hs,hxs⟩)
    have hna : ¬ a ⊆ s := fun h => (Finset.mem_sdiff.mp ((hy s).mpr ⟨h,hsu⟩)).2 hs
    have hun : (u \ s).Nonempty := by
      obtain ⟨v,hva,hvs⟩ := Finset.not_subset.mp hna
      exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hva,hvs⟩⟩
    have he : link Y s = (u \ s).powerset.erase (u \ s) := by
      ext t
      rw [link_mem_union hY, Finset.mem_erase, Finset.mem_powerset]
      constructor
      · rintro ⟨hts, htY⟩
        have htu : t ∪ s ⊆ u := by
          rcases Finset.mem_union.mp (hYZ htY) with h | h
          · exact False.elim (hxs (hX.1.2 _ h _ Finset.subset_union_right))
          · exact Finset.mem_powerset.mp h
        refine ⟨?_, fun w hw => Finset.mem_sdiff.mpr
          ⟨htu (Finset.mem_union_left _ hw), Finset.disjoint_left.mp hts hw⟩⟩
        rintro rfl
        apply (Finset.mem_sdiff.mp ((hy _).mpr ⟨?_, htu⟩)).2 htY
        intro w hw
        by_cases hws : w ∈ s
        · exact Finset.mem_union_right _ hws
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hw,hws⟩)
      · rintro ⟨hne,ht⟩
        refine ⟨Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp (ht h)).2), ?_⟩
        have htu := Finset.union_subset (ht.trans Finset.sdiff_subset) hsu
        by_contra hn
        have has := ((hy _).mp (Finset.mem_sdiff.mpr ⟨huZ htu,hn⟩)).1
        apply hne (Finset.Subset.antisymm ht _)
        intro w hw
        have h := Finset.mem_sdiff.mp hw
        rcases Finset.mem_union.mp h.1 with ha | hb
        · exact (Finset.mem_union.mp (has ha)).resolve_right h.2
        · exact False.elim (h.2 (hbs hb))
    rw [he]
    have hc : (u \ s).card = u.card - s.card := Finset.card_sdiff_of_subset hsu
    have hu : (u.card : ℤ) = d+2 := hd
    have hsize : s.card ≤ u.card := Finset.card_le_card hsu
    have ht : ((u \ s).card : ℤ) - 2 = d - s.card := by omega
    simpa only [ht] using boundary_groups (u \ s) hun i

theorem sphere_of_bistellar_path {K H : Finset (Finset V)} {d : ℤ}
    (hK : IsHomologySphere K d)
    (path : Relation.ReflTransGen (fun E H : Finset (Finset (V)) =>
          IsComplex H ∧ ∃ a b : Finset (V), a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧
            let u := a ∪ b
            let Z := E ∪ u.powerset
            (u.card : ℤ) = d + 2 ∧ Z = H ∪ u.powerset ∧
              (∀ t, t ∈ Z \ E ↔ b ⊆ t ∧ t ⊆ u) ∧
              (∀ t, t ∈ Z \ H ↔ a ⊆ t ∧ t ⊆ u)) K H) : IsHomologySphere H d := by
  induction path with
  | refl => exact hK
  | tail _ step ih =>
    obtain ⟨hH, a, b, _, _, hab, hd, he, hx, hy⟩ := step
    exact bistellar_sphere ih hH a b hab hd he hx hy

theorem sphere_of_simpIso {W : Type} [LinearOrder W] {A : Finset (Finset V)} {B : Finset (Finset W)}
    {d : ℤ} (hA : IsHomologySphere A d) (h : F11.SimpIso A B) : IsHomologySphere B d := by
  refine ⟨(F11.simpIso_isComplex _ _ h).mp hA.1, ?_⟩
  obtain ⟨e, he⟩ := h
  intro t ht i
  obtain ⟨s, hs, rfl⟩ := (F11.isSimpIsoMap_faces _ _ e he).2 t ht
  have hc := ((F11.isSimpIsoMap_faces _ _ e he).1 s hs).2
  rw [hc]
  have hl := F11.isSimpIsoMap_link _ _ hA.1 e he s hs
  obtain ⟨g⟩ := (F11.simpIso_homIso _ _ hl).2 i
  have hh := hA.2 s hs i
  constructor
  · intro hi
    obtain ⟨k⟩ := hh.1 hi
    exact ⟨g.symm.trans k⟩
  · intro hi
    have := hh.2 hi
    exact ⟨fun x y => g.symm.injective (Subsingleton.elim _ _)⟩

end PL

section PolyhedralNerve

variable {V E : Type} [LinearOrder V] [AddCommGroup E] [Module ℝ E]

/-- Reaching a nonzero point on the separating hyperplane inside a common pointed cone. -/
theorem nerve_cut {P : Finset V} (C : V → Set E) (N : Set E → Finset (Finset V))
    (hN : ∀ R t, t ∈ N R ↔ t = ∅ ∨ t ⊆ P ∧ ∃ x ∈ R, x ≠ 0 ∧ ∀ v ∈ t, x ∈ C v)
    (hC : ∀ v ∈ P, ∀ x ∈ C v, ∀ y ∈ C v, ∀ r : ℝ, 0 ≤ r → x + r • y ∈ C v)
    (hpt : ∀ v ∈ P, ∀ x ∈ C v, -x ∈ C v → x = 0)
    (R : Set E) (hr : ∀ x ∈ R, ∀ y ∈ R, ∀ r : ℝ, 0 ≤ r → x + r • y ∈ R)
    (f : E →ₗ[ℝ] ℝ) :
    let A := N {x ∈ R | 0 ≤ f x}
    let B := N {x ∈ R | f x ≤ 0}
    A ∪ B = N R ∧ A ∩ B = N {x ∈ R | f x = 0} := by
  classical
  dsimp only
  constructor
  · ext t
    simp only [Finset.mem_union, hN, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> rcases h with he | ⟨hp,x,⟨hrx,_⟩,hn,hx⟩
      all_goals first | exact Or.inl he | exact Or.inr ⟨hp,x,hrx,hn,hx⟩
    · rintro (he | ⟨hp,x,hrx,hn,hx⟩)
      · exact Or.inl (Or.inl he)
      rcases le_total 0 (f x) with h | h
      · exact Or.inl (Or.inr ⟨hp,x,⟨hrx,h⟩,hn,hx⟩)
      · exact Or.inr (Or.inr ⟨hp,x,⟨hrx,h⟩,hn,hx⟩)
  · ext t
    simp only [Finset.mem_inter, hN, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases ht : t = ∅
      · exact Or.inl ht
      obtain ⟨hp,x,⟨hxr,hfx⟩,hx0,hx⟩ := h.1.resolve_left ht
      obtain ⟨_,y,⟨hyr,hfy⟩,hy0,hy⟩ := h.2.resolve_left ht
      right
      by_cases he : f x = 0
      · exact ⟨hp,x,⟨hxr,he⟩,hx0,hx⟩
      by_cases hf : f y = 0
      · exact ⟨hp,y,⟨hyr,hf⟩,hy0,hy⟩
      let r := -(f x) / f y
      have hr0 : 0 ≤ r := by
        exact div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr hfx,hfy⟩)
      have hz (v) (hv : v ∈ t) := hC v (hp hv) x (hx v hv) y (hy v hv) r hr0
      refine ⟨hp,x+r • y,⟨hr x hxr y hyr r hr0, ?_⟩, ?_, hz⟩
      · simp only [map_add,map_smul,smul_eq_mul,r]
        field_simp
        ring
      · intro heq
        obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        have hxy : r • y = -x := (eq_neg_iff_add_eq_zero).mpr (by simpa only [add_comm (r • y) x] using heq)
        have h0 : (0 : E) ∈ C v := by simpa [heq] using hz v hv
        have hneg := hC v (hp hv) 0 h0 y (hy v hv) r hr0
        simp only [zero_add,hxy] at hneg
        exact hx0 (hpt v (hp hv) x (hx v hv) hneg)
    · rintro (rfl | ⟨hp,x,⟨hxr,he⟩,hn,hx⟩)
      · exact ⟨Or.inl rfl,Or.inl rfl⟩
      exact ⟨Or.inr ⟨hp,x,⟨hxr,he.ge⟩,hn,hx⟩,Or.inr ⟨hp,x,⟨hxr,he.le⟩,hn,hx⟩⟩

omit [LinearOrder V] [Module ℝ E] in
theorem nerve_complex {P : Finset V} {C : V → Set E} {N : Set E → Finset (Finset V)}
    (hN : ∀ R t, t ∈ N R ↔ t = ∅ ∨ t ⊆ P ∧ ∃ x ∈ R, x ≠ 0 ∧ ∀ v ∈ t, x ∈ C v)
    (R : Set E) : IsComplex (N R) := by
  refine ⟨(hN _ _).mpr (Or.inl rfl), ?_⟩
  intro s hs t hts
  apply (hN _ _).mpr
  rcases (hN _ _).mp hs with rfl | ⟨hP,x,hR,hx,h⟩
  · exact Or.inl (Finset.subset_empty.mp hts)
  · exact Or.inr ⟨hts.trans hP,x,hR,hx,fun v hv => h v (hts hv)⟩

/-- When both sides meet a cone that is not a subspace, its central section
still contains a direction whose negative lies outside the cone. -/
theorem central_asymmetric (R : Set E)
    (hr : ∀ x ∈ R, ∀ y ∈ R, ∀ r : ℝ, 0 ≤ r → x + r • y ∈ R)
    (f : E →ₗ[ℝ] ℝ) (p n : E) (hp : p ∈ R) (hn : n ∈ R)
    (hfp : 0 < f p) (hfn : f n < 0) (z : E) (hz : z ∈ R) (hneg : -z ∉ R) :
    ∃ w ∈ R, f w = 0 ∧ -w ∉ R := by
  by_cases hz0 : f z = 0
  · exact ⟨z,hz,hz0,hneg⟩
  have move (y : E) (hy : y ∈ R) (hy0 : f y ≠ 0) (h : 0 ≤ -f z / f y) :
      ∃ w ∈ R, f w = 0 ∧ -w ∉ R := by
    let r := -f z / f y
    refine ⟨z+r • y,hr z hz y hy r h,?_,?_⟩
    · simp only [map_add,map_smul,smul_eq_mul,r]
      field_simp
      ring
    · intro hw
      have := hr _ hw y hy r h
      apply hneg
      simpa [neg_add_rev, add_assoc, add_comm, add_left_comm] using this
  rcases lt_or_gt_of_ne hz0 with h | h
  · exact move p hp hfp.ne' (div_nonneg (neg_nonneg.mpr h.le) hfp.le)
  · exact move n hn hfn.ne (div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr h.le,hfn.le⟩))

open Classical in
omit [LinearOrder V] in
theorem common_cover_member {P : Finset V} (C : V → Set E)
    (J : V → Finset (E →ₗ[ℝ] ℝ)) (hc : ∀ v ∈ P, ∀ x, x ∈ C v ↔ ∀ f ∈ J v, 0 ≤ f x)
    (cover : ∀ x, ∃ v ∈ P, x ∈ C v) (R : Set E)
    (nomix : ∀ f ∈ P.biUnion J, ¬ ((∃ x ∈ R, f x < 0) ∧ ∃ x ∈ R, 0 < f x)) :
    ∃ v ∈ P, R ⊆ C v := by
  classical
  let bad := (P.biUnion J).filter (fun f => ∃ y ∈ R, f y < 0)
  let w (f : E →ₗ[ℝ] ℝ) : E := if h : ∃ y ∈ R, f y < 0 then h.choose else 0
  have hw {f} (hf : f ∈ bad) : w f ∈ R ∧ f (w f) < 0 := by
    have h := (Finset.mem_filter.mp hf).2
    simpa only [w,dite_eq_left h] using h.choose_spec
  obtain ⟨v,hv,hs⟩ := cover (∑ f ∈ bad, w f)
  refine ⟨v,hv,fun x hx => (hc _ hv _).mpr ?_⟩
  intro f hf
  by_contra! h
  have hfb : f ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hf⟩,x,hx,h⟩
  have hn {y} (hy : y ∈ R) : f y ≤ 0 := le_of_not_gt (fun hy' =>
    nomix f (Finset.mem_filter.mp hfb).1 ⟨⟨x,hx,h⟩,y,hy,hy'⟩)
  have neg : ∑ g ∈ bad, f (w g) < 0 :=
    Finset.sum_neg' (fun g hg => hn (hw hg).1) ⟨f,hfb,(hw hfb).2⟩
  have hp := (hc v hv _).mp hs f hf
  rw [map_sum] at hp
  exact (not_lt_of_ge hp) neg

/-- A finite pointed polyhedral cover, restricted to any cone containing a
one-sided direction, has acyclic nerve. Cutting by one defining linear form
at a time reduces the claim to nerves with a common cone vertex. -/
theorem polyhedral_nerve_acyclic {P : Finset V} (C : V → Set E) (N : Set E → Finset (Finset V))
    (hN : ∀ R t, t ∈ N R ↔ t = ∅ ∨ t ⊆ P ∧ ∃ x ∈ R, x ≠ 0 ∧ ∀ v ∈ t, x ∈ C v)
    (J : V → Finset (E →ₗ[ℝ] ℝ)) (hc : ∀ v ∈ P, ∀ x, x ∈ C v ↔ ∀ f ∈ J v, 0 ≤ f x)
    (cover : ∀ x, ∃ v ∈ P, x ∈ C v) (hpt : ∀ v ∈ P, ∀ x ∈ C v, -x ∈ C v → x = 0)
    (R : Set E) (h0 : (0 : E) ∈ R)
    (hr : ∀ x ∈ R, ∀ y ∈ R, ∀ r : ℝ, 0 ≤ r → x + r • y ∈ R)
    (hasym : ∃ x ∈ R, -x ∉ R) (i : ℤ) : Subsingleton (homology (N R) i) := by
  classical
  have hC (v) (hv : v ∈ P) (x) (hx : x ∈ C v) (y) (hy : y ∈ C v) (r : ℝ) (hr : 0 ≤ r) :
      x + r • y ∈ C v := by
    apply (hc _ hv _).mpr
    intro f hf
    simpa using add_nonneg ((hc _ hv _).mp hx f hf) (mul_nonneg hr ((hc _ hv _).mp hy f hf))
  let mixed (D : Set E) (f : E →ₗ[ℝ] ℝ) := (∃ x ∈ D, f x < 0) ∧ ∃ x ∈ D, 0 < f x
  let closed (D : Set E) := ∀ x ∈ D, ∀ y ∈ D, ∀ r : ℝ, 0 ≤ r → x + r • y ∈ D
  have go (S : Finset (E →ₗ[ℝ] ℝ)) (D : Set E) (hd0 : (0 : E) ∈ D) (hD : closed D)
      (hn : ∃ x ∈ D, -x ∉ D) (hs : ∀ f ∈ P.biUnion J, mixed D f → f ∈ S) :
      ∀ i : ℤ, Subsingleton (homology (N D) i) := by
    induction S using Finset.induction_on generalizing D with
    | empty =>
      obtain ⟨v,hv,had⟩ := common_cover_member C J hc cover D
        (fun f hf hm => Finset.notMem_empty f (hs f hf hm))
      obtain ⟨z,hz,hneg⟩ := hn
      have hz0 : z ≠ 0 := by rintro rfl; exact hneg (by simpa using hd0)
      apply cone_acyclic (N D) (nerve_complex hN D) v
      intro t ht
      apply (hN _ _).mpr
      rcases (hN _ _).mp ht with rfl | ⟨hP,x,hx,hx0,hm⟩
      · refine Or.inr ⟨Finset.insert_subset hv (Finset.empty_subset _),z,hz,hz0,?_⟩
        intro a ha
        have he : a = v := by simpa using ha
        exact he ▸ had hz
      · exact Or.inr ⟨Finset.insert_subset hv hP,x,hx,hx0,fun a ha =>
          (Finset.mem_insert.mp ha).elim (fun he => he ▸ had hx) (hm a)⟩
    | insert f S hf ih =>
      by_cases hm : mixed D f
      · obtain ⟨⟨n,hnD,hfn⟩,p,hpD,hfp⟩ := hm
        let A := {x ∈ D | 0 ≤ f x}
        let B := {x ∈ D | f x ≤ 0}
        let H := {x ∈ D | f x = 0}
        have step (U : Set E) (hU : U ⊆ D) (hu0 : (0:E) ∈ U) (hcl : closed U)
            (has : ∃ z ∈ U, -z ∉ U) (hfm : ¬ mixed U f) :
            ∀ i : ℤ, Subsingleton (homology (N U) i) := by
          apply ih U hu0 hcl has
          intro g hg hmg
          have mg : mixed D g := ⟨let ⟨x,hx,h⟩ := hmg.1; ⟨x,hU hx,h⟩,
            let ⟨x,hx,h⟩ := hmg.2; ⟨x,hU hx,h⟩⟩
          exact (Finset.mem_insert.mp (hs g hg mg)).resolve_left (fun he => hfm (he ▸ hmg))
        have ca : closed A := by
          intro x hx y hy r h
          exact ⟨hD x hx.1 y hy.1 r h, by simpa using add_nonneg hx.2 (mul_nonneg h hy.2)⟩
        have cb : closed B := by
          intro x hx y hy r h
          exact ⟨hD x hx.1 y hy.1 r h, by simpa using add_nonpos hx.2 (mul_nonpos_of_nonneg_of_nonpos h hy.2)⟩
        have ch : closed H := by
          intro x hx y hy r h
          exact ⟨hD x hx.1 y hy.1 r h, by simp [hx.2,hy.2]⟩
        have ha := step A (fun _ h => h.1) ⟨hd0,by simp⟩ ca
          ⟨p,⟨hpD,hfp.le⟩,fun he => by have := he.2; simp at this; linarith⟩
          (fun h => let ⟨x,hx,h⟩ := h.1; (not_lt_of_ge hx.2) h)
        have hb := step B (fun _ h => h.1) ⟨hd0,by simp⟩ cb
          ⟨n,⟨hnD,hfn.le⟩,fun he => by have := he.2; simp at this; linarith⟩
          (fun h => let ⟨x,hx,h⟩ := h.2; (not_lt_of_ge hx.2) h)
        obtain ⟨z,hz,hz'⟩ := hn
        obtain ⟨w,hw,he,hw'⟩ := central_asymmetric D hD f p n hpD hnD hfp hfn z hz hz'
        have hh := step H (fun _ h => h.1) ⟨hd0,by simp⟩ ch
          ⟨w,⟨hw,he⟩,fun ht => hw' ht.1⟩
          (fun h => let ⟨x,hx,h⟩ := h.1; (not_lt_of_ge hx.2.ge) h)
        obtain ⟨hu,hi⟩ := nerve_cut C N hN hC hpt D hD f
        intro i
        have e := mayer_vietoris_acyclic_union (nerve_complex hN A) (nerve_complex hN B) ha hb i
        change N A ∪ N B = N D at hu
        change N A ∩ N B = N H at hi
        rw [hu,hi] at e
        obtain ⟨e⟩ := e
        have := hh (i-1)
        exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
      · exact ih D hd0 hD hn (fun g hg mg => (Finset.mem_insert.mp (hs g hg mg)).resolve_left
          (fun he => hm (he ▸ mg)))
  exact go _ R h0 hr hasym (fun _ h _ => h) i

/-- The nonzero-intersection nerve of a complete finite cover by pointed
polyhedral cones in real coordinate space has the reduced homology of a sphere. -/
theorem polyhedral_nerve_groups {P : Finset V} {I : Type} [Fintype I]
    (C : V → Set (I → ℝ)) (N : Set (I → ℝ) → Finset (Finset V))
    (hN : ∀ R t, t ∈ N R ↔ t = ∅ ∨ t ⊆ P ∧ ∃ x ∈ R, x ≠ 0 ∧ ∀ v ∈ t, x ∈ C v)
    (J : V → Finset ((I → ℝ) →ₗ[ℝ] ℝ)) (hc : ∀ v ∈ P, ∀ x, x ∈ C v ↔ ∀ f ∈ J v, 0 ≤ f x)
    (cover : ∀ x, ∃ v ∈ P, x ∈ C v) (hpt : ∀ v ∈ P, ∀ x ∈ C v, -x ∈ C v → x = 0) (i : ℤ) :
    (i = (Fintype.card I : ℤ)-1 → Nonempty (homology (N Set.univ) i ≃ₗ[ℤ] ℤ)) ∧
    (i ≠ (Fintype.card I : ℤ)-1 → Subsingleton (homology (N Set.univ) i)) := by
  classical
  let R (T : Finset I) := {x : I → ℝ | ∀ j ∉ T, x j = 0}
  have rz (T) : (0 : I → ℝ) ∈ R T := fun _ _ => rfl
  have rc (T) (x) (hx : x ∈ R T) (y) (hy : y ∈ R T) (r : ℝ) :
      x + r • y ∈ R T := by
    intro j hj
    simp [Pi.add_apply, Pi.smul_apply, hx j hj,hy j hj]
  have hC (v) (hv : v ∈ P) (x) (hx : x ∈ C v) (y) (hy : y ∈ C v) (r : ℝ) (hr : 0 ≤ r) :
      x + r • y ∈ C v := by
    apply (hc _ hv _).mpr
    intro f hf
    simpa using add_nonneg ((hc _ hv _).mp hx f hf) (mul_nonneg hr ((hc _ hv _).mp hy f hf))
  have go (T : Finset I) (i : ℤ) :
      (i = (T.card : ℤ)-1 → Nonempty (homology (N (R T)) i ≃ₗ[ℤ] ℤ)) ∧
      (i ≠ (T.card : ℤ)-1 → Subsingleton (homology (N (R T)) i)) := by
    induction T using Finset.induction_on generalizing i with
    | empty =>
      have he : N (R ∅) = {∅} := by
        ext t
        rw [hN, Finset.mem_singleton]
        refine ⟨fun h => h.elim id ?_, Or.inl⟩
        rintro ⟨_,x,hx,hn,_⟩
        exact False.elim (hn (funext (fun j => hx j (Finset.notMem_empty _))))
      rw [he,Finset.card_empty]
      norm_num only [Nat.cast_zero, zero_sub]
      constructor
      · rintro rfl; exact F1.Sphere.homology_empty_neg1
      · intro hne
        have : IsEmpty ↥(faces ({∅} : Finset (Finset V)) i) := by
          constructor
          rintro ⟨t,ht⟩
          obtain ⟨ht,hcard⟩ := Finset.mem_filter.mp ht
          rw [Finset.mem_singleton.mp ht,Finset.card_empty] at hcard
          omega
        infer_instance
    | insert j T hj ih =>
      let S := insert j T
      let f : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
      let A := {x ∈ R S | 0 ≤ f x}
      let B := {x ∈ R S | f x ≤ 0}
      let e : I → ℝ := Pi.single j 1
      have ej : f e = 1 := by simp [f,e]
      have he : e ∈ R S := by
        intro l hl
        have hlj : l ≠ j := fun h => hl (h ▸ Finset.mem_insert_self ..)
        simp [e,Pi.single_eq_of_ne hlj]
      have hme : -e ∈ R S := fun l hl => by simp [he l hl]
      have ha := polyhedral_nerve_acyclic C N hN J hc cover hpt A ⟨rz _,by simp⟩
        (fun x hx y hy r hr => ⟨rc _ _ hx.1 _ hy.1 _,by simpa using add_nonneg hx.2 (mul_nonneg hr hy.2)⟩)
        ⟨e,⟨he,ej.ge.trans' zero_le_one⟩,fun h => by have hh := h.2; norm_num [ej] at hh⟩
      have hb := polyhedral_nerve_acyclic C N hN J hc cover hpt B ⟨rz _,by simp⟩
        (fun x hx y hy r hr => ⟨rc _ _ hx.1 _ hy.1 _,by simpa using add_nonpos hx.2 (mul_nonpos_of_nonneg_of_nonpos hr hy.2)⟩)
        ⟨-e,⟨hme,by simp [ej]⟩,fun h => by have hh := h.2; norm_num [ej] at hh⟩
      have wall : {x ∈ R S | f x = 0} = R T := by
        ext x
        constructor
        · rintro ⟨hx,hj0⟩ l hl
          by_cases hl' : l = j
          · exact hl' ▸ hj0
          · exact hx l (fun h => hl ((Finset.mem_insert.mp h).resolve_left hl'))
        · intro hx
          exact ⟨fun l hl => hx l (fun h => hl (Finset.mem_insert_of_mem h)),hx j hj⟩
      obtain ⟨hu,hi⟩ := nerve_cut C N hN hC hpt (R S) (fun x hx y hy r _ => rc S x hx y hy r) f
      change N A ∪ N B = N (R S) at hu
      change N A ∩ N B = N {x ∈ R S | f x = 0} at hi
      have eqv := mayer_vietoris_acyclic_union (nerve_complex hN A) (nerve_complex hN B) ha hb i
      rw [hu,hi,wall] at eqv
      obtain ⟨g⟩ := eqv
      have hcard := Finset.card_insert_of_notMem hj
      constructor
      · intro h
        obtain ⟨h⟩ := (ih (i-1)).1 (by omega)
        exact ⟨g.trans h⟩
      · intro h
        have := (ih (i-1)).2 (by omega)
        exact ⟨fun x y => g.injective (Subsingleton.elim _ _)⟩
  have hu : R Finset.univ = Set.univ := Set.eq_univ_of_forall (fun _ j h => False.elim (h (Finset.mem_univ j)))
  rw [← hu]
  simpa only [Finset.card_univ] using go Finset.univ i

end PolyhedralNerve

section Dowker
variable {U : Type} [LinearOrder U]

theorem strip_incidence_intervals (Z : Finset (Finset U)) (hZ : IsComplex Z) (P : Finset U)
    (boxes : ∀ a : Finset U, a.Nonempty → (∃ t ∈ Z, t ∩ P = a) →
      ∃ u : Finset U, a ⊆ u ∧ (∃ v ∈ u, v ∉ a) ∧
        ∀ t, (t ∈ Z ∧ t ∩ P = a) ↔ a ⊆ t ∧ t ⊆ u) (i : ℤ) :
    Nonempty (homology (Z.filter (fun t => Disjoint t P)) i ≃ₗ[ℤ] homology Z i) := by
  classical
  by_cases hall : ∀ t ∈ Z, Disjoint t P
  · have he : Z.filter (fun t => Disjoint t P) = Z := Finset.filter_true_of_mem hall
    rw [he]
    exact ⟨LinearEquiv.refl _ _⟩
  push Not at hall
  obtain ⟨s,hs,hns⟩ := hall
  let projs := Z.image (fun t => t ∩ P)
  obtain ⟨a,ha,hsa,hmax⟩ := F1.Sphere.exists_maximal projs (s ∩ P) (Finset.mem_image_of_mem _ hs)
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp ha
  have han : a.Nonempty := (Finset.not_disjoint_iff_nonempty_inter.mp hns).mono hsa
  have hap : a ⊆ P := he ▸ Finset.inter_subset_right
  obtain ⟨u,hau,⟨v,hvu,hva⟩,hbox⟩ := boxes a han ⟨w,hw,he⟩
  let Y := Z.filter (fun t => ¬ a ⊆ t)
  have hY : IsComplex Y := ⟨Finset.mem_filter.mpr ⟨hZ.1,fun h => han.ne_empty (Finset.subset_empty.mp h)⟩,
    fun t ht b hb => Finset.mem_filter.mpr ⟨hZ.2 t (Finset.mem_filter.mp ht).1 b hb,
      fun h => (Finset.mem_filter.mp ht).2 (h.trans hb)⟩⟩
  have proj {t} (ht : t ∈ Z) (h : a ⊆ t) : t ∩ P = a :=
    (hmax _ (Finset.mem_image_of_mem _ ht) (Finset.subset_inter h hap))
  have diff (t) : t ∈ Z \ Y ↔ a ⊆ t ∧ t ⊆ u := by
    constructor
    · intro h
      obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp h
      have hat : a ⊆ t := by by_contra h; exact hn (Finset.mem_filter.mpr ⟨ht,h⟩)
      exact (hbox _).mp ⟨ht,proj ht hat⟩
    · intro h
      obtain ⟨ht,_⟩ := (hbox _).mpr h
      exact Finset.mem_sdiff.mpr ⟨ht,fun hh => (Finset.mem_filter.mp hh).2 h.1⟩
  have hyboxes (b : Finset U) (hb : b.Nonempty) (h : ∃ t ∈ Y, t ∩ P = b) :
      ∃ u : Finset U, b ⊆ u ∧ (∃ v ∈ u, v ∉ b) ∧
        ∀ t, (t ∈ Y ∧ t ∩ P = b) ↔ b ⊆ t ∧ t ⊆ u := by
    obtain ⟨t,ht,het⟩ := h
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨u,hbu,hv,hb'⟩ := boxes b hb ⟨t,ht,het⟩
    have hba : ¬ a ⊆ b := fun h => hn (h.trans (het ▸ Finset.inter_subset_left))
    refine ⟨u,hbu,hv,fun z => ?_⟩
    constructor
    · exact fun h => (hb' _).mp ⟨(Finset.mem_filter.mp h.1).1,h.2⟩
    · intro h
      obtain ⟨hz,hez⟩ := (hb' _).mpr h
      exact ⟨Finset.mem_filter.mpr ⟨hz, fun ha => hba (hez ▸ Finset.subset_inter ha hap)⟩,hez⟩
  have low : Y.filter (fun t => Disjoint t P) = Z.filter (fun t => Disjoint t P) := by
    ext t
    simp only [Y,Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    intro ha
    obtain ⟨x,hx⟩ := han
    exact Finset.disjoint_left.mp h.2 (ha hx) (hap hx)
  have hlt : Y.card < Z.card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨w,hw,fun h =>
      (Finset.mem_filter.mp h).2 (he ▸ Finset.inter_subset_left)⟩)
  obtain ⟨e⟩ := strip_incidence_intervals Y hY P hyboxes i
  rw [low] at e
  obtain ⟨g⟩ := equiv_of_free_interval hY hZ (Finset.filter_subset ..) a u hau v hvu hva diff i
  exact ⟨e.trans g⟩
termination_by Z.card

/-- Nonempty faces on the first shore have Boolean intervals of compatible
vertices on the other shore. Removing these intervals retracts the incidence
complex to its second shore in integral homology. -/
theorem collapse_incidence (P Q : Finset U) (hd : Disjoint P Q) (r : U → U → Prop)
    (A B Z : Finset (Finset U))
    (ha : ∀ t, t ∈ A ↔ t = ∅ ∨ t ⊆ P ∧ ∃ b ∈ Q, ∀ a ∈ t, r a b)
    (hb : ∀ t, t ∈ B ↔ t = ∅ ∨ t ⊆ Q ∧ ∃ a ∈ P, ∀ b ∈ t, r a b)
    (hz : ∀ t, t ∈ Z ↔ t ⊆ P ∪ Q ∧ t ∩ P ∈ A ∧ t ∩ Q ∈ B ∧
      ∀ a ∈ t ∩ P, ∀ b ∈ t ∩ Q, r a b) (hZ : IsComplex Z) (i : ℤ) :
    Nonempty (homology B i ≃ₗ[ℤ] homology Z i) := by
  classical
  have low : Z.filter (fun t => Disjoint t P) = B := by
    ext t
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨ht,htp⟩
      have h := (hz t).mp ht
      have htq : t ⊆ Q := fun x hx => (Finset.mem_union.mp (h.1 hx)).resolve_left
        (Finset.disjoint_left.mp htp hx)
      simpa [Finset.inter_eq_left.mpr htq] using h.2.2.1
    · intro ht
      have hq : t ⊆ Q := ((hb t).mp ht).elim (fun e => e ▸ Finset.empty_subset _) And.left
      have hu : t ⊆ P ∪ Q := hq.trans Finset.subset_union_right
      have htp : Disjoint t P := hd.symm.mono_left hq
      refine ⟨(hz t).mpr ⟨hu,?_,?_,?_⟩,htp⟩
      · rw [Finset.disjoint_iff_inter_eq_empty.mp htp]
        exact (ha _).mpr (Or.inl rfl)
      · rwa [Finset.inter_eq_left.mpr hq]
      · intro a h
        obtain ⟨h1,h2⟩ := Finset.mem_inter.mp h
        exact False.elim (Finset.disjoint_left.mp htp h1 h2)
  rw [← low]
  apply strip_incidence_intervals Z hZ P _ i
  intro a han hex
  obtain ⟨w,hw,hew⟩ := hex
  obtain ⟨_,haA,_,_⟩ := (hz _).mp hw
  rw [hew] at haA
  obtain ⟨hap,b,hbq,hrb⟩ := ((ha a).mp haA).resolve_left han.ne_empty
  let M := Q.filter (fun y => ∀ x ∈ a, r x y)
  have hmq : M ⊆ Q := Finset.filter_subset _ _
  have ham : Disjoint a M := hd.mono hap hmq
  refine ⟨a ∪ M, Finset.subset_union_left,
    ⟨b,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbq,hrb⟩),fun h =>
      Finset.disjoint_left.mp hd (hap h) hbq⟩,?_⟩
  intro t
  constructor
  · rintro ⟨ht,he⟩
    have h := (hz _).mp ht
    refine ⟨he ▸ Finset.inter_subset_left,?_⟩
    intro y hyt
    rcases Finset.mem_union.mp (h.1 hyt) with hp | hq
    · exact Finset.mem_union_left _ (he ▸ Finset.mem_inter.mpr ⟨hyt,hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,fun x hx =>
        h.2.2.2 x (he ▸ hx) y (Finset.mem_inter.mpr ⟨hyt,hq⟩)⟩)
  · rintro ⟨hat,htu⟩
    have hep : t ∩ P = a := Finset.Subset.antisymm
      (fun y hy => let h := Finset.mem_inter.mp hy
                   (Finset.mem_union.mp (htu h.1)).resolve_right (fun hm => Finset.disjoint_left.mp hd h.2 (hmq hm)))
      (Finset.subset_inter hat hap)
    have hqm : t ∩ Q ⊆ M := fun y hy => let h := Finset.mem_inter.mp hy
      (Finset.mem_union.mp (htu h.1)).resolve_left (fun hpa => Finset.disjoint_left.mp hd (hap hpa) h.2)
    obtain ⟨x,hxa⟩ := han
    refine ⟨(hz t).mpr ⟨htu.trans (Finset.union_subset_union hap hmq),hep ▸ haA,
      (hb _).mpr (Or.inr ⟨Finset.inter_subset_right,x,hap hxa,fun b hb =>
        (Finset.mem_filter.mp (hqm hb)).2 x hxa⟩),?_⟩,hep⟩
    intro v hv b hbt
    exact (Finset.mem_filter.mp (hqm hbt)).2 v (hep ▸ hv)

end Dowker

/-- The two finite incidence complexes have isomorphic integral homology
(Dowker's relation theorem), by elementary interval attachments. -/
theorem dowker_homology {U : Type} [LinearOrder U] (P Q : Finset U) (hd : Disjoint P Q)
    (r : U → U → Prop) (A B : Finset (Finset U))
    (ha : ∀ t, t ∈ A ↔ t = ∅ ∨ t ⊆ P ∧ ∃ b ∈ Q, ∀ a ∈ t, r a b)
    (hb : ∀ t, t ∈ B ↔ t = ∅ ∨ t ⊆ Q ∧ ∃ a ∈ P, ∀ b ∈ t, r a b) (i : ℤ) :
    Nonempty (homology A i ≃ₗ[ℤ] homology B i) := by
  classical
  have cm (P Q : Finset U) (r : U → U → Prop) (X : Finset (Finset U))
      (hX : ∀ t, t ∈ X ↔ t = ∅ ∨ t ⊆ P ∧ ∃ b ∈ Q, ∀ a ∈ t, r a b) : IsComplex X := by
    refine ⟨(hX _).mpr (Or.inl rfl),?_⟩
    intro s hs t ht
    apply (hX _).mpr
    rcases (hX _).mp hs with rfl | ⟨hp,b,hb,h⟩
    · exact Or.inl (Finset.subset_empty.mp ht)
    · exact Or.inr ⟨ht.trans hp,b,hb,fun a ha => h a (ht ha)⟩
  have hA := cm P Q r A ha
  have hB := cm Q P (fun b a => r a b) B hb
  let Z := (P ∪ Q).powerset.filter (fun t => t ∩ P ∈ A ∧ t ∩ Q ∈ B ∧
    ∀ a ∈ t ∩ P, ∀ b ∈ t ∩ Q, r a b)
  have hz (t) : t ∈ Z ↔ t ⊆ P ∪ Q ∧ t ∩ P ∈ A ∧ t ∩ Q ∈ B ∧ ∀ a ∈ t ∩ P, ∀ b ∈ t ∩ Q, r a b := by
    simp only [Z,Finset.mem_filter,Finset.mem_powerset]
  have hZ : IsComplex Z := by
    refine ⟨(hz _).mpr (by simp [hA.1,hB.1]),?_⟩
    intro s hs t ht
    obtain ⟨hu,hp,hq,h⟩ := (hz _).mp hs
    have hp' : t ∩ P ⊆ s ∩ P := fun _ h => Finset.mem_inter.mpr ⟨ht (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
    have hq' : t ∩ Q ⊆ s ∩ Q := fun _ h => Finset.mem_inter.mpr ⟨ht (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
    exact (hz t).mpr ⟨ht.trans hu, hA.2 _ hp _ hp', hB.2 _ hq _ hq',
      fun a ha b hb => h a (hp' ha) b (hq' hb)⟩
  obtain ⟨eb⟩ := collapse_incidence P Q hd r A B Z ha hb hz hZ i
  obtain ⟨ea⟩ := collapse_incidence Q P hd.symm (fun b a => r a b) B A Z hb ha (fun t => by
    rw [hz,Finset.union_comm P Q]
    constructor
    · rintro ⟨hu,hp,hq,h⟩; exact ⟨hu,hq,hp,fun b hb a ha => h a ha b hb⟩
    · rintro ⟨hu,hq,hp,h⟩; exact ⟨hu,hp,hq,fun a ha b hb => h b hb a ha⟩) hZ i
  exact ⟨ea.trans eb.symm⟩

section FacetCover

theorem map_subset_lift {V U : Type} [Fintype V] (f : V ↪ U) (t : Finset U)
    (ht : t ⊆ Finset.univ.map f) : ∃ s : Finset V, s.map f = t := by
  classical
  refine ⟨Finset.univ.filter (fun v => f v ∈ t),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hv).2
  · intro h
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp (ht h)
    exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

/-- The face complex of a complete pointed polyhedral cone cover has sphere
homology when the nonzero cone intersections are detected by common vertices. -/
theorem facet_cover_groups {V : Type} [LinearOrder V] [Fintype V] (G : Finset (Finset V))
    (hG : IsComplex G) {D I : Type} [Fintype D] [LinearOrder D] [Fintype I] (B : D → Finset V)
    (J : D → Finset ((I → ℝ) →ₗ[ℝ] ℝ))
    (hface : ∀ t, t ∈ G ↔ ∃ b, t ⊆ B b)
    (cover : ∀ x, ∃ b, ∀ f ∈ J b, 0 ≤ f x)
    (hpt : ∀ b x, (∀ f ∈ J b, 0 ≤ f x) → (∀ f ∈ J b, 0 ≤ f (-x)) → x = 0)
    (hmeet : ∀ s : Finset D, s.Nonempty →
      ((∃ x : I → ℝ, x ≠ 0 ∧ ∀ b ∈ s, ∀ f ∈ J b, 0 ≤ f x) ↔ ∃ v, ∀ b ∈ s, v ∈ B b))
    (i : ℤ) :
    (i = (Fintype.card I : ℤ)-1 → Nonempty (homology G i ≃ₗ[ℤ] ℤ)) ∧
    (i ≠ (Fintype.card I : ℤ)-1 → Subsingleton (homology G i)) := by
  classical
  let U := V ⊕ₗ D
  let l : V ↪ U := Function.Embedding.inl.trans toLex.toEmbedding
  let r : D ↪ U := Function.Embedding.inr.trans toLex.toEmbedding
  let P := Finset.univ.map l
  let Q := Finset.univ.map r
  have hl (v) : l v ∈ P := Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have hr (b) : r b ∈ Q := Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
  have hd : Disjoint P Q := Finset.disjoint_left.mpr (by
    intro x hx hx'
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,he⟩ := Finset.mem_map.mp hx'
    change Sum.inr b = (Sum.inl v : V ⊕ D) at he
    cases he)
  let Rel (a b : U) : Prop := match ofLex a, ofLex b with
    | Sum.inl v, Sum.inr j => v ∈ B j
    | _, _ => False
  have rel (v b) : Rel (l v) (r b) ↔ v ∈ B b := Iff.rfl
  let A := F11.join G ({∅} : Finset (Finset D))
  have ja (s : Finset V) : F11.joinFace s (∅ : Finset D) = s.map l := by
    simp [F11.joinFace,l,Finset.map_map]
  have memA (t : Finset U) : t ∈ A ↔ ∃ s ∈ G, s.map l = t := by
    simp [A,F11.join,ja]
  have ha (t : Finset U) : t ∈ A ↔ t = ∅ ∨ t ⊆ P ∧ ∃ b ∈ Q, ∀ a ∈ t, Rel a b := by
    rw [memA]
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨b,hb⟩ := (hface s).mp hs
      right
      refine ⟨fun a h => ?_,r b,hr b,?_⟩
      · obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp h
        exact hl v
      · intro a ha
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
        exact (rel _ _).mpr (hb hv)
    · rintro (rfl | ⟨hp,b,hb,h⟩)
      · exact ⟨∅,hG.1,Finset.map_empty _⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨s,rfl⟩ := map_subset_lift l t hp
      exact ⟨s,(hface s).mpr ⟨b,fun v hv => (rel _ _).mp (h _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩))⟩,rfl⟩
  let J' (b : U) := (ofLex b).elim (fun _ => ∅) J
  let C (b : U) := {x : I → ℝ | ∀ f ∈ J' b, 0 ≤ f x}
  let N (R : Set (I → ℝ)) := Q.powerset.filter (fun t => t = ∅ ∨
    ∃ x ∈ R, x ≠ 0 ∧ ∀ b ∈ t, x ∈ C b)
  have hN (R) (t) : t ∈ N R ↔ t = ∅ ∨ t ⊆ Q ∧ ∃ x ∈ R, x ≠ 0 ∧ ∀ b ∈ t, x ∈ C b := by
    simp only [N,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨h,h'|h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h,h'⟩
    · rintro (rfl | ⟨h,h'⟩)
      · exact ⟨Finset.empty_subset _,Or.inl rfl⟩
      · exact ⟨h,Or.inr h'⟩
  have hb (t) : t ∈ N Set.univ ↔ t = ∅ ∨ t ⊆ Q ∧ ∃ a ∈ P, ∀ b ∈ t, Rel a b := by
    rw [hN]
    by_cases ht : t = ∅
    · simp [ht]
    simp only [ht,false_or,Set.mem_univ,true_and]
    apply and_congr_right
    intro hq
    obtain ⟨s,rfl⟩ := map_subset_lift r t hq
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => ht (by simp [he]))
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨v,hv⟩ := (hmeet s hs).mp ⟨x,hx,fun b hb => h (r b) (Finset.mem_map.mpr ⟨b,hb,rfl⟩)⟩
      refine ⟨l v,hl v,?_⟩
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact (rel _ _).mpr (hv b hb)
    · rintro ⟨a,ha,h⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨x,hne,hx⟩ := (hmeet s hs).mpr
        ⟨v,fun b hb => (rel _ _).mp (h _ (Finset.mem_map.mpr ⟨b,hb,rfl⟩))⟩
      refine ⟨x,hne,?_⟩
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact hx b hb
  have hh := polyhedral_nerve_groups C N hN J' (fun _ _ _ => Iff.rfl)
    (fun x => let ⟨b,hb⟩ := cover x; ⟨r b,hr b,hb⟩)
    (fun y hy x h1 h2 => by obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy; exact hpt b x h1 h2) i
  obtain ⟨e⟩ := dowker_homology P Q hd Rel A (N Set.univ) ha hb i
  have iso : F11.SimpIso A G := F11.simpIso_join_empty_right G hG
  obtain ⟨g⟩ := (F11.simpIso_homIso _ _ iso).2 i
  constructor
  · intro h
    obtain ⟨z⟩ := hh.1 h
    exact ⟨(g.symm.trans e).trans z⟩
  · intro h
    have := hh.2 h
    exact ⟨fun x y => (g.symm.trans e).injective (Subsingleton.elim _ _)⟩

end FacetCover

section CompleteFan

/-- A translate sufficiently far along p retains all strict signs of p in
a finite family of linear coordinates. -/
theorem translate_signs {E J : Type} [AddCommGroup E] [Module ℝ E] [Fintype J]
    (g : J → (E →ₗ[ℝ] ℝ)) (p x : E) :
    ∃ K : ℝ, ∀ j, (0 < g j p → 0 < g j (K • p + x)) ∧
      (g j p < 0 → g j (K • p + x) < 0) := by
  classical
  let w := fun j => |g j x / g j p|
  let K := 1 + ∑ j, w j
  refine ⟨K,?_⟩
  intro j
  have hw : w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hn := neg_abs_le (g j x / g j p)
  have hp : 0 < K + g j x / g j p := by dsimp only [w] at hw; dsimp only [K]; linarith
  have he (hne : g j p ≠ 0) : g j (K • p + x) = (K + g j x / g j p) * g j p := by
    simp only [map_add,map_smul,smul_eq_mul]
    field_simp
  exact ⟨fun h => he h.ne' ▸ mul_pos hp h, fun h => he h.ne ▸ mul_neg_of_pos_of_neg hp h⟩

/-- The facet coordinates are dual to the
ray generators, reconstruct every vector, and agree on the supporting face
where two cones meet. -/
theorem complete_fan_isHomologySphere {V D E : Type} [Fintype V] [LinearOrder V]
    [Fintype D] [LinearOrder D] [AddCommGroup E] [Module ℝ E]
    (X : Finset (Finset V)) (m : ℕ) (F : D → Finset V) (u : V → E) (g : D → V → (E →ₗ[ℝ] ℝ))
    (hface : ∀ t, t ∈ X ↔ ∃ b, t ⊆ F b) (hcard : ∀ b, (F b).card = m)
    (hdual : ∀ b, ∀ a ∈ F b, ∀ v ∈ F b, g b v (u a) = if a = v then 1 else 0)
    (hrec : ∀ b x, ∑ a ∈ F b, g b a x • u a = x)
    (hcover : ∀ x, ∃ b, ∀ a ∈ F b, 0 ≤ g b a x)
    (hcom : ∀ b c x, (∀ a ∈ F b, 0 ≤ g b a x) → (∀ a ∈ F c, 0 ≤ g c a x) →
      ∀ a ∈ F b, 0 < g b a x → a ∈ F c) : IsHomologySphere X ((m : ℤ)-1) := by
  classical
  obtain ⟨b₀,_⟩ := hcover 0
  have hX : IsComplex X := ⟨(hface _).mpr ⟨b₀,Finset.empty_subset _⟩,fun t ht s hs =>
    let ⟨b,h⟩ := (hface t).mp ht; (hface s).mpr ⟨b,hs.trans h⟩⟩
  refine ⟨hX,?_⟩
  intro s hs i
  obtain ⟨c₀,hsc⟩ := (hface s).mp hs
  let I := ↥(F c₀ \ s)
  let D' := {c : D // s ⊆ F c}
  let B (c : D') := F c.val \ s
  let p := ∑ a ∈ s, u a
  let pr (x : E) : I → ℝ := fun j => g c₀ j.val x
  let inc : (I → ℝ) →ₗ[ℝ] E := ∑ j : I, (LinearMap.proj j).smulRight (u j.val)
  have inc_apply (x : I → ℝ) : inc x = ∑ j : I, x j • u j.val := by
    simp [inc,LinearMap.sum_apply]
  have ps (c) (hsc' : s ⊆ F c) (v) (hv : v ∈ F c) :
      g c v p = if v ∈ s then 1 else 0 := by
    simp only [p,map_sum]
    simp_rw [Finset.sum_congr rfl (fun a ha => hdual c a (hsc' ha) v hv)]
    simp
  have npos (c) (hsc' : s ⊆ F c) : ∀ v ∈ F c, 0 ≤ g c v p := by
    intro v hv
    rw [ps c hsc' v hv]
    split <;> norm_num
  have incident (c) (hc : ∀ v ∈ F c, 0 ≤ g c v p) : s ⊆ F c := by
    intro a ha
    exact hcom c₀ c p (npos c₀ hsc) hc a (hsc ha) (by simp [ps c₀ hsc a (hsc ha),ha])
  have pr_inc (x : I → ℝ) : pr (inc x) = x := by
    funext j
    simp only [pr,inc_apply,map_sum,map_smul,smul_eq_mul]
    have hh (k : I) : g c₀ j.val (u k.val) = if k = j then 1 else 0 := by
      rw [hdual c₀ k.val (Finset.mem_sdiff.mp k.property).1 j.val (Finset.mem_sdiff.mp j.property).1]
      by_cases h : k = j
      · subst k; simp
      · have hn : k.val ≠ j.val := fun he => h (Subtype.ext he)
        rw [ite_eq_right h,ite_eq_right hn]
    simp [hh]
  have isoCoord (c : D') (v) (hv : v ∈ B c) (x : E) :
      g c.val v (inc (pr x)) = g c.val v x := by
    have hz (a) (ha : a ∈ s) : g c.val v (u a) = 0 := by
      rw [hdual c.val a (c.property ha) v (Finset.mem_sdiff.mp hv).1, ite_eq_right]
      exact fun he => (Finset.mem_sdiff.mp hv).2 (he ▸ ha)
    have he : ∑ j : I, g c₀ j.val x * g c.val v (u j.val) =
        ∑ j ∈ F c₀ \ s, g c₀ j x * g c.val v (u j) := by
      simpa only [Finset.attach_eq_univ] using Finset.sum_attach (F c₀ \ s) (fun a => g c₀ a x * g c.val v (u a))
    have he' : ∑ a ∈ F c₀ \ s, g c₀ a x * g c.val v (u a) =
        ∑ a ∈ F c₀, g c₀ a x * g c.val v (u a) := by
      apply Finset.sum_subset_zero_on_sdiff Finset.sdiff_subset
      all_goals intros; simp_all [Finset.mem_sdiff]
    calc
      g c.val v (inc (pr x)) = ∑ j : I, g c₀ j.val x * g c.val v (u j.val) := by
        simp [inc_apply,pr,map_sum]
      _ = _ := he
      _ = _ := he'
      _ = g c.val v x := by
        simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (g c.val v) (hrec c₀ x)
  have pr_zero (c : D') (x : E) (hx : ∀ v ∈ B c, g c.val v x = 0) : pr x = 0 := by
    funext j
    change g c₀ j.val x = 0
    rw [← hrec c.val x,map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    rw [map_smul,smul_eq_mul]
    by_cases has : a ∈ s
    · rw [hdual c₀ a (hsc has) j.val (Finset.mem_sdiff.mp j.property).1, ite_eq_right, mul_zero]
      exact fun he => (Finset.mem_sdiff.mp j.property).2 (he ▸ has)
    · rw [hx a (Finset.mem_sdiff.mpr ⟨ha,has⟩),zero_mul]
  let J (c : D') := (B c).image fun v => (g c.val v).comp inc
  have memC (c : D') (x : I → ℝ) : (∀ f ∈ J c, 0 ≤ f x) ↔ ∀ v ∈ B c, 0 ≤ g c.val v (inc x) := by
    simp only [J,Finset.forall_mem_image, LinearMap.comp_apply]
  have cov (x : I → ℝ) : ∃ c, ∀ f ∈ J c, 0 ≤ f x := by
    obtain ⟨K,hK⟩ := translate_signs (fun z : D × V => g z.1 z.2) p (inc x)
    obtain ⟨c,hc⟩ := hcover (K • p + inc x)
    have hinc : s ⊆ F c := incident c (fun v hv => le_of_not_gt (fun h =>
      (not_lt_of_ge (hc v hv)) ((hK (c,v)).2 h)))
    let c' : D' := ⟨c,hinc⟩
    refine ⟨c',(memC c' x).mpr ?_⟩
    intro a ha
    obtain ⟨hac,has⟩ := Finset.mem_sdiff.mp ha
    simpa [map_add,map_smul,ps c hinc a hac,has] using hc a hac
  have point (c : D') (x : I → ℝ) (hp : ∀ f ∈ J c, 0 ≤ f x) (hn : ∀ f ∈ J c, 0 ≤ f (-x)) : x = 0 := by
    rw [← pr_inc x]
    apply pr_zero c
    intro v hv
    exact le_antisymm (by simpa using (memC c (-x)).mp hn v hv) ((memC c x).mp hp v hv)
  have meet (S : Finset D') (hn : S.Nonempty) :
      ((∃ x : I → ℝ, x ≠ 0 ∧ ∀ c ∈ S, ∀ f ∈ J c, 0 ≤ f x) ↔ ∃ v, ∀ c ∈ S, v ∈ B c) := by
    obtain ⟨b,hb⟩ := hn
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨K,hK⟩ := translate_signs (fun z : D × V => g z.1 z.2) p (inc x)
      have hp (c) (hc : c ∈ S) (a) (ha : a ∈ F c.val) : 0 ≤ g c.val a (K • p + inc x) := by
        by_cases has : a ∈ s
        · exact ((hK (c.val,a)).1 (by simp [ps c.val c.property a ha,has])).le
        · simpa [ps c.val c.property a ha,has] using (memC c x).mp (h c hc) a (Finset.mem_sdiff.mpr ⟨ha,has⟩)
      have hnon : ∃ v ∈ B b, 0 < g b.val v (inc x) := by
        by_contra! no
        exact hx ((pr_inc x).symm.trans (pr_zero b _ (fun v hv =>
          le_antisymm (no v hv) ((memC b x).mp (h b hb) v hv))))
      obtain ⟨v,hv,hv'⟩ := hnon
      obtain ⟨hvb,hvs⟩ := Finset.mem_sdiff.mp hv
      refine ⟨v,fun c hc => Finset.mem_sdiff.mpr ⟨?_,hvs⟩⟩
      apply hcom b.val c.val _ (hp b hb) (hp c hc) v hvb
      simpa [ps b.val b.property v hvb,hvs] using hv'
    · rintro ⟨v,hv⟩
      have pos (c : D') (hc : c ∈ S) (w) (hw : w ∈ B c) :
          g c.val w (inc (pr (u v))) = if v = w then 1 else 0 := by
        rw [isoCoord c w hw, hdual c.val v (Finset.mem_sdiff.mp (hv c hc)).1 w (Finset.mem_sdiff.mp hw).1]
      refine ⟨pr (u v),fun h => ?_,fun c hc => (memC c _).mpr (fun w hw => ?_)⟩
      · have h' := pos b hb v (hv b hb)
        simp [h] at h'
      · rw [pos c hc w hw]
        split <;> norm_num
  have hf (t) : t ∈ link X s ↔ ∃ c : D', t ⊆ B c := by
    rw [link_mem_union hX]
    constructor
    · rintro ⟨ht,hu⟩
      obtain ⟨c,hc⟩ := (hface _).mp hu
      exact ⟨⟨c,Finset.subset_union_right.trans hc⟩, fun a ha =>
        Finset.mem_sdiff.mpr ⟨hc (Finset.mem_union_left _ ha),Finset.disjoint_left.mp ht ha⟩⟩
    · rintro ⟨c,h⟩
      exact ⟨Finset.disjoint_left.mpr (fun a ha => (Finset.mem_sdiff.mp (h ha)).2),
        (hface _).mpr ⟨c.val,Finset.union_subset (h.trans Finset.sdiff_subset) c.property⟩⟩
  have hh := facet_cover_groups (link X s) (F1.Sphere.isComplex_link X s hX hs) B J hf cov point meet i
  have hc : (Fintype.card I : ℤ) - 1 = (m : ℤ) - 1 - s.card := by
    change ((Fintype.card ↥(F c₀ \ s) : ℕ) : ℤ) - 1 = _
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset hsc]
    have h' := Finset.card_le_card hsc
    have := hcard c₀
    omega
  simpa only [hc] using hh

end CompleteFan

open Classical in
/-- Bijectivity of ray coordinates on nonnegative weights supported on faces
suffices for the integral sphere condition. Purity follows from bijectivity:
the relative interior point of a maximal cone has a neighbourhood in its span. -/
theorem ray_realization_facts {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) {I : Type} [Fintype I] (u : V → (I → ℝ))
    (bij : Function.Bijective (fun w : {w : V → ℝ // (∀ v, 0 ≤ w v) ∧
          (Finset.univ.filter (fun v => w v ≠ 0)) ∈ X} => ∑ v, w.val v • u v)) :
    IsHomologySphere X ((Fintype.card I : ℤ)-1) ∧ ∀ t ∈ X, IsClosed
      {x : I → ℝ | ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧
        (Finset.univ.filter (fun v => w v ≠ 0)) ⊆ t ∧ ∑ v, w v • u v = x} := by
  classical
  let E := I → ℝ
  let D := ↥(facets X)
  let _ : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  let F (c : D) := c.val
  have hF (c : D) : F c ∈ X := (Finset.mem_filter.mp c.property).1
  have hface (t) : t ∈ X ↔ ∃ c, t ⊆ F c := by
    constructor
    · intro h
      obtain ⟨a,ha,hta,hm⟩ := F1.Sphere.exists_maximal X t h
      exact ⟨⟨a,Finset.mem_filter.mpr ⟨ha,fun b hb he => (hm b hb he).symm⟩⟩,hta⟩
    · rintro ⟨c,ht⟩
      exact hX.2 _ (hF c) _ ht
  let extw (c : D) (q : ↥(F c) → ℝ) (v : V) := if h : v ∈ F c then q ⟨v,h⟩ else 0
  let M (c : D) : (↥(F c) → ℝ) →ₗ[ℝ] E := ∑ j : ↥(F c), (LinearMap.proj j).smulRight (u j.val)
  have sumext (c) (q) : ∑ v, extw c q v • u v = M c q := by
    have h := Finset.sum_subset (s₁ := F c) (s₂ := Finset.univ) (Finset.subset_univ _)
      (f := fun v => extw c q v • u v) (by intro v _ hv; simp [extw,hv])
    rw [← h, Finset.sum_subtype (F := (inferInstance : Fintype ↥(F c))) (F c) (fun _ => Iff.rfl)]
    simp [M,LinearMap.sum_apply,extw]
  have member (c) (q) (hn : ∀ j, 0 ≤ q j) :
      (∀ v, 0 ≤ extw c q v) ∧ Finset.univ.filter (fun v => extw c q v ≠ 0) ∈ X := by
    refine ⟨fun v => ?_, hX.2 _ (hF c) _ ?_⟩
    · by_cases h : v ∈ F c <;> simp [extw,h,hn]
    · intro v hv
      by_contra h
      exact (Finset.mem_filter.mp hv).2 (by simp [extw,h])
  have eqcoord (b c : D) (v : ↥(F b) → ℝ) (w : ↥(F c) → ℝ)
      (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j) (h : M b v = M c w) : extw b v = extw c w := by
    exact congrArg Subtype.val (bij.1 (a₁ := ⟨extw b v,member b v hv⟩) (a₂ := ⟨extw c w,member c w hw⟩)
      ((sumext b v).trans (h.trans (sumext c w).symm)))
  have hinj (c) : Function.Injective (M c) := by
    intro x y h
    let z := fun j => max (-x j) (-y j)
    have hh : M c (x+z) = M c (y+z) := by simp only [map_add,h]
    have he := eqcoord c c (x+z) (y+z)
      (fun j => by have := le_max_left (-x j) (-y j); change 0 ≤ x j + max _ _; linarith)
      (fun j => by have := le_max_right (-x j) (-y j); change 0 ≤ y j + max _ _; linarith) hh
    funext j
    have := congrFun he j.val
    simpa [extw,j.property] using this
  choose L hL using fun c => (M c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hinj c))
  have lm (c) (x) : L c (M c x) = x := DFunLike.congr_fun (hL c) x
  let C (c : D) : Set E := {x | M c (L c x) = x ∧ ∀ j, 0 ≤ L c x j}
  have hclosed (c) : IsClosed (C c) := by
    have h := isClosed_eq ((M c).continuous_of_finiteDimensional.comp (L c).continuous_of_finiteDimensional)
      (continuous_id (X := E))
    have h' : IsClosed (⋂ j : ↥(F c), {x : E | 0 ≤ L c x j}) :=
      isClosed_iInter (fun j => isClosed_le continuous_const
        ((continuous_apply j).comp (L c).continuous_of_finiteDimensional))
    have he : C c = {x : E | M c (L c x) = x} ∩ (⋂ j : ↥(F c), {x : E | 0 ≤ L c x j}) := by
      ext x
      simp [C]
    exact he ▸ h.inter h'
  have cover (x : E) : ∃ c, x ∈ C c := by
    obtain ⟨⟨w,hn,hw⟩,he⟩ := bij.2 x
    obtain ⟨c,hc⟩ := (hface _).mp hw
    let q : ↥(F c) → ℝ := fun j => w j.val
    have hext : extw c q = w := by
      funext v
      by_cases h : v ∈ F c
      · simp [q,extw,h]
      · have hv : w v = 0 := by by_contra hn; exact h (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
        simp [extw,h,hv]
    have hx : M c q = x := by rw [← sumext,hext]; exact he
    refine ⟨c,?_⟩
    change M c (L c x) = x ∧ ∀ j, 0 ≤ L c x j
    rw [← hx,lm]
    exact ⟨rfl,fun j => hn j.val⟩
  have surj (b) : Function.Surjective (M b) := by
    let p := M b (fun _ => 1)
    have unique (c) (hc : p ∈ C c) : c = b := by
      have he := eqcoord b c _ (L c p) (fun _ => zero_le_one) hc.2 hc.1.symm
      apply Subtype.ext
      apply Eq.symm
      apply (Finset.mem_filter.mp b.property).2 _ (hF c)
      intro v hv
      change v ∈ F b at hv
      by_contra h
      have hh := congrFun he v
      simp [extw,hv,h] at hh
    let S := (Finset.univ.erase b : Finset D)
    let O := (⋃ c ∈ (S : Set D), C c)ᶜ
    have ho : IsOpen O := (S.finite_toSet.isClosed_biUnion (fun c _ => hclosed c)).isOpen_compl
    have hp : p ∈ O := by
      intro h
      obtain ⟨c,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨hs,hc⟩ := Set.mem_iUnion.mp h
      exact (Finset.mem_erase.mp hs).1 (unique c hc)
    have hsub : O ⊆ (M b).range := by
      intro x hx
      obtain ⟨c,hc⟩ := cover x
      by_cases h : c = b
      · subst c; exact ⟨L b x,hc.1⟩
      · exact False.elim (hx (Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,hc⟩⟩))
    exact LinearMap.range_eq_top.mp ((M b).range.eq_top_of_nonempty_interior'
      ⟨p,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds hp) hsub)⟩)
  have ml (c) (x) : M c (L c x) = x := by
    obtain ⟨q,rfl⟩ := surj c x
    rw [lm]
  let g (c : D) (v : V) : E →ₗ[ℝ] ℝ := if h : v ∈ F c then (LinearMap.proj ⟨v,h⟩).comp (L c) else 0
  have hg (c) {v} (h : v ∈ F c) (x) : g c v x = L c x ⟨v,h⟩ := by simp [g,h]
  have unit (c) (a : ↥(F c)) : M c (Pi.single a 1) = u a.val := by
    simp [M,LinearMap.sum_apply,Pi.single_apply,ite_smul]
  constructor
  · refine complete_fan_isHomologySphere X (Fintype.card I) F u g hface (fun c => ?_) (fun c a ha v hv => ?_)
      (fun c x => ?_) (fun x => ?_) (fun c d x hc hd a ha hp => ?_)
    · have h := (LinearEquiv.ofBijective (M c) ⟨hinj c,surj c⟩).finrank_eq
      simpa [E,Module.finrank_pi] using h
    · rw [hg _ hv,← unit c ⟨a,ha⟩,lm]
      by_cases he : a = v
      · subst v; simp
      · have hne : (⟨v,hv⟩ : ↥(F c)) ≠ ⟨a,ha⟩ := fun h => he (congrArg Subtype.val h).symm
        simp [he]
    · rw [Finset.sum_subtype (F := (inferInstance : Fintype ↥(F c))) (F c) (fun _ => Iff.rfl)]
      simpa [M,LinearMap.sum_apply,g] using ml c x
    · obtain ⟨c,hc⟩ := cover x
      exact ⟨c,fun v hv => (hg c hv x) ▸ hc.2 ⟨v,hv⟩⟩
    · by_contra hn
      have he := eqcoord c d (L c x) (L d x)
        (fun j => (hg c j.property x) ▸ hc j.val j.property)
        (fun j => (hg d j.property x) ▸ hd j.val j.property) ((ml c x).trans (ml d x).symm)
      have hh := congrFun he a
      rw [hg _ ha] at hp
      simp [extw,ha,hn] at hh
      exact (ne_of_gt hp) hh
  · intro t ht
    obtain ⟨c,htc⟩ := (hface _).mp ht
    let H := ⋂ a : ↥(F c \ t), {x : E | g c a.val x = 0}
    have closedH : IsClosed H := isClosed_iInter (fun a =>
      isClosed_eq (g c a.val).continuous_of_finiteDimensional continuous_const)
    convert (hclosed c).inter closedH using 1
    ext x
    change (∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (Finset.univ.filter (fun v => w v ≠ 0)) ⊆ t ∧
      ∑ v, w v • u v = x) ↔ x ∈ C c ∧ x ∈ H
    constructor
    · rintro ⟨w,hn,hw,he⟩
      have hw0 {v} (hv : v ∉ t) : w v = 0 := by
        by_contra hn
        exact hv (hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
      let q : ↥(F c) → ℝ := fun j => w j.val
      have hext : extw c q = w := by
        funext v
        by_cases h : v ∈ F c
        · simp [q,extw,h]
        · simp [extw,h,hw0 (fun hv => h (htc hv))]
      have hx : M c q = x := by rw [← sumext,hext]; exact he
      rw [← hx]
      refine ⟨⟨by rw [lm],fun j => by rw [lm]; exact hn j.val⟩, Set.mem_iInter.mpr ?_⟩
      intro j
      change g c j.val (M c q) = 0
      rw [hg c (Finset.mem_sdiff.mp j.property).1,lm]
      exact hw0 (Finset.mem_sdiff.mp j.property).2
    · rintro ⟨hx,hH⟩
      let w := extw c (L c x)
      refine ⟨w,(member c _ hx.2).1,?_,(sumext c _).trans hx.1⟩
      intro v hv
      have hn := (Finset.mem_filter.mp hv).2
      by_contra hvt
      by_cases hvc : v ∈ F c
      · have h := Set.mem_iInter.mp hH (⟨v,Finset.mem_sdiff.mpr ⟨hvc,hvt⟩⟩ : ↥(F c \ t))
        change g c v x = 0 at h
        rw [hg _ hvc] at h
        exact hn (by simp [w,extw,hvc,h])
      · exact hn (by simp [w,extw,hvc])

open Classical in
theorem sphere_of_ray_realization {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (m : ℕ) (u : V → (Fin m → ℝ))
    (bij : Function.Bijective (fun w : {w : V → ℝ // (∀ v, 0 ≤ w v) ∧
          (Finset.univ.filter (fun v => w v ≠ 0)) ∈ X} => ∑ v, w.val v • u v)) :
    IsHomologySphere X ((m : ℤ)-1) := by simpa only [Fintype.card_fin] using (ray_realization_facts X hX u bij).1

section ParabolicReference
attribute [local instance] F2.coxVertexOrder

open Classical in
/-- The identity-chamber face on the colours outside J has residue of type W_J. -/
theorem parabolic_reference_sphere (Q : CoxFactor) (F : F16.Refl) :
    let outside := (Finset.univ.filter (fun j => InJ Q F j))ᶜ
    let τ := outside.map (⟨fun j => (⟨j, QuotientGroup.mk (1 : Q.G)⟩ : F2.CoxVertex Q.cs),
      fun _ _ h => congrArg Sigma.fst h⟩ : Q.B ↪ F2.CoxVertex Q.cs)
    IsHomologySphere (link (F2.coxeterComplex Q.cs) τ) ((mJ Q F : ℤ)-1) := by
  classical
  let J := Finset.univ.filter (fun j => InJ Q F j)
  let f : Q.B ↪ F2.CoxVertex Q.cs :=
    ⟨fun j => ⟨j, QuotientGroup.mk (1 : Q.G)⟩, fun _ _ h => congrArg Sigma.fst h⟩
  let τ := Jᶜ.map f
  have hs : τ ∈ F2.coxeterComplex Q.cs := by
    apply F2.CoxLinks.mem_of_subset_chamber (w := (1 : Q.G)) Q.cs
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact F2.CoxLinks.mk_mem_chamber Q.cs 1 j
  have he : (Fintype.card Q.B : ℤ) - 1 - τ.card = (mJ Q F : ℤ) - 1 := by
    change (Fintype.card Q.B : ℤ) - 1 - (Jᶜ.map f).card = (J.card : ℤ) - 1
    rw [Finset.card_map, Finset.card_compl]
    have := Finset.card_le_univ J
    omega
  exact he ▸ F1.Sphere.sphere_link _ _ _ (F2.coxeterComplex_isHomologySphere Q.cs) hs

theorem fresh_chamber_labels (W C : Type) [LinearOrder W] [Fintype W] [Fintype C] :
    ∃ (k : ℕ) (incl : W ↪o Fin k) (tag : C → Fin k),
      Function.Injective tag ∧ ∀ c w, tag c ≠ incl w := by
  classical
  let n := Fintype.card W
  let m := Fintype.card C
  let e : W ≃o Fin n := (Fintype.orderIsoFinOfCardEq W rfl).symm
  let incl : W ↪o Fin (n + m) := e.toOrderEmbedding.trans (Fin.castAddOrderEmb m)
  let tag (c : C) : Fin (n + m) := Fin.natAdd n ((Fintype.equivFin C) c)
  refine ⟨n+m, incl, tag, ?_, ?_⟩
  · intro c c' h
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    have hh := congrArg Fin.val h
    change n + ((Fintype.equivFin C) c).val = n + ((Fintype.equivFin C) c').val at hh
    exact Nat.add_left_cancel hh
  · intro c w h
    have hh := congrArg Fin.val h
    change n + ((Fintype.equivFin C) c).val = (e w).val at hh
    have hw := (e w).isLt
    omega

theorem union_images_complex {I A B : Type} [Fintype I] [Nonempty I] [LinearOrder A] [LinearOrder B]
    (X : Finset (Finset A)) (hX : IsComplex X) (f : I → A → B) :
    IsComplex (Finset.univ.biUnion (fun i => X.image (fun t => t.image (f i)))) := by
  classical
  let K := Finset.univ.biUnion (fun i => X.image (fun t => t.image (f i)))
  have mem (s : Finset B) : s ∈ K ↔ ∃ i t, t ∈ X ∧ t.image (f i) = s := by
    simp only [K,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  refine ⟨(mem _).mpr ⟨Classical.choice inferInstance,∅,hX.1,Finset.image_empty _⟩,?_⟩
  intro s hs t ht
  obtain ⟨i,a,ha,rfl⟩ := (mem s).mp hs
  let a' := a.filter (fun v => f i v ∈ t)
  refine (mem _).mpr ⟨i,a',hX.2 _ ha _ (Finset.filter_subset _ _),?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hw).2
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (ht hv)
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hv⟩,rfl⟩

theorem chamber_cones_complex {V : Type} [LinearOrder V] (A : Finset (Finset V)) (hA : IsComplex A)
    (Z : Finset V) (D : V → Finset (Finset V))
    (hd : ∀ z t, t ∈ D z → ∀ s, s ⊆ t → s ∈ D z) :
    IsComplex (A ∪ Z.biUnion (fun z => ((D z) ∩ A).image (insert z))) := by
  classical
  refine ⟨Finset.mem_union_left _ hA.1,?_⟩
  intro t ht s hs
  rcases Finset.mem_union.mp ht with ht | ht
  · exact Finset.mem_union_left _ (hA.2 t ht s hs)
  obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨had,haa⟩ := Finset.mem_inter.mp ha
  have hsa : s.erase z ⊆ a := fun v hv =>
    (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
  by_cases haz : z ∈ s
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr
      ⟨s.erase z,Finset.mem_inter.mpr ⟨hd z a had _ hsa,hA.2 a haa _ hsa⟩,Finset.insert_erase haz⟩⟩)
  · exact Finset.mem_union_left _ (hA.2 a haa s (Finset.erase_eq_of_notMem haz ▸ hsa))

section Radial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Filter Topology

theorem move_inside {C : Set E} (ho : IsOpen C) {x : E} (hx : x ∈ C) (v : E) :
    ∃ a : ℝ, 0 < a ∧ x - a • v ∈ C := by
  have ht : Tendsto (fun a : ℝ => x - a • v) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.sub (continuous_id.smul continuous_const)).tendsto' _ _ (by simp))
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  exact (hpos.and (ht.eventually (ho.mem_nhds hx))).exists

theorem interior_add_boundary {C : Set E} (ho : IsOpen C) (hc : Convex ℝ C)
    (hscale : ∀ {x}, x ∈ C → ∀ a : ℝ, 0 < a → a • x ∈ C)
    {p y : E} (hp : p ∈ C) (hy : y ∈ closure C) : p+y ∈ C := by
  have h := hc.combo_interior_closure_mem_interior (ho.interior_eq.symm ▸ hp) hy
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [ho.interior_eq,← smul_add] at h
  have := hscale h 2 (by norm_num)
  simpa [smul_smul] using this

theorem radial_unique {C : Set E} (ho : IsOpen C) (hc : Convex ℝ C)
    (hs : ∀ {x}, x ∈ C → ∀ a : ℝ, 0 < a → a • x ∈ C) {p : E} (hp : p ∈ C)
    (a b : ℝ) (y z : E) (hy : y ∈ closure C) (hy' : y ∉ C)
    (hz : z ∈ closure C) (hz' : z ∉ C) (he : a • p + y = b • p + z) : a = b ∧ y = z := by
  have less (a b : ℝ) (y z : E) (hab : b < a) (hy : y ∈ closure C)
      (hz : z ∉ C) (he : a • p + y = b • p + z) : False := by
    apply hz
    have h := interior_add_boundary ho hc hs (hs hp (a-b) (sub_pos.mpr hab)) hy
    convert h using 1
    rw [sub_smul]
    calc
      z = a • p + y - b • p := by rw [he]; abel
      _ = _ := by abel
  have h : a = b := le_antisymm (le_of_not_gt (fun h => less a b y z h hy hz' he))
    (le_of_not_gt (fun h => less b a z y h hz hy' he.symm))
  subst a
  exact ⟨rfl,add_left_cancel he⟩

/-- Each point of a proper open convex cone decomposes uniquely along a
chosen interior ray and the boundary. The zero boundary point is allowed. -/
theorem radial_boundary {C : Set E} (ho : IsOpen C) (hc : Convex ℝ C) (h0 : (0:E) ∉ C)
    (hs : ∀ {x}, x ∈ C → ∀ a : ℝ, 0 < a → a • x ∈ C) {p x : E} (hp : p ∈ C) (hx : x ∈ C) :
    ∃ a : ℝ, 0 < a ∧ x - a • p ∈ closure C ∧ x - a • p ∉ C := by
  let T := {a : ℝ | x - a • p ∈ closure C}
  have tc : IsClosed T := isClosed_closure.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨d,hd,hdf⟩ := move_inside ho hx p
  have hdt : d ∈ T := subset_closure hdf
  obtain ⟨e,he,hef⟩ := move_inside ho hp x
  have hpos : 0 < e⁻¹ := inv_pos.mpr he
  have high : e⁻¹ • p - x ∈ C := by
    simpa [smul_sub,smul_smul,he.ne'] using hs hef _ hpos
  have bound : BddAbove T := by
    refine ⟨e⁻¹, fun a ha => le_of_not_gt ?_⟩
    intro h
    have htop := interior_add_boundary ho hc hs (hs hp _ (sub_pos.mpr h)) (subset_closure high)
    have heq : (a-e⁻¹) • p + (e⁻¹ • p - x) = a • p - x := by rw [sub_smul]; abel
    rw [heq] at htop
    have := interior_add_boundary ho hc hs htop ha
    apply h0
    convert this using 1
    abel
  let a := sSup T
  have ha : a ∈ T := tc.csSup_mem ⟨d,hdt⟩ bound
  refine ⟨a,hd.trans_le (le_csSup bound hdt),ha,?_⟩
  intro hin
  obtain ⟨t,ht,h⟩ := move_inside ho hin p
  have hat : a+t ∈ T := by
    change x - (a+t) • p ∈ closure C
    rw [add_smul]
    simpa [sub_sub] using subset_closure h
  exact (not_lt_of_ge (le_csSup bound hat)) (lt_add_of_pos_right a ht)

open Classical in
/-- Fill complementary open convex cones by one vertex each. A boundary
chart supplies the old faces on the boundary of a chamber. The radial
decomposition proves injectivity and surjectivity of the completed ray map. -/
theorem fill_convex_chambers {V : Type} [LinearOrder V] [Fintype V]
    (A : Finset (Finset V)) (Z : Finset V) (B : V → Finset (Finset V)) (u : V → E)
    (C : V → Set E) (hB : ∀ z ∈ Z, B z ⊆ A) (fresh : ∀ z ∈ Z, ∀ t ∈ A, z ∉ t)
    (op : ∀ z ∈ Z, IsOpen (C z)) (cv : ∀ z ∈ Z, Convex ℝ (C z))
    (zero : ∀ z ∈ Z, (0:E) ∉ C z) (pt : ∀ z ∈ Z, u z ∈ C z)
    (sc : ∀ z ∈ Z, ∀ {x}, x ∈ C z → ∀ a : ℝ, 0 < a → a • x ∈ C z)
    (sep : ∀ z ∈ Z, ∀ v ∈ Z, ∀ x ∈ C z, x ∈ C v → z = v) :
    let supp := fun w : V → ℝ => Finset.univ.filter (fun v => w v ≠ 0)
    let val := fun w : V → ℝ => ∑ v, w v • u v
    let region := fun (K : Finset (Finset V)) (x : E) => ∃ w : V → ℝ,
      (∀ v, 0 ≤ w v) ∧ supp w ∈ K ∧ val w = x
    (∀ x, (∃ z ∈ Z, x ∈ C z) ↔ ¬ region A x) →
    (∀ z ∈ Z, ∀ x, region (B z) x ↔ x ∈ closure (C z) ∧ x ∉ C z) →
    (∀ v w : V → ℝ, (∀ j, 0 ≤ v j) → supp v ∈ A → (∀ j, 0 ≤ w j) → supp w ∈ A →
      val v = val w → v = w) →
    Function.Bijective (fun w : {w : V → ℝ // (∀ v, 0 ≤ w v) ∧
        supp w ∈ A ∪ Z.biUnion (fun z => (B z).image (insert z))} => val w.val) := by
  classical
  intro supp val region cover bd inj
  let pos (w : V → ℝ) := ∀ i, 0 ≤ w i
  have smem (w : V → ℝ) (v) : v ∈ supp w ↔ w v ≠ 0 := by simp [supp]
  have upd (w : V → ℝ) (z : V) (a : ℝ) :
      val (Function.update w z a) = a • u z + val (Function.update w z 0) := by
    change ∑ j, Function.update w z a j • u j = a • u z + ∑ j, Function.update w z 0 j • u j
    rw [← Finset.add_sum_erase (Finset.univ : Finset V) _ (Finset.mem_univ z)]
    conv_rhs => rw [← Finset.add_sum_erase (Finset.univ : Finset V)
      (fun j => Function.update w z 0 j • u j) (Finset.mem_univ z)]
    simp only [Function.update_self,zero_smul,zero_add,add_right_inj]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have oldval (w : V → ℝ) (z) : val w = w z • u z + val (Function.update w z 0) := by
    simpa using upd w z (w z)
  have upos {w : V → ℝ} (h : pos w) (z) (a : ℝ) (ha : 0 ≤ a) : pos (Function.update w z a) := by
    intro j
    by_cases hj : j = z
    · subst j; simpa using ha
    · simpa [Function.update_of_ne hj] using h j
  have suppl (w : V → ℝ) (z) {a : ℝ} (ha : a ≠ 0) :
      supp (Function.update w z a) = insert z (supp w) := by
    ext j
    by_cases h : j = z <;> simp [smem,Function.update_of_ne,h,ha]
  have supzero (w : V → ℝ) (z) : supp (Function.update w z 0) = (supp w).erase z := by
    ext j
    by_cases h : j = z <;> simp [smem,Function.update_of_ne,h]
  let Δ := A ∪ Z.biUnion (fun z => (B z).image (insert z))
  have decode (w : V → ℝ) (hw : pos w) (ht : supp w ∈ Δ) :
      supp w ∈ A ∨ ∃ z ∈ Z, 0 < w z ∧ supp (Function.update w z 0) ∈ B z ∧ val w ∈ C z := by
    rcases Finset.mem_union.mp ht with h | h
    · exact Or.inl h
    obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp h
    have hzs := fresh z hz s (hB z hz hs)
    have hzw : z ∈ supp w := he ▸ Finset.mem_insert_self ..
    have hwz := lt_of_le_of_ne (hw z) ((smem w z).mp hzw).symm
    have hb : supp (Function.update w z 0) ∈ B z := by
      rwa [supzero,← he,Finset.erase_insert hzs]
    have hy := (bd z hz _).mp ⟨_,upos hw z 0 le_rfl,hb,rfl⟩
    right
    refine ⟨z,hz,hwz,hb,?_⟩
    rw [oldval w z]
    exact interior_add_boundary (op z hz) (cv z hz) (sc z hz) (sc z hz (pt z hz) _ hwz) hy.1
  constructor
  · rintro ⟨v,hv,ht⟩ ⟨w,hw,hs⟩ he
    change val v = val w at he
    apply Subtype.ext
    rcases decode v hv ht with ha | ⟨z,hz,hvz,hvB,hvC⟩ <;>
      rcases decode w hw hs with hb | ⟨q,hq,hwq,hwB,hwC⟩
    · exact inj _ _ hv ha hw hb he
    · exact False.elim ((cover _).mp ⟨q,hq,hwC⟩ ⟨v,hv,ha,he⟩)
    · exact False.elim ((cover _).mp ⟨z,hz,hvC⟩ ⟨w,hw,hb,he.symm⟩)
    · have hqz := sep z hz q hq _ hvC (he ▸ hwC)
      subst q
      have hy := (bd z hz _).mp ⟨_,upos hv z 0 le_rfl,hvB,rfl⟩
      have hy' := (bd z hz _).mp ⟨_,upos hw z 0 le_rfl,hwB,rfl⟩
      obtain ⟨h1,h2⟩ := radial_unique (op z hz) (cv z hz) (sc z hz) (pt z hz) _ _ _ _
        hy.1 hy.2 hy'.1 hy'.2 ((oldval v z).symm.trans (he.trans (oldval w z)))
      have hu := inj _ _ (upos hv z 0 le_rfl) (hB z hz hvB) (upos hw z 0 le_rfl) (hB z hz hwB) h2
      funext j
      by_cases h : j = z
      · exact h ▸ h1
      · simpa [Function.update_of_ne h] using congrFun hu j
  · intro x
    by_cases h : region A x
    · obtain ⟨w,hw,ht,he⟩ := h
      exact ⟨⟨w,hw,Finset.mem_union_left _ ht⟩,he⟩
    obtain ⟨z,hz,hx⟩ := (cover x).mpr h
    obtain ⟨a,ha,hy,hy'⟩ := radial_boundary (op z hz) (cv z hz) (zero z hz) (sc z hz) (pt z hz) hx
    obtain ⟨w,hw,hs,he⟩ := (bd z hz _).mpr ⟨hy,hy'⟩
    have hz0 : w z = 0 := not_ne_iff.mp (fun hh => fresh z hz _ (hB z hz hs) ((smem w z).mpr hh))
    refine ⟨⟨Function.update w z a,upos hw z a ha.le,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨z,hz,Finset.mem_image.mpr ⟨supp w,hs,(suppl w z ha.ne').symm⟩⟩)⟩,?_⟩
    change val (Function.update w z a) = x
    rw [upd,← hz0,Function.update_eq_self,he]
    abel

end Radial

section ChamberRegions
open Filter Topology
variable {V E : Type} [Fintype V] [LinearOrder V] [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem fan_chamber_regions (K A : Finset (Finset V)) (hK : IsComplex K) (hA : IsComplex A) (hAK : A ⊆ K)
    (u : V → E) :
    let supp := fun w : V → ℝ => Finset.univ.filter (fun v => w v ≠ 0)
    let val := fun w : V → ℝ => ∑ v, w v • u v
    let region := fun (X : Finset (Finset V)) (x : E) => ∃ w : V → ℝ,
      (∀ v, 0 ≤ w v) ∧ supp w ∈ X ∧ val w = x
    let O := {x | ¬ region A x}
    Function.Bijective (fun w : {w : V → ℝ // (∀ v,0 ≤ w v) ∧ supp w ∈ K} => val w.val) →
    (∀ t ∈ K, IsClosed {x | ∃ w, (∀ v,0 ≤ w v) ∧ supp w ⊆ t ∧ val w = x}) →
    (∀ x ∈ O, Convex ℝ (connectedComponentIn O x)) →
    ∃ (H : Finset (Set E)) (B : Set E → Finset (Finset V)),
      (∀ x, x ∈ O ↔ ∃ C ∈ H, x ∈ C) ∧
      (∀ C ∈ H, ∀ D ∈ H, ∀ x ∈ C, x ∈ D → C = D) ∧
      (∀ C ∈ H, C.Nonempty ∧ IsOpen C ∧ Convex ℝ C ∧ (0:E) ∉ C ∧
        (∀ x ∈ C, ∀ a : ℝ, 0 < a → a • x ∈ C) ∧ B C ⊆ A ∧
        (∀ t ∈ B C, ∀ s, s ⊆ t → s ∈ B C) ∧
        ∀ x, region (B C) x ↔ x ∈ closure C ∧ x ∉ C) := by
  classical
  intro supp val region O bij closedF convexO
  let F (t : Finset V) := {x : E | ∃ w, (∀ v,0 ≤ w v) ∧ supp w ⊆ t ∧ val w = x}
  let R (t : Finset V) := {x : E | ∃ w, (∀ v,0 ≤ w v) ∧ supp w = t ∧ val w = x}
  let wt (t : Finset V) (j : V) : ℝ := if j ∈ t then 1 else 0
  let center (t : Finset V) := val (wt t)
  have smem (w : V → ℝ) (j) : j ∈ supp w ↔ w j ≠ 0 := by simp [supp]
  have center_mem (t) : center t ∈ R t := by
    refine ⟨wt t,fun j => by simp [wt]; positivity,?_,rfl⟩
    ext j
    by_cases h : j ∈ t <;> simp [smem,wt,h]
  have linear (a b : ℝ) (v w : V → ℝ) :
      val (fun j => a * v j + b * w j) = a • val v + b • val w := by
    simp [val,Finset.smul_sum,add_smul,mul_smul,Finset.sum_add_distrib]
  have pre (t) : IsPreconnected (R t) := by
    apply Convex.isPreconnected
    rintro _ ⟨v,hv,hs,rfl⟩ _ ⟨w,hw,ht,rfl⟩ a b ha hb he
    refine ⟨_,fun j => add_nonneg (mul_nonneg ha (hv j)) (mul_nonneg hb (hw j)),?_,linear a b v w⟩
    ext j
    rw [smem]
    by_cases hj : j ∈ t
    · have h1 := lt_of_le_of_ne (hv j) ((smem v j).mp (hs ▸ hj)).symm
      have h2 := lt_of_le_of_ne (hw j) ((smem w j).mp (ht ▸ hj)).symm
      have : 0 < a * v j + b * w j := by
        rcases ha.eq_or_lt with rfl | hp
        · have hb' : 0 < b := by linarith
          simpa using mul_pos hb' h2
        · exact add_pos_of_pos_of_nonneg (mul_pos hp h1) (mul_nonneg hb h2.le)
      simp [hj,this.ne']
    · have hv0 : v j = 0 := not_ne_iff.mp (fun h => hj (hs ▸ (smem v j).mpr h))
      have hw0 : w j = 0 := not_ne_iff.mp (fun h => hj (ht ▸ (smem w j).mpr h))
      simp [hj,hv0,hw0]
  have cl (t) (ht : t ∈ K) : closure (R t) = F t := by
    apply Set.Subset.antisymm (closure_minimal (fun x h => by
      obtain ⟨w,hp,hs,he⟩ := h
      exact ⟨w,hp,hs ▸ Finset.Subset.rfl,he⟩) (closedF t ht))
    rintro _ ⟨w,hp,hs,rfl⟩
    have hlim : Tendsto (fun a : ℝ => val w + a • center t) (𝓝[>] 0) (𝓝 (val w)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp [val]))
    apply mem_closure_of_tendsto hlim
    · have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
      filter_upwards [hpos] with a ha
      let w' := fun j => 1 * w j + a * wt t j
      refine ⟨w',fun j => by dsimp [w',wt]; split <;> nlinarith [hp j],?_,?_⟩
      · ext j
        rw [smem]
        by_cases hj : j ∈ t
        · have : 0 < w' j := by simpa [w',wt,hj] using add_pos_of_nonneg_of_pos (hp j) ha
          simp [hj,this.ne']
        · have hw0 : w j = 0 := not_ne_iff.mp (fun h => hj (hs ((smem w j).mpr h)))
          simp [w',wt,hj,hw0]
      · simpa [w',center] using linear 1 a w (wt t)
  have old : {x | region A x} = ⋃ t ∈ (A : Set (Finset V)), F t := by
    ext x
    constructor
    · rintro ⟨w,hp,ht,he⟩
      exact Set.mem_iUnion.mpr ⟨supp w,Set.mem_iUnion.mpr ⟨ht,w,hp,Finset.Subset.rfl,he⟩⟩
    · intro h
      obtain ⟨t,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨ht,w,hp,hs,he⟩ := Set.mem_iUnion.mp h
      exact ⟨w,hp,hA.2 t ht _ hs,he⟩
  have op : IsOpen O := by
    change IsOpen {x | region A x}ᶜ
    rw [old]
    exact (A.finite_toSet.isClosed_biUnion (fun t ht => closedF t (hAK ht))).isOpen_compl
  have uniq (w v : V → ℝ) (hw : ∀ j,0 ≤ w j) (ht : supp w ∈ K)
      (hv : ∀ j,0 ≤ v j) (hs : supp v ∈ K) (he : val w = val v) : w = v :=
    congrArg Subtype.val (bij.1 (a₁ := ⟨w,hw,ht⟩) (a₂ := ⟨v,hv,hs⟩) he)
  let N := K \ A
  have subO {t} (ht : t ∈ N) : R t ⊆ O := by
    rintro _ ⟨w,hp,hs,rfl⟩ ⟨v,hv,hva,he⟩
    have he' := uniq v w hv (hAK hva) hp (hs ▸ (Finset.mem_sdiff.mp ht).1) he
    exact (Finset.mem_sdiff.mp ht).2 (hs ▸ he' ▸ hva)
  have has_face {x} (hx : x ∈ O) : ∃ t ∈ N, x ∈ R t := by
    obtain ⟨⟨w,hn,hs⟩,he⟩ := bij.2 x
    exact ⟨supp w,Finset.mem_sdiff.mpr ⟨hs,fun ha => hx ⟨w,hn,ha,he⟩⟩,w,hn,rfl,he⟩
  let comp (t) := connectedComponentIn O (center t)
  let H := N.image comp
  let parts (C : Set E) := N.filter (fun t => comp t = C)
  let B (C : Set E) := A.filter (fun s => ∃ t ∈ parts C, s ⊆ t)
  have piece {t} (ht : t ∈ N) : R t ⊆ comp t := (pre t).subset_connectedComponentIn (center_mem t) (subO ht)
  have same {C} (hc : C ∈ H) {x} (hx : x ∈ C) : connectedComponentIn O x = C := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hc
    exact (connectedComponentIn_eq hx).symm
  have unionC {C} (hc : C ∈ H) : C = ⋃ t ∈ (parts C : Set (Finset V)), R t := by
    ext x
    constructor
    · intro hx
      have ho : x ∈ O := by
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hc
        exact connectedComponentIn_subset _ _ hx
      obtain ⟨t,ht,hx'⟩ := has_face ho
      have he : comp t = C := (connectedComponentIn_eq (piece ht hx')).trans (same hc hx)
      exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨ht,he⟩,hx'⟩⟩
    · intro h
      obtain ⟨t,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨ht,hx⟩ := Set.mem_iUnion.mp h
      exact (Finset.mem_filter.mp ht).2 ▸ piece (Finset.mem_filter.mp ht).1 hx
  have closedC {C} (hc : C ∈ H) : closure C = ⋃ t ∈ (parts C : Set (Finset V)), F t := by
    conv_lhs => rw [unionC hc,(parts C).finite_toSet.closure_biUnion]
    exact Set.iUnion_congr (fun t => Set.iUnion_congr (fun ht =>
      cl t (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1))
  have inH (x) : x ∈ O ↔ ∃ C ∈ H, x ∈ C := by
    constructor
    · intro hx
      obtain ⟨t,ht,hx'⟩ := has_face hx
      exact ⟨comp t,Finset.mem_image_of_mem _ ht,piece ht hx'⟩
    · rintro ⟨C,hc,hx⟩
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hc
      exact connectedComponentIn_subset O _ hx
  have equal {C D} (hc : C ∈ H) (hd : D ∈ H) {x} (hx : x ∈ C) (hx' : x ∈ D) : C = D :=
    (same hc hx).symm.trans (same hd hx')
  have zero_old : region A 0 := by
    refine ⟨0,fun _ => le_rfl,?_,?_⟩
    · simpa [supp] using hA.1
    · simp [val]
  refine ⟨H,B,inH,fun _ h _ h' _ hx hx' => equal h h' hx hx',?_⟩
  intro C hc
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hc
  have ho : IsOpen C := he ▸ op.connectedComponentIn
  have hcent : center t ∈ O := subO ht (center_mem t)
  refine ⟨⟨center t,he ▸ piece ht (center_mem t)⟩,ho,he ▸ convexO _ hcent,
    fun hz => (inH 0).mpr ⟨C,hc,hz⟩ zero_old,?_,Finset.filter_subset ..,?_,?_⟩
  · intro x hx a ha
    have ho := (inH x).mpr ⟨C,hc,hx⟩
    obtain ⟨s,hs,w,hw,hsw,hew⟩ := has_face ho
    have hxR : x ∈ R s := ⟨w,hw,hsw,hew⟩
    have hC := equal (Finset.mem_image_of_mem comp hs) hc (piece hs hxR) hx
    rw [← hC]
    apply piece hs
    refine ⟨fun j => a * w j,fun j => mul_nonneg ha.le (hw j),?_,?_⟩
    · rw [← hsw]
      ext j; simp [smem,ha.ne']
    · simp [val,← hew,Finset.smul_sum,smul_smul]
  · intro s hs r hrs
    obtain ⟨hs,⟨t,ht,hst⟩⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hA.2 _ hs _ hrs,t,ht,hrs.trans hst⟩
  · intro x
    constructor
    · rintro ⟨w,hw,hs,he⟩
      obtain ⟨hA',t,ht,hsub⟩ := Finset.mem_filter.mp hs
      refine ⟨?_,fun h => (inH x).mpr ⟨C,hc,h⟩ ⟨w,hw,hA',he⟩⟩
      rw [closedC hc]
      exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ht,w,hw,hsub,he⟩⟩
    · rintro ⟨hx,hnot⟩
      have oldx : region A x := by
        by_contra hn
        obtain ⟨D,hd,hdx⟩ := (inH x).mp hn
        have hop : IsOpen D := by
          obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hd
          exact op.connectedComponentIn
        obtain ⟨y,hyD,hyC⟩ := (mem_closure_iff.mp hx) D hop hdx
        exact hnot (equal hd hc hyD hyC ▸ hdx)
      obtain ⟨w,hw,hwA,he⟩ := oldx
      rw [closedC hc] at hx
      obtain ⟨t,h⟩ := Set.mem_iUnion.mp hx
      obtain ⟨ht,v,hv,hsub,hv'⟩ := Set.mem_iUnion.mp h
      have htk := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
      have hkst : supp v ∈ K := by
        exact hK.2 t htk _ hsub
      have hEq := uniq w v hw (hAK hwA) hv hkst (he.trans hv'.symm)
      exact ⟨w,hw,Finset.mem_filter.mpr ⟨hwA,t,ht,hEq ▸ hsub⟩,he⟩

end ChamberRegions

section RelabelRays
variable {V W E : Type} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    [AddCommGroup E] [Module ℝ E]

open Classical in
theorem relabel_ray_weights (inc : V ↪ W) (u : V → E) (v : W → E)
    (hu : ∀ a, v (inc a) = u a) (X : Finset (Finset V)) :
    let A := X.image (fun t => t.image inc)
    let old := {w : V → ℝ // (∀ a, 0 ≤ w a) ∧ Finset.univ.filter (fun a => w a ≠ 0) ∈ X}
    let new := {w : W → ℝ // (∀ a, 0 ≤ w a) ∧ Finset.univ.filter (fun a => w a ≠ 0) ∈ A}
    ∃ e : new ≃ old, ∀ w : new, ∑ j, w.val j • v j = ∑ a, (e w).val a • u a := by
  classical
  intro A old new
  let suppV (w : V → ℝ) := Finset.univ.filter (fun a => w a ≠ 0)
  let suppW (w : W → ℝ) := Finset.univ.filter (fun a => w a ≠ 0)
  let S := Finset.univ.image inc
  have im (t : Finset V) (a : V) : inc a ∈ t.image inc ↔ a ∈ t := by
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
      exact inc.injective he ▸ hb
    · exact Finset.mem_image_of_mem _
  have hv (w : new) : (suppV (fun a => w.val (inc a))) ∈ X ∧ ∀ j ∉ S, w.val j = 0 := by
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp w.property.2
    have hsup : suppV (fun a => w.val (inc a)) = t := by
      ext a
      change a ∈ Finset.univ.filter _ ↔ _
      rw [← im t a,he]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨hsup ▸ ht,?_⟩
    intro j hj
    by_contra h
    have hmem : j ∈ Finset.univ.filter (fun v => w.val v ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩
    rw [← he] at hmem
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hmem
    exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let pull (w : new) : old := ⟨fun a => w.val (inc a),fun a => w.property.1 _,(hv w).1⟩
  have hi : Function.Injective pull := by
    intro w z h
    apply Subtype.ext
    funext j
    by_cases hS : j ∈ S
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hS
      exact congrFun (congrArg Subtype.val h) a
    · rw [(hv w).2 _ hS,(hv z).2 _ hS]
  have hs : Function.Surjective pull := by
    intro w
    let z (j : W) := if h : ∃ a, inc a = j then w.val h.choose else 0
    have hz (a : V) : z (inc a) = w.val a := by
      have h : ∃ b, inc b = inc a := ⟨a,rfl⟩
      simp only [z,dite_eq_left h,inc.injective h.choose_spec]
    have hpos (j) : 0 ≤ z j := by
      dsimp [z]
      split
      · exact w.property.1 _
      · exact le_rfl
    have hsup : (suppV w.val).image inc = suppW z := by
      ext j
      by_cases h : ∃ a, inc a = j
      · obtain ⟨a,rfl⟩ := h
        simp only [im,suppV,suppW,Finset.mem_filter,
          Finset.mem_univ,true_and,hz]
      · constructor
        · intro h'
          obtain ⟨a,_,he⟩ := Finset.mem_image.mp h'
          exact False.elim (h ⟨a,he⟩)
        · intro hz
          exact False.elim ((Finset.mem_filter.mp hz).2 (by simp only [z,dite_eq_right h]))
    refine ⟨⟨z,hpos,Finset.mem_image.mpr ⟨suppV w.val,w.property.2,hsup⟩⟩,?_⟩
    exact Subtype.ext (funext hz)
  refine ⟨Equiv.ofBijective pull ⟨hi,hs⟩,?_⟩
  intro w
  change ∑ j, w.val j • v j = ∑ a, w.val (inc a) • u a
  rw [← Finset.sum_subset (Finset.subset_univ S) (f := fun j => w.val j • v j)
    (by intro j _ hj; simp [(hv w).2 j hj])]
  simp [S,Finset.sum_image inc.injective.injOn,hu]

end RelabelRays

open Classical in
theorem convex_complement_completion {W I : Type} [Fintype W] [LinearOrder W] [Fintype I]
    (K A : Finset (Finset W)) (hK : IsComplex K) (hA : IsComplex A) (hAK : A ⊆ K)
    (u : W → (I → ℝ))
    (bij : Function.Bijective (fun w : {w : W → ℝ // (∀ a,0 ≤ w a) ∧
      Finset.univ.filter (fun v => w v ≠ 0) ∈ K} => ∑ v, w.val v • u v))
    (hc : let O := {x : I → ℝ | ¬∃ w : W → ℝ, (∀ v,0 ≤ w v) ∧
        Finset.univ.filter (fun v => w v ≠ 0) ∈ A ∧ ∑ v, w v • u v = x}
      ∀ x ∈ O, Convex ℝ (connectedComponentIn O x)) :
    ∃ (k : ℕ) (incl : W ↪o Fin k) (D : Fin k → Finset (Finset (Fin k))),
      let S := Finset.univ.image (fun w => incl w)
      let A' := A.image (fun t => t.image (fun a => incl a))
      IsHomologySphere (A' ∪ Sᶜ.biUnion (fun z => ((D z) ∩ A').image (insert z))) ((Fintype.card I : ℤ)-1) ∧
      (A = K → ∀ z, D z = ∅) := by
  classical
  let E := I → ℝ
  let old (X : Finset (Finset W)) (x : E) := ∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧
    Finset.univ.filter (fun v => w v ≠ 0) ∈ X ∧ ∑ a, w a • u a = x
  obtain ⟨H,B,cover,sep,info⟩ := fan_chamber_regions K A hK hA hAK u bij (ray_realization_facts K hK u bij).2 hc
  obtain ⟨k,incl,tag,hinj,hsep⟩ := fresh_chamber_labels W ↥H
  let S := Finset.univ.image (fun w => incl w)
  let Z := Finset.univ.image tag
  let C (z : Fin k) : Set E := if h : ∃ c, tag c = z then ↑h.choose else ∅
  let p (c : ↥H) := (info c c.property).1.choose
  let v (z : Fin k) : E := if h : ∃ w, incl w = z then u h.choose else
    if h : ∃ c, tag c = z then p h.choose else 0
  have oldray (w) : v (incl w) = u w := by
    have h : ∃ a, incl a = incl w := ⟨w,rfl⟩
    simp only [v,dite_eq_left h,incl.injective h.choose_spec]
  have tagray (c) : v (tag c) = p c := by
    have h : ¬ ∃ w, incl w = tag c := fun ⟨w,h⟩ => hsep c w h.symm
    have h' : ∃ a, tag a = tag c := ⟨c,rfl⟩
    simp only [v,dite_eq_right h,dite_eq_left h',hinj h'.choose_spec]
  have tagC (c) : C (tag c) = ↑c := by
    have h : ∃ a, tag a = tag c := ⟨c,rfl⟩
    simp only [C,dite_eq_left h,hinj h.choose_spec]
  have hz (c) : tag c ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hCZ {z} (h : z ∈ Z) : C z ∈ H := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    rw [tagC]; exact c.property
  let mp (X : Finset (Finset W)) := X.image (fun t => t.image (fun a => incl a))
  let D (z : Fin k) := if z ∈ Z then mp (B (C z)) else ∅
  let reg (X : Finset (Finset (Fin k))) (x : E) := ∃ w : Fin k → ℝ, (∀ a,0 ≤ w a) ∧
    Finset.univ.filter (fun j => w j ≠ 0) ∈ X ∧ ∑ a, w a • v a = x
  have regions (X) (x) : reg (mp X) x ↔ old X x := by
    obtain ⟨e,he⟩ := relabel_ray_weights incl.toEmbedding u v oldray X
    constructor
    · rintro ⟨w,hw,hs,hv⟩
      let w' := e ⟨w,hw,hs⟩
      exact ⟨w'.val,w'.property.1,w'.property.2,(he ⟨w,hw,hs⟩).symm.trans hv⟩
    · rintro ⟨w,hw,hs,hv⟩
      let w' := e.symm ⟨w,hw,hs⟩
      refine ⟨w'.val,w'.property.1,w'.property.2,(he w').trans ?_⟩
      simpa [w'] using hv
  have ds {z} (h : z ∈ Z) : D z ⊆ mp A := by
    rw [show D z = mp (B (C z)) by simp [D,h]]
    exact Finset.image_subset_image (info _ (hCZ h)).2.2.2.2.2.1
  have dsall (z) : D z ⊆ mp A := by
    by_cases h : z ∈ Z
    · exact ds h
    · simp [D,h]
  have fresh (z) (h : z ∈ Z) (t) (ht : t ∈ mp A) : z ∉ t := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    intro h
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp h
    exact hsep c w hw.symm
  have cut (x) : (∃ z ∈ Z, x ∈ C z) ↔ ¬ reg (mp A) x := by
    rw [regions]
    change _ ↔ x ∈ {x | ¬old A x}
    rw [cover x]
    constructor
    · rintro ⟨z,hz,hx⟩
      exact ⟨C z,hCZ hz,hx⟩
    · rintro ⟨U,hU,hx⟩
      let c : ↥H := ⟨U,hU⟩
      exact ⟨tag c,hz c,tagC c ▸ hx⟩
  have boundary (z) (h : z ∈ Z) (x) : reg (D z) x ↔ x ∈ closure (C z) ∧ x ∉ C z := by
    simp only [D,ite_eq_left h,regions]
    exact (info _ (hCZ h)).2.2.2.2.2.2.2 x
  have hpoint (z) (h : z ∈ Z) : v z ∈ C z := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    rw [tagC,tagray]
    exact (info _ c.property).1.choose_spec
  have hseparate (z) (hz : z ∈ Z) (q) (hq : q ∈ Z) (x) (hx : x ∈ C z) (hy : x ∈ C q) : z=q := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hq
    rw [tagC] at hx hy
    exact congrArg tag (Subtype.ext (sep c c.property d d.property x hx hy))
  let Δ := mp A ∪ Z.biUnion (fun z => (D z).image (insert z))
  have filled := fill_convex_chambers (mp A) Z D v C (fun _ => ds) fresh
    (fun _ h => (info _ (hCZ h)).2.1) (fun _ h => (info _ (hCZ h)).2.2.1)
    (fun _ h => (info _ (hCZ h)).2.2.2.1) hpoint (fun _ h {x} => (info _ (hCZ h)).2.2.2.2.1 x) hseparate
    cut boundary
  have inj (w y : Fin k → ℝ) (hw : ∀ j,0 ≤ w j) (hs : Finset.univ.filter (fun j => w j ≠ 0) ∈ mp A)
      (hy : ∀ j,0 ≤ y j) (ht : Finset.univ.filter (fun j => y j ≠ 0) ∈ mp A)
      (h : ∑ j, w j • v j = ∑ j, y j • v j) : w = y := by
    obtain ⟨e,he⟩ := relabel_ray_weights incl.toEmbedding u v oldray A
    let b := e ⟨w,hw,hs⟩
    let d := e ⟨y,hy,ht⟩
    have hd : ∑ a, b.val a • u a = ∑ a, d.val a • u a :=
      (he ⟨w,hw,hs⟩).symm.trans (h.trans (he ⟨y,hy,ht⟩))
    have hh := bij.1 (a₁ := ⟨b.val,b.property.1,hAK b.property.2⟩)
      (a₂ := ⟨d.val,d.property.1,hAK d.property.2⟩) hd
    have vals := Subtype.ext_iff.mp hh
    have ed : e ⟨w,hw,hs⟩ = e ⟨y,hy,ht⟩ := Subtype.ext vals
    exact congrArg Subtype.val (e.injective ed)
  have hmc (X : Finset (Finset W)) (hx : IsComplex X) : IsComplex (mp X) := by
    have he : mp X = Finset.univ.biUnion (fun _ : Unit => X.image (fun t => t.image (fun a => incl a))) := by
      simp [mp]
    exact he ▸ union_images_complex X hx (fun (_ : Unit) a => incl a)
  have down (z) (t) (ht : t ∈ D z) (s) (hs : s ⊆ t) : s ∈ D z := by
    by_cases h : z ∈ Z
    · simp only [D,ite_eq_left h] at ht ⊢
      obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
      let s' := t'.filter (fun a => incl a ∈ s)
      have he : s'.image (fun a => incl a) = s := by
        ext a
        constructor
        · intro ha
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp hj).2
        · intro ha
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs ha)
          exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,ha⟩,rfl⟩
      exact Finset.mem_image.mpr ⟨s',(info _ (hCZ h)).2.2.2.2.2.2.1 _ ht' _ (Finset.filter_subset ..),he⟩
    · simp [D,h] at ht
  have hI (z) : D z ∩ mp A = D z := Finset.inter_eq_left.mpr (dsall z)
  have cm := chamber_cones_complex (mp A) (hmc A hA) Z D down
  simp only [hI] at cm
  have sphere : IsHomologySphere Δ ((Fintype.card I : ℤ)-1) := (ray_realization_facts Δ cm v (filled inj)).1
  have hzs : Z ⊆ Sᶜ := by
    intro z h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp h
    exact hsep c w hw.symm
  have eq : Sᶜ.biUnion (fun z => (D z).image (insert z)) = Z.biUnion (fun z => (D z).image (insert z)) := by
    ext t
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨z,hz,ht⟩
      by_cases h : z ∈ Z
      · exact ⟨z,h,ht⟩
      · simp [D,h] at ht
    · exact fun ⟨z,h,ht⟩ => ⟨z,hzs h,ht⟩
  refine ⟨k,incl,D,?_,?_⟩
  · change IsHomologySphere (mp A ∪ Sᶜ.biUnion (fun z => (D z ∩ mp A).image (insert z))) _
    simpa only [hI,eq] using sphere
  · intro he z
    have none (c : ↥H) : False := by
      have hn := (cover (p c)).mpr ⟨c.val,c.property,(info _ c.property).1.choose_spec⟩
      obtain ⟨⟨w,hw,ht⟩,h⟩ := bij.2 (p c)
      exact hn ⟨w,hw,he ▸ ht,h⟩
    have hz : z ∉ Z := fun h => let ⟨c,_,_⟩ := Finset.mem_image.mp h; none c
    simp [D,hz]

open Classical in
/-- Reflecting an orthant fan across its coordinate hyperplanes. Copies of a ray
are identified exactly on the signs of its nonzero coordinates. -/
theorem double_orthant {V W I : Type} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    [Fintype I] [DecidableEq I] (K : Finset (Finset V)) (r : V → I → ℝ) (hn : ∀ a j, 0 ≤ r a j)
    (L : (I → Bool) → V → W)
    (key : ∀ e h a b, L e a = L h b ↔ a = b ∧ ∀ j, r a j ≠ 0 → e j = h j) :
    let sv := fun w : V → ℝ => Finset.univ.filter (fun a => w a ≠ 0)
    let sw := fun w : W → ℝ => Finset.univ.filter (fun a => w a ≠ 0)
    let v := fun w : V → ℝ => ∑ a, w a • r a
    let signed := fun Y : Finset (Finset V) => Finset.univ.biUnion (fun e : I → Bool =>
      Y.image (fun t => t.image (L e)))
    (∀ x : I → ℝ, (∀ j,0 ≤ x j) → ∃! w : V → ℝ, (∀ a,0 ≤ w a) ∧ sv w ∈ K ∧ v w = x) →
    ∃ u : W → I → ℝ,
      Function.Bijective (fun w : {w : W → ℝ // (∀ a,0 ≤ w a) ∧ sw w ∈ signed K} => ∑ a, w.val a • u a) ∧
      ∀ Y x, (∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧ sw w ∈ signed Y ∧ ∑ a, w a • u a = x) ↔
        ∃ w : V → ℝ, (∀ a,0 ≤ w a) ∧ sv w ∈ Y ∧ v w = fun j => |x j| := by
  classical
  intro sv sw v signed unique
  let sg (e : I → Bool) (x : I → ℝ) := fun j => if e j then -x j else x j
  have linj (e) : Function.Injective (L e) := fun a b h => ((key e e a b).mp h).1
  have well (e h a b) (he : L e a = L h b) : sg e (r a) = sg h (r b) := by
    obtain ⟨rfl,h'⟩ := (key _ _ _ _).mp he
    funext j
    by_cases hj : r a j = 0
    · simp [sg,hj]
    · simp [sg,h' j hj]
  let u (j : W) := if h : ∃ ea : (I → Bool) × V, L ea.1 ea.2 = j then
      sg h.choose.1 (r h.choose.2) else 0
  have label (e a) : u (L e a) = sg e (r a) := by
    have h : ∃ ea : (I → Bool) × V, L ea.1 ea.2 = L e a := ⟨(e,a),rfl⟩
    simpa only [u,dite_eq_left h] using well _ _ _ _ h.choose_spec
  let push (e : I → Bool) (b : V → ℝ) (k : W) := ∑ a, if L e a = k then b a else 0
  have atL (e b a) : push e b (L e a) = b a := by simp [push,(linj e).eq_iff]
  have off (e b k) (h : ¬∃ a, L e a = k) : push e b k = 0 := Finset.sum_eq_zero (fun a _ =>
    ite_eq_right (fun he => h ⟨a,he⟩))
  have ps (e) (b : V → ℝ) : sw (push e b) = (sv b).image (L e) := by
    ext k
    by_cases h : ∃ a, L e a = k
    · obtain ⟨a,rfl⟩ := h
      simp [sw,sv,atL,Finset.mem_image,(linj e).eq_iff]
    · constructor
      · intro hk
        exact False.elim ((Finset.mem_filter.mp hk).2 (off e b k h))
      · intro hk
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hk
        exact False.elim (h ⟨a,ha⟩)
  have ppos (e) (b : V → ℝ) (hp : ∀ a,0 ≤ b a) (k) : 0 ≤ push e b k :=
    Finset.sum_nonneg fun a _ => by split <;> simp [hp]
  have pv (e) (b : V → ℝ) : ∑ k, push e b k • u k = sg e (v b) := by
    change ∑ k, (∑ a, if L e a = k then b a else 0) • u k = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,label]
    funext j
    cases he : e j <;> simp [sg,he,v,Finset.sum_apply,Finset.sum_neg_distrib]
  have heval (b : V → ℝ) (hb : ∀ a,0 ≤ b a) (j) : 0 ≤ v b j := by
    change 0 ≤ (∑ a, b a • r a) j
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hb a) (hn a j))
  have abs_sg (e : I → Bool) (y : I → ℝ) (h : ∀ j,0 ≤ y j) :
      (fun j => |sg e y j|) = y := by
    funext j
    cases he : e j <;> simp [sg,he,abs_of_nonneg (h j)]
  let signs (x : I → ℝ) := fun j => decide (x j < 0)
  have canon (x : I → ℝ) : sg (signs x) (fun j => |x j|) = x := by
    funext j
    by_cases h : x j < 0 <;> simp [sg,signs,h,abs_of_neg,abs_of_nonneg,le_of_not_gt]
  have encode (Y) (e) (b) (h : sv b ∈ Y) : sw (push e b) ∈ signed Y := by
    rw [ps]
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,Finset.mem_image_of_mem _ h⟩
  have decode (Y) (w : W → ℝ) (hw : ∀ a,0 ≤ w a) (ht : sw w ∈ signed Y) :
      ∃ e b, (∀ a,0 ≤ b a) ∧ sv b ∈ Y ∧ push e b = w := by
    obtain ⟨e,_,h⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
    let b (a) := w (L e a)
    have hst : sv b = t := by
      ext a
      have hmem := Finset.ext_iff.mp he (L e a)
      simpa [sv,sw,b,Finset.mem_image,(linj e).eq_iff] using hmem.symm
    refine ⟨e,b,fun a => hw _,hst ▸ ht,?_⟩
    funext k
    by_cases hk : ∃ a, L e a = k
    · obtain ⟨a,rfl⟩ := hk
      exact atL e b a
    · rw [off e b k hk]
      by_contra heq
      have hsw : k ∈ sw w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm heq⟩
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (he ▸ hsw)
      exact hk ⟨a,ha⟩
  have reg (Y) (x : I → ℝ) :
      (∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧ sw w ∈ signed Y ∧ ∑ a, w a • u a = x) ↔
        ∃ w : V → ℝ, (∀ a,0 ≤ w a) ∧ sv w ∈ Y ∧ v w = fun j => |x j| := by
    constructor
    · rintro ⟨w,hw,ht,hx⟩
      obtain ⟨e,b,hb,hbt,heb⟩ := decode Y w hw ht
      rw [← heb,pv] at hx
      exact ⟨b,hb,hbt,hx ▸ (abs_sg e _ (heval b hb)).symm⟩
    · rintro ⟨w,hw,ht,he⟩
      exact ⟨push (signs x) w,ppos _ _ hw,encode Y _ _ ht,pv _ _ |>.trans ((congrArg _ he).trans (canon x))⟩
  refine ⟨u,⟨?_,?_⟩,reg⟩
  · rintro ⟨w,hw,hs⟩ ⟨y,hy,ht⟩ hxy
    apply Subtype.ext
    obtain ⟨e,b,hb,hbs,hbe⟩ := decode K w hw hs
    obtain ⟨f,c,hc,hct,hcf⟩ := decode K y hy ht
    change ∑ a, w a • u a = ∑ a, y a • u a at hxy
    rw [← hbe,← hcf,pv,pv] at hxy
    obtain ⟨b₀,_,uniq⟩ := unique (v b) (heval b hb)
    have hevc : v c = v b := by
      rw [← abs_sg f _ (heval c hc),← hxy,abs_sg e _ (heval b hb)]
    have hbc : b = c := (uniq b ⟨hb,hbs,rfl⟩).trans (uniq c ⟨hc,hct,hevc⟩).symm
    subst c
    change w = y
    rw [← hbe,← hcf]
    funext k
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : b a = 0
    · simp [ha]
    · have agree : L e a = L f a := (key _ _ _ _).mpr ⟨rfl,fun j hj => by
        have hsum : b a * r a j ≤ v b j := by
          change _ ≤ (∑ a, b a • r a) j
          rw [Finset.sum_apply]
          exact Finset.single_le_sum (fun i _ => mul_nonneg (hb i) (hn i j)) (Finset.mem_univ a)
        have hpos := (mul_pos (lt_of_le_of_ne (hb a) (Ne.symm ha)) (lt_of_le_of_ne (hn a j) (Ne.symm hj))).trans_le hsum
        have he := congrFun hxy j
        cases h1 : e j <;> cases h2 : f j <;> simp [sg,h1,h2] at he ⊢ <;> linarith⟩
      rw [agree]
  · intro x
    obtain ⟨w,hw,_⟩ := unique (fun j => |x j|) (fun j => abs_nonneg _)
    obtain ⟨y,hy,ht,he⟩ := (reg K x).mpr ⟨w,hw⟩
    exact ⟨⟨y,hy,ht⟩,he⟩

section UnsignedCoordinates

theorem colour_coord (b : Bool) (j : Q.B) (v : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod b) v j = v j -
      (if Q.chi.colour j = b then 2 * gf Q v (simpleRoot j) else 0) := by
  classical
  let S := Finset.univ.filter (fun i => Q.chi.colour i = b)
  have act (i : Q.B) (v : Q.B →₀ ℝ) : grp Q (Q.cs.simple i) v =
      v - (2 * gf Q v (simpleRoot i)) • Finsupp.single i 1 := by
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) v = _
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple,
      F2.CoxGeom.CoxeterMatrix.geometricReflection_apply,F2.CoxGeom.CoxeterMatrix.geometricForm_comm]
    rfl
  have fixes (T : Finset Q.B) (hc : (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
      (hj : j ∉ T) : ∀ v : Q.B →₀ ℝ, grp Q (T.noncommProd Q.cs.simple hc) v j = v j := by
    apply Finset.noncommProd_induction T Q.cs.simple hc (fun g => ∀ v : Q.B →₀ ℝ, grp Q g v j = v j)
    · intro x y hx hy w
      change (F16.CoxeterSystem.geometricRepresentation Q.cs (x*y) w) j = _
      rw [map_mul]
      exact (hx _).trans (hy _)
    · intro w
      simp [grp]
    · intro i hi w
      have hne : i ≠ j := fun e => hj (e ▸ hi)
      simp [act,hne]
  have hc : (↑S : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi k hk _ => Q.chi.comm i k ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
  change grp Q (S.noncommProd Q.cs.simple hc) v j = _
  by_cases hj : Q.chi.colour j = b
  · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [← Finset.noncommProd_erase_mul S hmem Q.cs.simple hc]
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (_ * _) v) j = _
    rw [map_mul]
    apply (fixes (S.erase j) _ (by simp) _).trans
    change grp Q (Q.cs.simple j) v j = _
    simp [act,hj]
  · simpa [hj] using fixes S hc (by simpa [S] using hj) v

theorem coord_wall (a : Q.B →₀ ℝ) (j : Q.B) :
    gf Q (HXRF.lam Q a) (simpleRoot j) = 0 ↔ a j = 0 := by
  let g := F16.CoxeterSystem.geometricRepresentation Q.cs
  let x := xv Q.chi a
  let y := HXRF.lam Q a
  have h := (one_sub_cox_bijective Q.cs Q.chi).2 a
  change x - g (Q.chi.prod true * Q.chi.prod false) x = a at h
  rw [map_mul] at h
  have hw : grp Q (Q.chi.prod false) y = x := by
    change g (Q.chi.prod false) (g (Q.chi.prod false) x) = x
    change (g (Q.chi.prod false) * g (Q.chi.prod false)) x = x
    rw [← map_mul,colour_prod_square,map_one]; rfl
  have he : x j - grp Q (Q.chi.prod true) y j = a j := congrArg (fun w : Q.B →₀ ℝ => w j) h
  rw [← congrArg (fun w : Q.B →₀ ℝ => w j) hw] at he
  change grp Q (Q.chi.prod false) y j - grp Q (Q.chi.prod true) y j = a j at he
  rw [colour_coord,colour_coord] at he
  change gf Q y _ = 0 ↔ _
  cases hj : Q.chi.colour j <;> simp [hj] at he <;> constructor <;> intro hz <;> linarith

theorem coord_atom (a : Q.B →₀ ℝ) : jpos Q F (grp Q (cK Q F) a) = jpos Q F a := by
  funext j
  have hj : Q.chi.colour j.val = jcol F := j.property
  change grp Q (Q.chi.prod (!(jcol F))) a j.val = a j.val
  rw [colour_coord,hj]
  cases jcol F <;> simp

open scoped NNReal

open Classical in
theorem cone_weights_iff_span {V E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Finset V) (p : V → E) (x : E) :
    (∃ t : V → ℝ, (∀ a, 0 ≤ t a) ∧ x = ∑ a ∈ S, t a • p a) ↔ x ∈ Submodule.span ℝ≥0 (p '' (S : Set V)) := by
  classical
  constructor
  · rintro ⟨t,ht,rfl⟩
    apply Submodule.sum_mem
    intro a ha
    exact Submodule.smul_mem _ (⟨t a,ht a⟩ : ℝ≥0) (Submodule.subset_span ⟨a,ha,rfl⟩)
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      change a ∈ S at ha
      refine ⟨fun b => if b = a then 1 else 0,fun b => by by_cases h : b = a <;> simp [h],?_⟩
      simp [ite_smul,Finset.sum_ite_eq',ha]
    | zero => exact ⟨0,fun _ => le_rfl,by simp⟩
    | add x y hx hy ix iy =>
      obtain ⟨s,hs,rfl⟩ := ix
      obtain ⟨t,ht,rfl⟩ := iy
      exact ⟨s+t,fun a => add_nonneg (hs a) (ht a),by simp [add_smul,Finset.sum_add_distrib]⟩
    | smul k x hx ih =>
      obtain ⟨s,hs,rfl⟩ := ih
      exact ⟨fun a => k.val * s a,fun a => mul_nonneg k.property (hs a),by
        change k.val • (∑ a ∈ S, s a • p a) = _
        simp [Finset.smul_sum,smul_smul]⟩

theorem atom_root_exists (a : ↥((Omega Q F).biUnion id)) :
    ∃ b : Q.B →₀ ℝ, b ∈ positiveRoots Q.cs ∧ atomOf Q F b = a.val := by
  classical
  obtain ⟨s,hs,ha⟩ := Finset.mem_biUnion.mp a.property
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp ha
  exact ⟨b,((Finset.mem_filter.mp hT).2.2.1 b hb).1,eq⟩

section AtomPositions

variable (pick : ↥((Omega Q F).biUnion id) → Q.B →₀ ℝ)
    (pick_spec : ∀ a, pick a ∈ positiveRoots Q.cs ∧ atomOf Q F (pick a) = a.val)

include pick_spec in
theorem ray_props (a : ↥((Omega Q F).biUnion id)) :
    (∀ j, 0 ≤ jpos Q F (pick a) j) ∧ (pick a ∈ a.val.val) ∧
    ∀ b ∈ a.val.val, jpos Q F b = jpos Q F (pick a) := by
  classical
  obtain ⟨hb,he⟩ := pick_spec a
  change atomOf Q F (pick a) = a.val at he
  refine ⟨fun j => hb.2 j.val,?_,?_⟩
  · rw [← he]
    exact Finset.mem_insert_self ..
  · intro b h
    rw [← he] at h
    rcases Finset.mem_insert.mp h with rfl | h
    · rfl
    · rw [Finset.mem_singleton.mp h]
      exact coord_atom Q F _

include pick_spec in
open Classical in
theorem weights_in_subcomplex (P : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) (hp : IsComplex P)
    (hs : P ⊆ Omega Q F) (x : EJ Q F) :
    (∃ w : ↥((Omega Q F).biUnion id) → ℝ, (∀ a,0 ≤ w a) ∧
      (Finset.univ.filter (fun a => w a ≠ 0)).image (fun a => a.val) ∈ P ∧
      ∑ a, w a • jpos Q F (pick a) = x) ↔ x ∈ realOf Q F P := by
  classical
  let r (a) := jpos Q F (pick a)
  let f := fun a : ↥((Omega Q F).biUnion id) => a.val
  have im (s : Finset (↥((Omega Q F).biUnion id))) : jpos Q F '' (↑((s.image f).biUnion fun a => a.val) : Set _) =
      r '' (s : Set _) := by
    ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,ha,hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨a,hin,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨a,hin,((ray_props Q F pick pick_spec a).2.2 b hb).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨pick a,Finset.mem_biUnion.mpr ⟨f a,Finset.mem_image_of_mem _ ha,(ray_props Q F pick pick_spec a).2.1⟩,rfl⟩
  constructor
  · rintro ⟨w,hw,hP,rfl⟩
    let s := Finset.univ.filter (fun a => w a ≠ 0)
    refine ⟨s.image f,hP,?_⟩
    apply (cone_weights_iff_span ..).2
    rw [im]
    apply (cone_weights_iff_span s r _).1
    refine ⟨w,hw,?_⟩
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : w a = 0 <;> simp [hz,r]
  · rintro ⟨t,ht,wt,hn,he⟩
    let s := Finset.univ.filter (fun a : ↥((Omega Q F).biUnion id) => f a ∈ t)
    have eq : s.image f = t := by
      ext a
      constructor
      · rintro h
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hb).2
      · intro ha
        let b : ↥((Omega Q F).biUnion id) := ⟨a,Finset.mem_biUnion.mpr ⟨t,hs ht,ha⟩⟩
        exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
    have h := (cone_weights_iff_span (t.biUnion fun a => a.val) (jpos Q F) x).1 ⟨wt,hn,he⟩
    rw [← eq,im] at h
    obtain ⟨w,hw,hwv⟩ := (cone_weights_iff_span s r x).2 h
    let u := fun a => if a ∈ s then w a else 0
    refine ⟨u,fun a => by dsimp [u]; split <;> simp [hw],hp.2 t ht _ ?_,?_⟩
    · rw [← eq]
      apply Finset.image_subset_image
      intro a ha
      by_contra h
      exact (Finset.mem_filter.mp ha).2 (ite_eq_right (fun hm => (h hm).elim))
    · rw [hwv]
      have eqf : Finset.univ.filter (fun a => a ∈ s) = s := by
        ext a
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ,true_and]
      change (∑ a, (if a ∈ s then w a else 0) • r a) = _
      simp_rw [ite_smul,zero_smul]
      rw [← Finset.sum_filter,eqf]

end AtomPositions

theorem fixed_injective (u v : Q.B →₀ ℝ)
    (hu : grp Q (cK Q F) u = u) (hv : grp Q (cK Q F) v = v)
    (he : jpos Q F u = jpos Q F v) : u = v := by
  classical
  let g := F16.CoxeterSystem.geometricRepresentation Q.cs
  let y := u - v
  have hy : g (cK Q F) y = y := by
    change g (cK Q F) (u-v) = u-v
    rw [map_sub]
    exact congrArg₂ (· - ·) hu hv
  have hz (j : Q.B) (hj : InJ Q F j) : y j = 0 :=
    sub_eq_zero.mpr (congrFun he ⟨j,hj⟩)
  let t := xv Q.chi y
  let z := g (Q.chi.prod false) t
  have inv (b : Bool) : Function.Involutive (g (Q.chi.prod b)) :=
    involutive_rep g _ (colour_prod_square Q b)
  have rep : g (Q.chi.prod false) z - g (Q.chi.prod true) z = y := by
    rw [show g (Q.chi.prod false) z = t from inv false t]
    have h := (one_sub_cox_bijective Q.cs Q.chi).2 y
    change t - g (Q.chi.prod true * Q.chi.prod false) t = y at h
    rwa [map_mul] at h
  have fixj : g (Q.chi.prod (jcol F)) z = z := by
    ext j
    by_cases hj : InJ Q F j
    · have hh := congrArg (fun r : Q.B →₀ ℝ => r j) rep
      change grp Q (Q.chi.prod false) z j - grp Q (Q.chi.prod true) z j = y j at hh
      rw [hz j hj,sub_eq_zero] at hh
      have hc : Q.chi.colour j = jcol F := hj
      change grp Q (Q.chi.prod (jcol F)) z j = z j
      cases h : jcol F
      · rw [h] at hc
        rw [hh,colour_coord,hc]
        simp
      · rw [h] at hc
        rw [← hh,colour_coord,hc]
        simp
    · have h : Q.chi.colour j ≠ jcol F := hj
      change grp Q (Q.chi.prod (jcol F)) z j = z j
      simp [colour_coord,h]
  have neg : g (cK Q F) y = -y := by
    rw [← rep,map_sub]
    cases F with
    | S =>
      change g (Q.chi.prod true) (g (Q.chi.prod false) z) -
        g (Q.chi.prod true) (g (Q.chi.prod true) z) = -(_ - _)
      change g (Q.chi.prod false) z = z at fixj
      rw [fixj,inv true,neg_sub]
    | SR =>
      change g (Q.chi.prod false) (g (Q.chi.prod false) z) -
        g (Q.chi.prod false) (g (Q.chi.prod true) z) = -(_ - _)
      change g (Q.chi.prod true) z = z at fixj
      rw [fixj,inv false,neg_sub]
  apply sub_eq_zero.mp
  ext i
  have h := congrArg (fun r : Q.B →₀ ℝ => r i) (hy.symm.trans neg)
  change y i = -(y i) at h
  change y i = 0
  linarith

theorem fixed_lift (x : EJ Q F) : ∃ y : Q.B →₀ ℝ,
    grp Q (cK Q F) y = y ∧ jpos Q F y = x := by
  classical
  let g := F16.CoxeterSystem.geometricRepresentation Q.cs (cK Q F)
  let v : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm
    (fun j => if h : InJ Q F j then x ⟨j,h⟩ else 0)
  have inv : Function.Involutive g := involutive_rep _
    (cK Q F) (colour_prod_square Q _)
  refine ⟨(1/2 : ℝ) • (v + g v),?_,?_⟩
  · change g ((1/2 : ℝ) • (v + g v)) = _
    rw [map_smul,map_add,inv,add_comm]
  · funext j
    have he := congrFun (coord_atom Q F v) j
    change g v j.val = v j.val at he
    change (1/2 : ℝ) * (v j.val + g v j.val) = x j
    rw [he]
    have hv : v j.val = x j := by simp [v,j.property]
    rw [hv]
    ring

theorem weight_sum_apply {A D : Type} (s : Finset A) (f : A → D →₀ ℝ) (j : D) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert,ha,ih]

theorem orbit_rep (a : ↥((Omega Q F).biUnion id)) (b : Q.B →₀ ℝ)
    (hb : b ∈ a.val.val) : atomOf Q F b = a.val := by
  classical
  obtain ⟨p,_,he⟩ := atom_root_exists Q F a
  rw [← he] at hb ⊢
  rcases Finset.mem_insert.mp hb with rfl | hm
  · rfl
  · rw [Finset.mem_singleton.mp hm]
    let g := grp Q (cK Q F)
    have hi : Function.Involutive g := involutive_rep _
      (cK Q F) (colour_prod_square Q _)
    apply congrArg AtomOf.mk
    change ({g p,g (g p)} : Finset _) = {p,g p}
    rw [hi p,Finset.pair_comm]

theorem orbit_pair_weights (pick : ↥((Omega Q F).biUnion id) → Q.B →₀ ℝ)
    (hpick : ∀ a, pick a ∈ a.val.val) :
    let V := ↥((Omega Q F).biUnion id)
    let g := F16.CoxeterSystem.geometricRepresentation Q.cs (cK Q F)
    let L := Finsupp.linearCombination ℝ (id : (Q.B →₀ ℝ) → (Q.B →₀ ℝ))
    ∃ l : (V → ℝ) → ((Q.B →₀ ℝ) →₀ ℝ), Function.Injective l ∧
      ∀ w, (∀ a, 0 ≤ w a) →
      ((Finset.univ.filter (fun a => w a ≠ 0)).image (fun a => a.val) ∈ Omega Q F) →
      (∀ b, 0 ≤ l w b) ∧ (l w).support ∈ gammaC Q.chi ∧
        g (L (l w)) = L (l w) ∧ jpos Q F (L (l w)) = ∑ a, w a • jpos Q F (pick a) := by
  classical
  let V := ↥((Omega Q F).biUnion id)
  let g := F16.CoxeterSystem.geometricRepresentation Q.cs (cK Q F)
  let L := Finsupp.linearCombination ℝ (id : (Q.B →₀ ℝ) → (Q.B →₀ ℝ))
  let term (a : V) (t : ℝ) : (Q.B →₀ ℝ) →₀ ℝ :=
    Finsupp.single (pick a) (t/2) + Finsupp.single (g (pick a)) (t/2)
  let l (w : V → ℝ) := ∑ a, term a (w a)
  have rep (a : V) : atomOf Q F (pick a) = a.val := orbit_rep Q F a _ (hpick a)
  have other (a : V) : g (pick a) ∈ a.val.val := by
    rw [← rep a]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have out (a : V) (t : ℝ) (b : Q.B →₀ ℝ) (hb : b ∉ a.val.val) : term a t b = 0 := by
    have hp : pick a ≠ b := fun h => hb (h ▸ hpick a)
    have hg : g (pick a) ≠ b := fun h => hb (h ▸ other a)
    simp [term,Finsupp.single_apply,hp,hg]
  have get (w : V → ℝ) (a : V) : l w (pick a) = term a (w a) (pick a) := by
    change (∑ b, term b (w b)) (pick a) = _
    rw [weight_sum_apply]
    apply Finset.sum_eq_single a
    · intro b _ hn
      apply out
      intro h
      exact hn (Subtype.ext ((orbit_rep Q F b _ h).symm.trans (rep a)))
    · simp
  refine ⟨l,?_,?_⟩
  · intro u v he
    funext a
    have h := congrArg (fun t : (Q.B →₀ ℝ) →₀ ℝ => t (pick a)) he
    change l u (pick a) = l v (pick a) at h
    rw [get,get] at h
    by_cases eq : g (pick a) = pick a <;> simp [term,Finsupp.single_apply,eq] at h <;> linarith
  · intro w hw hs
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp hs
    have om := (Finset.mem_filter.mp hT).2
    have pos (a : V) (b : Q.B →₀ ℝ) : 0 ≤ term a (w a) b := by
      simp only [term,Finsupp.add_apply,Finsupp.single_apply]
      have h := hw a
      split <;> split <;> positivity
    have value : L (l w) = ∑ a, ((w a/2) • pick a + (w a/2) • g (pick a)) := by
      simp only [L,l,term,map_sum,map_add,Finsupp.linearCombination_single,id_eq]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a
      simp
      exact Finset.mem_attach _ _
    refine ⟨fun b => ?_,(gammaC_isComplex Q.cs Q.chi).2 _ om.1 _ ?_,?_,?_⟩
    · change 0 ≤ (∑ a, term a (w a)) b
      rw [weight_sum_apply]
      exact Finset.sum_nonneg (fun a _ => pos a b)
    · intro b hb
      by_contra hn
      apply (Finsupp.mem_support_iff.mp hb)
      change (∑ a, term a (w a)) b = 0
      rw [weight_sum_apply]
      apply Finset.sum_eq_zero
      intro a _
      by_cases h : w a = 0
      · simp [term,h]
      apply out
      intro hin
      have ha : a.val ∈ T.image (atomOf Q F) := he ▸ Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ha
      rw [← eq] at hin
      rcases Finset.mem_insert.mp hin with rfl | hmem
      · exact hn hp
      · apply hn
        rw [Finset.mem_singleton.mp hmem,← om.2.2]
        exact Finset.mem_image_of_mem _ hp
    · have inv : Function.Involutive g := involutive_rep _ _ (colour_prod_square Q _)
      rw [value,map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_add,map_smul,map_smul,inv,add_comm]
    · rw [value]
      funext j
      change (∑ a, ((w a/2) • pick a + (w a/2) • g (pick a))) j.val = (∑ a, w a • jpos Q F (pick a)) j
      rw [weight_sum_apply,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      have h := congrFun (coord_atom Q F (pick a)) j
      change g (pick a) j.val = pick a j.val at h
      change (w a/2) * pick a j.val + (w a/2) * g (pick a) j.val = w a * pick a j.val
      rw [h]
      ring

open Classical in
theorem omega_of_ambient_expansions
    (x : EJ Q F) (hx : ∀ j, 0 ≤ x j)
    (pick : ↥((Omega Q F).biUnion id) → Q.B →₀ ℝ) (hpick : ∀ a, pick a ∈ a.val.val)
    (ambient : ∀ y : Q.B →₀ ℝ, grp Q (cK Q F) y = y → jpos Q F y = x →
      ∃ t : (Q.B →₀ ℝ) →₀ ℝ, (∀ b, 0 ≤ t b) ∧ IsOmFace Q F t.support ∧
        Finsupp.linearCombination ℝ id t = y ∧
        ∀ t' : (Q.B →₀ ℝ) →₀ ℝ, (∀ b, 0 ≤ t' b) → t'.support ∈ gammaC Q.chi →
          Finsupp.linearCombination ℝ id t' = y → t' = t) :
    ∃! w : ↥((Omega Q F).biUnion id) → ℝ, (∀ a,0 ≤ w a) ∧
      (Finset.univ.filter (fun a => w a ≠ 0)).image (fun a => a.val) ∈ Omega Q F ∧
      ∑ a, w a • jpos Q F (pick a) = x := by
  classical
  obtain ⟨y,hy,he⟩ := fixed_lift Q F x
  obtain ⟨t,ht,hT,hval,unique⟩ := ambient y hy he
  let S := t.support.image (atomOf Q F)
  have hS : S ∈ Omega Q F := Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hT.1,hT⟩,rfl⟩
  have roots : S.biUnion (fun A => A.val) = t.support := by
    ext b
    constructor
    · intro hb
      obtain ⟨A,hA,hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hp
      · rw [Finset.mem_singleton.mp hb,← hT.2.2]
        exact Finset.mem_image_of_mem _ hp
    · intro hb
      exact Finset.mem_biUnion.mpr ⟨atomOf Q F b,Finset.mem_image_of_mem _ hb,Finset.mem_insert_self ..⟩
  have hr : x ∈ realOf Q F (Omega Q F) := by
    refine ⟨S,hS,t,ht,?_⟩
    rw [roots,← he,← hval]
    funext j
    change (∑ b ∈ t.support, t b • b) j.val = (∑ b ∈ t.support, t b • jpos Q F b) j
    rw [weight_sum_apply,Finset.sum_apply]
    rfl
  have spec (a : ↥((Omega Q F).biUnion id)) :
      pick a ∈ positiveRoots Q.cs ∧ atomOf Q F (pick a) = a.val := by
    obtain ⟨S,hS,ha⟩ := Finset.mem_biUnion.mp a.property
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ha
    have om := (Finset.mem_filter.mp hT).2
    have h := hpick a
    have heq : atomOf Q F p = a.val := eq
    rw [← heq] at h
    have hmem : pick a ∈ T := by
      rcases Finset.mem_insert.mp h with h | h
      · exact h.symm ▸ hp
      · rw [Finset.mem_singleton.mp h,← om.2.2]
        exact Finset.mem_image_of_mem _ hp
    exact ⟨(om.2.1 _ hmem).1,orbit_rep Q F a _ (hpick a)⟩
  obtain ⟨w,hw⟩ := (weights_in_subcomplex Q F pick spec _ (omega_complex Q F)
    (fun _ h => h) x).2 hr
  refine ⟨w,hw,?_⟩
  obtain ⟨l,hinj,hl⟩ := orbit_pair_weights Q F pick hpick
  have canonical (v : ↥((Omega Q F).biUnion id) → ℝ) (hn : ∀ a, 0 ≤ v a)
      (hs : (Finset.univ.filter (fun a => v a ≠ 0)).image (fun a => a.val) ∈ Omega Q F)
      (hev : ∑ a, v a • jpos Q F (pick a) = x) : l v = t := by
    obtain ⟨hn',hs',hf,hproj⟩ := hl v hn hs
    exact unique _ hn' hs' (fixed_injective Q F _ _ hf hy (hproj.trans (hev.trans he.symm)))
  intro v hv
  exact hinj ((canonical _ hv.1 hv.2.1 hv.2.2).trans (canonical _ hw.1 hw.2.1 hw.2.2).symm)

open Classical in
theorem support_invariant_of_unique {V : Type} [DecidableEq V] [AddCommGroup V] [Module ℝ V]
    (K : Finset (Finset V)) (g : V →ₗ[ℝ] V) (hg : Function.Involutive g)
    (t : V →₀ ℝ) (ht : ∀ v, 0 ≤ t v) (hK : t.support.image g ∈ K)
    (hf : g (Finsupp.linearCombination ℝ id t) = Finsupp.linearCombination ℝ id t)
    (hu : ∀ u : V →₀ ℝ, (∀ v, 0 ≤ u v) → u.support ∈ K →
      Finsupp.linearCombination ℝ id u = Finsupp.linearCombination ℝ id t → u = t) :
    t.support.image g = t.support := by
  classical
  let e : V ≃ V := ⟨g,g,hg,hg⟩
  let u := t.embDomain e.toEmbedding
  have val (v : V) : u (g v) = t v := Finsupp.embDomain_apply_self e.toEmbedding t v
  have hs : u.support = t.support.image g := by
    change t.support.map e.toEmbedding = _
    exact Finset.map_eq_image ..
  have hn (v : V) : 0 ≤ u v := by
    rw [← hg v,val]
    exact ht _
  have sum : Finsupp.linearCombination ℝ id u = g (Finsupp.linearCombination ℝ id t) := by
    change (∑ v ∈ u.support, u v • v) = g (∑ v ∈ t.support, t v • v)
    rw [hs,Finset.sum_image (fun _ _ _ _ h => hg.injective h),map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [val,map_smul]
  exact hs.symm.trans (congrArg Finsupp.support (hu u hn (hs.symm ▸ hK) (sum.trans hf)))

open Classical in
theorem fixed_support_from_cluster_expansion
    (y : Q.B →₀ ℝ) (hy : grp Q (cK Q F) y = y) (hpos : ∀ j : {j // InJ Q F j}, 0 ≤ y j.val)
    (expansion : ∃! t : (Q.B →₀ ℝ) →₀ ℝ, (∀ b, 0 ≤ t b) ∧ t.support ∈ gammaC Q.chi ∧
      Finsupp.linearCombination ℝ id t = y)
    (roots : ∀ S ∈ gammaC Q.chi, ∀ b ∈ S, b ∈ positiveRoots Q.cs ∨ ∃ j, b = -simpleRoot j)
    (negative : ∀ (S : Finset (Q.B →₀ ℝ)), S ∈ gammaC Q.chi → ∀ j,
      -simpleRoot j ∈ S → ∀ b ∈ S, b ≠ -simpleRoot j → b j = 0)
    (reflects : ∀ S ∈ gammaC Q.chi, (∀ j, InJ Q F j → -simpleRoot j ∉ S) →
      S.image (grp Q (cK Q F)) ∈ gammaC Q.chi)
    (onK : ∀ j, ¬ InJ Q F j → grp Q (cK Q F) (simpleRoot j) = -simpleRoot j) :
    ∃ t : (Q.B →₀ ℝ) →₀ ℝ, (∀ b, 0 ≤ t b) ∧ IsOmFace Q F t.support ∧
      Finsupp.linearCombination ℝ id t = y ∧
      ∀ t' : (Q.B →₀ ℝ) →₀ ℝ, (∀ b, 0 ≤ t' b) → t'.support ∈ gammaC Q.chi →
        Finsupp.linearCombination ℝ id t' = y → t' = t := by
  classical
  let g := F16.CoxeterSystem.geometricRepresentation Q.cs (cK Q F)
  obtain ⟨t,⟨hn,hS,he⟩,hu⟩ := expansion
  have negJ (j : Q.B) (hj : InJ Q F j) (hmem : -simpleRoot j ∈ t.support) : False := by
    have ht := negative _ hS j hmem
    have eq : y j = -(t (-simpleRoot j)) := by
      rw [← he]
      change (∑ b ∈ t.support, t b • b) j = _
      rw [weight_sum_apply,Finset.sum_eq_single (-simpleRoot j)]
      · simp [simpleRoot]
      · intro b hb hne
        change t b * b j = 0
        rw [ht b hb hne,mul_zero]
      · exact fun h => (h hmem).elim
    have hlt := lt_of_le_of_ne (hn (-simpleRoot j)) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
    have hp := hpos ⟨j,hj⟩
    linarith
  have hi : Function.Involutive g := involutive_rep _ _ (colour_prod_square Q _)
  have hs : t.support.image g = t.support := support_invariant_of_unique _ g hi t hn
    (reflects _ hS negJ) (he.symm ▸ hy) (fun u h₁ h₂ h₃ => hu u ⟨h₁,h₂,h₃.trans he⟩)
  have stable (b : Q.B →₀ ℝ) (hb : b ∈ t.support) : g b ∈ t.support :=
    hs ▸ Finset.mem_image_of_mem g hb
  have clash (j : Q.B) (ha : -simpleRoot j ∈ t.support) (hb : simpleRoot j ∈ t.support) : False := by
    have ne : (simpleRoot j : Q.B →₀ ℝ) ≠ -simpleRoot j := by
      intro eq
      have h := congrArg (fun v : Q.B →₀ ℝ => v j) eq
      norm_num [simpleRoot] at h
    have h := negative _ hS j ha _ hb ne
    simpa [simpleRoot] using h
  refine ⟨t,hn,⟨hS,?_,hs⟩,he,fun u h₁ h₂ h₃ => hu u ⟨h₁,h₂,h₃⟩⟩
  intro b hb
  constructor
  · rcases roots _ hS b hb with pos | ⟨j,rfl⟩
    · exact pos
    by_cases hj : InJ Q F j
    · exact (negJ j hj hb).elim
    · have hg : g (simpleRoot j) = -simpleRoot j := onK _ hj
      have hp := stable _ hb
      rw [map_neg,hg,neg_neg] at hp
      exact (clash j hb hp).elim
  · rintro j hj rfl
    have hp := stable _ hb
    have hg : g (simpleRoot j) = -simpleRoot j := onK _ hj
    exact clash j (hg ▸ hp) hb

namespace ClusterCoordinates

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => B →₀ ℝ

noncomputable def flip (col : B → Bool) (d : B → B → ℝ) (I : Finset B)
    (b : Bool) (x : E) : E :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ I ∧ col i = b
    then -x i + ∑ j, d i j * max (x j) 0 else x i)

theorem flip_apply (col : B → Bool) (d : B → B → ℝ) (I : Finset B)
    (b : Bool) (x : E) (i : B) :
    flip col d I b x i = if i ∈ I ∧ col i = b then -x i + ∑ j, d i j * max (x j) 0 else x i := by
  simp [flip]

def Supported (I : Finset B) (x : E) := ∀ i ∉ I, x i = 0

theorem flip_supported (col : B → Bool) (d : B → B → ℝ) (I : Finset B)
    (b : Bool) (x : E) (hx : Supported I x) : Supported I (flip col d I b x) := by
  intro i hi
  simp [flip_apply,hi,hx i hi]

theorem flip_involutive (col : B → Bool) (d : B → B → ℝ)
    (h0 : ∀ i j, col i = col j → d i j = 0) (I : Finset B) (b : Bool) :
    Function.Involutive (flip col d I b) := by
  intro x
  ext i
  by_cases hi : i ∈ I ∧ col i = b
  · have h : ∑ j, d i j * max (flip col d I b x j) 0 = ∑ j, d i j * max (x j) 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : col j = b
      · simp [h0 i j (hi.2.trans hj.symm)]
      · simp [flip_apply,hj]
    rw [flip_apply,if_pos hi,h,flip_apply,if_pos hi]
    ring
  · simp [flip_apply,hi]

noncomputable def signed (col : B → Bool) (b : Bool) (x y : E) : ℝ :=
  ∑ i, if col i = b then x i * y i else -(x i * y i)

theorem signed_symm (col : B → Bool) (b : Bool) (x y : E) :
    signed col b x y = signed col b y x := by
  simp only [signed,mul_comm]

noncomputable def degree (col : B → Bool) (d : B → B → ℝ) (I : Finset B)
    (b : Bool) (x y : E) : ℝ :=
  max 0 (max (signed col b x (flip col d I b y)) (signed col b y (flip col d I b x)))

theorem degree_symm (col : B → Bool) (d : B → B → ℝ) (I : Finset B)
    (b : Bool) (x y : E) : degree col d I b x y = degree col d I b y x := by
  unfold degree
  rw [max_comm (signed col b x _)]

theorem degree_flip_same (col : B → Bool) (d : B → B → ℝ)
    (h0 : ∀ i j, col i = col j → d i j = 0) (I : Finset B) (b : Bool) (x y : E) :
    degree col d I b (flip col d I b x) (flip col d I b y) = degree col d I b x y := by
  unfold degree
  rw [flip_involutive col d h0 I b x,flip_involutive col d h0 I b y,
    signed_symm col b (flip col d I b x) y,signed_symm col b (flip col d I b y) x,max_comm (signed col b y _)]

theorem signed_neg_simple (col : B → Bool) (b : Bool) (k : B) (x : E) :
    signed col b (-Finsupp.single k 1) x = if col k = b then -x k else x k := by
  classical
  unfold signed
  rw [Finset.sum_eq_single k]
  · by_cases h : col k = b <;> simp [h]
  · intro j _ hj
    simp [Finsupp.single_apply,Ne.symm hj]
  · simp

theorem degree_neg_simple (col : B → Bool) (d : B → B → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (I : Finset B) (b : Bool) {k : B} (hk : k ∈ I) (x : E) :
    degree col d I b (-Finsupp.single k 1) x = max 0 (x k) := by
  classical
  have hflip : flip col d I b (-Finsupp.single k 1) =
      if col k = b then Finsupp.single k 1 else -Finsupp.single k 1 := by
    ext i
    have z (j : B) : max ((-Finsupp.single k (1:ℝ)) j) 0 = 0 := by
      by_cases h : k = j <;> simp [Finsupp.single_apply,h]
    rw [flip_apply]
    simp_rw [z,mul_zero,Finset.sum_const_zero]
    by_cases h : k = i
    · subst i
      by_cases hc : col k = b <;> simp [hc,hk]
    · by_cases hc : col k = b <;> simp [hc,Finsupp.single_apply,h]
  unfold degree
  rw [hflip,signed_neg_simple,flip_apply]
  by_cases hc : col k = b
  · rw [if_pos hc,if_pos ⟨hk,hc⟩,if_pos hc,signed_symm]
    have hp : signed col b (Finsupp.single k 1) x = x k := by
      unfold signed
      rw [Finset.sum_eq_single k]
      · simp [hc]
      · intro j _ hj
        simp [Finsupp.single_apply,Ne.symm hj]
      · simp
    rw [hp]
    have hsum : 0 ≤ ∑ j, d k j * max (x j) 0 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hn _ _) (le_max_right _ _))
    rw [max_eq_right (show -(-x k + ∑ j, d k j * max (x j) 0) ≤ x k by linarith)]
  · simp [hc,signed_symm col b x (-Finsupp.single k 1),signed_neg_simple]

theorem signed_on_positive (col : B → Bool) (d : B → B → ℝ)
    (I : Finset B) (b : Bool) (x y : E) (hx : Supported I x) (hy : ∀ i, 0 ≤ y i) :
    signed col b x (flip col d I b y) =
      -(∑ i, x i*y i) + ∑ i, ∑ j, if col i = b then x i * d i j * y j else 0 := by
  unfold signed
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_apply]
  by_cases hc : col i = b
  · by_cases hi : i ∈ I
    · simp only [hc,hi,true_and,ite_true,max_eq_left (hy _)]
      rw [mul_add,Finset.mul_sum]
      simp only [mul_assoc,mul_neg]
    · simp [hx i hi]
  · simp [hc]

theorem signed_opposite (col : B → Bool) (d : B → B → ℝ)
    (hs : ∀ i j, d i j = d j i) (h0 : ∀ i j, col i = col j → d i j = 0)
    (I : Finset B) (b : Bool) (x y : E) (hx : Supported I x) (hy : Supported I y)
    (px : ∀ i, 0 ≤ x i) (py : ∀ i, 0 ≤ y i) :
    signed col b x (flip col d I b y) = signed col (!b) y (flip col d I (!b) x) := by
  rw [signed_on_positive _ _ _ _ _ _ hx py,signed_on_positive _ _ _ _ _ _ hy px]
  congr 1
  · simp only [mul_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hs j i]
    by_cases h : col i = col j
    · simp [h0 i j h]
    · cases e : col i <;> cases f : col j <;> cases b <;> simp_all <;> ring

def RootShape (I : Finset B) (x : E) : Prop :=
  (∀ i, 0 ≤ x i) ∨ ∃ k ∈ I, x = -Finsupp.single k 1

theorem degree_opposite (col : B → Bool) (d : B → B → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (h0 : ∀ i j, col i = col j → d i j = 0)
    (I : Finset B) (b : Bool) (x y : E) (hx : Supported I x) (hy : Supported I y)
    (px : RootShape I x) (py : RootShape I y) :
    degree col d I b x y = degree col d I (!b) x y := by
  rcases px with px | ⟨k,hk,rfl⟩
  · rcases py with py | ⟨k,hk,rfl⟩
    · unfold degree
      rw [signed_opposite col d hs h0 I b x y hx hy px py,
        signed_opposite col d hs h0 I b y x hy hx py px,max_comm (signed col (!b) y _)]
    · rw [degree_symm col d I b,degree_symm col d I (!b),
        degree_neg_simple col d hn I b hk,degree_neg_simple col d hn I (!b) hk]
  · rw [degree_neg_simple col d hn I b hk,degree_neg_simple col d hn I (!b) hk]

theorem degree_restrict (col : B → Bool) (d : B → B → ℝ)
    (I J : Finset B) (hIJ : I ⊆ J) (b : Bool) (x y : E)
    (hx : Supported I x) (hy : Supported I y) :
    degree col d I b x y = degree col d J b x y := by
  have pair (x y : E) (h : Supported I x) :
      signed col b x (flip col d I b y) = signed col b x (flip col d J b y) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · simp [flip_apply,hi,hIJ hi]
    · simp [h i hi]
  rw [degree,pair x y hx,pair y x hy]
  rfl

noncomputable abbrev value (t : E →₀ ℝ) : E :=
  Finsupp.linearCombination ℝ id t

def Good (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (I : Finset B) (t : E →₀ ℝ) : Prop :=
  (∀ r, 0 ≤ t r) ∧ (∀ r ∈ t.support, R r ∧ Supported I r) ∧
    ∀ r ∈ t.support, ∀ s ∈ t.support, r ≠ s → ∀ b, degree col d I b r s = 0

theorem shape_of_supported (R : E → Prop)
    (sh : ∀ r, R r → RootShape Finset.univ r) (I : Finset B) (r : E)
    (hr : R r) (hi : Supported I r) : RootShape I r := by
  classical
  rcases sh r hr with h | ⟨i,_,rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨i,?_,rfl⟩
    by_contra hn
    simpa using hi i hn

theorem coherent (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (sh : ∀ r, R r → RootShape Finset.univ r)
    (I : Finset B) (t : E →₀ ℝ) (ht : Good col d R I t) (j : B) :
    (∀ r ∈ t.support, 0 ≤ r j) ∨ (∀ r ∈ t.support, r j ≤ 0) := by
  classical
  by_cases h : ∀ r ∈ t.support, 0 ≤ r j
  · exact Or.inl h
  push_neg at h
  obtain ⟨r,hr,hneg⟩ := h
  obtain ⟨hR,hs⟩ := ht.2.1 _ hr
  rcases shape_of_supported R sh I r hR hs with pos | ⟨i,hi,rfl⟩
  · exact (not_lt_of_ge (pos j) hneg).elim
  have eq : i = j := by
    by_contra ne
    simpa [Finsupp.single_apply,ne] using hneg
  subst i
  refine Or.inr (fun s hs => ?_)
  by_cases he : -Finsupp.single j 1 = s
  · subst s
    simp
  · have h := ht.2.2 _ hr s hs he true
    rw [degree_neg_simple col d hn I true hi] at h
    exact h ▸ le_max_right 0 (s j)

theorem flip_expansion (col : B → Bool) (d : B → B → ℝ)
    (I : Finset B) (b : Bool) (t : E →₀ ℝ) (hn : ∀ r, 0 ≤ t r)
    (hc : ∀ j, (∀ r ∈ t.support, 0 ≤ r j) ∨ (∀ r ∈ t.support, r j ≤ 0)) :
    flip col d I b (value t) = ∑ r ∈ t.support, t r • flip col d I b r := by
  classical
  have ev (j : B) : value t j = ∑ r ∈ t.support, t r * r j := by
    change (∑ r ∈ t.support, t r • r) j = _
    rw [weight_sum_apply]
    rfl
  have part (j : B) : max (value t j) 0 = ∑ r ∈ t.support, t r * max (r j) 0 := by
    rw [ev]
    rcases hc j with hp | hm
    · rw [max_eq_left (Finset.sum_nonneg (fun r hr => mul_nonneg (hn r) (hp r hr)))]
      exact Finset.sum_congr rfl (fun r hr => by rw [max_eq_left (hp r hr)])
    · rw [max_eq_right (Finset.sum_nonpos (fun r hr => mul_nonpos_of_nonneg_of_nonpos (hn r) (hm r hr)))]
      symm
      exact Finset.sum_eq_zero (fun r hr => by rw [max_eq_right (hm r hr),mul_zero])
  ext i
  rw [flip_apply,weight_sum_apply]
  simp only [Finsupp.smul_apply,smul_eq_mul,flip_apply]
  by_cases hi : i ∈ I ∧ col i = b
  · simp only [if_pos hi,ev i,mul_add,Finset.sum_add_distrib,mul_neg,Finset.sum_neg_distrib]
    congr 1
    simp_rw [part,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [hi,ev]

noncomputable def flipEquiv (col : B → Bool) (d : B → B → ℝ)
    (h0 : ∀ i j, col i = col j → d i j = 0) (I : Finset B) (b : Bool) : E ≃ E :=
  ⟨flip col d I b,flip col d I b,flip_involutive col d h0 I b,flip_involutive col d h0 I b⟩

theorem good_flip (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (h0 : ∀ i j, col i = col j → d i j = 0)
    (sh : ∀ r, R r → RootShape Finset.univ r)
    (stable : ∀ I b r, R r → Supported I r → R (flip col d I b r))
    (I : Finset B) (b : Bool) (t : E →₀ ℝ) (ht : Good col d R I t) :
    let e := flipEquiv col d h0 I b
    let u := t.embDomain e.toEmbedding
    Good col d R I u ∧ value u = flip col d I b (value t) := by
  classical
  let e := flipEquiv col d h0 I b
  let u := t.embDomain e.toEmbedding
  have val (r : E) : u (e r) = t r := Finsupp.embDomain_apply_self _ _ _
  have on (r : E) (hr : r ∈ t.support) : R (e r) ∧ Supported I (e r) :=
    ⟨stable _ _ _ (ht.2.1 r hr).1 (ht.2.1 r hr).2,flip_supported _ _ _ _ _ (ht.2.1 r hr).2⟩
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro s
      obtain ⟨r,rfl⟩ := e.surjective s
      rw [val]
      exact ht.1 r
    · intro r hr
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hr
      exact on _ hv
    · intro r hr s hs' hne c
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hs'
      have h : degree col d I b (e v) (e w) = 0 :=
        (degree_flip_same _ _ h0 _ _ _ _).trans (ht.2.2 _ hv _ hw (fun eq => hne (congrArg e eq)) b)
      by_cases eq : c = b
      · subst c
        exact h
      · have eq' : c = !b := by cases b <;> cases c <;> simp_all
        change degree col d I c (e v) (e w) = 0
        rw [eq',← degree_opposite col d hn hs h0 I b (e v) (e w)
          (on _ hv).2 (on _ hw).2 (shape_of_supported R sh I _ (on _ hv).1 (on _ hv).2)
          (shape_of_supported R sh I _ (on _ hw).1 (on _ hw).2)]
        exact h
  · change (∑ r ∈ t.support.map e.toEmbedding, u r • r) = _
    rw [Finset.sum_map,flip_expansion _ _ _ _ t ht.1 (coherent _ _ _ hn sh I t ht)]
    exact Finset.sum_congr rfl (fun r _ => by change u (e r) • e r = _; rw [val]; rfl)

theorem good_insert_negative (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (neg : ∀ i, R (-Finsupp.single i 1))
    (I : Finset B) (i : B) (hi : i ∈ I) (t : E →₀ ℝ) (ht : Good col d R (I.erase i) t)
    (a : ℝ) (ha : 0 ≤ a) :
    Good col d R I (t + Finsupp.single (-Finsupp.single i 1) a) := by
  classical
  let p : E := -Finsupp.single i 1
  have incl : I.erase i ⊆ I := Finset.erase_subset _ _
  have ht' (r : E) (hr : r ∈ t.support) : R r ∧ Supported I r :=
    ⟨(ht.2.1 _ hr).1,fun j hj => (ht.2.1 _ hr).2 _ (fun h => hj (incl h))⟩
  have zero (r : E) (hr : r ∈ t.support) : r i = 0 :=
    (ht.2.1 _ hr).2 _ (Finset.notMem_erase _ _)
  have hp : Supported I p := by
    intro j hj
    have h : i ≠ j := fun e => hj (e ▸ hi)
    simp [p,Finsupp.single_apply,h]
  have mem (r : E) (hr : r ∈ (t+Finsupp.single p a).support) : r ∈ t.support ∨ r = p := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hr) (by simp [Finsupp.notMem_support_iff.mp h.1,
      Finsupp.single_apply,Ne.symm h.2])
  refine ⟨?_,?_,?_⟩
  · intro r
    change 0 ≤ t r + (Finsupp.single p a) r
    apply add_nonneg (ht.1 _)
    by_cases he : p = r <;> simp [Finsupp.single_apply,he,ha]
  · intro r hr
    rcases mem _ hr with h | rfl
    · exact ht' _ h
    · exact ⟨neg i,hp⟩
  · intro r hr s hs' ne b
    rcases mem _ hr with h | rfl <;> rcases mem _ hs' with k | rfl
    · rw [← degree_restrict _ _ _ _ incl _ _ _ (ht.2.1 _ h).2 (ht.2.1 _ k).2]
      exact ht.2.2 _ h _ k ne _
    · rw [degree_symm]
      change degree col d I b (-Finsupp.single i 1) r = 0
      rw [degree_neg_simple _ _ hn _ _ hi,zero _ h,max_self]
    · change degree col d I b (-Finsupp.single i 1) s = 0
      rw [degree_neg_simple _ _ hn _ _ hi,zero _ k,max_self]
    · exact (ne rfl).elim

noncomputable def steps (col : B → Bool) (d : B → B → ℝ) (I : Finset B) (l : List Bool) (x : E) : E :=
  l.foldl (fun y b => flip col d I b y) x

theorem steps_supported (col : B → Bool) (d : B → B → ℝ) (I : Finset B)
    (l : List Bool) (x : E) (hx : Supported I x) : Supported I (steps col d I l x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons b l ih => exact ih _ (flip_supported _ _ _ _ _ hx)

theorem exists_expansion (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (h0 : ∀ i j, col i = col j → d i j = 0)
    (sh : ∀ r, R r → RootShape Finset.univ r)
    (neg : ∀ i, R (-Finsupp.single i 1))
    (stable : ∀ I b r, R r → Supported I r → R (flip col d I b r))
    (escape : ∀ I x, Supported I x → x ≠ 0 → ∃ l i, i ∈ I ∧ steps col d I l x i < 0)
    (I : Finset B) (x : E) (hx : Supported I x) :
    ∃ t : E →₀ ℝ, Good col d R I t ∧ value t = x := by
  classical
  induction I using Finset.strongInductionOn generalizing x
  next I ih =>
    by_cases hx0 : x = 0
    · subst x
      exact ⟨0,⟨fun _ => le_rfl,by simp,by simp⟩,map_zero _⟩
    obtain ⟨l,i,hi,hlt⟩ := escape I x hx hx0
    let y := steps col d I l x
    let z := y - Finsupp.single i (y i)
    have hz : Supported (I.erase i) z := by
      intro j hj
      by_cases h : i = j
      · subst j
        simp [z]
      · have hj' : j ∉ I := fun hm => hj (Finset.mem_erase.mpr ⟨Ne.symm h,hm⟩)
        simp [z,Finsupp.single_apply,h,steps_supported col d I l x hx j hj',y]
    obtain ⟨u,hu,he⟩ := ih (I.erase i) (Finset.erase_ssubset hi) z hz
    have hy : ∃ t : E →₀ ℝ, Good col d R I t ∧ value t = y := by
      refine ⟨u + Finsupp.single (-Finsupp.single i 1) (-y i),
        good_insert_negative col d R hn neg I i hi _ hu _ (neg_nonneg.mpr hlt.le),?_⟩
      change Finsupp.linearCombination ℝ id (u + _) = _
      rw [map_add,Finsupp.linearCombination_single]
      change value u + (-y i) • (-Finsupp.single i 1) = y
      rw [he,neg_smul,smul_neg,neg_neg]
      have hz' : y i • Finsupp.single i 1 = Finsupp.single i (y i) := by
        simp [← Finsupp.single_smul]
      rw [hz']
      exact sub_add_cancel _ _
    have back (l : List Bool) (v : E) :
        (∃ t : E →₀ ℝ, Good col d R I t ∧ value t = steps col d I l v) →
        ∃ t : E →₀ ℝ, Good col d R I t ∧ value t = v := by
      induction l generalizing v with
      | nil => exact id
      | cons b l ihl =>
        intro hh
        obtain ⟨s,hg,eq⟩ := ihl (flip col d I b v) hh
        obtain ⟨hgood,hval⟩ := good_flip col d R hn hs h0 sh stable I b s hg
        exact ⟨_,hgood,hval.trans ((congrArg (flip col d I b) eq).trans (flip_involutive col d h0 I b v))⟩
    exact back l x hy

theorem negative_readout (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (sh : ∀ r, R r → RootShape Finset.univ r)
    (I : Finset B) (t : E →₀ ℝ) (ht : Good col d R I t) (i : B) (hi : i ∈ I) :
    t (-Finsupp.single i 1) = max 0 (-(value t i)) := by
  classical
  let p : E := -Finsupp.single i 1
  have other (r : E) (hr : r ∈ t.support) (ne : r ≠ p) : 0 ≤ r i := by
    rcases sh _ (ht.2.1 _ hr).1 with h | ⟨j,_,rfl⟩
    · exact h i
    · have h : j ≠ i := fun e => ne (e ▸ rfl)
      simp [Finsupp.single_apply,h]
  have val : value t i = ∑ r ∈ t.support, t r * r i := by
    change (∑ r ∈ t.support, t r • r) i = _
    rw [weight_sum_apply]
    rfl
  rw [val]
  by_cases hp : p ∈ t.support
  · rw [Finset.sum_eq_single p]
    · simp [p,ht.1]
    · intro r hr ne
      have h := ht.2.2 p hp r hr (Ne.symm ne) true
      rw [show p = -Finsupp.single i 1 by rfl,degree_neg_simple col d hn I true hi] at h
      have hh : r i = 0 := le_antisymm (h ▸ le_max_right 0 (r i)) (other _ hr ne)
      simp [hh]
    · exact fun h => (h hp).elim
  · have h := Finset.sum_nonneg (s := t.support) (fun r hr =>
        mul_nonneg (ht.1 r) (other r hr (fun e => hp (e ▸ hr))))
    rw [max_eq_left (neg_nonpos.mpr h)]
    exact Finsupp.notMem_support_iff.mp hp

theorem unique_expansion (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (h0 : ∀ i j, col i = col j → d i j = 0)
    (sh : ∀ r, R r → RootShape Finset.univ r)
    (nonzero : ∀ r, R r → r ≠ 0)
    (stable : ∀ I b r, R r → Supported I r → R (flip col d I b r))
    (escape : ∀ I x, Supported I x → x ≠ 0 → ∃ l i, i ∈ I ∧ steps col d I l x i < 0)
    (I : Finset B) (t u : E →₀ ℝ) (ht : Good col d R I t) (hu : Good col d R I u)
    (eq : value t = value u) : t = u := by
  classical
  have get (l : List Bool) (v : E) (s : E →₀ ℝ) (hg : Good col d R I s) :
      ∃ z : E →₀ ℝ, Good col d R I z ∧ value z = steps col d I l (value s) ∧
        z (steps col d I l v) = s v := by
    induction l generalizing s v with
    | nil => exact ⟨s,hg,rfl,rfl⟩
    | cons b l ih =>
      let e := flipEquiv col d h0 I b
      let f := s.embDomain e.toEmbedding
      obtain ⟨hf,hev⟩ := good_flip col d R hn hs h0 sh stable I b s hg
      obtain ⟨z,hz,hval,hzv⟩ := ih (e v) f hf
      exact ⟨z,hz,hval.trans (congrArg (steps col d I l) hev),
        hzv.trans (Finsupp.embDomain_apply_self _ _ _)⟩
  ext r
  by_cases hr : r ∈ t.support ∨ r ∈ u.support
  · have hp : R r ∧ Supported I r := hr.elim (ht.2.1 r) (hu.2.1 r)
    obtain ⟨l,i,hi,hlt⟩ := escape I r hp.2 (nonzero _ hp.1)
    have act (l : List Bool) (v : E) (hv : R v) (hs' : Supported I v) :
        R (steps col d I l v) := by
      induction l generalizing v with
      | nil => exact hv
      | cons b l ih => exact ih _ (stable _ _ _ hv hs') (flip_supported _ _ _ _ _ hs')
    rcases sh _ (act l r hp.1 hp.2) with hpos | ⟨k,_,hk⟩
    · exact (not_lt_of_ge (hpos i) hlt).elim
    have hki : k = i := by
      by_contra h
      simp [hk,Finsupp.single_apply,h] at hlt
    subst k
    obtain ⟨z,hz,ez,vz⟩ := get l r t ht
    obtain ⟨f,hf,ef,vf⟩ := get l r u hu
    rw [← vz,← vf,hk,negative_readout col d R hn sh _ _ hz i hi,
      negative_readout col d R hn sh _ _ hf i hi,ez,ef,eq]
  · push_neg at hr
    rw [Finsupp.notMem_support_iff.mp hr.1,Finsupp.notMem_support_iff.mp hr.2]

theorem negative_step_of_finite_action {G : Type} [Group G] [Finite G]
    (ρ : Representation ℝ G E)
    (col : B → Bool) (d : B → B → ℝ) (I : Finset B) (p : Bool → G)
    (lin : ∀ b v, Supported I v → (∀ j, 0 ≤ v j) → flip col d I b v = ρ (p b) v)
    (fix : ∀ v, Supported I v → ρ (p true*p false) v = v → v = 0)
    (x : E) (hx : Supported I x) (hx0 : x ≠ 0) :
    ∃ l i, i ∈ I ∧ steps col d I l x i < 0 := by
  classical
  by_contra! h
  have pos (l : List Bool) (i : B) : 0 ≤ steps col d I l x i := by
    by_cases hi : i ∈ I
    · exact h l i hi
    · rw [steps_supported col d I l x hx i hi]
  let c := p true * p false
  let orbit (n : ℕ) := ρ (c^n) x
  have next (n : ℕ) : ρ c (orbit n) = orbit (n+1) := by
    change ρ c (ρ (c^n) x) = ρ (c^(n+1)) x
    rw [pow_succ',map_mul ρ c (c^n)]
    rfl
  have repr (n : ℕ) : ∃ l, steps col d I l x = orbit n := by
    induction n with
    | zero => exact ⟨[],by simp [steps,orbit]⟩
    | succ n ih =>
      obtain ⟨l,he⟩ := ih
      let v := steps col d I l x
      let l' := l ++ [false]
      have hfirst : steps col d I l' x = ρ (p false) v := by
        change (l ++ [false]).foldl _ x = _
        rw [List.foldl_append]
        exact lin false v (steps_supported col d I l x hx) (pos l)
      refine ⟨l' ++ [true],?_⟩
      change (l' ++ [true]).foldl _ x = _
      rw [List.foldl_append]
      change flip col d I true (steps col d I l' x) = _
      rw [lin true _ (steps_supported col d I l' x hx) (pos l'),hfirst,← next]
      rw [show ρ c = ρ (p true) * ρ (p false) by exact map_mul ..]
      exact congrArg (fun v => ρ (p true) (ρ (p false) v)) he
  have hp (n : ℕ) (j : B) : 0 ≤ orbit n j := by
    obtain ⟨l,he⟩ := repr n
    simpa [← he] using pos l j
  let N := orderOf c
  have hN : 0 < N := orderOf_pos _
  let s := ∑ k ∈ Finset.range N, orbit k
  have hsI : Supported I s := by
    intro i hi
    change (∑ k ∈ Finset.range N, orbit k) i = 0
    rw [weight_sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    obtain ⟨l,he⟩ := repr k
    exact he ▸ steps_supported col d I l x hx i hi
  have hsfix : ρ c s = s := by
    change ρ c (∑ k ∈ Finset.range N, orbit k) = _
    rw [map_sum]
    simp_rw [next]
    have period : orbit N = orbit 0 := by
      change ρ (c^(orderOf c)) x = ρ (c^0) x
      rw [pow_orderOf_eq_one,pow_zero]
    apply add_right_cancel (b := orbit 0)
    change (∑ k ∈ Finset.range N, orbit (k+1)) + orbit 0 = (∑ k ∈ Finset.range N, orbit k) + orbit 0
    rw [← Finset.sum_range_succ',← period,← Finset.sum_range_succ]
  have hsz := fix s hsI hsfix
  apply hx0
  ext i
  have hle := Finset.single_le_sum (f := fun k => orbit k i)
    (fun k _ => hp k i) (Finset.mem_range.mpr hN)
  have hz := congrArg (fun v : E => v i) hsz
  change (∑ k ∈ Finset.range N, orbit k) i = 0 at hz
  rw [weight_sum_apply] at hz
  have eq := le_antisymm (hz ▸ hle) (hp 0 i)
  simpa [orbit] using eq

theorem fixed_on_simple_span {G : Type} [Group G] [Finite G]
    (ρ : Representation ℝ G E) (I : Finset B) (x : E) (hx : Supported I x)
    (reflect : ∀ i ∈ I, ∃ g : G, ρ g x = x ∧ ρ g (Finsupp.single i 1) = -Finsupp.single i 1) :
    x = 0 := by
  classical
  let H : Subgroup G :=
    { carrier := {g | ρ g x = x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ρ a x = x at ha
        change ρ b x = x at hb
        change ρ (a*b) x = x
        rw [map_mul]
        exact (congrArg (ρ a) hb).trans ha
      inv_mem' := by
        intro a ha
        change ρ a x = x at ha
        change ρ a⁻¹ x = x
        calc
          ρ a⁻¹ x = ρ a⁻¹ (ρ a x) := congrArg _ ha.symm
          _ = ρ (a⁻¹*a) x := by rw [map_mul]; rfl
          _ = x := by simp }
  letI : Fintype H := Fintype.ofFinite H
  let avg : E →ₗ[ℝ] E := ∑ g : H, ρ g.val
  have sum (v : E) : avg v = ∑ g : H, ρ g.val v := by simp [avg,LinearMap.sum_apply]
  have kill (i : B) (hi : i ∈ I) : avg (Finsupp.single i 1) = 0 := by
    obtain ⟨g,hxg,hg⟩ := reflect i hi
    let a : H := ⟨g,hxg⟩
    let e : E := Finsupp.single i 1
    have hz : avg e = -avg e := calc
      avg e = ∑ h : H, ρ (h*a).val e := (sum e).trans (Equiv.sum_comp (Equiv.mulRight a) (fun h : H => ρ h.val e)).symm
      _ = ∑ h : H, -(ρ h.val e) := by
        apply Finset.sum_congr rfl
        intro h _
        change ρ (h.val*g) e = _
        rw [map_mul]
        change ρ h.val (ρ g e) = _
        rw [hg,map_neg]
      _ = -avg e := by rw [sum,Finset.sum_neg_distrib]
    ext k
    have h := congrArg (fun y : E => y k) hz
    change avg e k = -(avg e k) at h
    change avg e k = 0
    linarith
  have av0 : avg x = 0 := by
    have decomp : ∑ i ∈ x.support, x i • Finsupp.single i (1 : ℝ) = x := by
      calc
        _ = ∑ i ∈ x.support, Finsupp.single i (x i) := Finset.sum_congr rfl (fun i _ => by simp)
        _ = x := Finsupp.sum_single x
    rw [← decomp,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have h : i ∈ I := by
      by_contra hh
      exact (Finsupp.mem_support_iff.mp hi) (hx i hh)
    rw [map_smul,kill i h,smul_zero]
  have eq : avg x = (Fintype.card H : ℝ) • x := by
    rw [sum]
    have h (g : H) : ρ g.val x = x := g.property
    simp_rw [h]
    simp only [Finset.sum_const,Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  exact (smul_eq_zero.mp (eq.symm.trans av0)).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem degree_steps (col : B → Bool) (d : B → B → ℝ) (R : E → Prop)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (h0 : ∀ i j, col i = col j → d i j = 0)
    (sh : ∀ r, R r → RootShape Finset.univ r)
    (stable : ∀ I b r, R r → Supported I r → R (flip col d I b r))
    (I : Finset B) (l : List Bool) (x y : E) (rx : R x) (ry : R y)
    (sx : Supported I x) (sy : Supported I y) (c : Bool) :
    degree col d I c (steps col d I l x) (steps col d I l y) = degree col d I c x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons b l ih =>
    let f := flip col d I b
    have rx' := stable I b x rx sx
    have ry' := stable I b y ry sy
    have sx' := flip_supported col d I b x sx
    have sy' := flip_supported col d I b y sy
    change degree col d I c (steps col d I l (f x)) (steps col d I l (f y)) = _
    rw [ih _ _ rx' ry' sx' sy']
    by_cases eq : c = b
    · subst c
      exact degree_flip_same col d h0 I b x y
    · have eq' : c = !b := by cases c <;> cases b <;> simp_all
      rw [eq',← degree_opposite col d hn hs h0 I b _ _ sx' sy'
        (shape_of_supported R sh I _ rx' sx') (shape_of_supported R sh I _ ry' sy'),
        ← degree_opposite col d hn hs h0 I b x y sx sy
        (shape_of_supported R sh I _ rx sx) (shape_of_supported R sh I _ ry sy)]
      exact degree_flip_same col d h0 I b x y

end ClusterCoordinates

noncomputable def partialColour (I : Finset Q.B) (b : Bool) : Q.G :=
  (I.filter (fun i => Q.chi.colour i = b)).noncommProd Q.cs.simple
    (fun i hi k hk _ => Q.chi.comm i k ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm))

theorem partial_coord (I : Finset Q.B) (b : Bool) (j : Q.B) (v : Q.B →₀ ℝ) :
    grp Q (partialColour Q I b) v j = v j -
      (if j ∈ I ∧ Q.chi.colour j = b then 2 * gf Q v (simpleRoot j) else 0) := by
  classical
  let S := I.filter (fun i => Q.chi.colour i = b)
  have act (i : Q.B) (v : Q.B →₀ ℝ) : grp Q (Q.cs.simple i) v =
      v - (2 * gf Q v (simpleRoot i)) • Finsupp.single i 1 := by
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) v = _
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple,
      F2.CoxGeom.CoxeterMatrix.geometricReflection_apply,F2.CoxGeom.CoxeterMatrix.geometricForm_comm]
    rfl
  have fixes (T : Finset Q.B) (hc : (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
      (hj : j ∉ T) : ∀ v : Q.B →₀ ℝ, grp Q (T.noncommProd Q.cs.simple hc) v j = v j := by
    apply Finset.noncommProd_induction T Q.cs.simple hc (fun g => ∀ v : Q.B →₀ ℝ, grp Q g v j = v j)
    · intro x y hx hy w
      change (F16.CoxeterSystem.geometricRepresentation Q.cs (x*y) w) j = _
      rw [map_mul]
      exact (hx _).trans (hy _)
    · intro w
      simp [grp]
    · intro i hi w
      have hne : i ≠ j := fun e => hj (e ▸ hi)
      simp [act,hne]
  have hc : (↑S : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi k hk _ => Q.chi.comm i k ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
  change grp Q (S.noncommProd Q.cs.simple hc) v j = _
  by_cases hj : j ∈ I ∧ Q.chi.colour j = b
  · have hmem : j ∈ S := Finset.mem_filter.mpr hj
    rw [← Finset.noncommProd_erase_mul S hmem Q.cs.simple hc]
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (_ * _) v) j = _
    rw [map_mul]
    apply (fixes (S.erase j) _ (by simp) _).trans
    change grp Q (Q.cs.simple j) v j = _
    simp [act,hj]
  · simpa [hj] using fixes S hc (by simpa [S] using hj) v

theorem ambient_simple_action (i : Q.B) (v : Q.B →₀ ℝ) : grp Q (Q.cs.simple i) v =
    v - (2 * gf Q v (simpleRoot i)) • Finsupp.single i 1 := by
  change F2.CoxGeom.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) v = _
  rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple,
    F2.CoxGeom.CoxeterMatrix.geometricReflection_apply,F2.CoxGeom.CoxeterMatrix.geometricForm_comm]
  rfl

noncomputable def adjacency (i j : Q.B) : ℝ :=
  if i = j then 0 else -2 * gf Q (simpleRoot j) (simpleRoot i)

theorem adjacency_symm (i j : Q.B) : adjacency Q i j = adjacency Q j i := by
  have h := F2.CoxGeom.CoxeterMatrix.geometricForm_comm Q.M (simpleRoot i) (simpleRoot j)
  by_cases e : i = j
  · subst j; rfl
  simp only [adjacency,if_neg e,if_neg (Ne.symm e)]
  rw [show gf Q (simpleRoot j) (simpleRoot i) = gf Q (simpleRoot i) (simpleRoot j) from h.symm]

theorem adjacency_sum (diag : ∀ i : Q.B, gf Q (simpleRoot i) (simpleRoot i) = 1)
    (x : Q.B →₀ ℝ) (i : Q.B) : ∑ j, adjacency Q i j * x j = 2*x i - 2*gf Q x (simpleRoot i) := by
  classical
  have decomp : ∑ j, x j • (simpleRoot j : Q.B →₀ ℝ) = x := by
    ext k
    rw [weight_sum_apply,Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro j _ h
      simp [simpleRoot,Finsupp.single_apply,h]
    · simp
  have eval : gf Q x (simpleRoot i) = ∑ j, x j * gf Q (simpleRoot j) (simpleRoot i) := by
    conv_lhs => rw [← decomp]
    simp [map_sum,LinearMap.sum_apply]
  have eq (j : Q.B) : adjacency Q i j * x j =
      (if i = j then 2*x i else 0) - 2*(x j * gf Q (simpleRoot j) (simpleRoot i)) := by
    by_cases h : i = j
    · subst j
      simp [adjacency,diag]
      <;> ring
    · simp [adjacency,h]
      ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,eval]
  simp

theorem flip_is_group_on_nonneg
    (diag : ∀ i : Q.B, gf Q (simpleRoot i) (simpleRoot i) = 1)
    (I : Finset Q.B) (b : Bool) (v : Q.B →₀ ℝ) (hv : ∀ i, 0 ≤ v i) :
    ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b v = grp Q (partialColour Q I b) v := by
  ext i
  rw [ClusterCoordinates.flip_apply,partial_coord]
  by_cases h : i ∈ I ∧ Q.chi.colour i = b
  · simp only [if_pos h,max_eq_left (hv _)]
    rw [adjacency_sum Q diag]
    ring
  · simp [h]

theorem partial_fixed_simple
    (I : Finset Q.B) (x : Q.B →₀ ℝ)
    (fixed : grp Q (partialColour Q I true * partialColour Q I false) x = x) :
    ∀ i ∈ I, grp Q (Q.cs.simple i) x = x := by
  let a := grp Q (partialColour Q I false) x
  have he : grp Q (partialColour Q I true) a = x := by
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (_*_)) x = x at fixed
    rwa [map_mul] at fixed
  have ha : a = x := by
    ext i
    by_cases hi : i ∈ I ∧ Q.chi.colour i = false
    · have hc : Q.chi.colour i ≠ true := by simp [hi.2]
      have h := congrArg (fun v : Q.B →₀ ℝ => v i) he
      simpa [partial_coord,hc] using h
    · change grp Q (partialColour Q I false) x i = _
      simp [partial_coord,hi]
  have hf (b : Bool) : grp Q (partialColour Q I b) x = x := by
    cases b
    · exact ha
    · simpa [ha] using he
  intro i hi
  have hh := congrArg (fun v : Q.B →₀ ℝ => v i) (hf (Q.chi.colour i))
  change grp Q (partialColour Q I (Q.chi.colour i)) x i = x i at hh
  rw [partial_coord,if_pos ⟨hi,rfl⟩] at hh
  have hz : gf Q x (simpleRoot i) = 0 := by linarith
  rw [ambient_simple_action,hz,mul_zero,zero_smul,sub_zero]

theorem gram_entry (i j : Q.B) : gf Q (simpleRoot i) (simpleRoot j) =
    -Real.cos (Real.pi / (Q.M.M i j : ℝ)) := by
  simp [gf,simpleRoot,F16.CoxeterMatrix.geometricForm]

theorem gram_diag (i : Q.B) : gf Q (simpleRoot i) (simpleRoot i) = 1 := by
  rw [gram_entry]
  simp

theorem gram_nonpos (i j : Q.B) (hne : i ≠ j) :
    gf Q (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [gram_entry,neg_nonpos]
  by_cases hz : Q.M.M i j = 0
  · simp [hz]
  have hone : Q.M.M i j ≠ 1 := Q.M.off_diagonal i j hne
  have hnat : 2 ≤ Q.M.M i j := by omega
  have hR : (2:ℝ) ≤ (Q.M.M i j : ℝ) := by exact_mod_cast hnat
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have h := div_nonneg Real.pi_pos.le (by positivity : (0:ℝ) ≤ Q.M.M i j)
    linarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hR

theorem root_image (g : Q.G) (a : Q.B →₀ ℝ) (ha : a ∈ positiveRoots Q.cs) :
    grp Q g a ∈ F16.roots Q.cs := by
  obtain ⟨w,i,he⟩ := ha.1
  refine ⟨g*w,i,?_⟩
  rw [← he,map_mul]
  rfl

theorem gram_orthogonal (i j : Q.B) (hc : Q.chi.colour i = Q.chi.colour j) (hne : i ≠ j) :
    gf Q (simpleRoot i) (simpleRoot j) = 0 := by
  let ρ := F16.CoxeterSystem.geometricRepresentation Q.cs
  let u : Q.B →₀ ℝ := simpleRoot i
  have self : ρ (Q.cs.simple i) u = -u := by
    change grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i
    rw [ambient_simple_action,gram_diag]
    change (simpleRoot i : Q.B →₀ ℝ) - (2 * (1:ℝ)) • simpleRoot i = -simpleRoot i
    module
  have comm := Q.chi.comm i j hc
  have eq := congrArg (fun w : Q.G => ρ w u) comm.eq
  simp only [map_mul] at eq
  change ρ (Q.cs.simple i) (ρ (Q.cs.simple j) u) = ρ (Q.cs.simple j) (ρ (Q.cs.simple i) u) at eq
  rw [self,map_neg] at eq
  have h := congrArg (fun v : Q.B →₀ ℝ => v j) eq
  change (grp Q (Q.cs.simple i) (grp Q (Q.cs.simple j) (simpleRoot i))) j =
    -((grp Q (Q.cs.simple j) (simpleRoot i)) j) at h
  rw [ambient_simple_action Q i,ambient_simple_action Q j] at h
  simp [simpleRoot,Finsupp.single_apply,hne] at h
  change gf Q (Finsupp.single i 1) (Finsupp.single j 1) = 0
  linarith

theorem flip_negative_label (I : Finset Q.B) (b : Bool) (k : Q.B) :
    ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b (-simpleRoot k) =
      if k ∈ I ∧ Q.chi.colour k = b then simpleRoot k else -simpleRoot k := by
  classical
  ext i
  have z (j : Q.B) : max ((-simpleRoot k : Q.B →₀ ℝ) j) 0 = 0 := by
    by_cases h : k = j <;> simp [simpleRoot,Finsupp.single_apply,h]
  rw [ClusterCoordinates.flip_apply]
  simp_rw [z,mul_zero,Finset.sum_const_zero]
  by_cases e : i = k
  · subst i
    split <;> simp_all [simpleRoot]
  · by_cases h : k ∈ I ∧ Q.chi.colour k = b <;>
      simp [h,simpleRoot,Finsupp.single_apply,Ne.symm e]

def clusterLabel (a : Q.B →₀ ℝ) : Prop :=
  a ∈ positiveRoots Q.cs ∨ ∃ i, a = -simpleRoot i

theorem restricted_label_of_full (diag : ∀ i : Q.B, gf Q (simpleRoot i) (simpleRoot i) = 1)
    (simple_pos : ∀ i : Q.B, simpleRoot i ∈ positiveRoots Q.cs)
    (root_image : ∀ g : Q.G, ∀ a ∈ positiveRoots Q.cs,
      grp Q g a ∈ F16.roots Q.cs)
    (full : ∀ b a, a ∈ positiveRoots Q.cs →
      clusterLabel Q (ClusterCoordinates.flip Q.chi.colour (adjacency Q) Finset.univ b a))
    (I : Finset Q.B) (b : Bool) (a : Q.B →₀ ℝ) (ha : clusterLabel Q a)
    (sa : ClusterCoordinates.Supported I a) :
    clusterLabel Q (ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b a) := by
  classical
  let p := ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b a
  let q := ClusterCoordinates.flip Q.chi.colour (adjacency Q) Finset.univ b a
  have on (i : Q.B) (hi : i ∈ I) : p i = q i := by
    simp [p,q,ClusterCoordinates.flip_apply,hi]
  have off : ClusterCoordinates.Supported I p := ClusterCoordinates.flip_supported _ _ _ _ _ sa
  rcases ha with h | ⟨k,rfl⟩
  · have root : p ∈ F16.roots Q.cs := by
      rw [show p = grp Q (partialColour Q I b) a from flip_is_group_on_nonneg Q diag I b a h.2]
      exact root_image _ _ h
    rcases full b a h with hq | ⟨k,hk⟩
    · refine Or.inl ⟨root,fun i => ?_⟩
      by_cases hi : i ∈ I
      · exact (on i hi).symm ▸ hq.2 i
      · rw [show ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b a i = 0 from off i hi]
    · by_cases hi : k ∈ I
      · refine Or.inr ⟨k,?_⟩
        ext i
        by_cases hh : i ∈ I
        · exact (on i hh).trans (congrArg (fun x : Q.B →₀ ℝ => x i) hk)
        · have ne : k ≠ i := fun e => hh (e ▸ hi)
          simpa [simpleRoot,Finsupp.single_apply,ne] using off i hh
      · refine Or.inl ⟨root,fun i => ?_⟩
        by_cases hh : i ∈ I
        · have ne : k ≠ i := fun e => hi (e.symm ▸ hh)
          have hz := (on i hh).trans (congrArg (fun x : Q.B →₀ ℝ => x i) hk)
          change 0 ≤ p i
          simp [hz,simpleRoot,Finsupp.single_apply,ne]
        · exact le_of_eq (off i hh).symm
  · rw [flip_negative_label]
    split
    · exact Or.inl (simple_pos _)
    · exact Or.inr ⟨_,rfl⟩

theorem ambient_fan_from_pairing
    (diag : ∀ i : Q.B, gf Q (simpleRoot i) (simpleRoot i) = 1)
    (hn : ∀ i j, 0 ≤ adjacency Q i j)
    (h0 : ∀ i j, Q.chi.colour i = Q.chi.colour j → adjacency Q i j = 0)
    (nz : ∀ r, clusterLabel Q r → r ≠ 0)
    (stable : ∀ I b r, clusterLabel Q r → ClusterCoordinates.Supported I r →
        clusterLabel Q (ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b r))
    (faces : ∀ t : (Q.B →₀ ℝ) →₀ ℝ, (∀ r, 0 ≤ t r) →
        (ClusterCoordinates.Good Q.chi.colour (adjacency Q) (clusterLabel Q) Finset.univ t ↔
          t.support ∈ gammaC Q.chi))
    (y : Q.B →₀ ℝ) :
    ∃! t : (Q.B →₀ ℝ) →₀ ℝ, (∀ r, 0 ≤ t r) ∧ t.support ∈ gammaC Q.chi ∧
      Finsupp.linearCombination ℝ id t = y := by
  classical
  let ρ := F16.CoxeterSystem.geometricRepresentation Q.cs
  have sh (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) :
      ClusterCoordinates.RootShape Finset.univ r := by
    rcases hr with h | ⟨k,rfl⟩
    · exact Or.inl h.2
    · exact Or.inr ⟨k,Finset.mem_univ _,rfl⟩
  have neg (i : Q.B) : clusterLabel Q (-Finsupp.single i 1) := Or.inr ⟨i,rfl⟩
  have escape (I : Finset Q.B) (x : Q.B →₀ ℝ) (hx : ClusterCoordinates.Supported I x) (he : x ≠ 0) :
      ∃ l i, i ∈ I ∧ ClusterCoordinates.steps Q.chi.colour (adjacency Q) I l x i < 0 := by
    apply ClusterCoordinates.negative_step_of_finite_action ρ Q.chi.colour (adjacency Q) I (partialColour Q I)
      (fun b v _ hv => flip_is_group_on_nonneg Q diag I b v hv) _ x hx he
    intro v hv hf
    apply ClusterCoordinates.fixed_on_simple_span ρ I v hv
    intro i hi
    refine ⟨Q.cs.simple i,partial_fixed_simple Q I v hf i hi,?_⟩
    change grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i
    rw [ambient_simple_action,diag]
    change (simpleRoot i : Q.B →₀ ℝ) - (2 * (1:ℝ)) • simpleRoot i = -simpleRoot i
    module
  have supp : ClusterCoordinates.Supported Finset.univ y := by intro i hi; simp at hi
  obtain ⟨t,hg,he⟩ := ClusterCoordinates.exists_expansion Q.chi.colour (adjacency Q) (clusterLabel Q) hn
    (adjacency_symm Q) h0 sh neg stable escape _ y supp
  refine ⟨t,⟨hg.1,(faces t hg.1).mp hg,he⟩,?_⟩
  intro u hu
  exact ClusterCoordinates.unique_expansion Q.chi.colour (adjacency Q) (clusterLabel Q) hn
    (adjacency_symm Q) h0 sh nz stable escape _ u t ((faces u hu.1).mpr hu.2.1) hg (hu.2.2.trans he.symm)

theorem adjacency_nonneg (i j : Q.B) : 0 ≤ adjacency Q i j := by
  by_cases h : i = j
  · simp [adjacency,h]
  · have hg := gram_nonpos Q j i (Ne.symm h)
    simp only [adjacency,if_neg h]
    linarith

theorem adjacency_orth (i j : Q.B) (h : Q.chi.colour i = Q.chi.colour j) :
    adjacency Q i j = 0 := by
  by_cases e : i = j
  · simp [adjacency,e]
  · simp [adjacency,e,gram_orthogonal Q j i h.symm (Ne.symm e)]

theorem simple_positive (i : Q.B) : simpleRoot i ∈ positiveRoots Q.cs := by
  refine ⟨⟨1,i,by simp⟩,?_⟩
  intro j
  by_cases eq : i = j <;> simp [simpleRoot,Finsupp.single_apply,eq]

theorem pos_ne_negative (a : Q.B →₀ ℝ) (ha : a ∈ positiveRoots Q.cs) (i : Q.B) :
    a ≠ -simpleRoot i := by
  intro he
  have h := ha.2 i
  norm_num [he,simpleRoot] at h

theorem simple_injective : Function.Injective (simpleRoot : Q.B → Q.B →₀ ℝ) := by
  intro i j h
  by_contra ne
  have he := congrArg (fun v : Q.B →₀ ℝ => v j) h
  simp [simpleRoot,Finsupp.single_apply,ne] at he

theorem label_nonzero (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) : r ≠ 0 := by
  rcases hr with hp | ⟨i,rfl⟩
  · obtain ⟨g,i,he⟩ := hp.1
    intro hz
    let ρ := F16.CoxeterSystem.geometricRepresentation Q.cs
    have h : ρ g (simpleRoot i) = 0 := he.trans hz
    have inv : simpleRoot i = (0 : Q.B →₀ ℝ) := calc
      simpleRoot i = ρ (g⁻¹*g) (simpleRoot i) := by simp
      _ = ρ g⁻¹ (ρ g (simpleRoot i)) := by rw [map_mul]; rfl
      _ = 0 := by rw [h,map_zero]
    simpa [simpleRoot] using congrArg (fun v : Q.B →₀ ℝ => v i) inv
  · simp [simpleRoot]

noncomputable abbrev fullFlip (b : Bool) := ClusterCoordinates.flip Q.chi.colour (adjacency Q) Finset.univ b

theorem fullFlip_pos (b : Bool) (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) :
    fullFlip Q b r = grp Q (Q.chi.prod b) r :=
  flip_is_group_on_nonneg Q (gram_diag Q) Finset.univ b r hr.2

theorem fullFlip_simple (b : Bool) (k : Q.B) (hk : Q.chi.colour k = b) :
    fullFlip Q b (simpleRoot k) = -simpleRoot k := by
  have h := flip_negative_label Q Finset.univ b k
  have he : fullFlip Q b (-simpleRoot k) = simpleRoot k := by simpa [hk] using h
  exact (congrArg (fullFlip Q b) he).symm.trans
    (ClusterCoordinates.flip_involutive Q.chi.colour (adjacency Q) (adjacency_orth Q) Finset.univ b _)

theorem label_fullFlip (b : Bool) (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) :
    clusterLabel Q (fullFlip Q b r) := by
  classical
  rcases hr with hp | ⟨i,rfl⟩
  · by_cases h : ∃ k, Q.chi.colour k = b ∧ r = simpleRoot k
    · obtain ⟨k,hk,rfl⟩ := h
      exact Or.inr ⟨k,fullFlip_simple Q b k hk⟩
    · rw [fullFlip_pos Q b r hp]
      push_neg at h
      exact Or.inl (F61.RankApi.IndepAux.prodX_pos Q.cs Q.chi b r hp h)
  · change clusterLabel Q (ClusterCoordinates.flip _ _ Finset.univ b _)
    rw [flip_negative_label]
    split
    · exact Or.inl (simple_positive Q i)
    · exact Or.inr ⟨i,rfl⟩

theorem label_stable (I : Finset Q.B) (b : Bool) (r : Q.B →₀ ℝ)
    (hr : clusterLabel Q r) (s : ClusterCoordinates.Supported I r) :
    clusterLabel Q (ClusterCoordinates.flip Q.chi.colour (adjacency Q) I b r) :=
  restricted_label_of_full Q (gram_diag Q) (simple_positive Q) (root_image Q)
    (fun b a h => label_fullFlip Q b a (Or.inl h)) I b r hr s

theorem rotation_flips (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) :
    Rphi Q.chi r = fullFlip Q true (fullFlip Q false r) := by
  classical
  rcases hr with hp | ⟨k,rfl⟩
  · have hn : ¬ ∃ i, Q.chi.colour i = true ∧ r = -simpleRoot i :=
      fun ⟨i,_,h⟩ => pos_ne_negative Q r hp i h
    by_cases hw : ∃ i, Q.chi.colour i = false ∧ r = simpleRoot i
    · rw [Rphi,if_pos hw]
      obtain ⟨i,hi,rfl⟩ := hw
      rw [fullFlip_simple Q false i hi]
      change _ = ClusterCoordinates.flip _ _ Finset.univ true (-simpleRoot i)
      rw [flip_negative_label]
      simp [hi]
    · rw [Rphi,if_neg hw,if_neg hn,fullFlip_pos Q false r hp]
      push_neg at hw
      have hp' := F61.RankApi.IndepAux.prodX_pos Q.cs Q.chi false r hp hw
      change grp Q (Q.chi.prod false) r ∈ positiveRoots Q.cs at hp'
      rw [fullFlip_pos Q true _ hp',map_mul]
      rfl
  · have hw : ¬ ∃ i, Q.chi.colour i = false ∧ (-simpleRoot k : Q.B →₀ ℝ) = simpleRoot i :=
      fun ⟨i,_,h⟩ => pos_ne_negative Q _ (simple_positive Q i) k h.symm
    rw [Rphi,if_neg hw]
    cases hk : Q.chi.colour k
    · have h : ¬ ∃ i, Q.chi.colour i = true ∧ (-simpleRoot k : Q.B →₀ ℝ) = -simpleRoot i := by
        rintro ⟨i,hi,he⟩
        have eq := simple_injective Q (neg_inj.mp he)
        subst i
        simp [hk] at hi
      rw [if_neg h]
      have hf : fullFlip Q false (-simpleRoot k) = simpleRoot k := by
        simpa [hk] using flip_negative_label Q Finset.univ false k
      have hg : grp Q (Q.chi.prod false) (simpleRoot k) = -simpleRoot k :=
        (fullFlip_pos Q false _ (simple_positive Q k)).symm.trans (fullFlip_simple Q false k hk)
      rw [hf,fullFlip_pos Q true _ (simple_positive Q k),map_mul]
      change grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (-simpleRoot k)) = _
      rw [map_neg,hg,neg_neg]
    · rw [if_pos ⟨k,hk,rfl⟩,neg_neg]
      have hf : fullFlip Q false (-simpleRoot k) = -simpleRoot k := by
        simpa [hk] using flip_negative_label Q Finset.univ false k
      rw [hf]
      symm
      simpa [hk] using flip_negative_label Q Finset.univ true k

theorem label_root_shape (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) :
    ClusterCoordinates.RootShape Finset.univ r := by
  rcases hr with h | ⟨i,rfl⟩
  · exact Or.inl h.2
  · exact Or.inr ⟨i,Finset.mem_univ i,rfl⟩

noncomputable abbrev clusterDeg (b : Bool) :=
  ClusterCoordinates.degree Q.chi.colour (adjacency Q) Finset.univ b

theorem rotation_degree (n : ℕ) (a b : Q.B →₀ ℝ) (ha : clusterLabel Q a)
    (hb : clusterLabel Q b) (c : Bool) :
    clusterDeg Q c ((Rphi Q.chi)^[n] a) ((Rphi Q.chi)^[n] b) = clusterDeg Q c a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have mem (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) : clusterLabel Q (Rphi Q.chi r) :=
      (mem_aPos Q.cs _).1 (F61.RankApi.IndepAux.Rphi_mem_aPos Q.cs Q.chi ((mem_aPos Q.cs r).2 hr))
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih _ _ (mem a ha) (mem b hb),
      rotation_flips Q a ha,rotation_flips Q b hb]
    exact ClusterCoordinates.degree_steps _ _ (clusterLabel Q) (adjacency_nonneg Q) (adjacency_symm Q)
      (adjacency_orth Q) (label_root_shape Q) (label_stable Q) Finset.univ [false,true] a b ha hb
      (by intro j hj; simp at hj) (by intro j hj; simp at hj) c

theorem rotation_iter_injective (n : ℕ) (a b : Q.B →₀ ℝ) (ha : clusterLabel Q a)
    (hb : clusterLabel Q b) (he : (Rphi Q.chi)^[n] a = (Rphi Q.chi)^[n] b) : a = b := by
  induction n generalizing a b with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at he
    have mem (r : Q.B →₀ ℝ) (hr : clusterLabel Q r) : clusterLabel Q (Rphi Q.chi r) :=
      (mem_aPos Q.cs _).1 (F61.RankApi.IndepAux.Rphi_mem_aPos Q.cs Q.chi ((mem_aPos Q.cs r).2 hr))
    have h := ih _ _ (mem a ha) (mem b hb) he
    rw [rotation_flips Q a ha,rotation_flips Q b hb] at h
    exact (ClusterCoordinates.flip_involutive _ _ (adjacency_orth Q) Finset.univ false).injective
      ((ClusterCoordinates.flip_involutive _ _ (adjacency_orth Q) Finset.univ true).injective h)

theorem degree_compat (a b : Q.B →₀ ℝ) (ha : clusterLabel Q a) (hb : clusterLabel Q b)
    (ne : a ≠ b) (c : Bool) : clusterDeg Q c a b = 0 ↔ Compat Q.chi a b := by
  constructor
  · intro hd
    obtain ⟨k,i,he⟩ := F49.C1Api.iterate_neg Q.cs Q.chi a ((mem_aPos Q.cs a).2 ha)
    refine ⟨k,i,he,?_⟩
    rw [← rotation_degree Q k a b ha hb c,he] at hd
    change ClusterCoordinates.degree Q.chi.colour (adjacency Q) Finset.univ c (-Finsupp.single i 1) _ = 0 at hd
    rw [ClusterCoordinates.degree_neg_simple _ _ (adjacency_nonneg Q) _ _ (Finset.mem_univ i)] at hd
    apply le_antisymm (hd ▸ le_max_right 0 _)
    have hr : ∀ n, clusterLabel Q ((Rphi Q.chi)^[n] b) := by
      intro n
      exact (mem_aPos Q.cs _).1 (Set.MapsTo.iterate (f := Rphi Q.chi)
        (s := (↑(aPos Q.cs) : Set _)) (fun _ h => F61.RankApi.IndepAux.Rphi_mem_aPos Q.cs Q.chi h)
        n ((mem_aPos Q.cs b).2 hb))
    rcases hr k with hp | ⟨j,hj⟩
    · exact hp.2 i
    · have h : j ≠ i := by
        rintro rfl
        exact ne (rotation_iter_injective Q k a b ha hb (he.trans hj.symm))
      simp [hj,simpleRoot,Finsupp.single_apply,h]
  · rintro ⟨k,i,ha',hb'⟩
    rw [← rotation_degree Q k a b ha hb c,ha']
    change ClusterCoordinates.degree Q.chi.colour (adjacency Q) Finset.univ c (-Finsupp.single i 1) _ = 0
    rw [ClusterCoordinates.degree_neg_simple _ _ (adjacency_nonneg Q) _ _ (Finset.mem_univ i),hb',max_self]

theorem gamma_face_iff (S : Finset (Q.B →₀ ℝ)) :
    S ∈ gammaC Q.chi ↔ S ⊆ aPos Q.cs ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat Q.chi a b := by
  classical
  simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]

theorem good_iff_face (t : (Q.B →₀ ℝ) →₀ ℝ) (hn : ∀ r, 0 ≤ t r) :
    ClusterCoordinates.Good Q.chi.colour (adjacency Q) (clusterLabel Q) Finset.univ t ↔
      t.support ∈ gammaC Q.chi := by
  classical
  constructor
  · intro ht
    apply (gamma_face_iff Q _).mpr
    refine ⟨fun r h => (mem_aPos Q.cs r).2 (ht.2.1 _ h).1,?_⟩
    intro a ha b hb ne
    exact (degree_compat Q _ _ (ht.2.1 a ha).1 (ht.2.1 b hb).1 ne true).1 (ht.2.2 _ ha _ hb ne true)
  · intro h
    obtain ⟨hs,hp⟩ := (gamma_face_iff Q _).mp h
    have lab (r : Q.B →₀ ℝ) (hr : r ∈ t.support) : clusterLabel Q r :=
      (mem_aPos Q.cs _).1 (hs hr)
    exact ⟨hn,fun r hr => ⟨lab r hr,by intro j hj; simp at hj⟩,
      fun a ha b hb ne c => (degree_compat Q a b (lab a ha) (lab b hb) ne c).2 (hp a ha b hb ne)⟩

theorem face_label {S : Finset (Q.B →₀ ℝ)} (h : S ∈ gammaC Q.chi) {r : Q.B →₀ ℝ}
    (hr : r ∈ S) : clusterLabel Q r :=
  (mem_aPos Q.cs _).1 (((gamma_face_iff Q _).mp h).1 hr)

theorem negative_face_zero (S : Finset (Q.B →₀ ℝ)) (hS : S ∈ gammaC Q.chi) (i : Q.B)
    (hi : -simpleRoot i ∈ S) (b : Q.B →₀ ℝ) (hb : b ∈ S) (ne : b ≠ -simpleRoot i) : b i = 0 := by
  have hr := face_label Q hS hb
  have hd := (degree_compat Q _ _ (face_label Q hS hi) hr ne.symm true).2
    (((gamma_face_iff Q _).mp hS).2 _ hi b hb ne.symm)
  change ClusterCoordinates.degree _ _ Finset.univ true (-Finsupp.single i 1) b = 0 at hd
  rw [ClusterCoordinates.degree_neg_simple _ _ (adjacency_nonneg Q) _ _ (Finset.mem_univ i)] at hd
  apply le_antisymm (hd ▸ le_max_right 0 _)
  rcases hr with hp | ⟨k,rfl⟩
  · exact hp.2 i
  · have hk : k ≠ i := fun e => ne (e ▸ rfl)
    simp [simpleRoot,Finsupp.single_apply,hk]

theorem outside_colour (i : Q.B) (hi : ¬ InJ Q F i) :
    Q.chi.colour i = !(jcol F) := by
  change Q.chi.colour i ≠ jcol F at hi
  cases h : Q.chi.colour i <;> cases e : jcol F <;> simp_all

theorem cK_on_simple (i : Q.B) (hi : ¬ InJ Q F i) :
    grp Q (cK Q F) (simpleRoot i) = -simpleRoot i :=
  (fullFlip_pos Q (!(jcol F)) _ (simple_positive Q i)).symm.trans
    (fullFlip_simple Q _ i (outside_colour Q F i hi))

theorem reflect_face (S : Finset (Q.B →₀ ℝ)) (hS : S ∈ gammaC Q.chi)
    (hJ : ∀ i, InJ Q F i → -simpleRoot i ∉ S) :
    S.image (grp Q (cK Q F)) ∈ gammaC Q.chi := by
  classical
  let k := !(jcol F)
  have eq (r : Q.B →₀ ℝ) (hr : r ∈ S) : grp Q (cK Q F) r = fullFlip Q k r := by
    rcases face_label Q hS hr with hp | ⟨i,rfl⟩
    · exact (fullFlip_pos Q k r hp).symm
    · have h : ¬ InJ Q F i := fun hi => hJ i hi hr
      have hc : Q.chi.colour i = k := outside_colour Q F i h
      rw [map_neg,cK_on_simple Q F i h,neg_neg]
      symm
      simpa [hc] using flip_negative_label Q Finset.univ k i
  have im : S.image (grp Q (cK Q F)) = S.image (fullFlip Q k) := Finset.image_congr eq
  rw [im]
  apply (gamma_face_iff Q _).mpr
  constructor
  · intro r hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
    exact (mem_aPos Q.cs _).2 (label_fullFlip Q _ b (face_label Q hS hb))
  · intro r hr s hs ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    have ab : a ≠ b := fun h => ne (congrArg _ h)
    have pa := face_label Q hS ha
    have pb := face_label Q hS hb
    apply (degree_compat Q _ _ (label_fullFlip Q _ _ pa) (label_fullFlip Q _ _ pb) ne k).1
    exact (ClusterCoordinates.degree_flip_same _ _ (adjacency_orth Q) Finset.univ k a b).trans
      ((degree_compat Q a b pa pb ab k).2 (((gamma_face_iff Q _).mp hS).2 _ ha _ hb ab))

open Classical in
/-- Lemma Omega, the unsigned simplicial fan on the projected atom rays: Each vector of the closed orthant has
a unique nonnegative expansion supported on an Omega face. -/
theorem omega_unique_position_expansion (hm : 2 ≤ mJ Q F) (x : EJ Q F) (hx : ∀ j, 0 ≤ x j)
    (pick : ↥((Omega Q F).biUnion id) → Q.B →₀ ℝ) (hpick : ∀ a, pick a ∈ a.val.val) :
    ∃! w : ↥((Omega Q F).biUnion id) → ℝ, (∀ a,0 ≤ w a) ∧
      (Finset.univ.filter (fun a => w a ≠ 0)).image (fun a => a.val) ∈ Omega Q F ∧
      ∑ a, w a • jpos Q F (pick a) = x := by
  classical
  apply omega_of_ambient_expansions Q F x hx pick hpick
  intro y hy he
  apply fixed_support_from_cluster_expansion Q F y hy
  · intro j
    change 0 ≤ jpos Q F y j
    simpa [he] using hx j
  · exact ambient_fan_from_pairing Q (gram_diag Q) (adjacency_nonneg Q) (adjacency_orth Q)
      (label_nonzero Q) (label_stable Q) (good_iff_face Q) y
  · exact fun _ hs _ ha => face_label Q hs ha
  · exact negative_face_zero Q
  · exact reflect_face Q F
  · exact cK_on_simple Q F

open Classical in
/-- The original, unsigned orthant with its marked coordinate facets. -/
theorem omega_orthant_position_chart (hm : 2 ≤ mJ Q F) :
    let B := (Omega Q F).biUnion id
    ∃ r : ↥B → EJ Q F,
      let face := fun w : ↥B → ℝ => (Finset.univ.filter (fun a => w a ≠ 0)).image (fun a => a.val)
      let value := fun w : ↥B → ℝ => ∑ a, w a • r a
      (∀ a j, 0 ≤ r a j ∧ (r a j ≠ 0 ↔ ∃ b ∈ a.val.val, b j.val ≠ 0)) ∧
      (∀ x : EJ Q F, (∀ j,0 ≤ x j) → ∃! w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧ face w ∈ Omega Q F ∧ value w = x) ∧
      (∀ P, IsComplex P → P ⊆ Omega Q F → ∀ x : EJ Q F,
        (∃ w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧ face w ∈ P ∧ value w = x) ↔ x ∈ realOf Q F P) ∧
      (∀ j : {j : Q.B // InJ Q F j}, ∀ x : EJ Q F, (∀ l,0 ≤ x l) →
        ((∃ w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧ face w ∈ OmPiece Q F (simpleRoot j.val) ∧ value w = x) ↔ x j = 0)) := by
  classical
  let B := (Omega Q F).biUnion id
  let pick (a : ↥((Omega Q F).biUnion id)) := (atom_root_exists Q F a).choose
  have spec (a) : pick a ∈ positiveRoots Q.cs ∧ atomOf Q F (pick a) = a.val := (atom_root_exists Q F a).choose_spec
  let r (a) := jpos Q F (pick a)
  let s := fun w : ↥((Omega Q F).biUnion id) → ℝ => Finset.univ.filter (fun a => w a ≠ 0)
  let face := fun w : ↥((Omega Q F).biUnion id) → ℝ => (s w).image (fun a => a.val)
  let val := fun w : ↥((Omega Q F).biUnion id) → ℝ => ∑ a, w a • r a
  have hn (a : ↥((Omega Q F).biUnion id)) (j) : 0 ≤ r a j := (ray_props Q F pick spec a).1 j
  have supp (a : ↥((Omega Q F).biUnion id)) (j : {i : Q.B // InJ Q F i}) :
      r a j ≠ 0 ↔ ∃ b ∈ a.val.val, b j.val ≠ 0 := by
    constructor
    · intro h
      exact ⟨pick a,(ray_props Q F pick spec a).2.1,h⟩
    · rintro ⟨b,hb,h⟩
      exact fun he => h ((congrFun ((ray_props Q F pick spec a).2.2 b hb) j).trans he)
  refine ⟨r,fun a j => ⟨hn a j,supp a j⟩,(fun x hx => omega_unique_position_expansion Q F hm x hx pick (fun a => (ray_props Q F pick spec a).2.1)),
    weights_in_subcomplex Q F pick spec,?_⟩
  intro j x hx
  have zeros (w : ↥((Omega Q F).biUnion id) → ℝ) (hw : ∀ a,0 ≤ w a) :
      val w j = 0 ↔ ∀ a ∈ s w, r a j = 0 := by
    change (∑ a, w a • r a) j = 0 ↔ _
    rw [Finset.sum_apply]
    constructor
    · intro he a ha
      have hle : w a * r a j ≤ ∑ b, (w b • r b) j :=
        Finset.single_le_sum (fun b _ => mul_nonneg (hw b) (hn b j)) (Finset.mem_univ a)
      have hz : w a * r a j = 0 := le_antisymm (he ▸ hle) (mul_nonneg (hw a) (hn a j))
      exact (mul_eq_zero.mp hz).resolve_left (Finset.mem_filter.mp ha).2
    · intro h
      apply Finset.sum_eq_zero
      intro a _
      by_cases h' : w a = 0
      · simp [h']
      · change w a * r a j = 0
        rw [h a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩),mul_zero]
  constructor
  · rintro ⟨w,hw,hp,he⟩
    change val w = x at he
    rw [← he]
    apply (zeros w hw).2
    intro a ha
    have hroot := (Finset.mem_filter.mp hp).2 a.val (Finset.mem_image_of_mem _ ha)
      (pick a) (ray_props Q F pick spec a).2.1
    exact (coord_wall Q _ _).1 hroot
  · intro hz
    obtain ⟨w,⟨hw,hs,he⟩,_⟩ := omega_unique_position_expansion Q F hm x hx pick (fun a => (ray_props Q F pick spec a).2.1)
    change val w = x at he
    refine ⟨w,hw,Finset.mem_filter.mpr ⟨hs,?_⟩,he⟩
    intro a ha b hb
    obtain ⟨a,hin,rfl⟩ := Finset.mem_image.mp ha
    apply (coord_wall Q _ _).2
    exact (congrFun ((ray_props Q F pick spec a).2.2 b hb) j).trans ((zeros w hw).1 (he ▸ hz) a hin)

end UnsignedCoordinates

open Classical in
theorem double_finset_orthant {A W I : Type} [LinearOrder A] [Fintype W] [LinearOrder W] [Fintype I] [DecidableEq I]
    (K : Finset (Finset A)) (B : Finset A) (hK : ∀ s ∈ K, s ⊆ B)
    (r : ↥B → I → ℝ) (hn : ∀ a j,0 ≤ r a j) (L : (I → Bool) → A → W)
    (key : ∀ e h (a b : ↥B), L e a.val = L h b.val ↔ a = b ∧ ∀ j,r a j ≠ 0 → e j = h j)
    (unique : ∀ x : I → ℝ, (∀ j,0 ≤ x j) → ∃! w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧
      (Finset.univ.filter (fun a => w a ≠ 0)).image Subtype.val ∈ K ∧ ∑ a, w a • r a = x) :
    let signed := fun Y : Finset (Finset A) => Finset.univ.biUnion (fun e : I → Bool => Y.image (fun t => t.image (L e)))
    ∃ u : W → I → ℝ,
      Function.Bijective (fun w : {w : W → ℝ // (∀ a,0 ≤ w a) ∧
        Finset.univ.filter (fun a => w a ≠ 0) ∈ signed K} => ∑ a, w.val a • u a) ∧
      ∀ Y, Y ⊆ K → ∀ x : I → ℝ,
        (∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧ Finset.univ.filter (fun a => w a ≠ 0) ∈ signed Y ∧ ∑ a, w a • u a = x) ↔
        ∃ w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧ (Finset.univ.filter (fun a => w a ≠ 0)).image Subtype.val ∈ Y ∧
          ∑ a, w a • r a = fun j => |x j| := by
  classical
  intro signed
  let L' (e : I → Bool) (a : ↥B) := L e a.val
  let model (Y : Finset (Finset A)) := (Finset.univ : Finset ↥B).powerset.filter (fun t => t.image Subtype.val ∈ Y)
  let lift (Y : Finset (Finset ↥B)) := Finset.univ.biUnion (fun e : I → Bool => Y.image (fun t => t.image (L' e)))
  have mem (Y t) : t ∈ model Y ↔ t.image Subtype.val ∈ Y :=
    ⟨fun ht => (Finset.mem_filter.mp ht).2,fun ht => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),ht⟩⟩
  have ml (Y) (hY : Y ⊆ K) : lift (model Y) = signed Y := by
    ext t
    simp only [lift,signed,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨e,a,ha,rfl⟩
      exact ⟨e,a.image Subtype.val,(mem _ _).mp ha,by simp [Finset.image_image,Function.comp_def,L']⟩
    · rintro ⟨e,s,hs,rfl⟩
      let a := Finset.univ.filter (fun v : ↥B => v.val ∈ s)
      have he : a.image Subtype.val = s := by
        ext v
        constructor
        · intro h
          obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hb).2
        · intro hv
          exact Finset.mem_image.mpr ⟨⟨v,hK s (hY hs) hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
      refine ⟨e,a,(mem _ _).mpr (he ▸ hs),?_⟩
      conv_rhs => rw [← he,Finset.image_image]
      rfl
  let sv (w : ↥B → ℝ) := Finset.univ.filter (fun a => w a ≠ 0)
  let sw (w : W → ℝ) := Finset.univ.filter (fun a => w a ≠ 0)
  let pos (w : ↥B → ℝ) := ∑ a, w a • r a
  have hu (x : I → ℝ) (hx : ∀ j,0 ≤ x j) :
      ∃! w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧ sv w ∈ model K ∧ pos w = x := by
    obtain ⟨w,⟨hw,hs,he⟩,one⟩ := unique x hx
    exact ⟨w,⟨hw,(mem _ _).2 hs,he⟩,fun v ⟨hv,ht,heq⟩ => one v ⟨hv,(mem _ _).1 ht,heq⟩⟩
  obtain ⟨u,hbij,regs⟩ := double_orthant (model K) r hn L' key hu
  let bijectiveOn (Y : Finset (Finset W)) :=
    Function.Bijective (fun w : {w : W → ℝ // (∀ a,0 ≤ w a) ∧ sw w ∈ Y} => ∑ a, w.val a • u a)
  let regOn (Y : Finset (Finset W)) (x : I → ℝ) :=
    ∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧ sw w ∈ Y ∧ ∑ a, w a • u a = x
  refine ⟨u,?_,?_⟩
  · have h : bijectiveOn (lift (model K)) := hbij
    exact (congrArg bijectiveOn (ml K (fun _ ht => ht))).mp h
  · intro Y hs x
    have hh : regOn (lift (model Y)) x ↔ ∃ w : ↥B → ℝ, (∀ a,0 ≤ w a) ∧ sv w ∈ model Y ∧
      pos w = fun j => |x j| := regs (model Y) x
    change regOn (signed Y) x ↔ _
    rw [← ml Y hs]
    exact hh.trans ⟨fun ⟨w,hw,ht,he⟩ => ⟨w,hw,(mem _ _).1 ht,he⟩,
      fun ⟨w,hw,ht,he⟩ => ⟨w,hw,(mem _ _).2 ht,he⟩⟩

open Classical in
/-- This is a statement about the original atom fan,
independent of the chambers of any complement. -/
theorem signed_orthant_position_realization (hm : 2 ≤ mJ Q F)
    {W : Type} [Fintype W] [LinearOrder W]
    (L : ({j : Q.B // InJ Q F j} → Bool) → AtomOf (Q.B →₀ ℝ) → W)
    (hL : ∀ ε η a, a ∈ (Omega Q F).biUnion id → ∀ b, b ∈ (Omega Q F).biUnion id →
      (L ε a = L η b ↔ a = b ∧ ∀ j : {j : Q.B // InJ Q F j},
        (∃ r ∈ a.val, r j.val ≠ 0) → ε j = η j)) :
    let signed := fun (Y : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) =>
      Finset.univ.biUnion (fun ε : {j : Q.B // InJ Q F j} → Bool => Y.image (fun t => t.image (L ε)))
    ∃ u : W → EJ Q F,
      let reg := fun (Y : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) (x : EJ Q F) =>
        ∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧ Finset.univ.filter (fun a => w a ≠ 0) ∈ signed Y ∧ ∑ a, w a • u a = x
      Function.Bijective (fun w : {w : W → ℝ // (∀ a,0 ≤ w a) ∧
        Finset.univ.filter (fun a => w a ≠ 0) ∈ signed (Omega Q F)} => ∑ a, w.val a • u a) ∧
      (∀ P, IsComplex P → P ⊆ Omega Q F → ∀ x, reg P x ↔ fold Q F x ∈ realOf Q F P) ∧
      (∀ j : {j : Q.B // InJ Q F j}, ∀ x, reg (OmPiece Q F (simpleRoot j.val)) x ↔ x j = 0) := by
  classical
  let B := (Omega Q F).biUnion id
  let E := {j : Q.B // InJ Q F j} → Bool
  obtain ⟨r,hr,uni,hreal,hw⟩ := omega_orthant_position_chart Q F hm
  have key (e h : E) (a b : ↥B) : L e a.val = L h b.val ↔ a = b ∧ ∀ j, r a j ≠ 0 → e j = h j := by
    rw [hL e h _ a.property _ b.property]
    exact ⟨fun ⟨he,hs⟩ => ⟨Subtype.ext he,fun j hj => hs j ((hr a j).2.mp hj)⟩,
      fun ⟨he,hs⟩ => ⟨congrArg Subtype.val he,fun j hj => hs j ((hr a j).2.mpr hj)⟩⟩
  have inB (s) (hs : s ∈ Omega Q F) : s ⊆ B := fun a ha => Finset.mem_biUnion.mpr ⟨s,hs,ha⟩
  obtain ⟨u,hbij,reg⟩ := double_finset_orthant (Omega Q F) B inB r (fun a j => (hr a j).1) L key uni
  exact ⟨u,hbij,fun P hp hs x => (reg P hs x).trans (hreal P hp hs _),
    fun j x => (reg _ (Finset.filter_subset ..) x).trans
      ((hw j (fold Q F x) (fun l => abs_nonneg _)).trans abs_eq_zero)⟩

open Classical in
/-- Direct chamber completion and integral homology via Mayer–Vietoris. -/
theorem signed_chamber_fan_sphere
    (P X : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) (T : Finset Q.B)
    (hm : 2 ≤ mJ Q F) (hP : IsComplex P) (hPΩ : P ⊆ Omega Q F)
    (hT : ∀ j ∈ T, InJ Q F j)
    (hX : ∀ t, t ∈ X ↔ t ∈ Omega Q F ∧
      (t ∈ P ∨ ∃ j ∈ T, t ∈ OmPiece Q F (simpleRoot j)))
    (hc : X = Omega Q F ∨
      let U := {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F P} ∩
        {x | ∀ j : {j : Q.B // InJ Q F j}, j.val ∈ T → x j ≠ 0}
      ∀ x ∈ U, Convex ℝ (connectedComponentIn U x))
    {W : Type} [Fintype W] [LinearOrder W]
    (L : ({j : Q.B // InJ Q F j} → Bool) → AtomOf (Q.B →₀ ℝ) → W)
    (hL : ∀ ε η a, a ∈ (Omega Q F).biUnion id → ∀ b, b ∈ (Omega Q F).biUnion id →
      (L ε a = L η b ↔ a = b ∧ ∀ j : {j : Q.B // InJ Q F j},
        (∃ r ∈ a.val, r j.val ≠ 0) → ε j = η j)) :
    ∃ (k : ℕ) (incl : W ↪o Fin k) (D : Fin k → Finset (Finset (Fin k))),
      let S := Finset.univ.image (fun w => incl w)
      let A := Finset.univ.biUnion (fun ε : {j : Q.B // InJ Q F j} → Bool =>
        X.image (fun σ => σ.image (fun a => incl (L ε a))))
      IsHomologySphere (A ∪ (if X = Omega Q F then ∅ else
        Sᶜ.biUnion (fun z => ((D z) ∩ A).image (insert z)))) ((mJ Q F : ℤ) - 1) := by
  classical
  let signed := fun (Y : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) =>
    Finset.univ.biUnion (fun ε : {j : Q.B // InJ Q F j} → Bool => Y.image (fun t => t.image (L ε)))
  obtain ⟨u,bij,real,wall⟩ := signed_orthant_position_realization Q F hm L hL
  let reg (Y) (x : EJ Q F) := ∃ w : W → ℝ, (∀ a,0 ≤ w a) ∧
    Finset.univ.filter (fun a => w a ≠ 0) ∈ signed Y ∧ ∑ a, w a • u a = x
  have mem (Y) (s) : s ∈ signed Y ↔ ∃ ε t, t ∈ Y ∧ t.image (L ε) = s := by
    simp only [signed,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  have mono {Y Z} (h : Y ⊆ Z) : signed Y ⊆ signed Z := by
    intro t ht
    obtain ⟨e,a,ha,rfl⟩ := (mem _ _).mp ht
    exact (mem _ _).mpr ⟨e,a,h ha,rfl⟩
  have rmono {Y Z} (h : Y ⊆ Z) {x} (hx : reg Y x) : reg Z x := by
    obtain ⟨w,hw,hs,he⟩ := hx
    exact ⟨w,hw,mono h hs,he⟩
  have hXC : IsComplex X := by
    refine ⟨(hX _).mpr ⟨(omega_complex Q F).1,Or.inl hP.1⟩,?_⟩
    intro t ht s hs
    obtain ⟨ho,hp⟩ := (hX t).mp ht
    apply (hX s).mpr
    refine ⟨(omega_complex Q F).2 _ ho _ hs,?_⟩
    rcases hp with h | ⟨j,hj,h⟩
    · exact Or.inl (hP.2 _ h _ hs)
    · exact Or.inr ⟨j,hj,(piece_complex Q F _).2 _ h _ hs⟩
  have decomp (x : EJ Q F) : reg X x ↔ reg P x ∨ ∃ j ∈ T, reg (OmPiece Q F (simpleRoot j)) x := by
    constructor
    · rintro ⟨w,hw,hs,he⟩
      obtain ⟨e,t,ht,ha⟩ := (mem _ _).mp hs
      rcases ((hX t).mp ht).2 with hp | ⟨j,hj,hp⟩
      · exact Or.inl ⟨w,hw,(mem _ _).mpr ⟨e,t,hp,ha⟩,he⟩
      · exact Or.inr ⟨j,hj,w,hw,(mem _ _).mpr ⟨e,t,hp,ha⟩,he⟩
    · rintro (h | ⟨j,hj,h⟩)
      · exact rmono (fun t ht => (hX t).mpr ⟨hPΩ ht,Or.inl ht⟩) h
      · exact rmono (fun t ht => (hX t).mpr ⟨(Finset.mem_filter.mp ht).1,Or.inr ⟨j,hj,ht⟩⟩) h
  have zer : (0 : EJ Q F) ∈ realOf Q F P := ⟨∅,hP.1,0,fun _ => le_rfl,by simp⟩
  have hcv : ∀ x ∈ {x : EJ Q F | ¬reg X x}, Convex ℝ (connectedComponentIn {x | ¬reg X x} x) := by
    rcases hc with he | hc
    · subst X
      intro x hx
      obtain ⟨⟨w,hw,hs⟩,he⟩ := bij.2 x
      exact False.elim (hx ⟨w,hw,hs,he⟩)
    · have he : {x : EJ Q F | ¬reg X x} =
          {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F P} ∩
          {x | ∀ j : {j : Q.B // InJ Q F j}, j.val ∈ T → x j ≠ 0} := by
        ext x
        change (¬reg X x) ↔ _
        have hr : reg P x ↔ fold Q F x ∈ realOf Q F P := real P hP hPΩ x
        rw [decomp,not_or,hr]
        constructor
        · rintro ⟨hr,hn⟩
          exact ⟨⟨fun he => hr (he ▸ zer),hr⟩,fun j hj he => hn ⟨j.val,hj,(wall j x).mpr he⟩⟩
        · rintro ⟨⟨_,hr⟩,hn⟩
          exact ⟨hr,fun ⟨j,hj,h⟩ => hn ⟨j,hT j hj⟩ hj ((wall ⟨j,hT j hj⟩ x).mp h)⟩
      rwa [he]
  obtain ⟨k,incl,D,hs,whole⟩ := convex_complement_completion (signed (Omega Q F)) (signed X)
    (union_images_complex _ (omega_complex Q F) L) (union_images_complex X hXC L)
    (mono (fun t ht => ((hX t).mp ht).1)) u bij hcv
  refine ⟨k,incl,D,?_⟩
  let S := Finset.univ.image (fun w => incl w)
  let A := Finset.univ.biUnion (fun ε : {j : Q.B // InJ Q F j} → Bool =>
    X.image (fun σ => σ.image (fun a => incl (L ε a))))
  have mapX : (signed X).image (fun t => t.image (fun a => incl a)) = A := by
    ext t
    simp only [Finset.mem_image,mem,signed,A,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨e,a,ha,rfl⟩,rfl⟩
      exact ⟨e,a,ha,by simp [Finset.image_image,Function.comp_def]⟩
    · rintro ⟨e,a,ha,rfl⟩
      exact ⟨_,⟨e,a,ha,rfl⟩,by simp [Finset.image_image,Function.comp_def]⟩
  have rank : Fintype.card {j : Q.B // InJ Q F j} = mJ Q F := by
    rw [Fintype.card_subtype]; rfl
  rw [mapX,rank] at hs
  change IsHomologySphere (A ∪ (if X = Omega Q F then ∅ else
    Sᶜ.biUnion (fun z => ((D z) ∩ A).image (insert z)))) _
  by_cases he : X = Omega Q F
  · have hz := whole (congrArg signed he)
    have hez : Sᶜ.biUnion (fun z => ((D z) ∩ A).image (insert z)) = ∅ := by
      ext t
      simp [hz]
    change IsHomologySphere (A ∪ Sᶜ.biUnion (fun z => ((D z) ∩ A).image (insert z))) _ at hs
    rw [hez,Finset.union_empty] at hs
    simpa only [ite_eq_left he,Finset.union_empty] using hs
  · simpa only [ite_eq_right he] using hs

end ParabolicReference

theorem signed_chamber_completion
    (P X : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) (T : Finset Q.B)
    (hm : 2 ≤ mJ Q F) (hP : IsComplex P) (hPΩ : P ⊆ Omega Q F)
    (hT : ∀ j ∈ T, InJ Q F j)
    (hX : ∀ t, t ∈ X ↔ t ∈ Omega Q F ∧
      (t ∈ P ∨ ∃ j ∈ T, t ∈ OmPiece Q F (simpleRoot j)))
    (hc : X = Omega Q F ∨
      let U := {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F P} ∩
        {x | ∀ j : {j : Q.B // InJ Q F j}, j.val ∈ T → x j ≠ 0}
      ∀ x ∈ U, Convex ℝ (connectedComponentIn U x))
    {W : Type} [Fintype W] [LinearOrder W]
    (L : ({j : Q.B // InJ Q F j} → Bool) → AtomOf (Q.B →₀ ℝ) → W)
    (hL : ∀ ε η a, a ∈ (Omega Q F).biUnion id → ∀ b, b ∈ (Omega Q F).biUnion id →
      (L ε a = L η b ↔ a = b ∧ ∀ j : {j : Q.B // InJ Q F j},
        (∃ r ∈ a.val, r j.val ≠ 0) → ε j = η j)) :
    ∃ (k : ℕ) (incl : W ↪o Fin k) (Δ : Finset (Finset (Fin k))),
      let S := Finset.univ.image (fun w => incl w)
      IsHomologySphere Δ ((mJ Q F : ℤ) - 1) ∧
      (∀ t, t ∈ induced Δ S ↔ ∃ ε σ, σ ∈ X ∧ (σ.image (fun a => incl (L ε a))) = t) ∧
      (∀ t ∈ Δ, (t \ S).card ≤ 1) ∧ (X = Omega Q F → ∀ t ∈ Δ, t ⊆ S) := by
  classical
  obtain ⟨k, incl, D, hsphere⟩ := signed_chamber_fan_sphere Q F P X T hm hP hPΩ hT hX hc L hL
  let S := Finset.univ.image (fun w => incl w)
  let A := Finset.univ.biUnion (fun ε : {j : Q.B // InJ Q F j} → Bool =>
    X.image (fun σ => σ.image (fun a => incl (L ε a))))
  let cones := Sᶜ.biUnion (fun z => ((D z) ∩ A).image (insert z))
  let C := if X = Omega Q F then ∅ else cones
  let Δ := A ∪ C
  have hA (t) : t ∈ A ↔ ∃ ε σ, σ ∈ X ∧ σ.image (fun a => incl (L ε a)) = t := by
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  have hAS {t} (ht : t ∈ A) : t ⊆ S := by
    obtain ⟨ε, σ, _, rfl⟩ := (hA _).mp ht
    intro w hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcface {t} (ht : t ∈ C) : ∃ z ∉ S, ∃ τ ∈ A, insert z τ = t := by
    have ht' : t ∈ cones := by
      by_cases he : X = Omega Q F
      · simp [C, he] at ht
      · simpa [C, he] using ht
    obtain ⟨z, hz, hz'⟩ := Finset.mem_biUnion.mp ht'
    obtain ⟨τ, hτ, he⟩ := Finset.mem_image.mp hz'
    exact ⟨z, Finset.mem_compl.mp hz, τ, (Finset.mem_inter.mp hτ).2, he⟩
  refine ⟨k, incl, Δ, hsphere, ?_, ?_, ?_⟩
  · intro t
    rw [← hA]
    constructor
    · intro ht
      obtain ⟨ht, hsub⟩ := Finset.mem_filter.mp ht
      rcases Finset.mem_union.mp ht with h | h
      · exact h
      · obtain ⟨z, hz, τ, _, rfl⟩ := hcface h
        exact False.elim (hz (hsub (Finset.mem_insert_self _ _)))
    · exact fun ht => Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ht, hAS ht⟩
  · intro t ht
    change (t \ S).card ≤ 1
    rcases Finset.mem_union.mp ht with ha | hc
    · have he : t \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (hAS ha)
      simp [he]
    · obtain ⟨z, _, τ, ha, rfl⟩ := hcface hc
      have hsub : insert z τ \ S ⊆ {z} := by
        intro a hh
        obtain ⟨hmem, hn⟩ := Finset.mem_sdiff.mp hh
        rcases Finset.mem_insert.mp hmem with he | ht
        · exact Finset.mem_singleton.mpr he
        · exact False.elim (hn (hAS ha ht))
      simpa using Finset.card_le_card hsub
  · intro he t ht
    apply hAS
    simpa [Δ, C, he] using ht

theorem supported_atom (hd : OrthDatum Q F q) (hsc : SC Q F q) :
    ∃ a, ({a} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Omega Q F ∧
      ∃ j : {j : Q.B // InJ Q F j}, ∃ b ∈ a.val, b j.val ≠ 0 := by
  classical
  obtain ⟨x, hx, hne⟩ := old_has_nonzero Q F q hd hsc
  obtain ⟨s, hs, t, _, he⟩ := hx
  have hsΩ : s ∈ Omega Q F := (Finset.mem_filter.mp hs).1
  by_contra! hn
  apply hne
  funext j
  rw [he, Finset.sum_apply]
  change ∑ b ∈ s.biUnion (fun A => A.val), (t b • jpos Q F b) j = 0
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hb
  have hsing := (omega_complex Q F).2 s hsΩ {a} (Finset.singleton_subset_iff.mpr ha)
  change t b * b j.val = 0
  rw [hn a hsing j b hb, mul_zero]

theorem simplicial_chamber_model
    (hd : OrthDatum Q F q) (hsc : SC Q F q)
    (P X : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) (T : Finset Q.B)
    (hP : IsComplex P) (hPΩ : P ⊆ Omega Q F) (hT : ∀ j ∈ T, InJ Q F j)
    (hX : ∀ t, t ∈ X ↔ t ∈ Omega Q F ∧
      (t ∈ P ∨ ∃ j ∈ T, t ∈ OmPiece Q F (simpleRoot j)))
    (hc : X = Omega Q F ∨
      let U := {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F P} ∩
        {x | ∀ j : {j : Q.B // InJ Q F j}, j.val ∈ T → x j ≠ 0}
      ∀ x ∈ U, Convex ℝ (connectedComponentIn U x)) :
    ∃ (k : ℕ) (Δ : Finset (Finset (Fin k))) (S : Finset (Fin k))
      (s : AtomOf (Q.B →₀ ℝ) → Fin k) (r : Fin k → AtomOf (Q.B →₀ ℝ)),
      IsHomologySphere Δ ((mJ Q F : ℤ) - 1) ∧
      (∀ t ∈ X, t.image s ∈ induced Δ S ∧ StrictMonoOn s (t : Set _)) ∧
      (∀ t ∈ induced Δ S, t.image r ∈ X ∧ StrictMonoOn r (t : Set _)) ∧
      (∀ t ∈ X, ∀ a ∈ t, r (s a) = a) ∧
      (∀ t ∈ Δ, (t \ S).card ≤ 1) ∧
      (X = Omega Q F → (∀ t ∈ Δ, t ⊆ S) ∧ ∃ z, {z} ∈ Δ ∧ ∀ t ∈ X, z ∉ t.image s) := by
  classical
  let B := (Omega Q F).biUnion id
  let E := {j : Q.B // InJ Q F j} → Bool
  let W := ↥B ×ₗ Fin (Fintype.card E)
  have hpool {t} (ht : t ∈ Omega Q F) {a} (ha : a ∈ t) : a ∈ B :=
    Finset.mem_biUnion.mpr ⟨t, ht, ha⟩
  obtain ⟨a₀, ha₀, j₀, hj₀⟩ := supported_atom Q F q hd hsc
  have haB : a₀ ∈ B := hpool ha₀ (Finset.mem_singleton_self _)
  let base (a : AtomOf (Q.B →₀ ℝ)) : ↥B := if h : a ∈ B then ⟨a,h⟩ else ⟨a₀, haB⟩
  have hbase {a} (ha : a ∈ B) : (base a).val = a := by simp [base, ha]
  let mask (ε : E) (a : AtomOf (Q.B →₀ ℝ)) : E :=
    fun j => if ∃ b ∈ a.val, b j.val ≠ 0 then ε j else false
  let L (ε : E) (a : AtomOf (Q.B →₀ ℝ)) : W :=
    toLex (base a, Fintype.equivFin E (mask ε a))
  have key (ε η : E) (a : AtomOf (Q.B →₀ ℝ)) (ha : a ∈ B) (b) (hb : b ∈ B) :
      L ε a = L η b ↔ a = b ∧ ∀ j, (∃ u ∈ a.val, u j.val ≠ 0) → ε j = η j := by
    constructor
    · intro h
      have hfst := congrArg (fun w : W => (ofLex w).1.val) h
      change (base a).val = (base b).val at hfst
      rw [hbase ha, hbase hb] at hfst
      subst b
      refine ⟨rfl, ?_⟩
      have hsnd := congrArg (fun w : W => (ofLex w).2) h
      have he := (Fintype.equivFin E).injective hsnd
      intro j hj
      simpa [mask, hj] using congrFun he j
    · rintro ⟨rfl, h⟩
      have he : mask ε a = mask η a := by
        funext j
        by_cases hj : ∃ u ∈ a.val, u j.val ≠ 0
        · simp [mask, hj, h j hj]
        · simp [mask, hj]
      simp [L, he]
  have hmono (ε : E) {t} (ht : t ∈ X) : StrictMonoOn (L ε) (t : Set _) := by
    intro a ha b hb hab
    apply Prod.Lex.left
    change (base a).val < (base b).val
    rw [hbase (hpool ((hX _).mp ht).1 ha), hbase (hpool ((hX _).mp ht).1 hb)]
    exact hab
  obtain ⟨k, incl, Δ, hΔ, himages, hnew, hwhole⟩ :=
    signed_chamber_completion Q F P X T hd.1 hP hPΩ hT hX hc L key
  let S := Finset.univ.image (fun w => incl w)
  let pos : E := fun _ => false
  let lift (ε : E) (a : AtomOf (Q.B →₀ ℝ)) := incl (L ε a)
  have : Nonempty W := ⟨L pos a₀⟩
  let r (w : Fin k) := (ofLex (Function.invFun incl w)).1.val
  have hproj (ε : E) {a} (ha : a ∈ B) : r (lift ε a) = a := by
    change (ofLex (Function.invFun incl (incl (L ε a)))).1.val = a
    rw [Function.leftInverse_invFun incl.injective]
    exact hbase ha
  have hlt (ε : E) {t} (ht : t ∈ X) : StrictMonoOn (lift ε) (t : Set _) :=
    fun _ ha _ hb h => incl.strictMono (hmono ε ht ha hb h)
  refine ⟨k, Δ, S, lift pos, r, hΔ, ?_, ?_, ?_, hnew, ?_⟩
  · intro t ht
    exact ⟨(himages _).mpr ⟨pos, t, ht, rfl⟩, hlt pos ht⟩
  · intro t ht
    obtain ⟨ε, σ, hσ, rfl⟩ := (himages _).mp ht
    have hh {a} (ha : a ∈ σ) := hproj ε (hpool ((hX _).mp hσ).1 ha)
    constructor
    · change (σ.image (lift ε)).image r ∈ X
      rw [Finset.image_image]
      have he : σ.image (r ∘ lift ε) = σ.image id :=
        Finset.image_congr fun a ha => hh ha
      rwa [he, Finset.image_id]
    · rintro a ha b hb hab
      obtain ⟨a', ha', ea⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', eb⟩ := Finset.mem_image.mp hb
      subst a
      subst b
      change r (lift ε a') < r (lift ε b')
      rw [hh ha', hh hb']
      exact ((hlt ε hσ).lt_iff_lt ha' hb').mp hab
  · intro t ht a ha
    exact hproj pos (hpool ((hX _).mp ht).1 ha)
  · intro hfull
    let neg : E := fun _ => true
    have hs : {a₀} ∈ X := hfull ▸ ha₀
    have hv : {lift neg a₀} ∈ induced Δ S := (himages _).mpr
      ⟨neg, {a₀}, hs, Finset.image_singleton _ _⟩
    refine ⟨hwhole hfull, lift neg a₀, (Finset.mem_filter.mp hv).1, ?_⟩
    intro t ht hmem
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hmem
    have hk := (key neg pos a₀ haB b (hpool ((hX _).mp ht).1 hb)).mp (incl.injective he.symm)
    exact Bool.noConfusion (hk.2 j₀ hj₀)

theorem omega_dim_and_acyclic (hd : OrthDatum Q F q) (hsc : SC Q F q) :
    dim (Omega Q F) ≤ (mJ Q F : ℤ) - 1 ∧
      ∀ i : ℤ, Subsingleton (homology (Omega Q F) i) := by
  classical
  let X := Omega Q F
  have hX := omega_complex Q F
  have hp (t) : t ∈ X ↔ t ∈ Omega Q F ∧ (t ∈ X ∨ ∃ j ∈ (∅ : Finset Q.B),
      t ∈ OmPiece Q F (simpleRoot j)) := by simp [X]
  obtain ⟨k, Δ, S, s, r, hΔ, hs, hr, hret, _, hfull⟩ :=
    simplicial_chamber_model Q F q hd hsc X X ∅ hX (by rfl) (by simp) hp (Or.inl rfl)
  obtain ⟨hfaces, z, hz, havoid⟩ := hfull rfl
  constructor
  · have hb : X.sup Finset.card ≤ mJ Q F := by
      apply Finset.sup_le
      intro t ht
      have h := hs t ht
      have hc := F1.Sphere.sphere_card_le Δ _ hΔ _ (Finset.mem_filter.mp h.1).1
      rw [Finset.card_image_of_injOn h.2.injOn] at hc
      omega
    unfold dim
    change ((X.sup Finset.card : ℕ) : ℤ) - 1 ≤ _
    omega
  · intro i
    let Y := induced Δ {z}ᶜ
    have hY := F1.Sphere.isComplex_induced Δ {z}ᶜ hΔ.1
    have hsi (t) (ht : t ∈ X) : t.image s ∈ Y ∧ StrictMonoOn s (t : Set _) := by
      have h := hs t ht
      refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1, ?_⟩, h.2⟩
      intro w hw
      apply Finset.mem_compl.mpr
      intro hwz
      exact havoid t ht ((Finset.mem_singleton.mp hwz) ▸ hw)
    have hri (t) (ht : t ∈ Y) : t.image r ∈ X ∧ StrictMonoOn r (t : Set _) := by
      have h := (Finset.mem_filter.mp ht).1
      exact hr t (Finset.mem_filter.mpr ⟨h, hfaces t h⟩)
    obtain ⟨f, g, hl⟩ := homology_retract_of_face_maps X Y hX hY s r hsi hri hret i
    have : Subsingleton (homology Y i) := sphere_deletion_acyclic Δ _ hΔ z hz i
    exact ⟨fun a b => hl.injective (Subsingleton.elim (f a) (f b))⟩

theorem AT_dual_model (hd : OrthDatum Q F q) (hsc : SC Q F q) (T : Finset Q.B)
    (hT : ∀ j ∈ T, InJ Q F j) :
    ∃ (k : ℕ) (Δ : Finset (Finset (Fin k))) (S : Finset (Fin k)),
      IsHomologySphere Δ ((mJ Q F : ℤ) - 1) ∧
      (∀ i : ℤ, 0 ≤ i → i < (mJ Q F : ℤ) - 2 →
        ∃ f : homology (AT Q F q T) i →ₗ[ℤ] homology (induced Δ S) i, Function.Injective f) ∧
      ∀ n : ℤ, 0 < n → Subsingleton (cohomology (induced Δ Sᶜ) n) := by
  classical
  have hc : ∀ x ∈ {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F (Oq Q F q)},
      Convex ℝ (connectedComponentIn
        {x : EJ Q F | fold Q F x ≠ 0 ∧ fold Q F x ∉ realOf Q F (Oq Q F q)} x) := by
    have he : fold Q F ⁻¹' Nplus Q F q = {x : EJ Q F | fold Q F x ≠ 0 ∧
        fold Q F x ∉ realOf Q F (Oq Q F q)} := by
      ext x
      change ((∀ j, 0 ≤ |x j|) ∧ _ ∧ _) ↔ _
      simp
    unfold SC at hsc
    rwa [he] at hsc
  obtain ⟨k, Δ, S, s, r, hΔ, hs, hr, hret, hnew, _⟩ :=
    simplicial_chamber_model Q F q hd hsc (Oq Q F q) (AT Q F q T) T
      (old_complex Q F q hd) (Finset.filter_subset _ _) hT (fun _ => Finset.mem_filter)
      (Or.inr (convex_components_cut _ {j | j.val ∈ T} hc))
  refine ⟨k, Δ, S, hΔ, ?_, ?_⟩
  · intro i _ _
    obtain ⟨f, g, hl⟩ := homology_retract_of_face_maps _ _ (AT_complex Q F q hd T)
      (F1.Sphere.isComplex_induced Δ S hΔ.1) s r hs hr hret i
    exact ⟨f, hl.injective⟩
  · intro n hn
    have : IsEmpty ↥(faces (induced Δ Sᶜ) n) := by
      constructor
      rintro ⟨t, ht⟩
      obtain ⟨hmem, hc⟩ := Finset.mem_filter.mp ht
      obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hmem
      have he : t \ S = t := by
        ext a
        simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
        exact fun ha => Finset.mem_compl.mp (hsub ha)
      have hh := hnew t hmem
      rw [he] at hh
      change (t.card : ℤ) = n+1 at hc
      omega
    exact F1.Glue.cohomology_subsingleton_of_isEmpty _ _

end U06cAux

/--  Keep this theorem's first line exactly as it is; -/
theorem unitProof_ThmC : ThmC_rel := by
  intro hsc Q F q hd T hT
  have h := hsc Q F q hd
  obtain ⟨hdim, hacyc⟩ := U06cAux.omega_dim_and_acyclic Q F q hd h
  exact U06cAux.CPT_of_dual_model Q F q hd h T hdim hacyc (U06cAux.AT_dual_model Q F q hd h T hT)

end HXU06

