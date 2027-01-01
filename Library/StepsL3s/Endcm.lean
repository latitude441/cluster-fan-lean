/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Endcm.Part1
public import Library.StepsL1l.M007
public import Library.StepsL1l.M008
public import Library.StepsL1l.M010
public import Library.StepsL1l.M012
public import Library.StepsL1l.M013
public import Library.StepsL1l.M019
public import Library.StepsL1l.M025
public import Library.StepsL1l.M027
public import Library.StepsL1l.M048
public import Library.StepsL1l.M054
public import Library.StepsL1l.M060
public import Library.StepsL1l.M066
public import Library.StepsL1l.M070
public import Library.StepsL1l.M074
public import Library.StepsL1l.M076
public import Library.StepsL1l.M078
public import Library.StepsL1l.M083
public import Library.StepsL1l.M087
public import Library.StepsL1l.M089
public import Library.StepsL1l.M092
public import Library.StepsL1l.M093
public import Library.StepsL1l.M102
public import Library.StepsL1l.M106
public import Library.StepsL1l.M108
public import Library.StepsL1l.M109
public import Library.StepsL1l.M112
public import Library.StepsL1l.M117
public import Library.StepsL1l.M122
public import Library.StepsL1l.M124
public import Library.StepsL1l.M126
public import Library.StepsL1l.M128
public import Library.StepsL1l.M135
public import Library.StepsL1l.M150
public import Library.StepsL3s.L3split
public import Library.StepsL57.L57full
public import Library.Base031.PureGlue
public import Library.Base016.Basic
public import Library.Base018.Basic
public import Mathlib.Tactic
public import Library.Base016.Main
public import Library.Base016.MainOpt
public import Library.Base016.CpfApi
public import Library.Base016.OrbitApi
public import Library.Base016.RkVertex
public import Library.Base016.Glue
public import Library.Base039.SxSign
public import Library.Base039.KindEquivSR
public import Library.Base049.C1Api
public import Library.Base065.Main
public import Library.Base043.Transport
public import Library.Base011.Iso
public import Library.Base008.Main
public import Library.Base052.Shared
public import Library.Base002.Main
public import Library.Base047.Main
public import Library.StepsR2b.Dncoxl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace HXBRIDAux
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
noncomputable section

open Classical F16 F18 L57C1
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def axis {n : ℕ} (i : Fin n) : ℤ := (i.val : ℤ) + 1

lemma axis_bounds {n : ℕ} (i : Fin n) : 1 ≤ axis i ∧ axis i ≤ n := by
  have := i.isLt
  unfold axis
  omega

lemma axis_inj {n : ℕ} : Function.Injective (@axis n) := by
  intro i j h
  apply Fin.ext
  unfold axis at h
  omega

lemma exists_axis {n : ℕ} {k : ℤ} (h₁ : 1 ≤ k) (h₂ : k ≤ n) :
    ∃ i : Fin n, axis i = k := by
  exact ⟨⟨(k-1).toNat, by omega⟩, by unfold axis; simp; omega⟩

lemma sum_axes {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℤ → A) :
    ∑ i : Fin n, f (axis i) = ∑ k ∈ Finset.Icc 1 (n : ℤ), f k := by
  apply Finset.sum_bij (fun i _ => axis i)
  · exact fun i _ => Finset.mem_Icc.mpr (axis_bounds i)
  · exact fun _ _ _ _ h => axis_inj h
  · intro k hk
    obtain ⟨i, hi⟩ := exists_axis (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intros; rfl

def rootsR {n : ℕ} (a : Vec) : Fin n → ℝ := fun i => (a (axis i) : ℝ)
def pointsR {n : ℕ} (y : L57K.QVec) : Fin n → ℝ := fun i => (y (axis i) : ℝ)

lemma rootsR_asimp {M : ℕ} (i : Fin (2*M)) :
    rootsR (asimp M (axis i)) = DnCox.aR i := by
  funext j
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + 1 < 2*M
  · rw [DnCox.aR_chain _ h]
    simp only [rootsR, Model.asimp_apply, axis, DnCox.eR, Pi.single_apply, Pi.sub_apply,
      Fin.ext_iff, Fin.val_mk]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [DnCox.aR_fork _ h]
    simp only [rootsR, Model.asimp_apply, axis, DnCox.eR, Pi.single_apply, Pi.add_apply,
      Fin.ext_iff, Fin.val_mk]
    split_ifs <;> first | (exfalso; omega) | norm_num

def coord {B : Type} {n : ℕ} (e : B ≃ Fin n) : (B →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Finsupp.linearCombination ℝ (fun i => DnCox.aR (e i))

def coeffFrame {B : Type} [Fintype B] {n : ℕ} (e : B ≃ Fin n) (c : ℤ → ℤ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => (c (axis (e i)) : ℝ))

@[simp] lemma coeffFrame_apply {B : Type} [Fintype B] {n : ℕ} (e : B ≃ Fin n) (c : ℤ → ℤ) (i : B) :
    coeffFrame e c i = c (axis (e i)) := rfl

lemma coord_sum {B : Type} [Fintype B] {n : ℕ} (e : B ≃ Fin n) (v : B →₀ ℝ) :
    coord e v = ∑ i, v i • DnCox.aR (e i) := by
  unfold coord
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro i; simp

lemma coord_coeffFrame {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (c : ℤ → ℤ) :
    coord e (coeffFrame e c) = rootsR (Model.lin M c) := by
  rw [coord_sum]
  simp only [coeffFrame_apply, ← rootsR_asimp]
  rw [Equiv.sum_comp e (fun i => (c (axis i) : ℝ) • rootsR (asimp M (axis i))),
    sum_axes (2*M) (fun k => (c k : ℝ) • rootsR (asimp M k))]
  funext i
  simp [rootsR, Model.lin, Finset.sum_apply, mul_comm]

lemma typeD_reindex {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) :
    DnCox.IsTypeD (2*M) (Q.M.reindex e) := by
  intro i j
  rw [CoxeterMatrix.reindex_apply]
  by_cases hij : i = j
  · subst j; simp
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
  have K := H.1 (e.symm i) (e.symm j)
  simp only [e.apply_symm_apply] at K
  simp only [hv, if_false]
  have hed : SMBRID.dnEdge (2*M) i j ↔ DnCox.edgeD (2*M) i j := by
    unfold SMBRID.dnEdge DnCox.edgeD
    omega
  split_ifs with h
  · exact K.1 hne (hed.mpr h)
  · exact K.2 hne (fun z => h (hed.mp z))

lemma matrix_dM {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i j : Q.B) :
    Q.M i j = DnKit.dM (2*M) (e i) (e j) := by
  simpa only [CoxeterMatrix.reindex_apply, e.symm_apply_apply] using
    DnCox.isTypeD_eq (by omega) _ (typeD_reindex hM H) (e i) (e j)

lemma coord_form {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i : Q.B) (v : Q.B →₀ ℝ) :
    DnCox.dot (coord e v) (DnCox.aR (e i)) =
      2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v := by
  have form : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v =
      ∑ j, v j * -Real.cos (Real.pi / Q.M i j) := by
    simp only [F16.simpleRoot, F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp [smul_eq_mul]
    · intro j; simp
  rw [form, Finset.mul_sum, coord_sum, DnCox.dot]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [matrix_dM hM H i j, mul_left_comm, ← DnCox.gram_symm (by omega)]
  unfold DnCox.dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _; ring

lemma group_coordinates {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) :
    ∃ ρ : Q.G ≃* DnKit.WD (2*M),
      (∀ i, ((ρ (Q.cs.simple i)).val) = DnKit.s (e i)) ∧
      ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
        DnKit.SPerm.act (ρ w).val (coord e v) := by
  obtain ⟨ρ, hs, -⟩ := (DnCox.unitProof_DNCOX (2*M) (by omega)).2.2.1 Q.G _ (Q.cs.reindex e)
    (typeD_reindex hM H)
  have hs' : ∀ i, (ρ (Q.cs.simple i)).val = DnKit.s (e i) := by
    intro i
    simpa only [CoxeterSystem.reindex_simple, e.symm_apply_apply] using hs (e i)
  refine ⟨ρ, hs', ?_⟩
  intro w
  induction w using Q.cs.simple_induction with
  | one => intro v; simp [DnKit.SPerm.act_one]
  | mul a b ha hb =>
    intro v
    rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, Subgroup.coe_mul, DnKit.SPerm.act_mul]
  | simple i =>
    intro v
    rw [F16.Glue.geometricRepresentation_simple_apply, hs', DnCox.act_s (by omega),
      map_sub, map_smul, DnCox.dot_comm, coord_form hM H]
    simp [coord, F16.simpleRoot]

lemma simple_pairing {M : ℕ} (i : Fin (2*M)) (v : Vec) :
    DnCox.dot (rootsR v) (DnCox.aR i) = (dot M v (asimp M (axis i)) : ℝ) := by
  rw [← rootsR_asimp, DnCox.dot, dot]
  simp only [rootsR]
  rw [sum_axes (2*M) (fun k => (v k : ℝ) * (asimp M (axis i) k : ℝ))]
  push_cast
  rfl

lemma prod_component (Q : CoxFactor) (b : Bool) (v : Q.B →₀ ℝ) (i : Q.B) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod b) v i =
      v i - (if Q.chi.colour i = b then 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v else 0) := by
  rw [F44.Bridge.prod_apply]
  simp [F16.simpleRoot, Finsupp.single_apply, mul_ite]

lemma colour_iff {M : ℕ} {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
    (H : SMBRID.IsDnSwap M Q δ e) (U : Bool) (i : Q.B) :
    Q.chi.colour i = !U ↔ InU M U (axis (e i)) := by
  have h := H.2.1 i
  have ⟨h1, h2⟩ := axis_bounds (e i)
  have hb : axis (e i) ≤ 2 * (M : ℤ) := by exact_mod_cast h2
  cases U <;> cases hc : Q.chi.colour i <;> simp_all [InU, axis]

lemma frame_prod {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (U : Bool) (c : ℤ → ℤ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!U)) (coeffFrame e c) =
      coeffFrame e (Model.upd M U (2 * M) c) := by
  ext i
  have ⟨h1, h2⟩ := axis_bounds (e i)
  have h2' : axis (e i) ≤ 2 * (M : ℤ) := by exact_mod_cast h2
  rw [prod_component, ← coord_form hM H, coord_coeffFrame, simple_pairing, Model.dot_lin _ (by exact_mod_cast hM) _ _ h1 h2']
  simp only [coeffFrame_apply, Model.upd, h1, h2', true_and]
  rw [← colour_iff H]
  split_ifs <;> push_cast <;> ring

def coeff (M : ℤ) (a : Vec) (k : ℤ) : ℤ := L57C3.b M k (Model.Inv M a)

lemma lin_coeff {M : ℤ} (hM : 2 ≤ M) {a : Vec} (ha : a ∈ AP M) : Model.lin M (coeff M a) = a :=
  (Model.Inv_spec hM ha).2

def label {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (a : Vec) : B →₀ ℝ :=
  coeffFrame e (coeff M a)

lemma label_lin {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) (c : ℤ → ℤ)
    (hc : Model.lin M c ∈ AP M) : label e (Model.lin M c) = coeffFrame e c := by
  ext i
  apply congrArg Int.cast
  apply Model.lin_inj (by exact_mod_cast hM) (lin_coeff (by exact_mod_cast hM) hc) _ (axis_bounds _).1
  exact_mod_cast (axis_bounds (e i)).2

lemma label_inj {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) :
    Set.InjOn (label e) (AP M) := by
  intro a ha b hb h
  rw [← lin_coeff (by exact_mod_cast hM) ha, ← lin_coeff (by exact_mod_cast hM) hb]
  apply Model.lin_congr
  intro k hk1 hk2
  obtain ⟨i, rfl⟩ := exists_axis (n := 2*M) hk1 (by exact_mod_cast hk2)
  have he := DFunLike.congr_fun h (e.symm i)
  change ((coeff M a (axis (e (e.symm i))) : ℝ)) = (coeff M b (axis (e (e.symm i))) : ℝ) at he
  rw [e.apply_symm_apply] at he
  exact_mod_cast he

lemma label_neg {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) (i : B) :
    label e (-asimp M (axis (e i))) = -simpleRoot i := by
  have hk := axis_bounds (e i)
  have hk' : axis (e i) ≤ 2*(M : ℤ) := by exact_mod_cast hk.2
  have E := Model.lin_neg_simple M _ hk.1 hk'
  have L := label_lin hM e _ (E.symm ▸ Model.ap_neg hk.1 hk')
  rw [E] at L
  rw [L]
  ext j
  simp [F16.simpleRoot, Finsupp.single_apply, Function.Injective.eq_iff axis_inj, eq_comm]
  split_ifs <;> norm_num

lemma label_tau {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (U : Bool) {a : Vec} (ha : a ∈ AP M) :
    label e (tau M U a) = F20.tauC (F44.Bridge.to20 Q.chi) (!U) (label e a) := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  have hf : (∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * (M : ℤ) ∧ ¬InU M U k ∧ a = -asimp M k) ↔
      ∃ i : Q.B, Q.chi.colour i ≠ !U ∧ label e a = -simpleRoot i := by
    constructor
    · rintro ⟨k,hk1,hk2,hcol,rfl⟩
      obtain ⟨j,hj⟩ := exists_axis (n := 2*M) hk1 (by exact_mod_cast hk2)
      refine ⟨e.symm j, fun he => hcol ?_, ?_⟩
      · simpa [hj] using (colour_iff H U (e.symm j)).mp he
      · simpa [hj] using label_neg hM e (e.symm j)
    · rintro ⟨i,hcol,he⟩
      have hk := axis_bounds (e i)
      have hk' : axis (e i) ≤ 2*(M : ℤ) := by exact_mod_cast hk.2
      exact ⟨_, hk.1, hk', fun hc => hcol ((colour_iff H U i).mpr hc),
        label_inj hM e ha (Model.ap_neg hk.1 hk') (he.trans (label_neg hM e i).symm)⟩
  let c := coeff M a
  have hc : Model.lin M c = a := lin_coeff hm ha
  have ht := Model.tau_AP hm U ha
  unfold tau at ht ⊢
  unfold F20.tauC
  by_cases h : ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * (M : ℤ) ∧ ¬InU M U k ∧ a = -asimp M k
  · rw [if_pos h]
    split
    · rfl
    · rename_i hh; exact (hh (hf.mp h)).elim
  · rw [if_neg h] at ht
    rw [if_neg h]
    split
    · rename_i hh; exact (h (hf.mpr hh)).elim
    rename_i hh
    rw [← hc, Model.prodRef_lin _ hm] at ht
    rw [← hc, Model.prodRef_lin _ hm, label_lin hM e _ ht, label_lin hM e _ (hc.symm ▸ ha)]
    exact (frame_prod hM H U c).symm

lemma label_mem {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    label e a ∈ aPos Q.cs := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g,hg,rfl⟩ := Model.Phi_surj hm ha
  have hr := Model.reach_all hm g hg
  clear hg ha
  induction hr with
  | init k h1 h2 =>
    obtain ⟨j,hj⟩ := exists_axis (n := 2*M) h1 (by exact_mod_cast h2)
    have hk : axis (e (e.symm j)) = k := by simp [hj]
    rw [Model.Phi_init hm k h1 h2, ← hk, label_neg hM e]
    exact (F44.Bridge.mem_aPos Q.cs _).mpr (Or.inr ⟨_,rfl⟩)
  | refl U g hr ih =>
    have hg := Model.reach_valid hm hr
    rw [Model.Phi_F' hm g hg, label_tau hM H _ (Model.Phi_AP hm g hg)]
    exact (F20.tau_aPos Q.cs (F44.Bridge.to20 Q.chi) (F32.Glue.hsc20 Q.cs)).1 _ _ ih

lemma label_surj {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    ∃ a ∈ AP (M : ℤ), label e a = x := by
  obtain ⟨i,j,_,_,rfl⟩ := F44.OptApi.l1_walk_cover Q.cs Q.irr Q.chi x hx
  suffices ∀ k : ℕ, ∃ a ∈ AP (M : ℤ), label e a = F20.qWalk (F44.Bridge.to20 Q.chi) i k from this _
  intro k
  induction k with
  | zero =>
    have hk := axis_bounds (e i)
    exact ⟨_, Model.ap_neg hk.1 (by exact_mod_cast hk.2), label_neg hM e i⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := ih
    let b := if k % 2 = 0 then Q.chi.colour i else !Q.chi.colour i
    exact ⟨_, Model.tau_AP (by exact_mod_cast hM) (!b) ha, by
      rw [label_tau hM H _ ha, Bool.not_not, h]; rfl⟩

def rot (M : ℤ) := tau M false ∘ tau M true

lemma label_rot {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) (k : ℕ) :
    (rot M)^[k] a ∈ AP M ∧ label e ((rot M)^[k] a) = (Rphi Q.chi)^[k] (label e a) := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  induction k with
  | zero => exact ⟨ha,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hw := Model.tau_AP hm true ih.1
    refine ⟨Model.tau_AP hm false hw, ?_⟩
    change label e (tau M false (tau M true _)) = _
    rw [label_tau hM H _ hw, label_tau hM H _ ih.1, ih.2]
    exact ((F20.tau_eq Q.cs (F44.Bridge.to20 Q.chi)).2.1 _).symm

lemma degree_rot {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d)
    {a b : Vec} (ha : a ∈ AP M) (hb : b ∈ AP M) (k : ℕ) :
    d ((rot M)^[k] a) ((rot M)^[k] b) = d a b := by
  have hm : Set.MapsTo (rot M) (AP M) (AP M) := fun _ h => Model.tau_AP hM false (Model.tau_AP hM true h)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha' := hm.iterate k ha
    have hb' := hm.iterate k hb
    exact ((hd.1 false _ _ (Model.tau_AP hM true ha') (Model.tau_AP hM true hb')).trans
      (hd.1 true _ _ ha' hb')).trans ih

lemma neg_degree_zero {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d)
    {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ 2*M) {b : Vec} (hb : b ∈ AP M) (hne : b ≠ -asimp M i) :
    d (-asimp M i) b = 0 ↔ coeff M b i = 0 := by
  have hc := lin_coeff hM hb
  rw [hd.2 i b (coeff M b) h1 h2 hb hc.symm]
  suffices 0 ≤ coeff M b i by simp [max_eq_left this]
  rcases Model.ap_coef hM hb with ⟨c,he,hpos⟩ | ⟨j,hj1,hj2,he⟩
  · rw [Model.lin_inj hM (hc.trans he) i h1 h2]; exact hpos _
  · have hij : i ≠ j := fun eq => hne (eq ▸ he)
    rw [← Model.lin_neg_simple M j hj1 hj2] at he
    rw [Model.lin_inj hM (hc.trans he) i h1 h2, if_neg hij]

lemma label_compat {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {d : Vec → Vec → ℤ}
    (hd : IsDeg M d) {a b : Vec} (ha : a ∈ AP M) (hb : b ∈ AP M) (hab : a ≠ b) :
    F16.Compat Q.chi (label e a) (label e b) ↔ d a b = 0 := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  have hla := label_mem hM H ha
  have hlb := label_mem hM H hb
  have hf := F44.Bridge.rphi_bijOn Q.cs Q.chi
  have step (k : ℕ) (i : Q.B) (h : (Rphi Q.chi)^[k] (label e a) = -simpleRoot i) :
      ((Rphi Q.chi)^[k] (label e b)) i = 0 ↔ d a b = 0 := by
    have A := label_rot hM H ha k
    have B := label_rot hM H hb k
    have hk := axis_bounds (e i)
    have h2 : axis (e i) ≤ 2 * (M : ℤ) := by exact_mod_cast hk.2
    have hA := label_inj hM e A.1 (Model.ap_neg hk.1 h2) (A.2.trans (h.trans (label_neg hM e i).symm))
    have hne : (rot M)^[k] b ≠ -asimp M (axis (e i)) := by
      intro he
      have E := congrArg (label e) (hA.trans he.symm)
      rw [A.2,B.2] at E
      exact hab (label_inj hM e ha hb ((hf.iterate k).injOn hla hlb E))
    rw [← degree_rot hm hd ha hb k, hA, neg_degree_zero hm hd hk.1 h2 B.1 hne, ← B.2]
    change ((coeff M _ _ : ℤ) : ℝ) = 0 ↔ _
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨k,i,he,hz⟩
    exact (step k i he).mp hz
  · intro hz
    let χ := F44.Bridge.to20 Q.chi
    obtain ⟨k,i,he⟩ := (F20.path_E Q.cs Q.irr χ (F32.Glue.hred20 Q.cs Q.irr χ)
      (F32.Glue.hsc20 Q.cs)).2 _ hla
    exact ⟨k,i,he,(step k i he).mpr hz⟩

lemma weight_value (M k t : ℤ) :
    L57K.omega M k t =
      if k ≤ 2*M-2 then (if 1 ≤ t ∧ t ≤ k then 1 else 0)
      else (1/2 : ℚ) * ((if 1 ≤ t ∧ t ≤ 2*M-1 then 1 else 0) +
        (if t = 2*M then (if k = 2*M-1 then -1 else 1) else 0)) := by
  have I (b : ℤ) : (∑ x ∈ Finset.Icc 1 b, L57K.eQ x) t =
      (if 1 ≤ t ∧ t ≤ b then 1 else 0) := by
    simp [Finset.sum_apply, L57K.eQ, Finset.sum_ite_eq]
  unfold L57K.omega
  split_ifs <;> simp_all [Pi.smul_apply, I, L57K.eQ] <;> norm_num

lemma dual_weight {M : ℕ} (hM : 2 ≤ M) (i j : Fin (2*M)) :
    DnCox.dot (pointsR (L57K.omega M (axis j))) (DnCox.aR i) = if j = i then 1 else 0 := by
  rw [DnCox.dot_comm]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val+1 < 2*M
  · rw [DnCox.aR_chain _ h, DnCox.dot_sub_left, DnCox.dot_eR_left, DnCox.dot_eR_left]
    simp only [pointsR, weight_value, axis, Fin.val_mk, Nat.cast_add, Nat.cast_one, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [DnCox.aR_fork _ h, DnCox.dot_add_left, DnCox.dot_eR_left, DnCox.dot_eR_left]
    simp only [pointsR, weight_value, axis, Fin.val_mk, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma dual_ext {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (h : ∀ i : Fin n, DnCox.dot x (DnCox.aR i) = DnCox.dot y (DnCox.aR i)) : x = y := by
  have adj (k : ℕ) (hk : k+1 < n) :
      x ⟨k+1,hk⟩ - y ⟨k+1,hk⟩ = x ⟨k,by omega⟩ - y ⟨k,by omega⟩ := by
    have H := h ⟨k,by omega⟩
    rw [DnCox.dot_comm x, DnCox.dot_comm y, DnCox.aR_chain _ hk, DnCox.dot_sub_left,
      DnCox.dot_sub_left] at H
    simp only [DnCox.dot_eR_left] at H
    linarith
  have c (k : ℕ) (hk : k < n) : x ⟨k,hk⟩ - y ⟨k,hk⟩ = x ⟨0,by omega⟩ - y ⟨0,by omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (adj k hk).trans (ih (by omega))
  have H := h ⟨n-1,by omega⟩
  rw [DnCox.dot_comm x, DnCox.dot_comm y, DnCox.aR_fork _ (by change ¬ n-1+1 < n; omega),
    DnCox.dot_add_left, DnCox.dot_add_left] at H
  simp only [DnCox.dot_eR_left] at H
  funext i
  linarith [c i.val i.isLt, c (n-1) (by omega), c (n-2) (by omega)]

def lamSum (M : ℤ) (c : ℤ → ℤ) : L57K.QVec :=
  ∑ k ∈ Finset.Icc 1 (2*M), ((if White M k then (-1 : ℚ) else 1) * (c k : ℚ)) • L57K.omega M k

lemma lamv_eq {M : ℤ} (hM : 2 ≤ M) {a : Vec} (ha : a ∈ AP M) :
    L57K.lamv M a = lamSum M (coeff M a) := by
  have ex : ∃ y, L57K.IsLam M a y := ⟨_, coeff M a, (lin_coeff hM ha).symm, rfl⟩
  rw [L57K.lamv, dif_pos ex]
  obtain ⟨c,hc,hy⟩ := Classical.choose_spec ex
  rw [hy]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  rw [Model.lin_inj hM (hc.symm.trans (lin_coeff hM ha).symm) j hj'.1 hj'.2]

lemma lam_pairing {M : ℕ} (hM : 2 ≤ M) (c : ℤ → ℤ) (i : Fin (2*M)) :
    DnCox.dot (pointsR (lamSum M c)) (DnCox.aR i) =
      (if White M (axis i) then (-1 : ℝ) else 1) * c (axis i) := by
  let r (j : Fin (2*M)) : ℝ := (if White M (axis j) then (-1 : ℝ) else 1) * c (axis j)
  have E : pointsR (n := 2*M) (lamSum M c) = ∑ j : Fin (2*M), r j • pointsR (L57K.omega M (axis j)) := by
    unfold lamSum
    funext k
    simp only [pointsR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, r]
    rw [sum_axes (2*M) (fun j => ((if White M j then (-1 : ℝ) else 1) * (c j : ℝ)) *
      (L57K.omega M j (axis k) : ℝ))]
    push_cast
    apply Finset.sum_congr rfl
    intro j _; split_ifs <;> simp
  rw [E, DnCox.dot_sum_left]
  simp [dual_weight hM, mul_ite, r]

lemma attached {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    coord e (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (label e a))) =
      pointsR (L57K.lamv M a) := by
  let x := xv Q.chi (label e a)
  let y := F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) x
  have eqn : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) y -
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) y = label e a := by
    dsimp only [y]
    rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      F16.Glue.geometricRepresentation_one_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    exact F44.Bridge.xv_sub Q.cs Q.chi _
  change coord e y = _
  apply dual_ext (by omega)
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [coord_form hM H, lamv_eq (by exact_mod_cast hM) ha, lam_pairing hM]
  have E := DFunLike.congr_fun eqn i
  simp only [Finsupp.sub_apply, prod_component, label, coeffFrame_apply] at E
  have hc := H.2.1 i
  change Q.chi.colour i = false ↔ White M (axis (e i)) at hc
  cases hcol : Q.chi.colour i <;> simp_all <;> linarith

def signed {n : ℕ} (w : DnKit.SPerm n) : L57K.SPerm n := (w.perm, fun i => !w.sgn i)

lemma sign_parity {n : ℕ} (w : DnKit.SPerm n) :
    (∏ i, L57K.tsgn ((signed w).2 i)) = if DnKit.SPerm.parity w = 0 then 1 else -1 := by
  classical
  suffices ∀ s : Finset (Fin n),
      (∏ i ∈ s, L57K.tsgn (!w.sgn i)) =
        if (∑ i ∈ s, (if w.sgn i then (1 : ZMod 2) else 0)) = 0 then 1 else -1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    generalize (∑ j ∈ s, if w.sgn j then (1 : ZMod 2) else 0) = a
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ha with rfl | rfl <;> cases w.sgn i <;> norm_num [L57K.tsgn, h11]

lemma signed_mem {n : ℕ} (w : DnKit.SPerm n) :
    signed w ∈ L57K.WD n ↔ w ∈ DnKit.WD n := by
  simp only [L57K.WD, Finset.mem_filter, Finset.mem_univ, true_and, sign_parity, DnKit.mem_WD]
  split_ifs <;> simp_all <;> norm_num

lemma unsigned {n : ℕ} (g : L57K.SPerm n) (hg : g ∈ L57K.WD n) :
    ∃ w : DnKit.WD n, signed w.val = g := by
  let w : DnKit.SPerm n := ⟨g.1, fun i => !g.2 i⟩
  have he : signed w = g := by ext i <;> simp [signed,w]
  exact ⟨⟨w, (signed_mem w).mp (he ▸ hg)⟩, he⟩

lemma odd_twist {n : ℕ} (hn : 1 ≤ n) (u : DnKit.WD n) :
    (∏ i, L57K.tsgn ((signed (u.val * DnCox.negLast n)).2 i)) = -1 := by
  have last : ∀ i : Fin n, i.val + 1 = n ↔ i = ⟨n-1,by omega⟩ := by
    intro i; rw [Fin.ext_iff]; simp; omega
  rw [sign_parity, DnKit.SPerm.parity_mul, (DnKit.mem_WD _).mp u.property, zero_add]
  simp [DnKit.SPerm.parity, DnCox.negLast, last]

lemma spAct_axis {n : ℕ} (w : DnKit.SPerm n) (y : L57K.QVec) (j : Fin n) :
    L57K.spAct (signed w) y (axis j) =
      y (axis (w.perm.symm j)) * L57K.tsgn (!w.sgn (w.perm.symm j)) := by
  classical
  unfold L57K.spAct
  rw [Finset.sum_apply, Finset.sum_eq_single (w.perm.symm j)]
  · simp [signed, L57K.eQ, axis]
  · intro i _ hij
    have h : axis j ≠ axis (w.perm i) := fun eq => hij (w.perm.injective ((axis_inj eq).symm.trans (w.perm.apply_symm_apply j).symm))
    simp [signed, L57K.eQ, axis] at h ⊢
    aesop
  · simp

lemma spAct_coord {n : ℕ} (w : DnKit.SPerm n) (y : L57K.QVec) :
    pointsR (L57K.spAct (signed w) y) = DnKit.SPerm.act w (pointsR y) := by
  funext j
  simp only [pointsR, spAct_axis, DnKit.SPerm.act, Rat.cast_mul]
  cases w.sgn (w.perm.symm j) <;> simp [L57K.tsgn]

lemma endSwap_numbering {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i : Q.B) :
    e (δ i) = DnCox.endSwap (2*M) (by omega) (e i) := by
  apply Fin.ext
  rw [DnCox.endSwap_val]
  have hi := (e i).isLt
  by_cases h1 : (e i).val + 2 = 2*M
  · have hz := H.2.2.1 i h1
    split_ifs <;> omega
  · by_cases h2 : (e i).val + 1 = 2*M
    · have hz := H.2.2.2.1 i h2
      split_ifs <;> omega
    · rw [H.2.2.2.2 i (by omega)]
      split_ifs <;> omega

lemma coord_swap {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (v : Q.B →₀ ℝ) :
    coord e (Finsupp.mapDomain δ v) = DnKit.SPerm.act (DnCox.negLast _) (coord e v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [DnCox.act_zero_R]
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add, DnCox.act_add_R]
  | single i r =>
    simp only [Finsupp.mapDomain_single, coord, Finsupp.linearCombination_single,
      DnCox.act_smul_R, DnCox.negLast_aR (n := 2*M) (by omega), endSwap_numbering hM H]

lemma coord_reads_weight {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M))
    (v : B →₀ ℝ) (i : B) :
    DnCox.dot (coord e v) (pointsR (L57K.omega M (axis (e i)))) = v i := by
  rw [coord_sum]
  have E := Equiv.sum_comp e (fun j => v (e.symm j) • DnCox.aR j)
  simp only [e.symm_apply_apply] at E
  rw [E, DnCox.dot_sum_left]
  simp_rw [DnCox.dot_comm (DnCox.aR _), dual_weight hM]
  simp [mul_ite]

lemma coord_inj {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) :
    Function.Injective (coord e) := by
  intro v w he
  ext i
  rw [← coord_reads_weight hM e v i, ← coord_reads_weight hM e w i, he]

lemma coord_label {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M))
    {a : Vec} (ha : a ∈ AP M) : coord e (label e a) = rootsR a := by
  rw [label, coord_coeffFrame, lin_coeff (by exact_mod_cast hM) ha]

lemma model_swap {M : ℕ} (a : Vec) :
    rootsR (n := 2*M) (dl M a) = DnKit.SPerm.act (DnCox.negLast _) (rootsR a) := by
  funext i
  simp only [rootsR, dl, DnCox.negLast_apply, axis]
  have eq : (i.val : ℤ) + 1 = 2 * (M : ℤ) ↔ i.val + 1 = 2*M := by omega
  by_cases h : i.val + 1 = 2*M
  · simp [h,eq.mpr h]
  · simp [h,mt eq.mp h]

lemma swap_simple {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i : Q.B) :
    dl M (-asimp M (axis (e i))) = -asimp M (axis (e (δ i))) := by
  rw [endSwap_numbering hM H]
  funext t
  have hi := (e i).isLt
  simp only [dl, Pi.neg_apply, Model.asimp_apply, axis, DnCox.endSwap_val]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma dl_mem {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    dl M a ∈ AP M := by
  rcases ha with ⟨x,y,hx,hxy,hy,h | h⟩ | ⟨k,hk1,hk2,h⟩
  · subst a
    refine Or.inl ⟨x,y,hx,hxy,hy,?_⟩
    by_cases he : y = 2*(M : ℤ)
    · right; funext t; simp only [dl, Pi.sub_apply, Pi.add_apply, L57C1.e]; split_ifs <;> omega
    · left; funext t; simp only [dl, Pi.sub_apply, L57C1.e]; split_ifs <;> omega
  · subst a
    refine Or.inl ⟨x,y,hx,hxy,hy,?_⟩
    by_cases he : y = 2*(M : ℤ)
    · left; funext t; simp only [dl, Pi.sub_apply, Pi.add_apply, L57C1.e]; split_ifs <;> omega
    · right; funext t; simp only [dl, Pi.add_apply, L57C1.e]; split_ifs <;> omega
  · obtain ⟨j,rfl⟩ := exists_axis (n := 2*M) hk1 (by exact_mod_cast hk2)
    subst a
    have he := swap_simple hM H (e.symm j)
    simp only [e.apply_symm_apply] at he
    rw [he]
    exact Model.ap_neg (axis_bounds _).1 (by exact_mod_cast (axis_bounds _).2)

lemma label_swap {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    label e (dl M a) = Finsupp.mapDomain δ (label e a) := by
  apply coord_inj hM e
  rw [coord_swap hM H, coord_label hM e ha, coord_label hM e (dl_mem hM H ha), model_swap]

lemma isLam_unique {M : ℤ} (hM : 2 ≤ M) {a : Vec} (ha : a ∈ AP M) {y : L57K.QVec} :
    L57K.IsLam M a y ↔ y = L57K.lamv M a := by
  rw [lamv_eq hM ha]
  constructor
  · rintro ⟨c,hc,rfl⟩
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [Model.lin_inj hM (hc.symm.trans (lin_coeff hM ha).symm) j hj'.1 hj'.2]
  · rintro rfl
    exact ⟨_,(lin_coeff hM ha).symm,rfl⟩

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

def fromCoords {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (x : Fin (2*M) → ℝ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => DnCox.dot x (pointsR (L57K.omega M (axis (e i)))))

lemma from_coord {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) (v : B →₀ ℝ) :
    fromCoords e (coord e v) = v := by
  ext i; exact coord_reads_weight hM e v i

def decode {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (v : Vec × L57K.QVec) : CPFVtx B :=
  ⟨label e v.1, fromCoords e (pointsR v.2)⟩

lemma APfin_iff {M : ℤ} {a : Vec} : a ∈ L57K.APfin M ↔ a ∈ AP M := by
  constructor
  · simp only [L57K.APfin, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rintro (⟨⟨x,y⟩,⟨⟨⟨hx1,_⟩,⟨_,hy2⟩⟩,hxy⟩,h⟩ | ⟨k,⟨h1,h2⟩,h⟩)
    · exact Or.inl ⟨x,y,hx1,hxy,hy2,h⟩
    · exact Or.inr ⟨k,h1,h2,h.symm⟩
  · rintro (⟨x,y,hx,hxy,hy,he⟩ | ⟨k,h1,h2,rfl⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hx,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,hy⟩⟩,hxy⟩,
        by simpa only [Finset.mem_insert,Finset.mem_singleton] using he⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h1,h2⟩))

lemma mem_pairs {M : ℕ} (v : Vec × L57K.QVec) :
    v ∈ L57K.pairs M ↔ v.1 ∈ AP M ∧ ∃ w : DnKit.WD (2*M),
      v.2 = L57K.spAct (signed w.val) (L57K.lamv M v.1) := by
  simp only [L57K.pairs, Finset.mem_image, Finset.mem_product, APfin_iff]
  constructor
  · rintro ⟨⟨a,g⟩,⟨ha,hg⟩,rfl⟩
    obtain ⟨w,rfl⟩ := unsigned g hg
    exact ⟨ha,w,rfl⟩
  · rintro ⟨ha,w,hw⟩
    exact ⟨(v.1,signed w.val),⟨ha,(signed_mem _).mpr w.property⟩, Prod.ext rfl hw.symm⟩

lemma supported_point {M : ℕ} {v : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) {t : ℤ}
    (ht : ¬(1 ≤ t ∧ t ≤ 2*(M : ℤ))) : v.2 t = 0 := by
  obtain ⟨_,w,hw⟩ := (mem_pairs _).mp hv
  rw [hw, L57K.spAct, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have H : t ≠ axis (w.val.perm i) := by
    rintro rfl
    exact ht ⟨(axis_bounds _).1, by exact_mod_cast (axis_bounds (w.val.perm i)).2⟩
  simp [signed, axis] at H
  simp [L57K.eQ, signed, H]

lemma point_ext {M : ℕ} {v w : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) (hw : w ∈ L57K.pairs M)
    (he : pointsR (n := 2*M) v.2 = pointsR w.2) : v.2 = w.2 := by
  funext t
  by_cases h : 1 ≤ t ∧ t ≤ 2*(M : ℤ)
  · obtain ⟨j,rfl⟩ := exists_axis (n := 2*M) h.1 (by exact_mod_cast h.2)
    have E := congrFun he j
    simp only [pointsR] at E
    exact_mod_cast E
  · rw [supported_point hv h,supported_point hw h]

section Face
variable {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
variable (H : SMBRID.IsDnSwap M Q δ e) (ρ : Q.G ≃* DnKit.WD (2*M))
variable (action : ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
  DnKit.SPerm.act (ρ w).val (coord e v))

include hM H ρ action

lemma lifted_point {a : Vec} (ha : a ∈ AP M) (w : Q.G) :
    coord e (F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.chi.prod false) (xv Q.chi (label e a))) =
      pointsR (L57K.spAct (signed (ρ w).val) (L57K.lamv M a)) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, action, attached hM H ha, spAct_coord]

lemma decoded_point {v : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) :
    coord e (decode e v).pt = pointsR v.2 := by
  obtain ⟨ha,w,hw⟩ := (mem_pairs _).mp hv
  have E := lifted_point hM H ρ action ha (ρ.symm w)
  rw [ρ.apply_symm_apply, ← hw] at E
  change coord e (fromCoords e (pointsR v.2)) = _
  rw [← E, from_coord hM]

lemma decode_inj : Set.InjOn (decode e) (L57K.pairs M) := by
  intro v hv w hw he
  exact Prod.ext (label_inj hM e ((mem_pairs _).mp hv).1 ((mem_pairs _).mp hw).1 (congrArg CPFVtx.root he))
    (point_ext hv hw (by rw [← decoded_point hM H ρ action hv, ← decoded_point hM H ρ action hw, he]))

omit hM H ρ action in
lemma cpf_face (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ (∀ v ∈ s, v.root ∈ aPos Q.cs) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → v.root ≠ w.root ∧ Compat Q.chi v.root w.root) ∧
      ∃ g : Q.G, ∀ v ∈ s, v.pt = F16.CoxeterSystem.geometricRepresentation Q.cs g (xv Q.chi v.root) := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f,hf,g,hs⟩
    obtain ⟨hf1,hf2⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi f).mp hf
    refine ⟨?_,?_,g,?_⟩
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := (hs v).mp hv
      exact hf1 ha
    · intro v hv w hw hne
      obtain ⟨a,ha,rfl⟩ := (hs v).mp hv
      obtain ⟨b,hb,rfl⟩ := (hs w).mp hw
      have hn : a ≠ b := by rintro rfl; exact hne rfl
      exact ⟨hn,hf2 _ ha _ hb hn⟩
    · intro v hv
      obtain ⟨_,_,rfl⟩ := (hs v).mp hv
      rfl
  · rintro ⟨h1,h2,g,hg⟩
    refine ⟨s.image CPFVtx.root, (F16.CpfApi.mem_gammaC_iff _ _).mpr ⟨?_,?_⟩, g, ?_⟩
    · intro a ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact h1 _ hv
    · intro a ha b hb hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
      exact (h2 _ hv _ hw (fun eq => hn (congrArg CPFVtx.root eq))).2
    · intro v
      constructor
      · intro hv
        exact ⟨_,Finset.mem_image_of_mem _ hv, by cases v; congr 1; exact (hg _ hv).symm⟩
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
        simpa [← hg _ hv] using hv

lemma coordinate_faces {d : Vec → Vec → ℤ} (hd : IsDeg M d) (s : Finset (Vec × L57K.QVec))
    (hs : s ⊆ L57K.pairs M) :
    s.image (decode e) ∈ cpf Q.cs Q.chi ↔ L57K.IsCPF M d s := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  have root (v) (hv : v ∈ s) := ((mem_pairs _).mp (hs hv)).1
  have emb := decode_inj hM H ρ action
  rw [cpf_face]
  constructor
  · rintro ⟨_,h2,g,hg⟩
    refine ⟨root, ?_, signed (ρ (g * Q.chi.prod false)).val, (signed_mem _).mpr (Subtype.property _), ?_⟩
    · intro v hv w hw hn
      have V := Finset.mem_image_of_mem (decode e) hv
      have W := Finset.mem_image_of_mem (decode e) hw
      have ne := fun eq => hn (emb (hs hv) (hs hw) eq)
      have A := h2 _ V _ W ne
      have B := h2 _ W _ V (Ne.symm ne)
      have nr : v.1 ≠ w.1 := fun eq => A.1 (congrArg (label e) eq)
      exact ⟨nr,root v hv, root w hw, (label_compat hM H hd (root v hv) (root w hw) nr).mp A.2,
        (label_compat hM H hd (root w hw) (root v hv) nr.symm).mp B.2⟩
    · intro v hv
      have ha := root v hv
      refine ⟨_, (isLam_unique hm ha).mpr rfl, ?_⟩
      let w := g * Q.chi.prod false
      have E := lifted_point hM H ρ action ha w
      have hw : w * Q.chi.prod false = g := by simp [w,mul_assoc,F44.Bridge.prod_mul_self]
      rw [hw] at E
      let v' := (v.1, L57K.spAct (signed (ρ w).val) (L57K.lamv M v.1))
      have hv' : v' ∈ L57K.pairs M := (mem_pairs _).mpr ⟨ha,ρ w,rfl⟩
      apply point_ext (hs hv) hv'
      rw [← decoded_point hM H ρ action (hs hv), hg _ (Finset.mem_image_of_mem _ hv)]
      exact E
  · rintro ⟨_,hr,g,hg,hpt⟩
    obtain ⟨w,rfl⟩ := unsigned g hg
    refine ⟨?_,?_,ρ.symm w * Q.chi.prod false,?_⟩
    · intro _ hv
      obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
      exact label_mem hM H (root v hvs)
    · intro v hv u hu hn
      obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u,hus,rfl⟩ := Finset.mem_image.mp hu
      have nr := hr _ hvs _ hus (fun eq => hn (congrArg (decode e) eq))
      exact ⟨fun eq => nr.1 (label_inj hM e (root v hvs) (root u hus) eq),
        (label_compat hM H hd (root v hvs) (root u hus) nr.1).mpr nr.2.2.2.1⟩
    · intro _ hv
      obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨l,hl,he⟩ := hpt v hvs
      rw [(isLam_unique hm (root v hvs)).mp hl] at he
      apply coord_inj hM e
      rw [decoded_point hM H ρ action (hs hvs), he]
      simpa only [decode, ρ.apply_symm_apply] using (lifted_point hM H ρ action (root v hvs) (ρ.symm w)).symm
end Face

lemma colDiag {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) : IsColDiag Q δ := by
  constructor
  · intro i j
    rw [matrix_dM hM H, matrix_dM hM H, endSwap_numbering hM H, endSwap_numbering hM H,
      DnCox.dM_endSwap (by omega)]
  · intro i
    have A := H.2.1 i
    have B := H.2.1 (δ i)
    rw [endSwap_numbering hM H, DnCox.endSwap_val] at B
    unfold White at A B
    have hi := (e i).isLt
    cases h : Q.chi.colour i <;> cases h' : Q.chi.colour (δ i) <;> simp_all <;>
      split_ifs at * <;> omega

lemma spAct_support {n : ℕ} (w : DnKit.SPerm n) (y : L57K.QVec) (t : ℤ)
    (h : ¬(1 ≤ t ∧ t ≤ n)) : L57K.spAct (signed w) y t = 0 := by
  rw [L57K.spAct, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have he : t ≠ axis (w.perm i) := by rintro rfl; exact h (axis_bounds _)
  simp [L57K.eQ, signed, axis] at he ⊢
  exact fun h' => (he h').elim

def twistSign (M : ℤ) (a : Vec) : ℚ :=
  if ∃ k, InU M false k ∧ dl M a = -asimp M k then 1 else -1

lemma pos_sign_iff {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    (∃ i, Q.chi.colour i = true ∧ Finsupp.mapDomain δ (label e a) = -simpleRoot i) ↔
      ∃ k, InU M false k ∧ dl M a = -asimp M k := by
  rw [← label_swap hM H ha]
  constructor
  · rintro ⟨i,hc,he⟩
    have hk := (colour_iff H false i).mp hc
    exact ⟨_,hk,label_inj hM e (dl_mem hM H ha) (Model.ap_neg hk.1 hk.2.1)
      (he.trans (label_neg hM e i).symm)⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨j,hj⟩ := exists_axis (n := 2*M) hk.1 (by exact_mod_cast hk.2.1)
    have h : axis (e (e.symm j)) = k := by simp [hj]
    exact ⟨e.symm j,(colour_iff H false _).mpr (h ▸ hk),by rw [he,← h,label_neg hM]⟩

section Map
variable {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
variable (H : SMBRID.IsDnSwap M Q δ e) (ρ : Q.G ≃* DnKit.WD (2*M))
variable (action : ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
  DnKit.SPerm.act (ρ w).val (coord e v))
include hM H ρ action

lemma pair_bij : Set.BijOn (decode e) (L57K.pairs M) (verts (cpf Q.cs Q.chi)) := by
  refine ⟨?_,decode_inj hM H ρ action,?_⟩
  · intro v hv
    obtain ⟨ha,w,hw⟩ := (mem_pairs _).mp hv
    apply (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mpr
    refine ⟨label_mem hM H ha,ρ.symm w * Q.chi.prod false,?_⟩
    apply coord_inj hM e
    rw [decoded_point hM H ρ action hv,hw]
    simpa only [decode, ρ.apply_symm_apply] using (lifted_point hM H ρ action ha (ρ.symm w)).symm
  · intro v hv
    obtain ⟨ha,g,hg⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mp hv
    obtain ⟨a,ha',he⟩ := label_surj hM H ha
    let w := g * Q.chi.prod false
    let z := (a,L57K.spAct (signed (ρ w).val) (L57K.lamv M a))
    have hz : z ∈ L57K.pairs M := (mem_pairs _).mpr ⟨ha',ρ w,rfl⟩
    have E := lifted_point hM H ρ action ha' w
    have hw : w * Q.chi.prod false = g := by simp [w,mul_assoc,F44.Bridge.prod_mul_self]
    rw [hw,he,← hg] at E
    refine ⟨z,hz,?_⟩
    cases v with
    | mk x y =>
      change CPFVtx.mk (label e a) (fromCoords e (pointsR z.2)) = _
      have hxy : fromCoords e (pointsR z.2) = y := by
        rw [← show coord e y = pointsR z.2 from E, from_coord hM]
      exact congrArg₂ CPFVtx.mk he hxy

lemma twist_step (u : Q.G) {v : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) :
    let p := signed ((ρ u).val * DnCox.negLast (2*M))
    L57K.twist M p v ∈ L57K.pairs M ∧
      decode e (L57K.twist M p v) = pieceT Q (some Refl.SR) u δ (decode e v) := by
  let p := signed ((ρ u).val * DnCox.negLast (2*M))
  let z := L57K.twist M p v
  change z ∈ L57K.pairs M ∧ decode e z = _
  have ha := ((mem_pairs _).mp hv).1
  have J := pair_bij hM H ρ action
  have D := colDiag hM H
  have hv' := J.mapsTo hv
  have hd := (F47.diag_cpf Q.cs Q.chi δ D.1 D.2).2.1.1.mapsTo hv'
  let b := act Q.cs u (dact δ (decode e v))
  have hb : b ∈ verts (cpf Q.cs Q.chi) := F44.Vert.act_mem_verts Q.cs Q.chi u hd
  have ht := (F44.jvtgt Q Refl.SR).1.1.mapsTo hb
  have hr := (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) b hb).2
  let T := pieceT Q (some Refl.SR) u δ
  have hT : T (decode e v) = SRx Q.chi b := rfl
  obtain ⟨v',hv',Ev⟩ := J.surjOn ht
  change decode e v' = SRx Q.chi b at Ev
  have hroot : label e z.1 = Sphi Q.chi (Rphi Q.chi b.root) := by
    change label e (tau M true (dl M v.1)) = _
    rw [label_tau hM H _ (dl_mem hM H ha),label_swap hM H ha]
    exact (F44.Bridge.srphi_eq_tau Q.cs Q.chi ((F44.Vert.mem_verts_cpf Q.cs Q.chi b).mp hb).1).symm
  have E1 : v'.1 = z.1 := by
    apply label_inj hM e ((mem_pairs _).mp hv').1 (Model.tau_AP (by exact_mod_cast hM) true (dl_mem hM H ha))
    exact (congrArg CPFVtx.root (Ev.trans hr)).trans hroot.symm
  have bp : coord e b.pt = pointsR (L57K.spAct p v.2) := by
    change coord e (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ (decode e v).pt)) = _
    rw [action,coord_swap hM H,decoded_point hM H ρ action hv,spAct_coord,DnKit.SPerm.act_mul]
  have es : (∃ i, Q.chi.colour i = true ∧ b.root = -simpleRoot i) ↔
      ∃ k, InU M false k ∧ dl M v.1 = -asimp M k := pos_sign_iff hM H ha
  have E2 : pointsR (n := 2*M) v'.2 = pointsR z.2 := by
    rw [← decoded_point hM H ρ action hv']
    have ep := congrArg CPFVtx.pt (Ev.trans hr)
    dsimp only at ep
    rw [ep]
    change _ = pointsR ((if ∃ k, InU M false k ∧ dl M v.1 = -asimp M k then (1:ℚ) else -1) • L57K.spAct p v.2)
    by_cases h : ∃ k, InU M false k ∧ dl M v.1 = -asimp M k
    · simp only [if_pos (es.mpr h), if_pos h,one_smul,bp]
    · simp only [if_neg (mt es.mp h), if_neg h,neg_one_smul,map_neg,bp]
      funext j
      simp [pointsR]
  have eq : v' = z := by
    refine Prod.ext E1 ?_
    funext t
    by_cases h : 1 ≤ t ∧ t ≤ 2*(M : ℤ)
    · obtain ⟨j,rfl⟩ := exists_axis (n := 2*M) h.1 (by exact_mod_cast h.2)
      have he := congrFun E2 j
      simp only [pointsR] at he
      exact_mod_cast he
    · rw [supported_point hv' h]
      change 0 = twistSign M v.1 * L57K.spAct p v.2 t
      rw [spAct_support _ _ _ (by exact_mod_cast h),mul_zero]
  exact ⟨eq ▸ hv', by rw [← eq]; exact Ev⟩
end Map

open F1

lemma atom_range {V : Type} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (hX : IsComplex X) (hT : Set.InjOn T (verts X)) (s : Finset V) :
    s ∈ F16.atoms X T ↔ s ∈ X ∧ ∃ v ∈ s, (s : Set V) = Set.range (fun k : ℕ => T^[k] v) := by
  classical
  rw [F16.OrbitApi.mem_atoms_iff]
  constructor
  · rintro ⟨hs,⟨v,hv⟩,himage,hmin⟩
    let r := s.filter (fun w => ∃ k : ℕ, T^[k] v = w)
    have hr : r ⊆ s := Finset.filter_subset _ _
    have hvr : v ∈ r := Finset.mem_filter.mpr ⟨hv,0,rfl⟩
    have hsT {x : V} (hx : x ∈ s) : T x ∈ s := F16.OrbitApi.mem_of_image_eq himage hx
    have iter (k : ℕ) : T^[k] v ∈ s := by
      induction k with
      | zero => exact hv
      | succ k ih => rw [Function.iterate_succ_apply']; exact hsT ih
    have hrT : r.image T = r := by
      apply F16.OrbitApi.image_eq_of_subset himage hr
      intro w hw
      obtain ⟨hw,⟨k,rfl⟩⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hsT hw,k+1,Function.iterate_succ_apply' ..⟩
    have hEq := hmin r (hX.2 _ hs _ hr) hr ⟨v,hvr⟩ hrT
    refine ⟨hs,v,hv,Set.ext (fun w => ?_)⟩
    constructor
    · intro hw
      exact (Finset.mem_filter.mp (show w ∈ r by rw [hEq]; exact hw)).2
    · rintro ⟨k,rfl⟩; exact iter k
  · rintro ⟨hs,v,hv,ho⟩
    have inj := hT.mono (Finset.coe_subset.mpr (F18.JoinApi.face_subset_verts X hX s hs))
    have iter (k : ℕ) : T^[k] v ∈ s := by
      change _ ∈ (s : Set V)
      rw [ho]
      exact ⟨k,rfl⟩
    have fwd : s.image T ⊆ s := by
      rintro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨k,rfl⟩ := ho ▸ (show q ∈ (s : Set V) from hq)
      simpa only [Function.iterate_succ_apply'] using iter (k+1)
    refine ⟨hs,⟨v,hv⟩,Finset.eq_of_subset_of_card_le fwd (by rw [Finset.card_image_of_injOn inj]),?_⟩
    rintro t _ hts ⟨w,hw⟩ he
    obtain ⟨k,hk⟩ := ho ▸ (show w ∈ (s : Set V) from hts hw)
    have back (j : ℕ) : T^[j] v ∈ t → v ∈ t := by
      induction j with
      | zero => exact id
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        intro ht
        obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp (he.symm ▸ ht)
        exact ih (inj (hts hz) (iter j) heq ▸ hz)
    change T^[k] v = w at hk
    have hvt := back k (hk.symm ▸ hw)
    apply Finset.Subset.antisymm hts
    intro q hq
    obtain ⟨l,rfl⟩ := ho ▸ (show q ∈ (s : Set V) from hq)
    change T^[l] v ∈ t
    clear hq
    induction l with
    | zero => exact hvt
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact F16.OrbitApi.mem_of_image_eq he ih

lemma cpf_down {M : ℕ} {d : Vec → Vec → ℤ} {s t : Finset (Vec × L57K.QVec)}
    (hs : L57K.IsCPF M d s) (ht : t ⊆ s) : L57K.IsCPF M d t := by
  obtain ⟨h1,h2,g,hg,h3⟩ := hs
  exact ⟨fun v hv => h1 _ (ht hv), fun v hv w hw => h2 _ (ht hv) _ (ht hw),g,hg,fun v hv => h3 _ (ht hv)⟩

lemma cpf_empty (M : ℕ) (d : Vec → Vec → ℤ) : L57K.IsCPF M d ∅ := by
  refine ⟨by simp,by simp,signed (1 : DnKit.SPerm (2*M)),(signed_mem _).mpr (Subgroup.one_mem _),by simp⟩

lemma kp_mem {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} {S} :
    S ∈ L57K.Kp M d p ↔ S ⊆ L57K.Kverts M d p ∧ L57K.IsCPF M d (S.biUnion id) := by
  simp [L57K.Kp]

lemma kp_cx {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} [LinearOrder (Finset (Vec × L57K.QVec))] :
    IsComplex (L57K.Kp M d p) := by
  refine ⟨kp_mem.mpr ⟨Finset.empty_subset _,by simpa using cpf_empty M d⟩,?_⟩
  intro S hS T hT
  have h := kp_mem.mp hS
  refine kp_mem.mpr ⟨hT.trans h.1,cpf_down h.2 ?_⟩
  intro z hz
  obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨s,hT hs,hz⟩

lemma kverts_mem {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} {s} :
    s ∈ L57K.Kverts M d p ↔ s ⊆ L57K.pairs M ∧ L57K.IsKVertex M d p s := by simp [L57K.Kverts]

lemma kp_v {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} [LinearOrder (Finset (Vec × L57K.QVec))]
    (s : Finset (Vec × L57K.QVec)) : s ∈ verts (L57K.Kp M d p) ↔ s ∈ L57K.Kverts M d p := by
  rw [F18.JoinApi.mem_verts_iff, kp_mem]
  simp only [Finset.singleton_subset_iff, Finset.singleton_biUnion, id_eq]
  exact ⟨And.left, fun h => ⟨h,(kverts_mem.mp h).2.2⟩⟩

lemma orbit_injective {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
    (H : SMBRID.IsDnSwap M Q δ e) (u : Q.G) :
    Set.InjOn (pieceT Q (some Refl.SR) u δ) (verts (cpf Q.cs Q.chi)) := by
  have D := colDiag hM H
  have ds := (F47.diag_cpf Q.cs Q.chi δ D.1 D.2).2.1.1
  have jv := (F44.jvtgt Q Refl.SR).1.1
  intro v hv w hw he
  have E := jv.injOn (F44.Vert.act_mem_verts Q.cs Q.chi u (ds.mapsTo hv))
    (F44.Vert.act_mem_verts Q.cs Q.chi u (ds.mapsTo hw)) he
  apply ds.injOn hv hw
  have E' := congrArg (act Q.cs u⁻¹) E
  have undo (b : CPFVtx Q.B) : act Q.cs u⁻¹ (act Q.cs u b) = b := by
    cases b
    simp [act, ← F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_one_apply]
  simpa only [undo] using E'

section Orbits
variable {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
variable (H : SMBRID.IsDnSwap M Q δ e) (ρ : Q.G ≃* DnKit.WD (2*M))
variable (action : ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
  DnKit.SPerm.act (ρ w).val (coord e v))
variable (u : Q.G)
local notation "P" => signed (Subtype.val (ρ u) * DnCox.negLast (2*M))
local notation "T" => pieceT Q (some Refl.SR) u δ
local notation "X" => cpf Q.cs Q.chi
include hM H ρ action

lemma atom_correspond {d : Vec → Vec → ℤ} (hd : IsDeg M d) {s : Finset (Vec × L57K.QVec)}
    (hs : s ⊆ L57K.pairs M) :
    s.image (decode e) ∈ atoms X T ↔ L57K.IsKVertex M d P s := by
  rw [atom_range X T (F16.cpf_isComplex Q.cs Q.chi) (orbit_injective hM H u),
    coordinate_faces hM H ρ action hd s hs]
  have I := decode_inj hM H ρ action
  have iter (v) (hv : v ∈ L57K.pairs M) (k : ℕ) :
      (L57K.twist M P)^[k] v ∈ L57K.pairs M ∧ decode e ((L57K.twist M P)^[k] v) = T^[k] (decode e v) := by
    induction k with
    | zero => exact ⟨hv,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨hm,hc⟩ := twist_step hM H ρ action u ih.1
      exact ⟨hm,hc.trans (congrArg T ih.2)⟩
  constructor
  · rintro ⟨hf,z,hz,ho⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨⟨v,hv,Set.ext (fun w => ?_)⟩,hf⟩
    constructor
    · intro hw
      obtain ⟨k,hk⟩ := ho ▸ (show decode e w ∈ (↑(s.image (decode e)) : Set _) from Finset.mem_image_of_mem _ hw)
      have E := iter v (hs hv) k
      exact ⟨k,I E.1 (hs hw) (E.2.trans hk)⟩
    · rintro ⟨k,rfl⟩
      have E := iter v (hs hv) k
      have hm : T^[k] (decode e v) ∈ (s.image (decode e) : Set _) := ho.symm ▸ Set.mem_range_self k
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      change (L57K.twist M P)^[k] v ∈ s
      rw [← I (hs hz) E.1 (h.trans E.2.symm)]
      exact hz
  · rintro ⟨⟨v,hv,ho⟩,hf⟩
    refine ⟨hf,decode e v,Finset.mem_image_of_mem _ hv,Set.ext (fun z => ?_)⟩
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨k,rfl⟩ := ho ▸ (show w ∈ (s:Set _) from hw)
      exact ⟨k,(iter v (hs hv) k).2.symm⟩
    · rintro ⟨k,rfl⟩
      have hm : (L57K.twist M P)^[k] v ∈ (s : Set _) := ho.symm ▸ Set.mem_range_self k
      exact Finset.mem_image.mpr ⟨_,hm,(iter v (hs hv) k).2⟩

set_option maxHeartbeats 1000000 in
lemma bridge_iso {d : Vec → Vec → ℤ} (hd : IsDeg M d) [LinearOrder (Finset (Vec × L57K.QVec))] :
    SimpIso (piece Q (some Refl.SR) u δ) (L57K.Kp M d P) := by
  classical
  let f (s : Finset (Vec × L57K.QVec)) : AtomOf (CPFVtx Q.B) := ⟨s.image (decode e)⟩
  let K := L57K.Kp M d P
  let O := orbitC X T
  have J := pair_bij hM H ρ action
  have sub {s : Finset (Vec × L57K.QVec)} (hs : s ∈ verts K) : s ⊆ L57K.pairs M :=
    (kverts_mem.mp ((kp_v s).mp hs)).1
  have correspond {s : Finset (Vec × L57K.QVec)} (hs : s ⊆ L57K.pairs M) :
      f s ∈ verts O ↔ s ∈ verts K := by
    rw [kp_v,kverts_mem,F18.JoinApi.mem_verts_orbitC_iff]
    change s.image (decode e) ∈ atoms X T ↔ _
    rw [atom_correspond hM H ρ action u hd hs]
    exact ⟨fun h => ⟨hs,h⟩,And.right⟩
  have maps : Set.MapsTo f (verts K) (verts O) := fun _ hs => (correspond (sub hs)).mpr hs
  have inj : Set.InjOn f (verts K) := by
    intro s hs t ht he
    have eq := congrArg AtomOf.val he
    change s.image (decode e) = t.image (decode e) at eq
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,h⟩ := Finset.mem_image.mp (eq ▸ Finset.mem_image_of_mem (decode e) hz)
      exact J.injOn (sub ht hw) (sub hs hz) h ▸ hw
    · intro hz
      obtain ⟨w,hw,h⟩ := Finset.mem_image.mp (eq.symm ▸ Finset.mem_image_of_mem (decode e) hz)
      exact J.injOn (sub hs hw) (sub ht hz) h ▸ hw
  have surj : Set.SurjOn f (verts K) (verts O) := by
    intro A hA
    have hAtom := (F18.JoinApi.mem_verts_orbitC_iff X T A).mp hA
    have hAv := F18.JoinApi.face_subset_verts X (F16.cpf_isComplex Q.cs Q.chi) _
      (F16.atoms_spec X T _ hAtom).1
    let s := (L57K.pairs M).filter (fun z => decode e z ∈ A.val)
    have ss : s ⊆ L57K.pairs M := Finset.filter_subset _ _
    have E : f s = A := by
      apply F43.Shared.atomOf_eq_iff.mpr
      ext x
      change x ∈ s.image (decode e) ↔ _
      constructor
      · rintro hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hz).2
      · intro hx
        obtain ⟨z,hz,h⟩ := J.surjOn (hAv hx)
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,h ▸ hx⟩,h⟩
    have hmem : f s ∈ verts O := by rw [E]; exact hA
    refine ⟨s,?_,E⟩
    exact (correspond ss).mp hmem
  apply F16.Glue.simpIso_symm K O
  apply F43.Shared.simpIso_of_vmap K O kp_cx (F16.orbitC_isComplex X T (F16.cpf_isComplex Q.cs Q.chi))
    f ⟨maps,inj,surj⟩
  intro S hS
  have hkv : S ⊆ L57K.Kverts M d P := fun s hs => (kp_v _).mp (hS hs)
  have hsub : S.biUnion id ⊆ L57K.pairs M := by
    intro z hz
    obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
    exact sub (hS hs) hz
  have fsub : S.image f ⊆ verts O := by
    intro v hv; obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv; exact maps (hS hs)
  have E : (S.image f).biUnion AtomOf.val = (S.biUnion id).image (decode e) := by
    rw [Finset.image_biUnion, Finset.biUnion_image]
    first
    | rfl
    | apply Finset.biUnion_congr rfl; intro a ha; rfl
    | ext x; simp only [Finset.mem_biUnion, f, id_eq, Finset.mem_image]
  change S ∈ L57K.Kp M d P ↔ S.image f ∈ orbitC X T
  rw [kp_mem,F16.OrbitApi.mem_orbitC_iff,← F16.OrbitApi.verts_orbitC,E,
    coordinate_faces hM H ρ action hd _ hsub]
  exact ⟨fun h => ⟨fsub,h.2⟩, fun h => ⟨hkv,h.2⟩⟩

end Orbits

end
end HXBRIDAux

theorem SMBRID.unitProof_BRID : SMBRID.UNIT_BRID := by
  intro M hM Q δ e H u
  obtain ⟨ρ,_,action⟩ := HXBRIDAux.group_coordinates hM H
  have hd := HXBRIDAux.Model.deg0_isDeg (M := (M : ℤ)) (by exact_mod_cast hM)
  refine ⟨HXBRIDAux.signed ((ρ u).val * _root_.DnCox.negLast (2*M)), _,
    HXBRIDAux.odd_twist (by omega) (ρ u), hd, ?_⟩
  intro inst
  exact HXBRIDAux.bridge_iso hM H ρ action u hd

namespace SMUNCG

open F1 F16 F18 L57C1 L57K

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Cohen-Macaulayness of K(p) with a positive even cycle; the isomorphism of K(p) with the label complex J_(1,1); Cohen-Macaulayness of J_(1,1) without a positive even cycle; the colour exchange: for every even n >= 4, every finite Coxeter system Q of type D_n with a bicolouring, delta the exchange of the two fork ends, F in {S, SR} such that the reflection F fixes the negative simple roots of the fork ends, and every u in W(Q), the twisted orbit-face complex of F o u o delta is Cohen-Macaulay over Z.
Library: CPF, K.
the isomorphism with K(p), black fork ends, SR), `CMEin` (the named input: J_(1,1) is Cohen-Macaulay over Z without a positive even
cycle), `IsDn`, `IsSwap` (type D_n, the exchange of the fork ends), `FixesNeg` (F fixes the negative simple root of the node).
fidelity pending -/
def dnEdge (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 2 ≤ n) ∨ (j + 1 = i ∧ i + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

/-- `e` numbers the nodes of `Q` as the simple roots of the root layer (node `i` of `Fin (2M)` is the simple root `a_(i+1)`). -/
def IsDnSwapB (M : ℕ) (Q : CoxFactor) (δ : Equiv.Perm Q.B) (e : Q.B ≃ Fin (2 * M)) : Prop :=
  (∀ i j : Q.B, (i ≠ j → dnEdge (2 * M) (e i) (e j) → Q.M i j = 3) ∧ (i ≠ j → ¬ dnEdge (2 * M) (e i) (e j) → Q.M i j = 2)) ∧
    (∀ i : Q.B, Q.chi.colour i = false ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1)) ∧
    (∀ i : Q.B, (e i : ℕ) + 2 = 2 * M → (e (δ i) : ℕ) + 1 = 2 * M) ∧
    (∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → (e (δ i) : ℕ) + 2 = 2 * M) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < 2 * M → δ i = i

def BRIDin : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B) (e : Q.B ≃ Fin (2 * M)), IsDnSwapB M Q δ e → ∀ u : Q.G,
    ∃ (p : SPerm (2 * M)) (d : Vec → Vec → ℤ), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 ∧ IsDeg (M : ℤ) d ∧
      ∀ [LinearOrder (Finset (Vec × QVec))], F16.SimpIso (piece Q (some F16.Refl.SR) u δ) (Kp M d p)

def CMEin : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 →
    ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d →
      ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ) (pos : Fin t → Bool),
        L57ID.IsCycleEnum p cyc L pos → (AI.setE L pos).Nonempty →
        ∀ [LinearOrder (Finset (Vec × QVec))], IsCM (Kp M d p)

def CM0in : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (L57J.Lab t n)],
    AI.ValidType n L pos → AI.setE L pos = ∅ → IsCM (L57J.J11 n L pos)

/-- `e` numbers the nodes of `Q` so that its matrix is the one of `D_n`: 3 on edges, 2 off edges (1 on the diagonal by definition). -/
def IsDn (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) : Prop :=
  ∀ i j : Q.B, i ≠ j → (dnEdge n (e i) (e j) → Q.M i j = 3) ∧ (¬ dnEdge n (e i) (e j) → Q.M i j = 2)

/-- `δ` exchanges the two fork ends `n - 2` and `n - 1` and fixes every other node. -/
def IsSwap (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i : Q.B, (e i : ℕ) + 2 = n → (e (δ i) : ℕ) + 1 = n) ∧ (∀ i : Q.B, (e i : ℕ) + 1 = n → (e (δ i) : ℕ) + 2 = n) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < n → δ i = i

/-- The reflection `F` fixes the negative simple root of the node `k`: `k` is white for `F = S` and black for `F = SR`. -/
def FixesNeg (P : CoxFactor) (F : F16.Refl) (k : P.B) : Prop :=
  P.chi.colour k = (match F with | F16.Refl.S => false | F16.Refl.SR => true)

def UNIT_UNCG : Prop :=
  BRIDin → CMEin → L57ID.IdentStatement → CM0in → TWC.CS →
  ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), IsDn n Q e → IsSwap n Q e δ →
    ∀ F : F16.Refl, (∀ i : Q.B, (e i : ℕ) + 1 = n → FixesNeg Q F i) → ∀ u : Q.G, IsCM (piece Q (some F) u δ)

end SMUNCG

namespace HXUNCGAux

open F1 F16 F18 L57C1 L57K SMUNCG

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

theorem signProduct {α : Type*} (s : Finset α) (b : α → Bool) :
    ∏ i ∈ s, tsgn (b i) = (-1 : ℚ) ^ (s.filter fun i => b i = false).card := by
  classical
  calc
    _ = ∏ i ∈ s, (if b i = false then (-1 : ℚ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      cases b i <;> simp [tsgn]
    _ = _ := by rw [← Finset.prod_filter]; simp

theorem cycleEnumeration {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) (p : SPerm n)
    (hs : ∏ i, tsgn (p.2 i) = -1) :
    ∃ t cyc L pos, @L57ID.IsCycleEnum n t p cyc L pos ∧ AI.ValidType n L pos := by
  classical
  let R := Equiv.Perm.SameCycle.setoid p.1
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let num := Fintype.equivFin (Quotient R)
  let t := Fintype.card (Quotient R)
  let idx (x : Fin n) : Fin t := num (Quotient.mk R x)
  let cyc (i : Fin t) := Finset.univ.filter fun x => idx x = i
  let L (i : Fin t) := (cyc i).card
  let prodSign (i : Fin t) := ∏ x ∈ cyc i, tsgn (p.2 x)
  let pos (i : Fin t) := decide (prodSign i = 1)
  have mem (x : Fin n) (i : Fin t) : x ∈ cyc i ↔ idx x = i := by simp [cyc]
  have nonempty (i : Fin t) : (cyc i).Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (num.symm i)
    exact ⟨x, (mem x i).2 (by simp [idx, hx])⟩
  refine ⟨t, cyc, L, pos, ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩, ?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hx hy => hij (((mem _ _).1 hx).symm.trans ((mem _ _).1 hy))
  · exact fun x => ⟨idx x, (mem _ _).2 rfl⟩
  · intro i
    refine ⟨nonempty i, fun x hx => ?_⟩
    ext y
    rw [mem, ← (mem _ _).1 hx, eq_comm (a := idx y)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change num (Quotient.mk R x) = num (Quotient.mk R y) ↔ _
    rw [num.injective.eq_iff, Quotient.eq]
    change p.1.SameCycle x y ↔ _
    constructor
    · intro h
      simpa only [Equiv.Perm.coe_pow] using h.exists_nat_pow_eq
    · rintro ⟨k, rfl⟩
      simpa only [← Equiv.Perm.coe_pow] using
        (Equiv.Perm.SameCycle.rfl.pow_right : p.1.SameCycle x ((p.1 ^ k) x))
  · intro i
    simp [pos, prodSign]
  · refine ⟨fun i => Finset.card_pos.mpr (nonempty i), hn, he, ?_, ?_⟩
    · simpa [AI.wt, L, cyc] using Finset.sum_fiberwise Finset.univ idx (fun _ => (1 : ℕ))
    · have hp (i : Fin t) : tsgn (pos i) = prodSign i := by
        have hor : prodSign i = 1 ∨ prodSign i = -1 := by
          dsimp [prodSign]
          rw [signProduct]
          exact neg_one_pow_eq_or _ _
        rcases hor with hi | hi <;> norm_num [pos, hi, tsgn]
      have hprod : ∏ i, tsgn (pos i) = -1 := by
        simp_rw [hp]
        exact (Finset.prod_fiberwise Finset.univ idx (fun x => tsgn (p.2 x))).trans hs
      rw [signProduct] at hprod
      have ho := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℚ) ≠ 1)).mp hprod
      have hu : AI.setM L pos ∪ AI.setN L pos = Finset.univ.filter (fun i => pos i = false) := by
        ext i
        simp only [AI.setM, AI.setN, AI.IsM, AI.IsN, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases h : pos i = false <;> simp [h]
        omega
      have hd : Disjoint (AI.setM L pos) (AI.setN L pos) := by
        apply Finset.disjoint_left.mpr
        intro i hm hN
        have h₁ := (Finset.mem_filter.mp hm).2.2
        have h₂ := (Finset.mem_filter.mp hN).2.2
        omega
      rw [← Finset.card_union_of_disjoint hd, hu]
      exact Nat.odd_iff.mp ho

theorem blackDiagram {M : ℕ} (hM : 2 ≤ M) (Q : CoxFactor) (e : Q.B ≃ Fin (2 * M))
    (δ : Equiv.Perm Q.B) (hd : IsDn (2 * M) Q e) (hs : IsSwap (2 * M) Q e δ)
    (hb : ∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → FixesNeg Q .SR i) :
    IsDnSwapB M Q δ e := by
  refine ⟨fun i j => ⟨fun h => (hd i j h).1, fun h => (hd i j h).2⟩, ?_, hs⟩
  let good (i : Q.B) := Q.chi.colour i = false ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1)
  have step {i j : Q.B} (a : (coxeterGraph Q.M).Adj i j) (hi : good i) : good j := by
    have hij := (coxeterGraph Q.M).ne_of_adj a
    have ed : dnEdge (2 * M) (e i) (e j) := by
      by_contra h
      have hm := (hd i j hij).2 h
      rcases (SimpleGraph.fromRel_adj _ i j).mp a with ⟨_, h' | h'⟩
      · exact h' hm
      · exact h' (by rw [Q.M.symmetric]; exact hm)
    have hc := F16.Glue.colour_ne_of_adj Q.chi a
    have toggle : White (M : ℤ) (((e j : ℕ) : ℤ) + 1) ↔ ¬ White (M : ℤ) (((e i : ℕ) : ℤ) + 1) := by
      unfold dnEdge at ed
      unfold White
      omega
    have flip (x y : Bool) (h : x ≠ y) : y = false ↔ ¬ x = false := by
      cases x <;> cases y <;> simp_all
    exact (flip _ _ hc).trans ((not_congr hi).trans toggle.symm)
  let a : Q.B := e.symm ⟨2 * M - 1, by omega⟩
  have ha : (e a : ℕ) + 1 = 2 * M := by simp [a]; omega
  have hba : Q.chi.colour a = true := hb a ha
  have hga : good a := by
    change Q.chi.colour a = false ↔ _
    rw [hba]
    simp only [Bool.true_eq_false, false_iff]
    rintro ⟨_, _, h⟩
    omega
  have walk {i j : Q.B} (w : (coxeterGraph Q.M).Walk i j) : good i → good j := by
    induction w with
    | nil => exact id
    | cons adj _ ih => exact fun h => ih (step adj h)
  intro j
  obtain ⟨w⟩ := Q.irr.2.preconnected a j
  exact walk w hga

theorem blackCM (brid : BRIDin) (cme : CMEin) (ident : L57ID.IdentStatement)
    (cm0 : CM0in) {M : ℕ} (hM : 2 ≤ M) (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (e : Q.B ≃ Fin (2 * M)) (hd : IsDnSwapB M Q δ e) (u : Q.G) :
    IsCM (piece Q (some .SR) u δ) := by
  classical
  let : LinearOrder (Finset (Vec × QVec)) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨p, d, hs, hdeg, iso⟩ := brid M hM Q δ e hd u
  apply (F16.Glue.simpIso_isCM _ _ iso).mpr
  obtain ⟨t, cyc, L, pos, hc, hv⟩ := cycleEnumeration (by omega) (by omega) p hs
  by_cases h : (AI.setE L pos).Nonempty
  · exact cme M hM p hs d hdeg t cyc L pos hc h
  · let : LinearOrder (L57J.Lab t (2 * M)) := IsWellOrder.linearOrder WellOrderingRel
    apply (F11.simpIso_isCM _ _ (ident M hM p hs d hdeg t cyc L pos hc)).mpr
    exact cm0 _ t L pos hv (Finset.not_nonempty_iff_eq_empty.mp h)

theorem diagramInvolution {M : ℕ} (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (e : Q.B ≃ Fin (2 * M)) (hd : IsDnSwapB M Q δ e) : TWM.IsColDiagInv Q.cs Q.chi δ := by
  obtain ⟨hm, hc, hleft, hright, hfixed⟩ := hd
  have positions (i : Q.B) :
      ((e i : ℕ) + 2 = 2 * M ∧ (e (δ i) : ℕ) + 1 = 2 * M) ∨
      ((e i : ℕ) + 1 = 2 * M ∧ (e (δ i) : ℕ) + 2 = 2 * M) ∨
      ((e i : ℕ) + 2 < 2 * M ∧ (e (δ i) : ℕ) = (e i : ℕ)) := by
    by_cases hl : (e i : ℕ) + 2 = 2 * M
    · exact Or.inl ⟨hl, hleft i hl⟩
    by_cases hr : (e i : ℕ) + 1 = 2 * M
    · exact Or.inr (Or.inl ⟨hr, hright i hr⟩)
    have hi := (e i).isLt
    have hf : (e i : ℕ) + 2 < 2 * M := by omega
    exact Or.inr (Or.inr ⟨hf, by rw [hfixed i hf]⟩)
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simp
    have hδ := δ.injective.ne hij
    have edges : dnEdge (2 * M) (e (δ i)) (e (δ j)) ↔ dnEdge (2 * M) (e i) (e j) := by
      have hi := positions i
      have hj := positions j
      unfold dnEdge
      omega
    by_cases adj : dnEdge (2 * M) (e i) (e j)
    · exact ((hm _ _).1 hδ (edges.mpr adj)).trans ((hm i j).1 hij adj).symm
    · exact ((hm _ _).2 hδ (adj ∘ edges.mp)).trans ((hm i j).2 hij adj).symm
  constructor
  · intro i
    have hw : White (M : ℤ) (((e (δ i) : ℕ) : ℤ) + 1) ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1) := by
      have h := positions i
      unfold White
      omega
    have hh := ((hc (δ i)).trans hw).trans (hc i).symm
    have same (x y : Bool) (h : x = false ↔ y = false) : x = y := by
      cases x <;> cases y <;> simp_all
    exact same _ _ hh
  · ext i
    apply e.injective
    apply Fin.ext
    change (e (δ (δ i)) : ℕ) = (e i : ℕ)
    have hi := positions i
    have hj := positions (δ i)
    omega

theorem atomNeg_injective (B : Type) :
    Function.Injective (@TWC.atomNeg B) := by
  classical
  apply Function.LeftInverse.injective (g := @TWC.atomNeg B)
  rintro ⟨s⟩
  change AtomOf.mk ((s.image TWC.negPt).image TWC.negPt) = AtomOf.mk s
  congr 1
  rw [Finset.image_image]
  have hinv (v : CPFVtx B) : TWC.negPt (TWC.negPt v) = v := by
    cases v
    simp [TWC.negPt]
  rw [show TWC.negPt ∘ TWC.negPt = (id : CPFVtx B → CPFVtx B) from funext hinv, Finset.image_id]

theorem fixedForkCM (brid : BRIDin) (cme : CMEin) (ident : L57ID.IdentStatement)
    (cm0 : CM0in) (cs : TWC.CS) {M : ℕ} (hM : 2 ≤ M) (Q : CoxFactor)
    (e : Q.B ≃ Fin (2 * M)) (δ : Equiv.Perm Q.B) (hd : IsDn (2 * M) Q e)
    (hs : IsSwap (2 * M) Q e δ) (F : Refl)
    (hb : ∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → FixesNeg Q F i) (u : Q.G) :
    IsCM (piece Q (some F) u δ) := by
  classical
  cases F with
  | SR => exact blackCM brid cme ident cm0 hM Q δ e (blackDiagram hM Q e δ hd hs hb) u
  | S =>
    let P : CoxFactor := { Q with chi := TWC.chiBar Q.chi }
    have hb' (i : P.B) (hi : (e i : ℕ) + 1 = 2 * M) : FixesNeg P .SR i := by
      have h : Q.chi.colour i = false := hb i hi
      change (!Q.chi.colour i) = true
      simp [h]
    have hp := blackDiagram hM P e δ hd hs hb'
    have cm := blackCM brid cme ident cm0 hM P δ e hp u
    have inv := diagramInvolution P δ e hp
    have invQ : TWM.IsColDiagInv Q.cs Q.chi δ := by
      refine ⟨inv.1, fun i => ?_, inv.2.2⟩
      have hi := inv.2.1 i
      change (!Q.chi.colour (δ i)) = (!Q.chi.colour i) at hi
      simpa using hi
    have faces := (cs Q.B Q.G Q.M Q.cs Q.chi .SR δ u Q.irr invQ).1
    let f : AtomOf (CPFVtx Q.B) ↪ AtomOf (CPFVtx Q.B) := ⟨TWC.atomNeg, atomNeg_injective _⟩
    have iso := F11.Iso.simpIso_image f (piece P (some .SR) u δ) cm.1
    have imageCM := (F11.simpIso_isCM _ _ iso).mp cm
    change IsCM (TWM.Ktw Q.cs Q.chi (TWC.swapF .SR) u δ)
    rw [← faces]
    have hf (s : Finset (AtomOf (CPFVtx Q.B))) : s.map f = s.image TWC.atomNeg :=
      Finset.map_eq_image _ _
    rw [show Finset.map f = (fun s => s.image TWC.atomNeg) from funext hf] at imageCM
    exact imageCM

end HXUNCGAux

theorem SMUNCG.unitProof_UNCG : SMUNCG.UNIT_UNCG := by
  intro brid cme ident cm0 cs n hn he
  obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
  exact HXUNCGAux.fixedForkCM brid cme ident cm0 cs (by omega : 2 ≤ M)

namespace SMESTY

open F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Relative to the classification of the finite irreducible Coxeter systems (a cited named input): let Q be a finite irreducible Coxeter system with a bicolouring and delta a diagram involution that keeps the colours, is not the identity and is not the opposition involution of Q. Then Q has type D_n with n even, n >= 4, and delta exchanges the two end nodes of the fork and fixes the other nodes, for a suitable numbering of the nodes.
Library: CPF.
`dnEdge`, `IsDn` and `IsSwap` (the diagram D_n, a numbering of the nodes, the exchange of the fork ends).
fidelity pending -/
def dnEdge (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 2 ≤ n) ∨ (j + 1 = i ∧ i + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

/-- `e` numbers the nodes of `Q` so that its matrix is the one of `D_n`: 3 on edges, 2 off edges (1 on the diagonal by definition). -/
def IsDn (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) : Prop :=
  ∀ i j : Q.B, i ≠ j → (dnEdge n (e i) (e j) → Q.M i j = 3) ∧ (¬ dnEdge n (e i) (e j) → Q.M i j = 2)

/-- `δ` exchanges the two fork ends `n - 2` and `n - 1` and fixes every other node. -/
def IsSwap (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i : Q.B, (e i : ℕ) + 2 = n → (e (δ i) : ℕ) + 1 = n) ∧ (∀ i : Q.B, (e i : ℕ) + 1 = n → (e (δ i) : ℕ) + 2 = n) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < n → δ i = i

def UNIT_ESTY : Prop :=
  UCore.CLASS → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    (¬ ∀ i : Q.B, δ i = F16.opp Q.cs Set.univ i) →
      ∃ (n : ℕ) (e : Q.B ≃ Fin n), 4 ≤ n ∧ n % 2 = 0 ∧ IsDn n Q e ∧ IsSwap n Q e δ

end SMESTY

namespace HXESTYAux

open F18 UCore SMESTY
open scoped BigOperators

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

abbrev Diagram {n : ℕ} (M : Fin n → Fin n → ℕ) (p : Equiv.Perm (Fin n)) :=
  ∀ i j, M (p i) (p j) = M i j

def transport {α : Type} {n : ℕ} (e : α ≃ Fin n) (p : Equiv.Perm α) : Equiv.Perm (Fin n) :=
  (e.symm.trans p).trans e

lemma transport_at {α : Type} {n : ℕ} (e : α ≃ Fin n) (p : Equiv.Perm α) (i : α) :
    transport e p (e i) = e (p i) := by simp [transport]

lemma entry_at (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M)) (i j : Q.B) :
    Q.M i j = T.entry (e i) (e j) := by
  simpa only [CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply] using hm (e i) (e j)

lemma transported_diagram (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M)) (p : Equiv.Perm Q.B)
    (h : ∀ i j, Q.M (p i) (p j) = Q.M i j) : Diagram T.entry (transport e p) := by
  intro i j
  simpa [entry_at Q e hm, transport] using h (e.symm i) (e.symm j)

lemma cannot_cross (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M)) (p : Equiv.Perm Q.B) (h : IsColDiag Q p) :
    ∀ i, T.entry i (transport e p i) ≤ 2 := by
  intro i
  let x := e.symm i
  have ent : Q.M x (p x) = T.entry i (transport e p i) := by
    simpa [x, transport] using entry_at Q e hm x (p x)
  by_contra! hg
  have ne : x ≠ p x := by
    intro eq
    rw [← ent, ← eq, Q.M.diagonal] at hg
    omega
  have hc := F16.Glue.colour_ne_of_adj Q.chi (F8.PD.coxeterGraph_adj_iff.mpr
    ⟨ne, fun h2 => by omega⟩)
  exact hc (h.2 x).symm

abbrev FixedVector {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Fin n → ℕ) :=
  ∀ i, v (p i) = v i

lemma propagate {n : ℕ} {M : Fin n → Fin n → ℕ} {p : Equiv.Perm (Fin n)}
    (hp : Diagram M p) (v w : Fin n → ℕ) (hv : FixedVector p v)
    (hw : ∀ i, w i = ∑ j, (M i j - 2) * v j) : FixedVector p w := by
  intro i
  rw [hw, hw, ← Equiv.sum_comp p (fun j => (M (p i) j - 2) * v j)]
  simp only [hp, hv]

lemma E8_fixed (p : Equiv.Perm (Fin 8)) (hp : Diagram CoxeterMatrix.E₈ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 1, 2, 3, 2, 2, 2, 1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1, 1, 2, 3, 2, 2, 2, 1] ![2, 3, 4, 5, 5, 4, 3, 2] h1 (by decide)
  have h3 := propagate hp ![2, 3, 4, 5, 5, 4, 3, 2] ![4, 5, 7, 12, 9, 8, 6, 3] h2 (by decide)
  have inj : Function.Injective (![4, 5, 7, 12, 9, 8, 6, 3] : Fin 8 → ℕ) := by
    change ∀ ⦃i j : Fin 8⦄, _ → i = j
    decide
  exact fun i => inj (h3 i)

lemma E7_fixed (p : Equiv.Perm (Fin 7)) (hp : Diagram CoxeterMatrix.E₇ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 1, 2, 3, 2, 2, 1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1, 1, 2, 3, 2, 2, 1] ![2, 3, 4, 5, 5, 3, 2] h1 (by decide)
  have h3 := propagate hp ![2, 3, 4, 5, 5, 3, 2] ![4, 5, 7, 12, 8, 7, 3] h2 (by decide)
  have h4 := propagate hp ![4, 5, 7, 12, 8, 7, 3] ![7, 12, 16, 20, 19, 11, 7] h3 (by decide)
  have h5 := propagate hp ![7, 12, 16, 20, 19, 11, 7] ![16, 20, 27, 47, 31, 26, 11] h4 (by decide)
  have inj : Function.Injective (![16, 20, 27, 47, 31, 26, 11] : Fin 7 → ℕ) := by
    change ∀ ⦃i j : Fin 7⦄, _ → i = j
    decide
  exact fun i => inj (h5 i)

lemma E6_fixed (p : Equiv.Perm (Fin 6)) (hp : Diagram CoxeterMatrix.E₆ p)
    (h0 : p 0 = 0) : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 1, 2, 3, 2, 1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1, 1, 2, 3, 2, 1] ![2, 3, 4, 5, 4, 2] h1 (by decide)
  have h3 := propagate hp ![2, 3, 4, 5, 4, 2] ![4, 5, 7, 11, 7, 4] h2 (by decide)
  have chk : ∀ i j : Fin 6, (![4, 5, 7, 11, 7, 4] : Fin 6 → ℕ) j = ![4, 5, 7, 11, 7, 4] i → CoxeterMatrix.E₆ 0 j = CoxeterMatrix.E₆ 0 i → j = i := by decide
  intro i
  exact chk _ _ (h3 i) (by simpa only [h0] using hp 0 i)

lemma F4_fixed (p : Equiv.Perm (Fin 4)) (hp : Diagram CoxeterMatrix.F₄ p)
    (hc : ∀ i, CoxeterMatrix.F₄ i (p i) ≤ 2) : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 3, 3, 1] (fun _ => rfl) (by decide)
  have fixed : p 1 = 1 := by
    have chk : ∀ b : Fin 4, (![1, 3, 3, 1] : Fin 4 → ℕ) b = 3 → CoxeterMatrix.F₄ 1 b ≤ 2 → b = 1 := by decide
    exact chk _ (h1 1) (hc 1)
  have chk : ∀ i j : Fin 4, (![1, 3, 3, 1] : Fin 4 → ℕ) j = ![1, 3, 3, 1] i → CoxeterMatrix.F₄ 1 j = CoxeterMatrix.F₄ 1 i → j = i := by decide
  intro i
  exact chk _ _ (h1 i) (by simpa only [fixed] using hp 1 i)

lemma H3_fixed (p : Equiv.Perm (Fin 3)) (hp : Diagram CoxeterMatrix.H₃ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 4, 3] (fun _ => rfl) (by decide)
  have inj : Function.Injective (![1, 4, 3] : Fin 3 → ℕ) := by
    change ∀ ⦃i j : Fin 3⦄, _ → i = j
    decide
  exact fun i => inj (h1 i)

lemma H4_fixed (p : Equiv.Perm (Fin 4)) (hp : Diagram CoxeterMatrix.H₄ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 2, 4, 3] (fun _ => rfl) (by decide)
  have inj : Function.Injective (![1, 2, 4, 3] : Fin 4 → ℕ) := by
    change ∀ ⦃i j : Fin 4⦄, _ → i = j
    decide
  exact fun i => inj (h1 i)

lemma E6_end (p : Equiv.Perm (Fin 6)) (hp : Diagram CoxeterMatrix.E₆ p) : p 0 = 0 ∨ p 0 = 5 := by
  have h1 := propagate hp (fun _ => 1) ![1,1,2,3,2,1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1,1,2,3,2,1] ![2,3,4,5,4,2] h1 (by decide)
  have chk : ∀ j : Fin 6, (![2,3,4,5,4,2] : Fin 6 → ℕ) j = 2 → j = 0 ∨ j = 5 := by decide
  exact chk _ (h2 0)

lemma I2_fixed (k : ℕ) (hk : 3 ≤ k) (p : Equiv.Perm (Fin 2))
    (hc : ∀ i, (TypeName.I2 k).entry i (p i) ≤ 2) : ∀ i, p i = i := by
  intro i
  by_contra h
  have h' : i ≠ p i := Ne.symm h
  have hh := hc i
  simp [TypeName.entry, i2Entry, h'] at hh
  omega

lemma path_shape {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n))
    (step : ∀ i j : Fin n, i.val + 1 = j.val →
      (p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) :
    (∀ i, p i = i) ∨ (∀ i, (p i).val + i.val + 1 = n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have inc : Monotone (fun i : Fin (m+1) => i.val + (p i).val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    have h := step k.castSucc k.succ rfl
    change k.val + (p k.castSucc).val ≤ k.val + 1 + (p k.succ).val
    omega
  have dec : Monotone (fun i : Fin (m+1) => i.val + (m - (p i).val)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    have h := step k.castSucc k.succ rfl
    change k.val + (m - (p k.castSucc).val) ≤ k.val + 1 + (m - (p k.succ).val)
    omega
  let x := p.symm 0
  let y := p.symm (Fin.last m)
  have hx : (p x).val = 0 := by simp [x]
  have hy : (p y).val = m := by simp [y]
  rcases le_total x y with h | h
  · left
    have hxy := dec h
    change x.val + (m - (p x).val) ≤ y.val + (m - (p y).val) at hxy
    have bounds : x.val = 0 ∧ y.val = m := by have := y.isLt; omega
    intro i
    have hil : x ≤ i := by change x.val ≤ i.val; omega
    have hir : i ≤ y := by change i.val ≤ y.val; have := i.isLt; omega
    have hl := dec hil
    have hr := dec hir
    dsimp only at hl hr
    apply Fin.ext
    have := (p i).isLt
    omega
  · right
    have hxy := inc h
    change y.val + (p y).val ≤ x.val + (p x).val at hxy
    have bounds : y.val = 0 ∧ x.val = m := by have := x.isLt; omega
    intro i
    have hil : y ≤ i := by change y.val ≤ i.val; omega
    have hir : i ≤ x := by change i.val ≤ x.val; have := i.isLt; omega
    have hl := inc hil
    have hr := inc hir
    dsimp only at hl hr
    omega

def bval (n i j : ℕ) : ℕ := if i=j then 1 else if
    i=n-1 ∧ j=n-2 ∨ j=n-1 ∧ i=n-2 then 4 else if j+1=i ∨ i+1=j then 3 else 2

lemma A_shape {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) (hp : Diagram (TypeName.A n).entry p) :
    (∀ i, p i = i) ∨ (∀ i, (p i).val + i.val + 1 = n) := by
  apply path_shape hn p
  intro i j hij
  have h := hp i j
  change (if p i = p j then 1 else if (p j).val+1=(p i).val ∨ (p i).val+1=(p j).val then 3 else 2) = (if i=j then 1 else if j.val+1=i.val ∨ i.val+1=j.val then 3 else 2) at h
  simp only [Fin.ext_iff] at h
  split_ifs at h <;> omega

lemma B_fixed {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (hp : Diagram (TypeName.B n).entry p)
    (hc : ∀ i, (TypeName.B n).entry i (p i) ≤ 2) : ∀ i, p i = i := by
  have shape := path_shape (by omega : 0 < n) p (by
    intro i j hij
    have h := hp i j
    change (if p i=p j then 1 else if (p i).val=n-1 ∧ (p j).val=n-2 ∨ (p j).val=n-1 ∧ (p i).val=n-2 then 4 else if (p j).val+1=(p i).val ∨ (p i).val+1=(p j).val then 3 else 2) = (if i=j then 1 else if i.val=n-1 ∧ j.val=n-2 ∨ j.val=n-1 ∧ i.val=n-2 then 4 else if j.val+1=i.val ∨ i.val+1=j.val then 3 else 2) at h
    simp only [Fin.ext_iff] at h
    split_ifs at h <;> omega)
  rcases shape with h | h
  · exact h
  · let x : Fin n := ⟨n-1, by omega⟩
    let y : Fin n := ⟨n-2, by omega⟩
    have hx := h x
    have hy := h y
    have pair := hp x y
    have cross := hc x
    simp only [TypeName.entry, CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff] at pair cross
    change (p x).val + (n-1) + 1 = n at hx
    change (p y).val + (n-2) + 1 = n at hy
    have xv : x.val = n-1 := rfl
    have yv : y.val = n-2 := rfl
    have bottom : (if x.val = y.val then 1 else if
        x.val = n-1 ∧ y.val = n-2 ∨ y.val = n-1 ∧ x.val = n-2 then 4 else
        if y.val + 1 = x.val ∨ x.val + 1 = y.val then 3 else 2) = 4 := by
      split_ifs <;> omega
    rw [bottom] at pair
    exfalso
    change bval n (p x).val (p y).val = 4 at pair
    unfold bval at pair
    split_ifs at pair <;> try omega
    all_goals split_ifs at cross <;> omega

def cartan (l : ℕ) : ℤ := if l = 1 then 2 else if l = 3 then -1 else 0

lemma cartan_real {l : ℕ} (hl : l = 1 ∨ l = 2 ∨ l = 3) :
    (cartan l : ℝ) = 2 * -Real.cos (Real.pi / l) := by
  rcases hl with rfl | rfl | rfl <;> norm_num [cartan, Real.cos_pi_div_two, Real.cos_pi_div_three]

lemma opp_obstruction (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M))
    (hlabels : ∀ i j, T.entry i j = 1 ∨ T.entry i j = 2 ∨ T.entry i j = 3)
    (t : ℤ) (z : Fin T.rank → ℤ)
    (hz : ∀ i, t ∣ ∑ j, cartan (T.entry i j) * z j)
    (a : Fin T.rank) (ha : ¬ t ∣ 2 * z a) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  classical
  let v : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun j => (z (e j) : ℝ))
  let rep := F8.CoxeterSystem.geometricRepresentation Q.cs
  have vv (i : Fin T.rank) : v (e.symm i) = (z i : ℝ) := by simp [v]
  have coset (w : Q.G) : ∀ i, ∃ b : ℤ, rep w v (e.symm i) = ((z i + t * b : ℤ) : ℝ) := by
    induction w using Q.cs.simple_induction_left with
    | one => intro i; refine ⟨0, ?_⟩; simpa [rep] using vv i
    | mul_simple_left w x ih =>
      choose b hb using ih
      let u := rep w v
      let r := e x
      let c := fun j => cartan (T.entry r j)
      obtain ⟨d, hd⟩ := hz r
      let m := d + ∑ j, c j * b j
      have prod : (∑ j, c j * (z j + t * b j)) = t * m := by
        dsimp only [m]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        change (∑ j, cartan (T.entry r j) * z j) + _ = _
        rw [hd, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have form : 2 * F8.CoxeterMatrix.geometricForm Q.M (Finsupp.single x 1) u = ((t * m : ℤ) : ℝ) := by
        simp only [F8.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by intro j; simp)]
        simp only [smul_eq_mul, Finset.mul_sum]
        rw [← Equiv.sum_comp e.symm, ← prod, Int.cast_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hc := cartan_real (hlabels r j)
        have hxj : Q.M x (e.symm j) = T.entry r j := by simpa [r] using entry_at Q e hm x (e.symm j)
        simp only [u, hb, Int.cast_mul, Int.cast_add, c, hxj, hc]
        ring
      have refl_eq : rep (Q.cs.simple x) u =
          u - (2 * F8.CoxeterMatrix.geometricForm Q.M (Finsupp.single x 1) u) • Finsupp.single x 1 := by
        have hs : rep (Q.cs.simple x) = F8.CoxeterMatrix.geometricReflection Q.M x :=
          Q.cs.lift_apply_simple (F8.CoxeterMatrix.isLiftable_geometricReflection Q.M) x
        rw [hs]
        simp only [F8.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul]
      intro i
      by_cases hi : x = e.symm i
      · refine ⟨b i - m, ?_⟩
        rw [map_mul, Module.End.mul_apply]
        change (rep (Q.cs.simple x) u) _ = _
        rw [refl_eq, form]
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, if_pos hi,
          smul_eq_mul, mul_one, u, hb, Int.cast_sub, Int.cast_add, Int.cast_mul]
        ring
      · refine ⟨b i, ?_⟩
        rw [map_mul, Module.End.mul_apply]
        change (rep (Q.cs.simple x) u) _ = _
        rw [refl_eq]
        simpa [Finsupp.single_apply, hi, Ne.symm hi, u] using hb i
  intro fix
  have eq : F52.Shared.oppPerm Q = Equiv.refl Q.B := by
    ext j
    apply e.injective
    simpa only [transport_at, Equiv.refl_apply] using fix (e j)
  have opp := F52.Shared.neg_longest_eq_mapDomain Q v
  rw [eq] at opp
  have eval := congrArg (fun f : Q.B →₀ ℝ => f (e.symm a)) opp
  change -(rep (F16.longest Q.cs Set.univ) v (e.symm a)) = _ at eval
  rw [Finsupp.mapDomain_equiv_apply] at eval
  change - (rep (F16.longest Q.cs Set.univ) v (e.symm a)) = v (e.symm a) at eval
  obtain ⟨b, hb⟩ := coset (F16.longest Q.cs Set.univ) a
  rw [hb, vv] at eval
  have iz : -(z a + t*b) = z a := by exact_mod_cast eval
  apply ha
  exact ⟨-b, by rw [mul_neg]; linarith⟩

lemma E6_opp (Q : CoxFactor) (e : Q.B ≃ Fin 6)
    (hm : HasEntries .E6 (CoxeterMatrix.reindex e Q.M)) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  let z : Fin 6 → ℤ := ![1,0,2,0,-2,-1]
  have labels : ∀ i j : Fin 6, CoxeterMatrix.E₆ i j = 1 ∨ CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hz : ∀ i : Fin 6, (3:ℤ) ∣ ∑ j : Fin 6, cartan (CoxeterMatrix.E₆ i j) * z j := by decide
  apply opp_obstruction (T := .E6) Q e hm labels 3 z hz (0 : Fin 6)
  decide

def spike {n : ℕ} (k : ℕ) (x : ℤ) (j : Fin n) : ℤ := if j.val = k then x else 0

lemma sum_spike {n k : ℕ} (hk : k < n) (x : ℤ) : (∑ j : Fin n, spike k x j) = x := by
  have h (j : Fin n) : spike k x j = if j = ⟨k,hk⟩ then x else 0 := by simp [spike, Fin.ext_iff]
  simp [h]

lemma A_row {n : ℕ} (i : Fin n) : (∑ j : Fin n, cartan (CoxeterMatrix.A n i j) * ((j.val : ℤ)+1)) =
    (if i.val+1=n then (n:ℤ)+1 else 0) := by
  let k := i.val
  have row (j : Fin n) : cartan (CoxeterMatrix.A n i j) * ((j.val : ℤ)+1) =
      spike k (2*((k:ℤ)+1)) j +
      (if 0 < k then spike (k-1) (-(k:ℤ)) j else 0) +
      (if k+1 < n then spike (k+1) (-((k:ℤ)+2)) j else 0) := by
    simp only [cartan, CoxeterMatrix.A, Matrix.of_apply, spike, Fin.ext_iff, k]
    split_ifs <;> omega
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spike i.isLt]
  by_cases hl : 0 < k <;> by_cases hr : k+1 < n
  all_goals simp only [hl, hr, ↓reduceIte, Finset.sum_const_zero]
  all_goals try rw [sum_spike (show k-1 < n by dsimp [k]; have := i.isLt; omega)]
  all_goals try rw [sum_spike (show k+1 < n by omega)]
  all_goals dsimp [k] at *; split_ifs <;> have := i.isLt <;> omega

lemma A_opp (Q : CoxFactor) {n : ℕ} (hn : 2 ≤ n) (e : Q.B ≃ Fin n)
    (hm : HasEntries (.A n) (CoxeterMatrix.reindex e Q.M)) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  have labels : ∀ i j : Fin n, CoxeterMatrix.A n i j = 1 ∨ CoxeterMatrix.A n i j = 2 ∨ CoxeterMatrix.A n i j = 3 := by
    intro i j
    simp only [CoxeterMatrix.A, Matrix.of_apply]
    split_ifs <;> omega
  have hz (i : Fin n) : (n:ℤ)+1 ∣ ∑ j : Fin n, cartan (CoxeterMatrix.A n i j) * ((j.val:ℤ)+1) := by
    rw [A_row i]
    split <;> simp
  refine opp_obstruction (T := .A n) Q e hm labels ((n:ℤ)+1) (fun i => (i.val:ℤ)+1) hz (⟨0, by omega⟩ : Fin n) ?_
  change ¬ (n:ℤ)+1 ∣ 2*(0+1)
  norm_num
  intro h
  have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
  omega

def spin (n k : ℕ) : ℤ :=
  if k+2 = n then (n:ℤ)-2 else if k+1 = n then (n:ℤ) else 2*((k:ℤ)+1)

lemma D_row {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (∑ j, cartan (dEntry n i j) * spin n j.val) = if i.val+1=n then 4 else 0 := by
  let k := i.val
  have row (j : Fin n) : cartan (dEntry n i j) * spin n j.val =
      spike k (2 * spin n k) j +
      (if 0 < k ∧ k+1 < n then spike (k-1) (-spin n (k-1)) j else 0) +
      (if k+2 < n then spike (k+1) (-spin n (k+1)) j else 0) +
      (if k+3 = n then spike (n-1) (-spin n (n-1)) j else 0) +
      (if k+1 = n then spike (n-3) (-spin n (n-3)) j else 0) := by
    simp only [cartan, dEntry, spike, Fin.ext_iff, k]
    grind
  simp_rw [row]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_spike i.isLt, sum_spike (show k-1<n by dsimp [k]; have := i.isLt; omega),
    sum_spike (show n-1<n by omega), sum_spike (show n-3<n by omega)]
  by_cases hr : k+2<n
  · rw [if_pos hr, sum_spike (by omega : k+1<n)]
    simp only [spin, k] at *
    split_ifs <;> omega
  · rw [if_neg hr]
    simp only [spin, k] at *
    split_ifs <;> omega

lemma D_opp (Q : CoxFactor) {n : ℕ} (hn : 4 ≤ n) (hodd : n%2 ≠ 0) (e : Q.B ≃ Fin n)
    (hm : HasEntries (.D n) (CoxeterMatrix.reindex e Q.M)) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  have labels : ∀ i j : Fin n, dEntry n i j = 1 ∨ dEntry n i j = 2 ∨ dEntry n i j = 3 := by
    intro i j
    unfold dEntry
    split_ifs <;> omega
  have hz (i : Fin n) : (4:ℤ) ∣ ∑ j : Fin n, cartan (dEntry n i j) * spin n j.val := by
    rw [D_row hn i]
    split <;> decide
  refine opp_obstruction (T := .D n) Q e hm labels 4 (fun i => spin n i.val) hz (⟨n-2, by omega⟩ : Fin n) ?_
  change ¬ 4 ∣ 2 * spin n (n-2)
  rw [spin, if_pos (by omega)]
  omega

def forkFlip (n k : ℕ) : ℕ := if k+2=n then n-1 else if k+1=n then n-2 else k

lemma three_neighbors {n b x y z : ℕ} (hb : b<n) (hx : x<n) (hy : y<n) (hz : z<n)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (ex : dnEdge n b x) (ey : dnEdge n b y) (ez : dnEdge n b z) : b+3=n := by
  unfold dnEdge at *
  omega

local instance (n i j : ℕ) : Decidable (dnEdge n i j) := by unfold dnEdge; infer_instance

lemma diagram_edges {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Diagram (dEntry n) p)
    {i j : Fin n} (h : dnEdge n i.val j.val) : dnEdge n (p i).val (p j).val := by
  have eq := hp i j
  change (if p i = p j then 1 else if dnEdge n (p i).val (p j).val then 3 else 2) =
    (if i = j then 1 else if dnEdge n i.val j.val then 3 else 2) at eq
  have ne : i ≠ j := by rintro rfl; unfold dnEdge at h; omega
  simp only [ne, p.injective.ne ne, if_false, if_pos h] at eq
  split at eq <;> simp_all

set_option maxHeartbeats 2400000 in
lemma D_shape {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : Diagram (dEntry n) p) (hne : ¬ ∀ i, p i = i) :
    ∀ i, (p i).val = forkFlip n i.val := by
  let f (k : ℕ) := if hk : k<n then (p ⟨k,hk⟩).val else k
  have atFin (i : Fin n) : f i.val = (p i).val := by simp [f, i.isLt]
  have bound {k : ℕ} (hk : k<n) : f k < n := by simp [f, hk]
  have inj {i j : ℕ} (hi : i<n) (hj : j<n) : f i = f j → i=j := by
    intro e
    have eq : p ⟨i,hi⟩ = p ⟨j,hj⟩ := Fin.ext (by simpa [f, hi, hj] using e)
    exact congrArg Fin.val (p.injective eq)
  have ed {i j : ℕ} (hi : i<n) (hj : j<n) (h : dnEdge n i j) : dnEdge n (f i) (f j) := by
    simpa [f, hi, hj] using diagram_edges p hp (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) h
  let a := n-4
  let b := n-3
  let l := n-2
  let r := n-1
  let c := n-5
  have nums : a+4=n ∧ b+3=n ∧ l+2=n ∧ r+1=n ∧ c+5=n := by dsimp [a,b,l,r,c]; omega
  have ebA : dnEdge n (f b) (f a) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have ebL : dnEdge n (f b) (f l) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have ebR : dnEdge n (f b) (f r) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have eaC : dnEdge n (f a) (f c) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have distinct (i j : ℕ) (hi : i<n) (hj : j<n) (hij : i≠j) : f i ≠ f j := fun h => hij (inj hi hj h)
  have hal := distinct a l (by omega) (by omega) (by omega)
  have har := distinct a r (by omega) (by omega) (by omega)
  have hlr := distinct l r (by omega) (by omega) (by omega)
  have hbc := distinct b c (by omega) (by omega) (by omega)
  have hb := three_neighbors (bound (show b<n by omega)) (bound (by omega))
    (bound (by omega)) (bound (by omega)) hal har hlr ebA ebL ebR
  have branch : f b=b := by omega
  have stem : f a=a := by unfold dnEdge at ebA eaC; omega
  have leaf : (f l=l ∧ f r=r) ∨ (f l=r ∧ f r=l) := by unfold dnEdge at ebL ebR; omega
  have chain : ∀ d k : ℕ, k+d=b → f k=k := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k hk
      by_cases atB : d=0
      · have : k=b := by omega
        simpa [this] using branch
      by_cases atA : d=1
      · have : k=a := by omega
        simpa [this] using stem
      have near : f (k+1) = k+1 := ih (d-1) (by omega) (k+1) (by omega)
      have next : f (k+2) = k+2 := ih (d-2) (by omega) (k+2) (by omega)
      have diff := distinct k (k+2) (by omega) (by omega) (by omega)
      have adj : dnEdge n (f k) (f (k+1)) := ed (by omega) (by omega) (by unfold dnEdge; omega)
      unfold dnEdge at adj
      omega
  rcases leaf with same | swap
  · exfalso
    apply hne
    intro i
    apply Fin.ext
    rw [← atFin]
    have hi := i.isLt
    by_cases hk : i.val ≤ b
    · exact chain (b-i.val) _ (by omega)
    · have cases : i.val=l ∨ i.val=r := by omega
      rcases cases with h | h <;> simp [h, same]
  · intro i
    rw [← atFin]
    have hi := i.isLt
    unfold forkFlip
    split_ifs with h h
    · have eq : i.val=l := by omega
      rw [eq, swap.1]
    · have eq : i.val=r := by omega
      rw [eq, swap.2]
    · exact chain (b-i.val) _ (by omega)

def trialPerm (k : Fin 3) : Equiv.Perm (Fin 4) :=
  if k=0 then Equiv.refl _ else if k=1 then Equiv.swap 0 2 else Equiv.swap 0 3

lemma trial (p : Equiv.Perm (Fin 4)) (hp : Diagram (dEntry 4) p)
    (hinv : ∀ i, p (p i) = i) (hne : ¬ ∀ i, p i = i) :
    ∃ k, Diagram (dEntry 4) (trialPerm k) ∧
      ∀ i : Fin 4, ((trialPerm k) (p i)).val = forkFlip 4 ((trialPerm k i).val) := by
  let v (a b c d : Fin 4) : Fin 4 → Fin 4 := ![a,b,c,d]
  have cert : ∀ a b c d : Fin 4, (∀ i j, dEntry 4 (v a b c d i) (v a b c d j) = dEntry 4 i j) →
      (∀ i, v a b c d (v a b c d i) = i) → (¬ ∀ i, v a b c d i = i) →
      ∃ k : Fin 3, (∀ i j, dEntry 4 (trialPerm k i) (trialPerm k j) = dEntry 4 i j) ∧
        ∀ i : Fin 4, (trialPerm k (v a b c d i)).val = forkFlip 4 (trialPerm k i).val := by
    decide
  have he (i : Fin 4) : v (p 0) (p 1) (p 2) (p 3) i = p i := by fin_cases i <;> rfl
  simpa only [he] using cert (p 0) (p 1) (p 2) (p 3) (by simpa only [he] using hp)
    (by simpa only [he] using hinv) (by simpa only [he] using hne)

lemma concludeD (Q : CoxFactor) (δ : Equiv.Perm Q.B) {n : ℕ} (hn : 2 ≤ n) (e : Q.B ≃ Fin n)
    (mat : ∀ i j, Q.M i j = dEntry n (e i) (e j))
    (flip : ∀ i, (e (δ i)).val = forkFlip n (e i).val) : IsDn n Q e ∧ IsSwap n Q e δ := by
  constructor
  · intro i j h
    rw [mat]
    change (dnEdge n (e i).val (e j).val → (if e i = e j then 1 else if dnEdge n (e i).val (e j).val then 3 else 2) = 3) ∧ _
    have ne := e.injective.ne h
    constructor <;> intro hh
    · simp only [ne, if_false, if_pos hh]
    · change (if e i = e j then 1 else if dnEdge n (e i).val (e j).val then 3 else 2) = 2
      simp [ne, hh]
  · refine ⟨?_, ?_, ?_⟩ <;> intro i hi
    · rw [flip]; unfold forkFlip; split_ifs <;> omega
    · rw [flip]; unfold forkFlip; split_ifs <;> omega
    · apply e.injective
      apply Fin.ext
      rw [flip]; unfold forkFlip; split_ifs <;> omega

lemma E6_unique (p o : Equiv.Perm (Fin 6)) (hp : Diagram CoxeterMatrix.E₆ p)
    (ho : Diagram CoxeterMatrix.E₆ o) (nonid : ¬ ∀ i, p i = i)
    (other : ¬ ∀ i, o i = i) : ∀ i, p i = o i := by
  have pend := (E6_end p hp).resolve_left (fun h => nonid (E6_fixed p hp h))
  have oend := (E6_end o ho).resolve_left (fun h => other (E6_fixed o ho h))
  let u := p.trans o.symm
  have hcomp : Diagram CoxeterMatrix.E₆ u := by
    intro i j
    change CoxeterMatrix.E₆ (o.symm (p i)) (o.symm (p j)) = _
    exact (ho (o.symm (p i)) (o.symm (p j))).symm.trans (by simpa using hp i j)
  have h0 : u 0 = 0 := by change o.symm (p 0) = 0; rw [pend, ← oend, o.symm_apply_apply]
  intro i
  have hh := E6_fixed u hcomp h0 i
  change o.symm (p i) = i at hh
  simpa using congrArg o hh

lemma classified : UNIT_ESTY := by
  intro cls Q δ hd hδ hne hopp
  obtain ⟨T,e,hvalid,hm⟩ := cls Q.B Q.G Q.M Q.cs Q.irr
  let p := transport e δ
  let o := transport e (F52.Shared.oppPerm Q)
  have hp : Diagram T.entry p := transported_diagram Q e hm δ hd.1
  have ho : Diagram T.entry o := transported_diagram Q e hm _ (F52.Shared.oppPerm_matrix Q)
  have inv : ∀ i, p (p i) = i := by
    intro i
    have eq : δ (δ (e.symm i)) = e.symm i := congrArg (fun d : Equiv.Perm Q.B => d (e.symm i)) hδ
    simp [p, transport, eq]
  have nonid : ¬ ∀ i, p i = i := by
    intro h
    apply hne
    ext j
    apply e.injective
    simpa only [p, transport_at, Equiv.Perm.one_apply] using h (e j)
  have diff : ¬ ∀ i, p i = o i := by
    intro heq
    apply hopp
    intro j
    apply e.injective
    simpa only [p, o, transport_at, F52.Shared.oppPerm_apply] using heq (e j)
  have hc := cannot_cross Q e hm δ hd
  have hm' := entry_at Q e hm
  cases T with
  | I2 k => exact (nonid (I2_fixed k hvalid p hc)).elim
  | B n => exact (nonid (B_fixed hvalid p hp hc)).elim
  | E7 => exact (nonid (E7_fixed p hp)).elim
  | E8 => exact (nonid (E8_fixed p hp)).elim
  | H3 => exact (nonid (H3_fixed p hp)).elim
  | H4 => exact (nonid (H4_fixed p hp)).elim
  | F4 => exact (nonid (F4_fixed p hp hc)).elim
  | A n =>
    exfalso
    have hn : 2 ≤ n := by
      by_contra! hn
      apply nonid
      intro i
      apply Fin.ext
      have h1 : i.val < n := i.isLt
      have h2 : (p i).val < n := (p i).isLt
      omega
    have rev := (A_shape hvalid p hp).resolve_left nonid
    have opprev := (A_shape hvalid o ho).resolve_left (A_opp Q hn e hm)
    apply diff
    intro i
    exact Fin.ext (by have := rev i; have := opprev i; omega)
  | E6 =>
    exfalso
    exact diff (E6_unique p o hp ho nonid (E6_opp Q e hm))
  | D n =>
    change 4 ≤ n at hvalid
    by_cases hfour : n=4
    · subst n
      obtain ⟨k,mat,flip⟩ := trial p hp inv nonid
      let e' := e.trans (trialPerm k)
      refine ⟨4,e',by decide,by decide,concludeD Q δ (by decide) e' ?_ ?_⟩
      · intro i j
        exact (hm' i j).trans (mat (e i) (e j)).symm
      · intro i
        change (trialPerm k (e (δ i))).val = forkFlip 4 (trialPerm k (e i)).val
        exact (congrArg (fun j : Fin 4 => (trialPerm k j).val) (transport_at e δ i)).symm.trans (flip (e i))
    · have hn : 5 ≤ n := by omega
      have flip := D_shape hn p hp nonid
      have evenrank : n%2 = 0 := by
        by_contra hodd
        have second := D_shape hn o ho (D_opp Q hvalid hodd e hm)
        exact diff (fun i => Fin.ext ((flip i).trans (second i).symm))
      refine ⟨n,e,hvalid,evenrank,concludeD (n:=n) Q δ (by omega) e hm' ?_⟩
      intro i
      exact (congrArg Fin.val (transport_at e δ i)).symm.trans (flip (e i))

end HXESTYAux

theorem SMESTY.unitProof_ESTY : SMESTY.UNIT_ESTY := by
  exact HXESTYAux.classified

namespace SMCOVCM

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The covered end-swap members of even `D_n` are Cohen-Macaulay over `ℤ`, relative to the cited FZD: `Q` of type `D_n`, `n ≥ 4` even, with
any bicolouring, `δ` the exchange of the two fork ends, `F` the reflection whose fixed negative simple roots do not include those of the fork
ends, and every `u ∈ W(Q)`. -/
def UNIT_COVCM : Prop :=
  DNM4A.FZD → ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), SMEXTD.IsDn n Q e →
    SMEXTD.IsSwap n Q e δ → ∀ F : F16.Refl, (∀ i : Q.B, (e i : ℕ) + 1 = n → ¬ HXRF.InJ Q F i) → ∀ u : Q.G,
      IsCM (piece Q (some F) u δ)

end SMCOVCM

namespace HXCOVCMAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem entries_of_isDn {n : ℕ} {Q : CoxFactor} {e : Q.B ≃ Fin n} (h : SMEXTD.IsDn n Q e) (i j : Fin n) :
    Q.M.M (e.symm i) (e.symm j) = UCore.dEntry n i j := by
  unfold UCore.dEntry
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact Q.M.diagonal (e.symm i)
  · have hne : e.symm i ≠ e.symm j := fun h' => hij (e.symm.injective h')
    have h' := h (e.symm i) (e.symm j) hne
    rw [e.apply_symm_apply, e.apply_symm_apply] at h'
    rw [if_neg hij]
    split_ifs with hE
    · exact h'.1 hE
    · exact h'.2 hE

theorem typeD_of_isDn {n : ℕ} {Q : CoxFactor} {e : Q.B ≃ Fin n} (h : SMEXTD.IsDn n Q e) : FFBRIDGE.IsTypeD n Q :=
  ⟨e, fun i j => entries_of_isDn h i j⟩

theorem cm_untwisted (hFZD : DNM4A.FZD) {n : ℕ} (hn : 4 ≤ n) (Q : CoxFactor) (hD : FFBRIDGE.IsTypeD n Q) (F : F16.Refl) (u : Q.G) :
    IsCM (piece Q (some F) u 1) := by
  obtain ⟨e, he⟩ := hD
  have hcm := FFBRIDGE.dfam hFZD n hn Q.G (CoxeterMatrix.reindex e Q.M) (Q.cs.reindex e) he
    (FFBRIDGE.irr_reindex e Q.M Q.irr) (UCore.reindexCol Q.chi e) F u
  have hiso := unitProof_RELABEL Q.B (Fin n) Q.G Q.M Q.cs e Q.irr Q.chi F u
  rw [FFBRIDGE.piece_eq_Kfw]
  exact (F16.Glue.simpIso_isCM _ _ hiso).2 hcm

theorem cm_link {V : Type*} [LinearOrder V] {X : Finset (Finset V)} (h : IsCM X) {s : Finset V} (hs : s ∈ X) : IsCM (link X s) := by
  classical
  have hm : ∀ t : Finset V, t ∈ link X s ↔ t ∈ X ∧ Disjoint t s ∧ t ∪ s ∈ X := fun t => by simp [link]
  have hcx : IsComplex (link X s) := by
    refine ⟨(hm ∅).2 ⟨h.1.1, by simp, by simpa using hs⟩, fun t ht v hv => ?_⟩
    have h' := (hm t).1 ht
    exact (hm v).2 ⟨h.1.2 t h'.1 v hv, h'.2.1.mono_left hv, h.1.2 _ h'.2.2 _ (Finset.union_subset_union_left hv)⟩
  refine ⟨hcx, fun t ht i hi => ?_⟩
  have h' := (hm t).1 ht
  have hl : link (link X s) t = link X (t ∪ s) := by
    ext v
    simp only [link, Finset.mem_filter, Finset.disjoint_union_right]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
      exact ⟨h1, ⟨h4, h2⟩, by rwa [← Finset.union_assoc]⟩
    · rintro ⟨h1, ⟨h4, h2⟩, h3⟩
      have h7 : v ∪ t ∪ s ∈ X := by rwa [Finset.union_assoc]
      refine ⟨⟨h1, h2, h.1.2 _ h3 _ ?_⟩, h4, h.1.2 _ h7 _ Finset.subset_union_left, ?_, h7⟩
      · exact Finset.union_subset_union_right Finset.subset_union_right
      · exact Finset.disjoint_union_left.2 ⟨h2, h'.2.1⟩
  rw [hl] at hi ⊢
  exact h.2 _ h'.2.2 i hi

theorem main (hE : SMEXTD.UNIT_EXTD) : SMCOVCM.UNIT_COVCM := by
  intro hFZD n hn h2 Q e δ hQ hδ F hJ u
  obtain ⟨P, e', o, inc, δ', hP, hdel, hcol, hinv, ho, hres, hne, hopp, hc⟩ := hE n hn h2 Q e δ hQ hδ
  have hfix : SMEXTL.FixesNeg P F o := by
    obtain ⟨i, hi⟩ : ∃ i : Q.B, (e i : ℕ) + 1 = n := ⟨e.symm ⟨n - 1, by omega⟩, by simp; omega⟩
    have h3 := hJ i hi
    have h4 := hc i hi
    unfold SMEXTL.FixesNeg
    unfold HXRF.InJ at h3
    rw [h4]
    cases F <;> simpa using h3
  obtain ⟨w, x, -, hx, hiso⟩ := SMEXTL.unitProof_EXTL P Q o inc F δ' δ hdel hfix hcol hinv ho hres u
  obtain ⟨F', u', hh⟩ := HXRF.unitProof_HalfRot_Iso P F w δ' hcol hinv ⟨hne, hopp⟩
  have h1 := cm_untwisted hFZD (by omega : 4 ≤ n + 1) P (typeD_of_isDn hP) F' u'
  have h3 := (F16.Glue.simpIso_isCM _ _ hh).1 h1
  exact (F16.Glue.simpIso_isCM _ _ hiso).1 (cm_link h3 hx)
end HXCOVCMAux

namespace SMENDCM

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Every end-swap member is Cohen-Macaulay over `ℤ`. -/
def EndSwapCM : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → HXRF.IsEndSwap Q δ →
    IsCM (piece Q (some F) u δ)

/-- (G) at every end-swap member of a crystallographic factor. -/
def EndSwapG : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → HXRF.IsEndSwap Q δ →
    HXRF.GoodG (piece Q (some F) u δ)

/-- Relative to the cited FZD and the cited classification: CM over `ℤ` at every end swap, the purity binder `Pure_TwCr` of the route D
stitch, and (G) at every end swap of a crystallographic factor. -/
def UNIT_ENDCM : Prop :=
  DNM4A.FZD → UCore.CLASS → EndSwapCM ∧ HXL3S.Pure_TwCr ∧ EndSwapG

def UncCM : Prop :=
  ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), SMEXTD.IsDn n Q e → SMEXTD.IsSwap n Q e δ →
    ∀ F : F16.Refl, (∀ i : Q.B, (e i : ℕ) + 1 = n → HXRF.InJ Q F i) → ∀ u : Q.G, IsCM (piece Q (some F) u δ)

def EndType : Prop :=
  UCore.CLASS → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    (¬ ∀ i : Q.B, δ i = F16.opp Q.cs Set.univ i) →
      ∃ (n : ℕ) (e : Q.B ≃ Fin n), 4 ≤ n ∧ n % 2 = 0 ∧ SMEXTD.IsDn n Q e ∧ SMEXTD.IsSwap n Q e δ

theorem main (hE : SMEXTD.UNIT_EXTD) (hU : UncCM) (hT : EndType) : UNIT_ENDCM := by
  intro hFZD hC
  have hcm : EndSwapCM := by
    intro Q F u δ hcol hinv hes
    obtain ⟨n, e, hn, h2, hD, hS⟩ := hT hC Q δ hcol hinv hes.1 hes.2
    have hlast : ∀ i j : Q.B, (e i : ℕ) + 1 = n → (e j : ℕ) + 1 = n → i = j := fun i j hi hj =>
      e.injective (Fin.ext (by omega))
    by_cases hJ : ∀ i : Q.B, (e i : ℕ) + 1 = n → HXRF.InJ Q F i
    · exact hU n hn h2 Q e δ hD hS F hJ u
    · refine HXCOVCMAux.main hE hFZD n hn h2 Q e δ hD hS F (fun i hi hi' => hJ fun j hj => ?_) u
      rwa [hlast j i hj hi]
  refine ⟨hcm, ?_, ?_⟩
  · intro Q _ F u δ L hcol hinv hes _ _
    exact F31.PureGlue.isPure_of_isCM _ (hcm Q F u δ hcol hinv hes)
  · intro Q _ F u δ hcol hinv hes
    exact FFBRIDGE.goodG_of_isCM _ (F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)).1 (hcm Q F u δ hcol hinv hes)

end SMENDCM

namespace HXENDCMAux

open F1 F16 F18 L57C1 L57K

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem cmE : SMUNCG.CMEin := by
  intro M hM p hp d hd t cyc L pos hc hE inst
  letI : LinearOrder (L57J.Lab t (2 * M)) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (AI.AV t (2 * M / 2)) := IsWellOrder.linearOrder WellOrderingRel
  exact (LSL57FULL.unitProof_L57FULL M hM p hp d hd t cyc L pos hc hE).1

theorem unc (hB : SMBRID.UNIT_BRID) (hG : SMG2J.UNIT_G2J) (hU : SMUNCG.UNIT_UNCG) : SMENDCM.UncCM :=
  fun n hn h2 Q e δ hD hS F hJ u => hU hB cmE L57ID.unitProof_C2 hG unitProof_CS n hn h2 Q e δ hD hS F hJ u

end HXENDCMAux

theorem SMENDCM.unitProof_ENDCM : SMENDCM.UNIT_ENDCM := by
  exact SMENDCM.main SMEXTD.unitProof_EXTD (HXENDCMAux.unc SMBRID.unitProof_BRID SMG2J.unitProof_G2J SMUNCG.unitProof_UNCG) SMESTY.unitProof_ESTY

