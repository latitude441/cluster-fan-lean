/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Rot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP52

open F16

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Proposition 5.2 (a) and (c) of the capstone paper. -/
def UNIT_CAP52 : Prop :=
  ∀ Q : F18.CoxFactor,
    ((∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[Q.chi.order + 2] v = v) ∧
      ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 → ∃ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] v ≠ v) ∧
    (∀ k : ℕ, 0 < k → k < Q.chi.order + 2 →
      (∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] v ≠ v) ∧
      ∀ S ∈ cpf Q.cs Q.chi, S.Nonempty → S.image ((Rx Q.chi)^[k]) ≠ S)

end CAP52

namespace HXCAP52Aux

open F16 F18 F56

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Each wrap of the level modulo `h + 2` reverses the point. -/
theorem iterate_rx_point_sign (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i ≤ Q.chi.order + 1)
    (ha : v.root ∈ lev Q.chi i) (k : ℕ) :
    ((Rx Q.chi)^[k] v).pt = ((-1 : ℝ) ^ ((i + 2 * k) / (Q.chi.order + 2))) • v.pt := by
  have hL := Base.levelsL1_47 Q
  induction k with
  | zero =>
    have hq : (i + 2 * 0) / (Q.chi.order + 2) = 0 := Nat.div_eq_of_lt (by omega)
    rw [Function.iterate_zero_apply, hq, pow_zero, one_smul]
  | succ k ih =>
    have htop := F47.HalfApi.top_iff Q.cs Q.chi hL hi ha k
    rw [← F47.OptApi.iterate_rx_root Q.chi v k] at htop
    have hstep := F47.OptApi.rx_lift Q.cs Q.chi hL _ (Base.iterate_rx_mem_verts Q k hv)
    have hsum : i + 2 * (k + 1) = i + 2 * k + 2 := by omega
    rw [Function.iterate_succ_apply', hsum]
    by_cases ht : Q.chi.order ≤ (i + 2 * k) % (Q.chi.order + 2)
    · have hflip : (Rx Q.chi ((Rx Q.chi)^[k] v)).pt = -((Rx Q.chi)^[k] v).pt :=
        congrArg CPFVtx.pt (hstep.1 (htop.2 ht))
      have hq := F47.HalfApi.div_step_top (x := i + 2 * k) (n := Q.chi.order + 2)
        (by omega) (by omega)
      rw [hflip, ih, hq, pow_succ, mul_neg_one, neg_smul]
    · have hkeep := congrArg CPFVtx.pt (hstep.2 fun h => ht (htop.1 h))
      change (Rx Q.chi ((Rx Q.chi)^[k] v)).pt = ((Rx Q.chi)^[k] v).pt at hkeep
      have hq := F47.HalfApi.div_step_low (x := i + 2 * k) (n := Q.chi.order + 2)
        (by omega) (by omega)
      rw [hkeep, hq, ih]

theorem full_rotation (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[Q.chi.order + 2] v = v := by
  have hL := Base.levelsL1_47 Q
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  obtain ⟨i, ⟨hi, hai⟩, _⟩ := hL.2.1 v.root ha
  have hr := (F47.rot_order_gamma Q.cs Q.chi hL).1 v.root ha
  rw [← F47.OptApi.iterate_rx_root Q.chi v] at hr
  have hp := iterate_rx_point_sign Q hv hi hai (Q.chi.order + 2)
  have hq : (i + 2 * (Q.chi.order + 2)) / (Q.chi.order + 2) = 2 := by
    rw [Nat.mul_comm 2 (Q.chi.order + 2),
      Nat.add_mul_div_left _ _ (by omega : 0 < Q.chi.order + 2),
      Nat.div_eq_of_lt (by omega : i < Q.chi.order + 2), zero_add]
  rw [hq, neg_one_sq, one_smul] at hp
  have hroot := congrArg (fun a => CPFVtx.mk a (((Rx Q.chi)^[Q.chi.order + 2] v).pt)) hr
  have hpoint := congrArg (CPFVtx.mk v.root) hp
  exact hroot.trans hpoint

theorem short_rotation_ne (Q : CoxFactor) {k : ℕ} (hk : 0 < k) (hlt : k < Q.chi.order + 2)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[k] v ≠ v := by
  intro hfixed
  have hL := Base.levelsL1_47 Q
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  have hr := congrArg CPFVtx.root hfixed
  rw [F47.OptApi.iterate_rx_root] at hr
  obtain ⟨q, hq⟩ := (F47.rot_order_gamma Q.cs Q.chi hL).2 k v.root ha hr
  have hqpos : 0 < q := by
    by_contra! hn
    have hzero : q = 0 := by omega
    simp [hzero] at hq
    omega
  have hqsmall : q < 2 := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (Q.chi.order + 2) hn
    omega
  have hqone : q = 1 := by omega
  obtain ⟨i, ⟨hi, hai⟩, _⟩ := hL.2.1 v.root ha
  have hdiv : (i + 2 * k) / (Q.chi.order + 2) = 1 := by
    rw [hq, Nat.add_mul_div_left _ _ (by omega : 0 < Q.chi.order + 2),
      Nat.div_eq_of_lt (by omega : i < Q.chi.order + 2), zero_add, hqone]
  have hp := iterate_rx_point_sign Q hv hi hai k
  rw [hdiv, pow_one, neg_one_smul, hfixed] at hp
  apply Rot.pt_ne_zero Q hv
  ext j
  have he := congrArg (fun x : Q.B →₀ ℝ => x j) hp
  simp only [Finsupp.coe_neg, Pi.neg_apply] at he
  simp only [Finsupp.zero_apply]
  linarith

/-- A root and its opposite cannot occur together in a cluster face. -/
theorem cluster_excludes_opposites (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)}
    (hC : C ∈ gammaC Q.chi) {a : Q.B →₀ ℝ} (ha : a ∈ C) : -a ∉ C := by
  intro hneg
  obtain ⟨hsub, hcompat⟩ := (F44.Bridge.mem_gammaC_iff Q.chi C).1 hC
  have simple_case (j : Q.B) (hn : -simpleRoot j ∈ C) (hp : simpleRoot j ∈ C) : False := by
    rcases (F16.mem_aPos Q.cs _).1 (hsub hp) with hpos | ⟨j', hj'⟩
    · have hc := hcompat _ hn _ hp (F44.Vert.simpleRoot_ne_neg j j).symm
      have hz := (F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi j hpos).1 hc
      rw [F16.Glue.simpleRoot_apply_self] at hz
      exact one_ne_zero hz
    · exact F44.Vert.simpleRoot_ne_neg j j' hj'
  rcases (F16.mem_aPos Q.cs a).1 (hsub ha) with hpos | ⟨j, hj⟩
  · rcases (F16.mem_aPos Q.cs (-a)).1 (hsub hneg) with hnpos | ⟨j, hj⟩
    · have hp : a ∈ roots Q.cs ∧ IsNonneg a := hpos
      have hn : -a ∈ roots Q.cs ∧ IsNonneg (-a) := hnpos
      apply F16.Glue.root_ne_zero Q.cs hp.1
      ext j
      have hpj := hp.2 j
      have hnj := hn.2 j
      simp only [Finsupp.coe_neg, Pi.neg_apply] at hnj
      simp only [Finsupp.zero_apply]
      linarith
    · have hj' : a = simpleRoot j := by
        simpa only [neg_neg] using congrArg (fun x : Q.B →₀ ℝ => -x) hj
      rw [hj'] at ha hneg
      exact simple_case j hneg ha
  · rw [hj, neg_neg] at hneg
    rw [hj] at ha
    exact simple_case j ha hneg

theorem face_eq_of_point_eq_or_neg (Q : CoxFactor) {S : Finset (CPFVtx Q.B)}
    (hS : S ∈ cpf Q.cs Q.chi) {v w : CPFVtx Q.B} (hv : v ∈ S) (hw : w ∈ S)
    (hp : w.pt = v.pt ∨ w.pt = -v.pt) : w = v := by
  obtain ⟨C, hC, u, hmem⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi S).1 hS
  obtain ⟨a, ha, rfl⟩ := (hmem v).1 hv
  obtain ⟨b, hb, rfl⟩ := (hmem w).1 hw
  let ρ := F16.CoxeterSystem.geometricRepresentation Q.cs u
  have hρ : Function.Injective ρ := F16.Glue.geometricRepresentation_apply_injective Q.cs u
  have hx : Function.Injective (xv Q.chi) := by
    intro a b hab
    have he := (F44.Bridge.xv_eq_iff Q.cs Q.chi a (xv Q.chi b)).1 hab
    rw [F44.Bridge.xv_sub Q.cs Q.chi b] at he
    exact he.symm
  change ρ (xv Q.chi b) = ρ (xv Q.chi a) ∨ ρ (xv Q.chi b) = -ρ (xv Q.chi a) at hp
  rcases hp with he | he
  · have hab := hx (hρ he)
    subst b
    rfl
  · rw [← map_neg, ← F44.Orth.xv_neg Q.cs Q.chi a] at he
    have hbneg : b = -a := hx (hρ he)
    rw [hbneg] at hb
    exact (cluster_excludes_opposites Q hC ha hb).elim

theorem short_rotation_face_ne (Q : CoxFactor) {k : ℕ} (hk : 0 < k)
    (hlt : k < Q.chi.order + 2) {S : Finset (CPFVtx Q.B)}
    (hS : S ∈ cpf Q.cs Q.chi) (hne : S.Nonempty) : S.image ((Rx Q.chi)^[k]) ≠ S := by
  intro himage
  obtain ⟨v, hv⟩ := hne
  have hv' := Base.cpf_face_verts Q S hS hv
  have hw : (Rx Q.chi)^[k] v ∈ S := by
    rw [← himage]
    exact Finset.mem_image_of_mem _ hv
  exact short_rotation_ne Q hk hlt hv'
    (face_eq_of_point_eq_or_neg Q hS hv hw (Rot.iterate_rx_pt Q k hv'))

theorem vertices_nonempty (Q : CoxFactor) : (verts (cpf Q.cs Q.chi)).Nonempty := by
  obtain ⟨i⟩ := Q.irr.1
  exact ⟨_, F44.Vert.mk_mem_verts Q.cs Q.chi (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) 1⟩

end HXCAP52Aux

theorem CAP52.unitProof_CAP52 : CAP52.UNIT_CAP52 := by
  intro Q
  refine ⟨⟨fun v hv => HXCAP52Aux.full_rotation Q hv, ?_⟩, ?_⟩
  · intro k hk hlt
    obtain ⟨v, hv⟩ := HXCAP52Aux.vertices_nonempty Q
    exact ⟨v, hv, HXCAP52Aux.short_rotation_ne Q hk hlt hv⟩
  · intro k hk hlt
    exact ⟨fun v hv => HXCAP52Aux.short_rotation_ne Q hk hlt hv,
      fun S hS hne => HXCAP52Aux.short_rotation_face_ne Q hk hlt hS hne⟩
