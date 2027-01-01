/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace PosAlign

section NonnegCore

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- split `x = xp - xm` into its positive and
negative parts (disjoint supports); -/
theorem nonneg_core [Finite W] (cs : CoxeterSystem M W) (K : Set B) (x : B →₀ ℝ)
    (hx : ∀ k, x k ≠ 0 → k ∈ K)
    (hlab : ∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x) : ∀ k, 0 ≤ x k := by
  intro k0
  obtain ⟨xm, hxm_apply⟩ : ∃ xm : B →₀ ℝ, ∀ k, xm k = max (-x k) 0 :=
    ⟨Finsupp.mapRange (fun r : ℝ => max (-r) 0) (by simp) x, fun k => Finsupp.mapRange_apply⟩
  obtain ⟨xp, hxp_apply⟩ : ∃ xp : B →₀ ℝ, ∀ k, xp k = max (x k) 0 :=
    ⟨Finsupp.mapRange (fun r : ℝ => max r 0) (by simp) x, fun k => Finsupp.mapRange_apply⟩
  have hxe : x = xp - xm := by
    ext k
    rw [Finsupp.sub_apply, hxp_apply, hxm_apply, max_zero_sub_eq_self]
  have hxm_nonneg : ∀ k, 0 ≤ xm k := fun k => by
    rw [hxm_apply]
    exact le_max_right _ _
  have hxp_nonneg : ∀ k, 0 ≤ xp k := fun k => by
    rw [hxp_apply]
    exact le_max_right _ _
  have hneg_of : ∀ k, xm k ≠ 0 → x k < 0 := by
    intro k hk
    by_contra h
    push Not at h
    apply hk
    rw [hxm_apply]
    exact max_eq_right (by linarith)
  have hdisj : ∀ k, xm k ≠ 0 → xp k = 0 := by
    intro k hk
    rw [hxp_apply]
    exact max_eq_right (hneg_of k hk).le
  have hxm_K : ∀ k, xm k ≠ 0 → k ∈ K := fun k hk => hx k (ne_of_lt (hneg_of k hk))
  -- `B(xm, x) ≥ 0`: every term `xm_k B(α_k, x)` is `≥ 0`.
  have h1 : 0 ≤ CoxeterMatrix.geometricForm M xm x := by
    rw [Glue.form_eq_sum]
    refine Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg (hxm_nonneg k) (hlab k (hxm_K k (Finsupp.mem_support_iff.mp hk)))
  -- `B(xm, xp) ≤ 0`: the supports are disjoint and the off-diagonal Gram entries are `≤ 0`.
  have h2 : CoxeterMatrix.geometricForm M xm xp ≤ 0 := by
    rw [Glue.form_eq_sum]
    refine Finset.sum_nonpos fun j hj => ?_
    have hj' : xm j ≠ 0 := Finsupp.mem_support_iff.mp hj
    refine mul_nonpos_of_nonneg_of_nonpos (hxm_nonneg j) ?_
    rw [Glue.form_simpleRoot_eq_sum]
    refine Finset.sum_nonpos fun k hk => ?_
    have hk' : xp k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hjk : j ≠ k := by
      rintro rfl
      exact hk' (hdisj j hj')
    exact mul_nonpos_of_nonneg_of_nonpos (hxp_nonneg k) (Glue.geometricForm_simpleRoot_nonpos hjk)
  have h3 : CoxeterMatrix.geometricForm M xm x =
      CoxeterMatrix.geometricForm M xm xp - CoxeterMatrix.geometricForm M xm xm := by
    conv_lhs => rw [hxe]
    rw [map_sub]
  have hxm0 : xm = 0 := by
    by_contra hne
    have := Glue.geometricForm_pos cs xm hne
    linarith
  have hk0 : xm k0 = 0 := by
    rw [hxm0]
    rfl
  rw [hxm_apply] at hk0
  have hle : -x k0 ≤ 0 := by
    have := le_max_left (-x k0) 0
    linarith
  linarith

end NonnegCore

section PosAlignPos

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem posAlign_pos [Finite W] (cs : CoxeterSystem M W) (K : Set B)
    (hK : ((coxeterGraph M).induce K).Connected) (x y : B →₀ ℝ) (hyK : ∀ k, y k ≠ 0 → k ∈ K)
    (hyx : ∀ k ∈ K, y k = x k)
    (hlab : ∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y) :
    (∀ k ∈ K, x k = 0) ∨ (∀ k ∈ K, x k ≠ 0) := by
  have hy0 : ∀ k, 0 ≤ y k := nonneg_core cs K y hyK hlab
  by_cases h : ∃ k0 ∈ K, x k0 = 0
  · left
    obtain ⟨k0, hk0, hx0⟩ := h
    intro k hk
    rw [← hyx k hk]
    have hreach : ((coxeterGraph M).induce K).Reachable ⟨k0, hk0⟩ ⟨k, hk⟩ := hK.preconnected _ _
    have hy0' : y k0 = 0 := by rw [hyx k0 hk0, hx0]
    exact Glue.zero_of_reachable_induce hy0 (fun j hj _ => hlab j hj) hreach hy0'
  · right
    push Not at h
    exact h

end PosAlignPos

section PosAlignCore

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem posAlign_core [Finite W] (cs : CoxeterSystem M W) (K : Set B)
    (hK : ((coxeterGraph M).induce K).Connected) (x y : B →₀ ℝ) (hyK : ∀ k, y k ≠ 0 → k ∈ K)
    (hyx : ∀ k ∈ K, y k = x k)
    (hsign : (∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y) ∨
      (∀ j ∈ K, CoxeterMatrix.geometricForm M (simpleRoot j) y ≤ 0)) :
    (∀ k ∈ K, x k = 0) ∨ (∀ k ∈ K, x k ≠ 0) := by
  rcases hsign with hpos | hneg
  · exact posAlign_pos cs K hK x y hyK hyx hpos
  · have h1 : ∀ k, (-y) k ≠ 0 → k ∈ K := by
      intro k hk
      rw [Finsupp.neg_apply, neg_ne_zero] at hk
      exact hyK k hk
    have h2 : ∀ k ∈ K, (-y) k = (-x) k := by
      intro k hk
      rw [Finsupp.neg_apply, Finsupp.neg_apply, hyx k hk]
    have h3 : ∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (-y) := by
      intro j hj
      rw [map_neg]
      linarith [hneg j hj]
    rcases posAlign_pos cs K hK (-x) (-y) h1 h2 h3 with h | h
    · left
      intro k hk
      have hk' := h k hk
      rwa [Finsupp.neg_apply, neg_eq_zero] at hk'
    · right
      intro k hk
      have hk' := h k hk
      rwa [Finsupp.neg_apply, neg_ne_zero] at hk'

end PosAlignCore

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, a vector `x` supported in `K` whose labels `B(α_j, x)`, `j ∈ K`, are all `≥ 0` has
every coefficient `≥ 0`. (`K` arbitrary). -/
theorem nonneg [Finite W] (cs : CoxeterSystem M W) (K : Set B) (x : B →₀ ℝ) (hx : ∀ k, x k ≠ 0 → k ∈ K)
    (hlab : ∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x) : ∀ k, 0 ≤ x k := by
  exact nonneg_core cs K x hx hlab

open Classical in
/-- the local pairing `g_j(x, K) =
B(α_j, x^K)`, `x^K = ∑_{k ∈ K} x_k α_k`, which is `x.filter (· ∈ K)` in the basis of simple roots. For finite `W`,
every `K ⊆ B` inducing a connected subgraph of the Coxeter graph and every `x`: if the local pairings
`B(α_j, x^K)`, `j ∈ K`, are all `≥ 0` or all `≤ 0`, then `x` vanishes at every node of `K` or at none of them. -/
theorem posAlign [Finite W] (cs : CoxeterSystem M W) (K : Set B) (hK : ((coxeterGraph M).induce K).Connected)
    (x : B →₀ ℝ)
    (hsign : (∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (x.filter (· ∈ K))) ∨
      (∀ j ∈ K, CoxeterMatrix.geometricForm M (simpleRoot j) (x.filter (· ∈ K)) ≤ 0)) :
    (∀ k ∈ K, x k = 0) ∨ (∀ k ∈ K, x k ≠ 0) := by
  classical
  refine posAlign_core cs K hK x _ ?_ ?_ hsign
  · intro k hk
    by_contra hkK
    exact hk (Finsupp.filter_apply_neg _ _ hkK)
  · intro k hk
    exact Finsupp.filter_apply_pos _ _ hk

/-- For finite `W`, every `D ⊆ B`
inducing a connected subgraph and every `u ∈ D`: a vector `y` supported in `D` with `B(α_j, y) = [j = u]` for every
`j ∈ D` (the `u`-th member of the `B`-dual family of `V_D`) has every coefficient on `D` positive. -/
theorem weightPos [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (D : Set B)
    (hD : ((coxeterGraph M).induce D).Connected) (u : B) (hu : u ∈ D) (y : B →₀ ℝ)
    (hy : ∀ k, y k ≠ 0 → k ∈ D)
    (hdual : ∀ j ∈ D, CoxeterMatrix.geometricForm M (simpleRoot j) y = if j = u then 1 else 0) :
    ∀ k ∈ D, 0 < y k := by
  have hlab : ∀ j ∈ D, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) y := by
    intro j hj
    rw [hdual j hj]
    split_ifs <;> norm_num
  have hy0 : ∀ k, 0 ≤ y k := nonneg_core cs D y hy hlab
  have hyu : y u ≠ 0 := by
    intro h0
    have h1 := Glue.label_nonpos_of_nonneg_of_eq_zero (M := M) hy0 h0
    rw [hdual u hu, ite_eq_left rfl] at h1
    norm_num at h1
  rcases posAlign_pos cs D hD y y hy (fun _ _ => rfl) hlab with h | h
  · exact absurd (h u hu) hyu
  · intro k hk
    exact lt_of_le_of_ne (hy0 k) (Ne.symm (h k hk))

/-- v_K = 0 or supp v_K = K"; For
finite `W`, every `J ⊆ B` and every `v` supported in `J` with `B(α_j, v) ≥ 0` for every `j ∈ J` (`W_J`-dominant):
`v j = 0 ↔ v k = 0` for adjacent `j, k ∈ J`, i.e. the support of `v` is a union of components of the subgraph
induced on `J`. -/
theorem lComp [Finite W] (cs : CoxeterSystem M W) (J : Set B) (v : B →₀ ℝ) (hvJ : ∀ k, v k ≠ 0 → k ∈ J)
    (hdom : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) v) (j k : B) (hj : j ∈ J) (hk : k ∈ J)
    (hjk : (coxeterGraph M).Adj j k) :
    v j = 0 ↔ v k = 0 := by
  have hv0 : ∀ k, 0 ≤ v k := nonneg_core cs J v hvJ hdom
  constructor
  · intro h0
    exact Glue.zero_of_adj_of_nonneg hv0 h0 (hdom j hj) hjk
  · intro h0
    exact Glue.zero_of_adj_of_nonneg hv0 h0 (hdom k hk) hjk.symm

/-- For finite
`W`, fundamental weights `ω`, a node `t`, every `C ⊆ B` inducing a connected subgraph with `t ∉ C` (a component of
`S - t` in the library; its maximality is not used: if `x = a ω_t + v` has `B(α_j, x) ≥ 0` for every `j ∈ C`, then `v` vanishes on all
of `C` or on none of it. -/
theorem sliceComp [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (t : B) (C : Set B) (hC : ((coxeterGraph M).induce C).Connected)
    (htC : t ∉ C) (a : ℝ) (v : B →₀ ℝ) (hv : ∀ k, v k ≠ 0 → k ∈ C)
    (hdom : ∀ j ∈ C, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (a • ω t + v)) :
    (∀ k ∈ C, v k = 0) ∨ (∀ k ∈ C, v k ≠ 0) := by
  have hlab : ∀ j ∈ C, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) v := by
    intro j hj
    have hjt : j ≠ t := fun h => htC (h ▸ hj)
    have h := hdom j hj
    rw [map_add, map_smul, hω t j, ite_eq_right hjt, smul_zero, zero_add] at h
    exact h
  exact posAlign_pos cs C hC v v hv (fun _ _ => rfl) hlab

end Exports

end PosAlign

end F29
