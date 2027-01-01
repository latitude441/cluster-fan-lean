/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Main
public import Library.Base049.Main
public import Library.Base072.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT62

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the
product of the `t_a = rootRefl cs a`, `a ∈ C ∩ Π^(i)`.  Only the levels `0 .. h+1` occur (`Π^(h+2) = Π^(0)` as
sets). -/
noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

/--  `v_C(θ) = U_C(θ)⁻¹ c`, `c = c_b c_w = χ.prod true * χ.prod false`
(`v_C(θ)` runs down a maximal chain `1 = v_C(h+1) < ⋯ < v_C(-1) = c` of `[1, c]`). -/
noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- hand proof
count 0, not formalized: over a cluster `C`, the label of each `b ∈ C` is `x_b`. -/
def LabelsOfCluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ C, ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
    labelY cs χ C p b = xv χ b

/-- the reflection `t_l` fixes `x_{a_j}` for all `j ≠ l`, and it is not
`1`, so it moves `x_{a_l}` (the `x_a` span); hand proof count 0, not formalized: for `b` in a cluster `C` some
`t ∈ W` fixes every `x_b'`, `b' ∈ C - b`, and moves `x_b`. -/
def RidgeReflection [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ C, ∃ t : W,
    (∀ b' ∈ C, b' ≠ b → CoxeterSystem.geometricRepresentation cs t (xv χ b') = xv χ b') ∧
      CoxeterSystem.geometricRepresentation cs t (xv χ b) ≠ xv χ b

end Inputs

section ChainFacts

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for `a` later than `b` or on its level, `a ∥ b ⟺ E(b, a) = 0`,
`E(b, a) = B(b, x_a)`).  Two different roots of a cluster, `a` of level `p` and `b` of level `q ≤ p`:
`B(x_a, b) = 0`.  Hand proof:  If `exLt χ b a` (`b`'s level `≤` `a`'s):  If `exLt χ a b`: `B(u, σ(c) x_v) = -B(x_u, v)`, and `σ(c) x_v = x_v - v`). -/
theorem cluster_pairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a b : B →₀ ℝ) (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) (p q : ℕ) (hp : p ≤ χ.order + 1) (hqp : q ≤ p) (hap : a ∈ lev χ p) (hbq : b ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (xv χ a) b = 0 := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hface := (F16.CpfApi.mem_gammaC_iff χ C).mp hC.1
  have hedge := (F48.lemma_edge cs hM χ hL (F49.compat_c1 cs χ) b a
    (hface.1 hb) (hface.1 ha) hab.symm).mp (hface.2 b hb a ha hab.symm)
  obtain ⟨hne, hle⟩ := (F48.ExApi.exEdge_iff_of_le cs χ hL hqp hp hbq hap).mp hedge
  exact (F48.ec cs χ b a (F48.RootApi.mem_roots_of_mem_aPos cs (hface.1 hb))
    (F48.RootApi.mem_roots_of_mem_aPos cs (hface.1 ha)) hab.symm hne).mp hle

lemma cluster_list_pairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    (F48.JvList.jvList χ C).Pairwise
      (fun a b => CoxeterMatrix.geometricForm M (xv χ a) b = 0) := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).1
  have hp := (F48.JvList.jvList_pairwise cs χ C).and (F48.JvList.jvList_nodup cs χ hL C)
  apply List.Pairwise.imp_of_mem _ hp
  rintro a b ha hb ⟨⟨q, p, hqp, hp, hbq, hap⟩, hab⟩
  exact cluster_pairwise cs hM χ C hC a b ((F48.JvList.mem_jvList cs χ hL hsub a).mp ha)
    ((F48.JvList.mem_jvList cs χ hL hsub b).mp hb) hab p q hp hqp hap hbq

open Classical in
noncomputable def chainList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) : List (B →₀ ℝ) :=
  (((List.range (χ.order + 2)).reverse.filter (fun i => decide (i ≤ θ))).map
    (fun i => (C.filter (fun a => a ∈ lev χ i)).toList)).flatten

lemma chainList_sublist [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) :
    (chainList χ C θ).Sublist (F48.JvList.jvList χ C) := by
  classical
  exact (List.filter_sublist.map (fun i => (C.filter (fun a => a ∈ lev χ i)).toList)).flatten

lemma chainList_prod [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) :
    ((chainList χ C θ).map (rootRefl cs)).prod = chainU χ C θ := by
  classical
  unfold chainList chainU
  rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  rfl

lemma mem_chainList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ C) (p θ : ℕ)
    (hp : p ≤ χ.order + 1) (hpθ : p ≤ θ) (hbp : b ∈ lev χ p) : b ∈ chainList χ C θ := by
  classical
  apply List.mem_flatten.mpr
  refine ⟨(C.filter (fun a => a ∈ lev χ p)).toList, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨p, by simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]; omega, rfl⟩
  · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hb, hbp⟩)

/-- `x_b ∈ Fix(v_C(θ))` when `k_b ≤ θ`).  Hand proof: `U_C(p + 1)` is the
product of the `t_a` over the list `L` of the `a ∈ C` of level `≤ p + 1`, in decreasing level order (the
`Finset.toList` of the levels, concatenated: `List.prod_join`, `List.map_join` or an induction on the levels); `σ(v_C(p + 1)) x_b = x_b`. -/
theorem labelsOfCluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) : LabelsOfCluster cs χ := by
  intro C hC b hb p hp hbp
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).1
  have hlist := chainList_sublist cs χ C (p + 1)
  have hfix := F48.Bw39.fix_xv cs χ (chainList χ C (p + 1))
    (fun a ha => F48.RootApi.mem_roots_of_mem_aPos cs
      (hsub ((F48.JvList.mem_jvList cs χ hL hsub a).mp (hlist.subset ha))))
    ((cluster_list_pairwise cs hM χ C hC).sublist hlist) b
    (mem_chainList cs χ C b hb p (p + 1) hp (by omega) hbp)
  rw [chainList_prod cs χ C (p + 1)] at hfix
  unfold labelY chainV
  rw [Glue.geometricRepresentation_mul_apply, ← hfix, Glue.geometricRepresentation_inv_apply_apply]

/-- `t_l = u_l⁻¹ t_{a_l} u_l`, `u_l = t_{a_(l+1)} ⋯ t_{a_n}`.  Hand
proof: list `C` in decreasing level order; `b` at position `l`; `P` = the product of the `t_a`, `a` after `b`;
`t = P⁻¹ t_b P`.  For `a` before `b`: `t_b` and every factor of `P` fix `x_a` (`B(a', x_a) = B(x_a, a') = 0` for
`a'` after `a`: `cluster_pairwise`;  For `a` after `b`). -/
theorem ridgeReflection [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) : RidgeReflection cs χ := by
  classical
  intro C hC b hb
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).1
  have hmem (a : B →₀ ℝ) := F48.JvList.mem_jvList cs χ hL hsub a
  have hrootb := F48.RootApi.mem_roots_of_mem_aPos cs (hsub hb)
  obtain ⟨L₁, L₂, he⟩ := List.mem_iff_append.mp ((hmem b).mpr hb)
  have hpair := cluster_list_pairwise cs hM χ C hC
  rw [he, List.pairwise_append, List.pairwise_cons] at hpair
  obtain ⟨hleft, ⟨hba, htail⟩, hcross⟩ := hpair
  have hroot (a : B →₀ ℝ) (ha : a ∈ L₂) : a ∈ roots cs := by
    apply F48.RootApi.mem_roots_of_mem_aPos cs
    apply hsub
    apply (hmem a).mp
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  let P := (L₂.map (rootRefl cs)).prod
  have hP (a : B →₀ ℝ) (ha : a ∈ L₂) :
      CoxeterSystem.geometricRepresentation cs P (xv χ a) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) :=
    F48.Bw39.fix_xv cs χ L₂ hroot htail a ha
  have hPb : CoxeterSystem.geometricRepresentation cs P (xv χ b) = xv χ b := by
    apply F48.Bw39.prod_fix_of_perp cs L₂ hroot
    intro a ha
    rw [Glue.geometricForm_comm]
    exact hba a ha
  have hbne : b ≠ 0 := by
    intro hh
    have hf := F48.RootApi.geometricForm_root_self cs hrootb
    rw [hh] at hf
    simpa using hf
  have hmove : CoxeterSystem.geometricRepresentation cs (rootRefl cs b) (xv χ b) ≠ xv χ b := by
    intro hh
    rw [F48.RootApi.rootRefl_apply cs hrootb, Glue.geometricForm_comm,
      F48.XApi.geometricForm_xv_self cs χ hrootb] at hh
    have hz : xv χ b - b = xv χ b := by norm_num at hh ⊢; exact hh
    exact hbne (sub_eq_self.mp hz)
  refine ⟨P⁻¹ * rootRefl cs b * P, ?_, ?_⟩
  · intro a ha hab
    have hh : a ∈ L₁ ++ b :: L₂ := by rw [← he]; exact (hmem a).mpr ha
    have hfix : CoxeterSystem.geometricRepresentation cs (rootRefl cs b)
        (CoxeterSystem.geometricRepresentation cs P (xv χ a)) =
          CoxeterSystem.geometricRepresentation cs P (xv χ a) := by
      rcases List.mem_append.mp hh with ha₁ | ha₂
      · have hPa : CoxeterSystem.geometricRepresentation cs P (xv χ a) = xv χ a := by
          apply F48.Bw39.prod_fix_of_perp cs L₂ hroot
          intro a' ha'
          rw [Glue.geometricForm_comm]
          exact hcross a ha₁ a' (List.mem_cons_of_mem _ ha')
        have hperp : CoxeterMatrix.geometricForm M b (xv χ a) = 0 := by
          rw [Glue.geometricForm_comm]
          exact hcross a ha₁ b (by simp)
        rw [hPa, F48.RootApi.rootRefl_apply cs hrootb, hperp]
        simp
      · rcases List.mem_cons.mp ha₂ with heq | ha₂
        · exact (hab heq).elim
        · rw [hP a ha₂, F48.RootApi.rootRefl_apply cs hrootb,
            F48.XApi.geometricForm_cox_xv cs χ b a, hba a ha₂]
          simp
    simp only [Glue.geometricRepresentation_mul_apply]
    rw [hfix, Glue.geometricRepresentation_inv_apply_apply]
  · intro hh
    have hh' := congrArg (CoxeterSystem.geometricRepresentation cs P) hh
    apply hmove
    simpa only [Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_apply_inv_apply, hPb] using hh'

end ChainFacts

end HXT62
