/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Time
public import Library.Base072.Carter
public import Library.Base072.Par
public import Library.Base072.Points
public import Library.Base048.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72.PosFace

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a product of root reflections fixes every vector orthogonal to all its roots. -/
theorem list_fix_of_orth (cs : CoxeterSystem M W) (l : List (B →₀ ℝ)) (hroot : ∀ r ∈ l, r ∈ roots cs)
    (v : B →₀ ℝ) (hv : ∀ r ∈ l, F16.CoxeterMatrix.geometricForm M r v = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (l.map (rootRefl cs)).prod v = v := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      ih (fun r hr => hroot r (List.mem_cons.mpr (Or.inr hr))) (fun r hr => hv r (List.mem_cons.mpr (Or.inr hr))),
      F48.RootApi.rootRefl_apply cs (hroot a (List.mem_cons.mpr (Or.inl rfl))),
      hv a (List.mem_cons.mpr (Or.inl rfl)), mul_zero, zero_smul, sub_zero]

theorem list_xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (l : List (B →₀ ℝ))
    (hroot : ∀ r ∈ l, r ∈ roots cs)
    (hpw : l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0)) :
    ∀ r ∈ l, F16.CoxeterSystem.geometricRepresentation cs (l.map (rootRefl cs)).prod (xv χ r - r) = xv χ r := by
  induction l with
  | nil => intro r hr; simp at hr
  | cons a l ih =>
    intro r hr
    rw [List.pairwise_cons] at hpw
    have hroot' : ∀ r ∈ l, r ∈ roots cs := fun r hr => hroot r (List.mem_cons.mpr (Or.inr hr))
    have ha : a ∈ roots cs := hroot a (List.mem_cons.mpr (Or.inl rfl))
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
    rcases List.mem_cons.mp hr with h | hr'
    · rw [h]
      have hfix : ∀ r' ∈ l, F16.CoxeterMatrix.geometricForm M r' (xv χ a - a) = 0 := by
        intro r' hr'
        have h1 := F72.Points.form_xv_add cs χ r' a
        have h2 := hpw.1 r' hr'
        rw [F16.Glue.geometricForm_comm (xv χ r') a] at h1
        rw [map_sub]
        linarith
      rw [list_fix_of_orth cs l hroot' _ hfix, F48.RootApi.rootRefl_apply cs ha]
      have h3 : F16.CoxeterMatrix.geometricForm M a (xv χ a - a) = -(1 / 2) := by
        rw [map_sub, F72.Points.form_self_xv, F48.RootApi.geometricForm_root_self cs ha]
        norm_num
      rw [h3, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul, sub_neg_eq_add, sub_add_cancel]
    · rw [ih hroot' hpw.2 r hr', F48.RootApi.rootRefl_apply cs ha, hpw.1 r hr', mul_zero, zero_smul, sub_zero]

/-- the time-orthogonality of a level-ordered face list, in the form `B(a, T b) = 0` for `a` before
`b` (Time.time_orth). -/
theorem pairwise_form_xv [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) := by
  have hcompat : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Compat χ a b := by
    intro a ha b hb hab
    have hf := hface
    simp only [gammaC, Finset.mem_filter] at hf
    exact hf.2 a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) hab
  refine (hord.and (show l.Pairwise (· ≠ ·) from hl)).imp_of_mem ?_
  intro a b ha hb h
  obtain ⟨⟨p, q, hp, hpq, hq, hpa, hqb⟩, hne⟩ := h
  exact F72.Time.time_orth cs hirr χ a b p q (hpos a ha) (hpos b hb) hne (hcompat a ha b hb hne)
    (hcompat b hb a ha (Ne.symm hne)) hpa hqb hp hpq hq

theorem finrank_sup_span_xv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (S : Submodule ℝ (B →₀ ℝ))
    (l : List (B →₀ ℝ)) (hS : ∀ r ∈ l, ∀ v ∈ S, F16.CoxeterMatrix.geometricForm M r v = 0)
    (hpw : l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0))
    (hself : ∀ r ∈ l, F16.CoxeterMatrix.geometricForm M r (xv χ r) = 1 / 2) :
    Module.finrank ℝ ((S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}) : Submodule ℝ (B →₀ ℝ))) =
      Module.finrank ℝ S + l.length := by
  induction l with
  | nil =>
    have h0 : {r : B →₀ ℝ | r ∈ ([] : List (B →₀ ℝ))} = ∅ := by
      ext r
      simp
    rw [h0, Set.image_empty, Submodule.span_empty, sup_bot_eq, List.length_nil, add_zero]
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    have hmem : a ∈ a :: l := List.mem_cons.mpr (Or.inl rfl)
    have hset : xv χ '' {r | r ∈ a :: l} = insert (xv χ a) (xv χ '' {r | r ∈ l}) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext r
      simp [List.mem_cons]
    rw [hset, Submodule.span_insert, sup_left_comm]
    have hUa : S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}) ≤
        LinearMap.ker (F16.CoxeterMatrix.geometricForm M a) := by
      refine sup_le (fun v hv => LinearMap.mem_ker.mpr (hS a hmem v hv)) (Submodule.span_le.mpr ?_)
      rintro _ ⟨r, hr, rfl⟩
      exact LinearMap.mem_ker.mpr (hpw.1 r hr)
    have hTa : xv χ a ≠ 0 := by
      intro h
      have h1 := hself a hmem
      rw [h, map_zero] at h1
      norm_num at h1
    have hinf : (Submodule.span ℝ {xv χ a}) ⊓ (S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l})) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      have h := LinearMap.mem_ker.mp (hUa hx2)
      rw [map_smul, smul_eq_mul, hself a hmem] at h
      have hc : c = 0 := by linarith
      rw [hc, zero_smul]
      exact Submodule.zero_mem _
    have key := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {xv χ a})
      (S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}))
    rw [hinf, finrank_span_singleton hTa] at key
    simp only [finrank_bot, add_zero] at key
    rw [key, ih (fun r hr => hS r (List.mem_cons.mpr (Or.inr hr))) hpw.2
      (fun r hr => hself r (List.mem_cons.mpr (Or.inr hr))), List.length_cons]
    omega

/-- `c_J` fixes `V_J^⊥` (cox_on_fix)
and every `t_r` does (`r ∈ V_J`); `σ(c_J) T r_j = T r_j - r_j` (Par.coxOn_xv), then `t_{r_i}`, `i > j`, fix `T r_j - r_j` by
T + T* = 1 and time_orth, `t_{r_j}` sends it to `T r_j` (`B(r_j, T r_j) = 1/2`), and `t_{r_i}`, `i < j`, fix `T r_j` by
time_orth. -/
theorem perp_sup_span_le [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    ((⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) : Submodule ℝ (B →₀ ℝ)) ⊔
        Submodule.span ℝ (xv χ '' {r | r ∈ l}) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1) := by
  have hroot : ∀ r ∈ l, r ∈ roots cs := fun r hr => (hpos r hr).1
  have hpw := pairwise_form_xv cs hirr χ l hl hpos hface hord
  refine sup_le (fun v hv => ?_) (Submodule.span_le.mpr ?_)
  · have hv' := (Prim.mem_perp_iff J v).mp hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      F16.Glue.geometricRepresentation_mul_apply, (Par.cox_on_fix cs χ J v).mpr hv']
    exact list_fix_of_orth cs l hroot v (fun r hr => Prim.form_eq_zero_of_supp J r v (hsupp r hr) hv')
  · rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      F16.Glue.geometricRepresentation_mul_apply, Par.coxOn_xv cs χ J r (hsupp r hr)]
    exact list_xv_sub cs χ l hroot hpw r hr

/--  `dim (V_J^⊥ ⊔ span {T r : pairing with `r_i ∈ V_J` kills `V_J^⊥` and the matrix `B(r_i, T r_j)` is triangular (time_orth) with diagonal `1/2`
(form_self_xv), so the `T r` are independent modulo `V_J^⊥`; Lev.finrank_perp). -/
theorem finrank_perp_sup_span [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    Module.finrank ℝ ((((⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) :
        Submodule ℝ (B →₀ ℝ)) ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}) : Submodule ℝ (B →₀ ℝ))) =
      Fintype.card B - J.card + l.length := by
  have hpw := pairwise_form_xv cs hirr χ l hl hpos hface hord
  have hself : ∀ r ∈ l, F16.CoxeterMatrix.geometricForm M r (xv χ r) = 1 / 2 := by
    intro r hr
    rw [F72.Points.form_self_xv, F48.RootApi.geometricForm_root_self cs (hpos r hr).1]
    norm_num
  rw [finrank_sup_span_xv χ _ l (fun r hr v hv => Prim.form_eq_zero_of_supp J r v (hsupp r hr)
    ((Prim.mem_perp_iff J v).mp hv)) hpw hself, Lev.finrank_perp cs J]

/--
z_J=t_(r_1)...t_(r_k)c_J fixes each T_J r_i ... Hence Fix_{V_J}(z_J)=span{T_J r_i}. On V, z_J fixes E_N pointwise"; for finite irreducible `W`, every bicolouring, every `J` and a list `l`
of distinct positive roots supported on `J`, forming a face of `Γ`, in non-decreasing level order (`1 ≤ p ≤ q ≤ h`), the
element `z_J = t_{l_0} ⋯ t_{l_{k-1}} c_J` has fixed space `V_J^⊥ ⊔ span {T r : r ∈ l}`, of dimension `|B| - |J| + k`. -/
theorem pos_face_fix_on [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1) =
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) ⊔
        Submodule.span ℝ (xv χ '' {r | r ∈ l}) ∧
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1)) =
      Fintype.card B - J.card + l.length := by
  have hA := perp_sup_span_le cs hirr χ J l hl hpos hsupp hface hord
  have hB := finrank_perp_sup_span cs hirr χ J l hl hpos hsupp hface hord
  have hC := Carter.finrank_fix_le cs χ J l (fun r hr => (hpos r hr).1)
  have heq := Submodule.eq_of_le_of_finrank_le hA (hC.trans hB.ge)
  refine ⟨heq.symm, ?_⟩
  rw [← heq]
  exact hB

/-- Carter's reflection length inequality forces fixed-space dimension
exactly k"; the case `J = univ` of pos_face_fix_on: `z = t_{l_0} ⋯ t_{l_{k-1}} c`
fixes every `T r`, `r ∈ l`, and its fixed space has dimension `k`. -/
theorem pos_face_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    (∀ r ∈ l, F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (χ.prod true * χ.prod false)) (xv χ r) = xv χ r) ∧
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (χ.prod true * χ.prod false)) - 1)) = l.length := by
  obtain ⟨hker, hdim⟩ := pos_face_fix_on cs hirr χ Finset.univ l hl hpos
    (fun r _ i hi => absurd (Finset.mem_univ i) hi) hface hord
  rw [← Prim.prod_eq_prodOn_univ, ← Prim.prod_eq_prodOn_univ] at hker hdim
  refine ⟨fun r hr => ?_, ?_⟩
  · have hmem : xv χ r ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (χ.prod true * χ.prod false)) - 1) := by
      rw [hker]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, hr, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hmem
    exact hmem
  · rw [hdim, Finset.card_univ, Nat.sub_self, zero_add]

end F72.PosFace
