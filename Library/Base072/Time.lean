/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Lev
public import Library.Base072.Points
public import Library.Base072.Rot
public import Library.Base059.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72.Time

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- below the top level, `R^j = σ(c)^j` on `Π^(m)`, `1 ≤ m`, `m + 2j ≤ h + 1`. -/
theorem iter_eq_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ (j : ℕ) {x : B →₀ ℝ} {m : ℕ}, x ∈ lev χ m → 1 ≤ m → m + 2 * j ≤ χ.order + 1 →
      (Rphi χ)^[j] x = (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))^[j] x := by
  intro j
  induction j with
  | zero => intro x m _ _ _; rfl
  | succ j ih =>
    intro x m hx hm hmj
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← Lev.Rphi_eq_cox_of_lev cs hirr χ hx hm (by omega)]
    exact ih (Prim.Rphi_mem_lev χ hx) (by omega) (by omega)

/-- `T` commutes with `σ(c)^j`. -/
theorem xv_iter_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : ℕ) (y : B →₀ ℝ) :
    xv χ ((F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))^[j] y) =
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))^[j] (xv χ y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, F44.Orth.xv_cox]

/-- `B` is invariant under `σ(w)^j`. -/
theorem form_iter (cs : CoxeterSystem M W) (w : W) (j : ℕ) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M ((F16.CoxeterSystem.geometricRepresentation cs w)^[j] u)
      ((F16.CoxeterSystem.geometricRepresentation cs w)^[j] v) = F16.CoxeterMatrix.geometricForm M u v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      F16.Glue.geometricForm_geometricRepresentation]

/-- compatibility on `Φ_{≥-1}` is invariant under `R^j`. -/
theorem compat_iter [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (j : ℕ) : ∀ {x y : B →₀ ℝ}, x ∈ aPos cs → y ∈ aPos cs →
      (Compat χ ((Rphi χ)^[j] x) ((Rphi χ)^[j] y) ↔ Compat χ x y) := by
  induction j with
  | zero => intro x y _ _; rfl
  | succ j ih =>
    intro x y hx hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (Rot.compat_rot cs hirr χ x hx).1 (Rot.compat_rot cs hirr χ y hy).1]
    exact ((Rot.compat_rot cs hirr χ x hx).2 y hy).1.symm

/-- the levels `0 .. h+1` lie in `Φ_{≥-1}`. -/
theorem mem_aPos_of_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {x : B →₀ ℝ} {m : ℕ} (hx : x ∈ lev χ m) (hm : m ≤ χ.order + 1) : x ∈ aPos cs :=
  (Rot.levelsL1_of cs hirr χ).1 m hm hx

/-- `σ(c_w)` is an involution. -/
theorem cw_cw [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, Prim.prod_eq_prodOn_univ, Prim.prodOn_mul_self,
    F16.Glue.geometricRepresentation_one_apply]

/-- `σ(c⁻¹) ρ_j` is `-α_j` (`j` white) or `-σ(c_w) α_j` (`j` black). -/
theorem cinv_rhoLev [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (rhoLev χ j) =
      if χ.colour j = true then
        -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j)
      else -simpleRoot j := by
  have key : rhoLev χ j = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (if χ.colour j = true then
        -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j)
      else -simpleRoot j) := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    by_cases hc : χ.colour j = true
    · have hb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot j) = -simpleRoot j :=
        Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ true (Finset.mem_univ j) hc
      rw [if_pos hc, map_neg, cw_cw, map_neg, hb, neg_neg]
      simp [rhoLev, hc]
    · have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j) = -simpleRoot j :=
        Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ j) (by simpa using hc)
      rw [if_neg hc, map_neg, hw, neg_neg]
      simp [rhoLev, hc]
  rw [key, F16.Glue.geometricRepresentation_inv_apply_apply]

/-- for finite irreducible `W` and every bicolouring, distinct compatible positive roots `a ∈ Π^(p)`,
`b ∈ Π^(q)` with `1 ≤ p ≤ q ≤ h` have `B(a, T b) = 0`. -/
theorem time_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (a b : B →₀ ℝ) (p q : ℕ) (ha : a ∈ positiveRoots cs) (hb : b ∈ positiveRoots cs) (hne : a ≠ b)
    (hab : Compat χ a b) (hba : Compat χ b a)
    (hpa : a ∈ lev χ p) (hqb : b ∈ lev χ q) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ χ.order) :
    F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0 := by
  classical
  obtain ⟨a₀, ha₀, rfl⟩ := Prim.lev_down_iter χ ((p - 1) / 2) hpa (by omega)
  obtain ⟨b', hb', rfl⟩ := Prim.lev_down_iter χ ((p - 1) / 2) hqb (by omega)
  have hlo : 1 ≤ p - 2 * ((p - 1) / 2) := by omega
  have hhi : p - 2 * ((p - 1) / 2) ≤ 2 := by omega
  obtain ⟨i, rfl, hi⟩ := Prim.lev_low χ ha₀ hlo hhi
  have hA0 : rhoLev χ i ∈ aPos cs := mem_aPos_of_lev cs hirr χ ha₀ (by omega)
  have hB0 : b' ∈ aPos cs := mem_aPos_of_lev cs hirr χ hb' (by omega)
  have hcomp : Compat χ (rhoLev χ i) b' := (compat_iter cs hirr χ _ hA0 hB0).mp hab
  have hne' : rhoLev χ i ≠ b' := fun h => hne (by rw [h])
  rw [iter_eq_cox cs hirr χ _ ha₀ hlo (by omega), iter_eq_cox cs hirr χ _ hb' (by omega) (by omega),
    xv_iter_cox, form_iter, Points.pair_identity]
  suffices h : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b') i = 0 by
    rw [h, mul_zero]
  by_cases hq3 : 3 ≤ q - 2 * ((p - 1) / 2)
  · obtain ⟨b'', hb'', rfl⟩ := Prim.lev_down χ hb' (by omega)
    have hB1 : b'' ∈ aPos cs := mem_aPos_of_lev cs hirr χ hb'' (by omega)
    have hN : -simpleRoot i ∈ aPos cs := (F44.Bridge.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩)
    rw [← Prim.Rphi_neg_simpleRoot χ i] at hcomp
    have h0 : b'' i = 0 :=
      (Rot.compat_neg_simpleRoot cs χ i hB1).mp ((compat_iter cs hirr χ 1 hN hB1).mp hcomp)
    rw [Lev.Rphi_eq_cox_of_lev cs hirr χ hb'' (by omega) (by omega),
      F16.Glue.geometricRepresentation_inv_apply_apply, h0]
  · obtain ⟨j, rfl, hj⟩ := Prim.lev_low χ hb' (by omega) (by omega)
    have hij : i ≠ j := fun h => hne' (by rw [h])
    rw [cinv_rhoLev]
    by_cases hcj : χ.colour j = true
    · have hci : χ.colour i = true := by
        by_contra hci
        rw [if_pos hcj] at hj
        rw [if_neg hci] at hi
        omega
      rw [if_pos hcj, Finsupp.neg_apply, Prim.prod_eq_prodOn_univ, Prim.prodOn_apply, Finsupp.sub_apply,
        Prim.sum_smul_simpleRoot_apply]
      simp [hci, simpleRoot, Ne.symm hij]
    · rw [if_neg hcj, Finsupp.neg_apply]
      simp [simpleRoot, Ne.symm hij]

/-- for finite irreducible `W` and every bicolouring, the points `T a` of a face of `Γ`
made of positive roots are linearly independent. -/
theorem pos_face_indep [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hpos : ∀ r ∈ f, r ∈ positiveRoots cs) :
    LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) := by
  classical
  have hlev : ∀ r : f, ∃ p, 1 ≤ p ∧ p ≤ χ.order ∧ (r : B →₀ ℝ) ∈ lev χ p :=
    fun r => Lev.exists_lev cs hirr χ (hpos r r.2)
  choose L hL1 hLh hLm using hlev
  have hcomp := (Finset.mem_filter.mp hf).2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push_neg at hne
  obtain ⟨i, hi⟩ := hne
  obtain ⟨i0, hi0, hmin⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun j => g j ≠ 0)) L ⟨i, by simp [hi]⟩
  have hi0' : g i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
  have hpair := congrArg (F16.CoxeterMatrix.geometricForm M (i0 : B →₀ ℝ)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i0] at hpair
  · rw [map_smul, smul_eq_mul, Points.form_self_xv, F70.Ncp.form_root_self cs (hpos _ i0.2).1] at hpair
    apply hi0'
    linarith
  · intro j _ hj
    rw [map_smul, smul_eq_mul]
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hle := hmin j (by simp [hgj])
      have hne' : (i0 : B →₀ ℝ) ≠ j := fun h => hj (Subtype.ext h).symm
      rw [time_orth cs hirr χ i0 j (L i0) (L j) (hpos _ i0.2) (hpos _ j.2) hne' (hcomp _ i0.2 _ j.2 hne')
        (hcomp _ j.2 _ i0.2 hne'.symm) (hLm i0) (hLm j) (hL1 i0) hle (hLh j), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i0) h

end F72.Time
