/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base024.Dual

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace NoSq

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(u, v) = ∑_{i ∈ supp u} u_i B(α_i, v)`, a `Finsupp.sum` over the support of `u` (no `Fintype B`). -/
theorem form_eq_sum (M : CoxeterMatrix B) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v =
      u.sum (fun i a => a * CoxeterMatrix.geometricForm M (simpleRoot i) v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.sum_add_index']
    all_goals intros; ring
  | single i a =>
    rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rfl

/-- `B(v, v) > 0` for `v ≠ 0`, while
`B(v, v) = ∑ v_i B(α_i, v) = 0`. -/
theorem eq_zero_of_forall_simpleRoot [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ)
    (h : ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) v = 0) : v = 0 := by
  by_contra hv
  have hpos := Glue.geometricForm_pos cs v hv
  rw [form_eq_sum M v v] at hpos
  simp [h] at hpos

/-- A vector with nonnegative coordinates pairs nonnegatively with the closed chamber. -/
theorem form_nonneg_of_nonneg {γ c : B →₀ ℝ} (hγ : ∀ i, 0 ≤ γ i) (hc : c ∈ closedChamber M) :
    0 ≤ CoxeterMatrix.geometricForm M γ c := by
  rw [form_eq_sum]
  exact Finsupp.sum_nonneg (fun i _ => mul_nonneg (hγ i) ((Glue.mem_closedChamber_iff M c).1 hc i))

/-- A vector with nonpositive coordinates pairs nonpositively with the closed chamber. -/
theorem form_nonpos_of_nonpos {γ c : B →₀ ℝ} (hγ : ∀ i, γ i ≤ 0) (hc : c ∈ closedChamber M) :
    CoxeterMatrix.geometricForm M γ c ≤ 0 := by
  rw [form_eq_sum]
  exact Finsupp.sum_nonpos
    (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hγ i) ((Glue.mem_closedChamber_iff M c).1 hc i))

/-- `B(α, σ v c) = B(σ v⁻¹ α, c)` (invariance of the form). -/
theorem form_apply_geometricRepresentation (cs : CoxeterSystem M W) (v : W) (α c : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M α (CoxeterSystem.geometricRepresentation cs v c) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs v⁻¹ α) c := by
  rw [← Glue.geometricForm_geometricRepresentation cs v (CoxeterSystem.geometricRepresentation cs v⁻¹ α) c,
    Glue.geometricRepresentation_apply_inv_apply]

theorem sign_of_mem_image (cs : CoxeterSystem M W) (v : W) {c c' : B →₀ ℝ} (hc : c ∈ closedChamber M)
    (hc' : c' ∈ closedChamber M) {α : B →₀ ℝ} (hα : α ∈ roots cs) :
    0 ≤ CoxeterMatrix.geometricForm M α (CoxeterSystem.geometricRepresentation cs v c) *
      CoxeterMatrix.geometricForm M α (CoxeterSystem.geometricRepresentation cs v c') := by
  rw [form_apply_geometricRepresentation, form_apply_geometricRepresentation]
  have hγ : CoxeterSystem.geometricRepresentation cs v⁻¹ α ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs v⁻¹ hα
  rcases (Glue.root_nonneg_or_nonpos cs _ hγ).1 with h | h
  · exact mul_nonneg (form_nonneg_of_nonneg h hc) (form_nonneg_of_nonneg h hc')
  · exact mul_nonneg_of_nonpos_of_nonpos (form_nonpos_of_nonpos h hc) (form_nonpos_of_nonpos h hc')

/-- `B(-γ, z) = 0 ↔ B(γ, z) = 0`. -/
theorem form_neg_left_eq_zero_iff (γ z : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (-γ) z = 0 ↔ CoxeterMatrix.geometricForm M γ z = 0 := by
  rw [map_neg, LinearMap.neg_apply, neg_eq_zero]

/-- the property `P t` "`B(γ, z) = 0` for every root `γ`
with `γ t ≠ 0`" holds where `B(α_t, r) > 0` and spreads along the edges of the Coxeter graph, which is
connected; so `B(α_i, z) = 0` for every `i` and `z = 0`. -/
theorem noSquare_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (r z : B →₀ ℝ) (hrC : r ∈ closedChamber M) (hr : r ≠ 0) (hz : z ≠ 0) :
    ∃ α ∈ roots cs, CoxeterMatrix.geometricForm M α r ≠ 0 ∧ CoxeterMatrix.geometricForm M α z ≠ 0 := by
  classical
  have hrC' := (Glue.mem_closedChamber_iff M r).1 hrC
  by_contra hcon
  push Not at hcon
  -- some `t` with `B(α_t, r) > 0`
  obtain ⟨t, ht⟩ : ∃ t, 0 < CoxeterMatrix.geometricForm M (simpleRoot t) r := by
    by_contra hall
    push Not at hall
    exact hr (eq_zero_of_forall_simpleRoot cs r (fun i => le_antisymm (hall i) (hrC' i)))
  -- the property `P`
  let P : B → Prop := fun i =>
    ∀ γ ∈ roots cs, γ i ≠ 0 → CoxeterMatrix.geometricForm M γ z = 0
  -- it suffices to check `P` on the roots with nonnegative coordinates
  have Pnn : ∀ i, (∀ γ ∈ roots cs, (∀ k, 0 ≤ γ k) → γ i ≠ 0 →
      CoxeterMatrix.geometricForm M γ z = 0) → P i := by
    intro i h γ hγ hγi
    rcases (Glue.root_nonneg_or_nonpos cs γ hγ).1 with hnn | hnp
    · exact h γ hγ hnn hγi
    · have h1 := h (-γ) ((Glue.neg_mem_roots_iff cs γ).2 hγ)
        (fun k => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (hnp k))
        (by rw [Finsupp.neg_apply]; exact neg_ne_zero.2 hγi)
      exact (form_neg_left_eq_zero_iff γ z).1 h1
  -- `P t`
  have Pt : P t := by
    apply Pnn
    intro γ hγ hnn hγt
    apply hcon γ hγ
    have hγt' : 0 < γ t := lt_of_le_of_ne (hnn t) (Ne.symm hγt)
    have hpos : 0 < CoxeterMatrix.geometricForm M γ r := by
      rw [form_eq_sum]
      calc (0 : ℝ) < γ t * CoxeterMatrix.geometricForm M (simpleRoot t) r := mul_pos hγt' ht
        _ ≤ γ.sum (fun i a => a * CoxeterMatrix.geometricForm M (simpleRoot i) r) :=
          Finset.single_le_sum (f := fun i => γ i * CoxeterMatrix.geometricForm M (simpleRoot i) r)
            (fun i _ => mul_nonneg (hnn i) (hrC' i)) (Finsupp.mem_support_iff.2 hγt)
    exact ne_of_gt hpos
  -- `P` spreads along edges
  have spread : ∀ a b : B, (coxeterGraph M).Adj a b → P a → P b := by
    intro a b hab hPa
    apply Pnn
    intro γ hγ hnn hγb
    by_cases hγa : γ a = 0
    · -- `B(α_a, γ) < 0`
      have hneg : CoxeterMatrix.geometricForm M (simpleRoot a) γ < 0 := by
        rw [Glue.geometricForm_comm, form_eq_sum]
        have hb_mem : b ∈ γ.support := Finsupp.mem_support_iff.2 hγb
        unfold Finsupp.sum
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have h1 : γ b * CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot a) < 0 :=
          mul_neg_of_pos_of_neg (lt_of_le_of_ne (hnn b) (Ne.symm hγb))
            (Glue.geometricForm_simpleRoot_neg_of_adj cs hab.symm)
        have h2 : ∑ i ∈ γ.support.erase b,
            γ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot a) ≤ 0 := by
          apply Finset.sum_nonpos
          intro i _
          by_cases hia : i = a
          · rw [hia, hγa, zero_mul]
          · apply mul_nonpos_of_nonneg_of_nonpos (hnn i)
            by_cases hadj : (coxeterGraph M).Adj i a
            · exact le_of_lt (Glue.geometricForm_simpleRoot_neg_of_adj cs hadj)
            · exact le_of_eq (Glue.geometricForm_simpleRoot_eq_zero_of_not_adj hia hadj)
        linarith
      -- `s_a γ` is a root with `a`-coordinate `-2 B(α_a, γ) ≠ 0`
      have hγ'eq := Glue.geometricRepresentation_simple_apply cs a γ
      have hγ'root : CoxeterSystem.geometricRepresentation cs (cs.simple a) γ ∈ roots cs :=
        Glue.geometricRepresentation_mem_roots cs _ hγ
      have hγ'a : CoxeterSystem.geometricRepresentation cs (cs.simple a) γ a ≠ 0 := by
        rw [hγ'eq, Finsupp.sub_apply, Finsupp.smul_apply, Glue.simpleRoot_apply_self, hγa, smul_eq_mul,
          mul_one, zero_sub, neg_ne_zero]
        exact mul_ne_zero two_ne_zero (ne_of_lt hneg)
      have h1 := hPa _ hγ'root hγ'a
      have h2 : CoxeterMatrix.geometricForm M (simpleRoot a) z = 0 :=
        hPa (simpleRoot a) (Glue.simpleRoot_mem_roots cs a)
          (by rw [Glue.simpleRoot_apply_self]; exact one_ne_zero)
      rw [hγ'eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h2, smul_zero,
        sub_zero] at h1
      exact h1
    · exact hPa γ hγ hγa
  -- `P` everywhere (the Coxeter graph is connected)
  have hconn : (coxeterGraph M).Connected := ((Glue.isIrreducible_iff M).1 hirr).2
  have Pall : ∀ i, P i := by
    intro i
    have hreach := (SimpleGraph.reachable_iff_reflTransGen t i).1 (hconn.preconnected t i)
    induction hreach with
    | refl => exact Pt
    | tail _ hadj ih => exact spread _ _ hadj ih
  apply hz
  apply eq_zero_of_forall_simpleRoot cs z
  intro i
  exact Pall i (simpleRoot i) (Glue.simpleRoot_mem_roots cs i)
    (by rw [Glue.simpleRoot_apply_self]; exact one_ne_zero)

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem noSquare [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (r z : B →₀ ℝ)
    (hr : r ≠ 0) (hz : z ≠ 0) :
    ∃ α ∈ roots cs, CoxeterMatrix.geometricForm M α r ≠ 0 ∧ CoxeterMatrix.geometricForm M α z ≠ 0 := by
  obtain ⟨g, hg⟩ := Glue.exists_mem_closedChamber cs r
  have hr' : CoxeterSystem.geometricRepresentation cs g r ≠ 0 := fun h =>
    hr (Glue.geometricRepresentation_apply_injective cs g (h.trans (map_zero _).symm))
  have hz' : CoxeterSystem.geometricRepresentation cs g z ≠ 0 := fun h =>
    hz (Glue.geometricRepresentation_apply_injective cs g (h.trans (map_zero _).symm))
  obtain ⟨α, hα, h1, h2⟩ := noSquare_of_mem_closedChamber cs hirr _ _ hg hr' hz'
  refine ⟨CoxeterSystem.geometricRepresentation cs g⁻¹ α, Glue.geometricRepresentation_mem_roots cs _ hα,
    ?_, ?_⟩
  · rwa [form_apply_geometricRepresentation] at h1
  · rwa [form_apply_geometricRepresentation] at h2

theorem sign_of_mem_chamber (cs : CoxeterSystem M W) (v : W) (x x' : B →₀ ℝ)
    (hxx' : (x ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M ∧
        x' ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M) ∨
      (-x ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M ∧
        -x' ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M)) :
    ∀ α ∈ roots cs, 0 ≤ CoxeterMatrix.geometricForm M α x * CoxeterMatrix.geometricForm M α x' := by
  intro α hα
  rcases hxx' with ⟨⟨c, hc, hcx⟩, ⟨c', hc', hcx'⟩⟩ | ⟨⟨c, hc, hcx⟩, ⟨c', hc', hcx'⟩⟩
  · rw [← hcx, ← hcx']
    exact sign_of_mem_image cs v hc hc' hα
  · have h := sign_of_mem_image cs v hc hc' hα
    have e1 : CoxeterSystem.geometricRepresentation cs v c = -x := hcx
    have e2 : CoxeterSystem.geometricRepresentation cs v c' = -x' := hcx'
    rw [e1, e2, map_neg, map_neg, neg_mul_neg] at h
    exact h

end Exports

end NoSq

end F24
