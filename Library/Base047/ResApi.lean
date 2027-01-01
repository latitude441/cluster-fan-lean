/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Basic
public import Library.Base047.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F47

namespace ResApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- with the inherited matrix (`hM`), `B_Y(α_{e i}, e v) = B_X(α_i, v)` (no injectivity). -/
theorem form_transfer {X Y : Type} {MX : CoxeterMatrix X} {MY : CoxeterMatrix Y} (e : X → Y)
    (hM : ∀ i i', MX i i' = MY (e i) (e i')) (i : X) (v : X →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm MY (simpleRoot (e i)) (Finsupp.mapDomain e v) =
      F16.CoxeterMatrix.geometricForm MX (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single a r =>
    rw [Finsupp.mapDomain_single]
    unfold F16.simpleRoot
    rw [F16.Glue.geometricForm_single_single, F16.Glue.geometricForm_single_single, hM i a]

/-- if `M j (e i) = 2` for every `i`, then `B(α_j, e v) = 0`. -/
theorem form_orth {X Y : Type} {MY : CoxeterMatrix Y} (e : X → Y) (j : Y) (hj : ∀ i, MY j (e i) = 2)
    (v : X →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm MY (simpleRoot j) (Finsupp.mapDomain e v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, add_zero]
  | single a r =>
    rw [Finsupp.mapDomain_single]
    unfold F16.simpleRoot
    rw [F16.Glue.geometricForm_single_single, hj a]
    simp [Real.cos_pi_div_two]

/-- with the inherited matrix, `e ∘ σ_X(s_i) = σ_Y(s_{e i}) ∘ e`. -/
theorem simple_transfer {X Y GX GY : Type} [Group GX] [Group GY] {MX : CoxeterMatrix X}
    {MY : CoxeterMatrix Y} (csX : CoxeterSystem MX GX) (csY : CoxeterSystem MY GY) (e : X → Y)
    (hM : ∀ i i', MX i i' = MY (e i) (e i')) (i : X) (v : X →₀ ℝ) :
    Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation csX (csX.simple i) v) =
      F16.CoxeterSystem.geometricRepresentation csY (csY.simple (e i)) (Finsupp.mapDomain e v) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Shared.mapDomain_simpleRoot, form_transfer e hM]

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- type ascription. -/
theorem prod_apply16 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.prod_apply cs (F20.Glue.ofF16 χ) c v

/-- if every node `j` of colour `c` outside `e(Q)` has `M j (e i) = 2` for all `i`, then
`σ(c_c) ∘ e = e ∘ σ_Q(c_c)` on `V_Q` (the class formula on both sides; the nodes of colour `c` in `e(Q)` are the
`e`-images of `Q`'s nodes of colour `c` by `hc`). -/
theorem class_restrict [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Q : CoxFactor)
    (e : Q.B → B) (he : Function.Injective e) (hM : ∀ i i', Q.M i i' = M (e i) (e i'))
    (hc : ∀ i, Q.chi.colour i = χ.colour (e i)) (c : Bool)
    (horth : ∀ j, χ.colour j = c → j ∉ Set.range e → ∀ i, M j (e i) = 2) (v : Q.B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod c) v) := by
  rw [prod_apply16 cs χ c, prod_apply16 Q.cs Q.chi c, Finsupp.mapDomain_sub, Finsupp.mapDomain_finsetSum]
  congr 1
  simp only [Finsupp.mapDomain_smul, Shared.mapDomain_simpleRoot]
  have hsub : (Finset.univ.filter (fun i => Q.chi.colour i = c)).map ⟨e, he⟩ ⊆
      Finset.univ.filter (fun j => χ.colour j = c) := by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, (hc i).symm.trans hi.2⟩
  rw [← Finset.sum_subset hsub ?_, Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Function.Embedding.coeFn_mk]
    rw [form_transfer e hM i v]
  · intro j hj hjn
    have hjr : j ∉ Set.range e := by
      rintro ⟨i, rfl⟩
      apply hjn
      rw [Finset.mem_map]
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, (hc i).trans hj.2⟩
    rw [Finset.mem_filter] at hj
    rw [form_orth e j (horth j hj.2 hjr) v, mul_zero, zero_smul]

/-- `τ_w` fixes `-Π_b`. -/
theorem sr_negBlack [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = true) : Sphi χ (Rphi χ (-simpleRoot i)) = -simpleRoot i := by
  have hmem : -simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩)
  refine ((F20.tau_eq cs (F20.Glue.ofF16 χ)).2.2.1 (-simpleRoot i) hmem).trans ?_
  unfold F20.tauC
  refine ite_eq_left ⟨i, ?_, rfl⟩
  change χ.colour i ≠ false
  rw [hi]
  decide

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for an injective index map `e`, `e v = α_j` iff `j = e i` and `v = α_i`. -/
theorem mapDomain_eq_simpleRoot_iff {X Y : Type} (e : X → Y) (he : Function.Injective e) (v : X →₀ ℝ)
    (j : Y) :
    Finsupp.mapDomain e v = simpleRoot j ↔ ∃ i, e i = j ∧ v = simpleRoot i := by
  constructor
  · intro h
    have hj : Finsupp.mapDomain e v j ≠ 0 := by
      rw [h, F16.Glue.simpleRoot_apply_self]
      exact one_ne_zero
    obtain ⟨i, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hj
    refine ⟨i, rfl, ?_⟩
    apply Finsupp.mapDomain_injective he
    rw [h, Shared.mapDomain_simpleRoot]
  · rintro ⟨i, rfl, rfl⟩
    exact Shared.mapDomain_simpleRoot e i

/-- for an injective index map `e`, `e v = -α_j` iff `j = e i` and `v = -α_i`. -/
theorem mapDomain_eq_neg_simpleRoot_iff {X Y : Type} (e : X → Y) (he : Function.Injective e)
    (v : X →₀ ℝ) (j : Y) :
    Finsupp.mapDomain e v = -simpleRoot j ↔ ∃ i, e i = j ∧ v = -simpleRoot i := by
  constructor
  · intro h
    have h' : Finsupp.mapDomain e (-v) = simpleRoot j := by
      rw [Shared.mapDomain_neg, h, neg_neg]
    obtain ⟨i, hi, hv⟩ := (mapDomain_eq_simpleRoot_iff e he (-v) j).mp h'
    exact ⟨i, hi, by rw [← hv, neg_neg]⟩
  · rintro ⟨i, rfl, rfl⟩
    rw [Shared.mapDomain_neg, Shared.mapDomain_simpleRoot]

/-- with the inherited matrix (`hM`), for every `u ∈ W_Q` some `w ∈ W` has
`e ∘ σ_Q(u) = σ(w) ∘ e` on `V_Q` (generators: `w(s_i) = s_{e i}`). -/
theorem mapDomain_intertwine (cs : CoxeterSystem M W) (Q : CoxFactor) (e : Q.B → B)
    (hM : ∀ i i', Q.M i i' = M (e i) (e i')) (u : Q.G) :
    ∃ w : W, ∀ v : Q.B →₀ ℝ,
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation Q.cs u v) =
        F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain e v) := by
  refine Q.cs.simple_induction (p := fun u => ∃ w : W, ∀ v : Q.B →₀ ℝ,
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation Q.cs u v) =
        F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain e v)) u ?_ ?_ ?_
  · intro i
    exact ⟨cs.simple (e i), fun v => simple_transfer Q.cs cs e hM i v⟩
  · refine ⟨1, fun v => ?_⟩
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · rintro u1 u2 ⟨w1, h1⟩ ⟨w2, h2⟩
    refine ⟨w1 * w2, fun v => ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h1, h2]

/-- `e` maps `Φ_{≥-1}(Q)` into `Φ_{≥-1}(W)` (with the inherited matrix). -/
theorem mapDomain_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (Q : CoxFactor) (e : Q.B → B)
    (hM : ∀ i i', Q.M i i' = M (e i) (e i')) :
    ∀ a ∈ aPos Q.cs, Finsupp.mapDomain e a ∈ aPos cs := by
  intro a ha
  rcases (F16.mem_aPos Q.cs a).mp ha with ⟨⟨u, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩
  · apply (F16.mem_aPos cs _).mpr
    left
    obtain ⟨w, hw⟩ := mapDomain_intertwine cs Q e hM u
    refine ⟨⟨w, e i, ?_⟩, ?_⟩
    · rw [hw, Shared.mapDomain_simpleRoot]
    · classical
      intro j
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      apply Finset.sum_nonneg
      intro x _
      rw [Finsupp.single_apply]
      split_ifs
      · exact hnn x
      · exact le_refl 0
  · apply (F16.mem_aPos cs _).mpr
    right
    exact ⟨e i, by rw [Shared.mapDomain_neg, Shared.mapDomain_simpleRoot]⟩

theorem res_factor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Q : CoxFactor)
    (e : Q.B → B) (he : Function.Injective e) (hM : ∀ i i', Q.M i i' = M (e i) (e i'))
    (hc : ∀ i, Q.chi.colour i = χ.colour (e i)) (b : Bool) (J0 : Set B) (hJ0 : ∀ j ∈ J0, χ.colour j = b)
    (hdisj : ∀ i, e i ∉ J0) (hsep : ∀ i, ∀ j, j ∉ J0 → j ∉ Set.range e → M (e i) j = 2) :
    ∀ a ∈ aPos Q.cs, Finsupp.mapDomain e a ∈ aPos cs ∧
      (b = false → Sphi χ (Finsupp.mapDomain e a) = Finsupp.mapDomain e (Sphi Q.chi a)) ∧
      (b = true →
        Sphi χ (Rphi χ (Finsupp.mapDomain e a)) = Finsupp.mapDomain e (Sphi Q.chi (Rphi Q.chi a))) := by
  intro a ha
  have hea : Finsupp.mapDomain e a ∈ aPos cs := mapDomain_mem_aPos cs Q e hM a ha
  refine ⟨hea, ?_, ?_⟩
  ·
    rintro rfl
    by_cases h0 : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := h0
      have hQ : Sphi Q.chi (-simpleRoot i) = -simpleRoot i := by
        unfold F16.Sphi
        exact ite_eq_left ⟨i, hi, rfl⟩
      have hW : Sphi χ (-simpleRoot (e i)) = -simpleRoot (e i) := by
        unfold F16.Sphi
        exact ite_eq_left ⟨e i, (hc i).symm.trans hi, rfl⟩
      rw [hQ, Shared.mapDomain_neg, Shared.mapDomain_simpleRoot, hW]
    · have hn0 : Finsupp.mapDomain e a ∉ lev χ 0 := by
        rw [Shared.lev_zero]
        rintro ⟨j, hj, hja⟩
        obtain ⟨i, rfl, rfl⟩ := (mapDomain_eq_neg_simpleRoot_iff e he a j).mp hja
        exact h0 ⟨i, (hc i).trans hj, rfl⟩
      have hn0Q : a ∉ lev Q.chi 0 := by
        rw [Shared.lev_zero]
        exact h0
      rw [Shared.sphi_of_not_mem_lev_zero χ hn0, Shared.sphi_of_not_mem_lev_zero Q.chi hn0Q]
      refine class_restrict cs χ Q e he hM hc true ?_ a
      intro j hj hjr i
      have hj0 : j ∉ J0 := fun hmem => absurd (hj.symm.trans (hJ0 j hmem)) (by decide)
      exact (M.symmetric j (e i)).trans (hsep i j hj0 hjr)
  ·
    rintro rfl
    by_cases h1 : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := h1
      rw [sr_negBlack Q.cs Q.chi i hi, Shared.mapDomain_neg, Shared.mapDomain_simpleRoot,
        sr_negBlack cs χ (e i) ((hc i).symm.trans hi)]
    · have hn1 : ¬ ∃ j, χ.colour j = true ∧ Finsupp.mapDomain e a = -simpleRoot j := by
        rintro ⟨j, hj, hja⟩
        obtain ⟨i, rfl, rfl⟩ := (mapDomain_eq_neg_simpleRoot_iff e he a j).mp hja
        exact h1 ⟨i, (hc i).trans hj, rfl⟩
      rw [Shared.sr_of_not_negBlack cs χ hea hn1, Shared.sr_of_not_negBlack Q.cs Q.chi ha h1]
      refine class_restrict cs χ Q e he hM hc false ?_ a
      intro j hj hjr i
      have hj0 : j ∉ J0 := fun hmem => absurd (hj.symm.trans (hJ0 j hmem)) (by decide)
      exact (M.symmetric j (e i)).trans (hsep i j hj0 hjr)

end Exports

end ResApi

end F47
