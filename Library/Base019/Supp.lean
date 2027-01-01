/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

namespace Supp

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem neg_mem_positiveRoots_of_nonpos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnp : ∀ i, β i ≤ 0) : -β ∈ positiveRoots cs := by
  refine ⟨(Glue.neg_mem_roots_iff cs β).mpr hβ, ?_⟩
  intro i
  rw [Finsupp.neg_apply]
  linarith [hnp i]

/-- If the support of `β` is pairwise non-adjacent in the Coxeter graph, then `B(α_j, β) = β_j` for every `j` in
the support (the other Gram entries `B(α_k, α_j)`, `k ≠ j` in the support, vanish). -/
theorem form_simpleRoot_eq_apply_of_indep {β : B →₀ ℝ} {j : B} (hj : β j ≠ 0)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot j) β = β j := by
  rw [Glue.geometricForm_comm, Glue.form_eq_sum, Finset.sum_eq_single j]
  · rw [Glue.geometricForm_simpleRoot_self, mul_one]
  · intro k hk hkj
    rw [Glue.geometricForm_simpleRoot_of_not_adj hkj
      (hind k j (Finsupp.mem_support_iff.mp hk) hj), mul_zero]
  · intro hj'
    exact absurd (Finsupp.mem_support_iff.mpr hj) hj'

/-- a positive root `β` whose support is pairwise
non-adjacent is simple. For `j` in the support, `σ(s_j) β` has `j`-coordinate `β_j - 2 B(α_j, β) = -β_j < 0`
and keeps the other coordinates of `β`; it is a root, so by the dichotomy all its coordinates are `≤ 0`, and the
coordinates of `β` off `j` vanish. -/
theorem supp_c_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    ∃ k, β = simpleRoot k := by
  obtain ⟨hroot, hnn⟩ := (Glue.mem_positiveRoots_iff cs β).mp hβ
  have hne0 : β ≠ 0 := Glue.root_ne_zero cs hroot
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (by ext a; simp [h a])
  have hjpos : 0 < β j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
  have hγroot : CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs _ hroot
  have hγj : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j = -β j := by
    rw [Glue.simple_apply_apply_self, form_simpleRoot_eq_apply_of_indep hj hind]
    ring
  have hγneg : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j < 0 := by
    rw [hγj]
    linarith
  have hneg : -CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs :=
    Glue.neg_mem_positiveRoots_of_neg cs hγroot hγneg
  refine ⟨j, Glue.eq_simpleRoot_of_support cs hroot hnn j ?_⟩
  intro l hl
  have h1 : 0 ≤ (-CoxeterSystem.geometricRepresentation cs (cs.simple j) β) l :=
    ((Glue.mem_positiveRoots_iff cs _).mp hneg).2 l
  rw [Finsupp.neg_apply, Glue.simple_apply_apply_of_ne cs j β hl] at h1
  linarith [hnn l]

/-- from
`1 = B(β, β) = Σ_{k ∈ supp β} β_k B(α_k, β)` ((U)) some `k` in the support has `β_k B(α_k, β) > 0`, hence
`B(α_k, β) > 0` (`β_k ≥ 0`), and `σ(s_k) β ∈ Φ⁺` by (SP). -/
theorem exists_desc_step (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hne : ∀ k, β ≠ simpleRoot k) :
    ∃ j, β j ≠ 0 ∧ 0 < CoxeterMatrix.geometricForm M (simpleRoot j) β ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs := by
  obtain ⟨hroot, hnn⟩ := (Glue.mem_positiveRoots_iff cs β).mp hβ
  have h1 : CoxeterMatrix.geometricForm M β β = 1 := Glue.form_self_of_mem_roots cs hroot
  rw [Glue.form_eq_sum] at h1
  have hlt : ∑ k ∈ β.support, (0 : ℝ) <
      ∑ k ∈ β.support, β k * CoxeterMatrix.geometricForm M (simpleRoot k) β := by
    rw [h1, Finset.sum_const_zero]
    exact one_pos
  obtain ⟨k, hk, hpos⟩ := Finset.exists_lt_of_sum_lt hlt
  have hk0 : β k ≠ 0 := Finsupp.mem_support_iff.mp hk
  have hB : 0 < CoxeterMatrix.geometricForm M (simpleRoot k) β := by
    by_contra hle
    push Not at hle
    nlinarith [hnn k]
  exact ⟨k, hk0, hB, (Glue.simple_apply_mem_positiveRoots cs k hβ (hne k)).1⟩

/-- a property of vectors that holds at
every simple root and passes from `σ(s_j) β` to `β` along every descent step holds on `Φ⁺`. The measure is the
natural number `#{γ ∈ T : ht γ < ht β}` with `ht γ = Σ_i γ_i`: along a step `ht` drops by `2 B(α_j, β) > 0`, so
the measure drops strictly (strong induction on `ℕ`; no induction on `ℝ`). -/
theorem descent_induction [Fintype B] (cs : CoxeterSystem M W) (T : Finset (B →₀ ℝ))
    (hT : ∀ γ, γ ∈ T ↔ γ ∈ positiveRoots cs) (P : (B →₀ ℝ) → Prop)
    (hsimple : ∀ k, P (simpleRoot k))
    (hstep : ∀ β ∈ positiveRoots cs, ∀ j, β j ≠ 0 →
      0 < CoxeterMatrix.geometricForm M (simpleRoot j) β →
      CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs →
      P (CoxeterSystem.geometricRepresentation cs (cs.simple j) β) → P β) :
    ∀ β ∈ positiveRoots cs, P β := by
  classical
  suffices H : ∀ n : ℕ, ∀ β ∈ positiveRoots cs,
      (T.filter (fun γ => ∑ i, γ i < ∑ i, β i)).card = n → P β from
    fun β hβ => H _ β hβ rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih β hβ hn
  by_cases hs : ∃ k, β = simpleRoot k
  · obtain ⟨k, rfl⟩ := hs
    exact hsimple k
  · push Not at hs
    obtain ⟨j, hj, hB, hβ'⟩ := exists_desc_step cs hβ hs
    have hcoord : ∀ i, CoxeterSystem.geometricRepresentation cs (cs.simple j) β i =
        β i - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) β * simpleRoot j i := by
      intro i
      rw [Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have hsum1 : ∑ i, simpleRoot j i = 1 := by
      rw [Finset.sum_eq_single j (fun b _ hb => Glue.simpleRoot_apply_of_ne hb)
        (fun h => absurd (Finset.mem_univ j) h)]
      exact Glue.simpleRoot_apply_self j
    have hht : ∑ i, CoxeterSystem.geometricRepresentation cs (cs.simple j) β i < ∑ i, β i := by
      have h2 : ∑ i, CoxeterSystem.geometricRepresentation cs (cs.simple j) β i =
          ∑ i, β i - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) β * ∑ i, simpleRoot j i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [h2, hsum1]
      linarith
    refine hstep β hβ j hj hB hβ' (ih _ ?_ _ hβ' rfl)
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨CoxeterSystem.geometricRepresentation cs (cs.simple j) β, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨(hT _).mpr hβ', hht⟩
      · rw [Finset.mem_filter]
        exact fun h => lt_irrefl _ h.2
    · intro γ hγ
      rw [Finset.mem_filter] at hγ ⊢
      exact ⟨hγ.1, lt_trans hγ.2 hht⟩

/-- A coordinate that is nonzero in `σ(s_j) β` is nonzero in `β`, when `β_j ≠ 0` (only coordinate `j` moves). -/
theorem coord_ne_zero_of_simple_apply (cs : CoxeterSystem M W) {β : B →₀ ℝ} {j x : B} (hj : β j ≠ 0)
    (hx : CoxeterSystem.geometricRepresentation cs (cs.simple j) β x ≠ 0) : β x ≠ 0 := by
  by_cases hxj : x = j
  · rw [hxj]
    exact hj
  · rwa [Glue.simple_apply_apply_of_ne cs j β hxj] at hx

/-- `σ(w) α_j` for a word `w` in the letters of `J` and `j ∈ J` is supported in `J` (each `σ(s_i)`, `i ∈ J`,
changes only the coordinate `i`). -/
theorem support_wordProd_subset (cs : CoxeterSystem M W) {J : Set B} {j : B} (hj : j ∈ J) :
    ∀ ω : List B, (∀ i ∈ ω, i ∈ J) →
      ∀ i, CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) (simpleRoot j) i ≠ 0 → i ∈ J := by
  intro ω
  induction ω with
  | nil =>
    intro _ i hi
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply] at hi
    by_contra hiJ
    exact hi (Glue.simpleRoot_apply_of_ne (fun h => hiJ (by rw [h]; exact hj)))
  | cons a ω ih =>
    intro hω i hi
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply] at hi
    by_cases hia : i = a
    · rw [hia]
      exact hω a (List.mem_cons.mpr (Or.inl rfl))
    · rw [Glue.simple_apply_apply_of_ne cs a _ hia] at hi
      exact ih (fun x hx => hω x (List.mem_cons.mpr (Or.inr hx))) i hi

/-- A graph induced on a singleton is preconnected. -/
theorem induce_singleton_preconnected (G : SimpleGraph B) (j : B) :
    (G.induce ({j} : Set B)).Preconnected := by
  intro u v
  have huv : u = v :=
    Subtype.ext ((Set.mem_singleton_iff.mp u.2).trans (Set.mem_singleton_iff.mp v.2).symm)
  subst huv
  exact SimpleGraph.Reachable.refl _

/-- The support of a simple root induces a connected subgraph (it is `{k}`). -/
theorem connected_simpleRoot (k : B) :
    ((coxeterGraph M).induce ((simpleRoot k).support : Set B)).Connected := by
  have hs : ((simpleRoot k).support : Set B) = {k} := by
    have h : (simpleRoot k).support = {k} := Finsupp.support_single k one_ne_zero
    rw [h, Finset.coe_singleton]
  rw [hs, SimpleGraph.connected_iff]
  exact ⟨induce_singleton_preconnected _ k, ⟨⟨k, Set.mem_singleton k⟩⟩⟩

/-- if `β_j ≠ 0` and `β' = σ(s_j) β` has connected support, then so does
`β`. Either `β'_j ≠ 0` and the supports agree, or `β'_j = 0`, `supp β = supp β' ∪ {j}`, and `j` is adjacent to a
node of `supp β'` (otherwise `B(α_j, β') = 0`, `β = σ(s_j) β' = β'` and `β_j = 0`). -/
theorem connected_step (cs : CoxeterSystem M W) {β β' : B →₀ ℝ} {j : B} (hj : β j ≠ 0)
    (hβ' : CoxeterSystem.geometricRepresentation cs (cs.simple j) β = β')
    (hconn : ((coxeterGraph M).induce (β'.support : Set B)).Connected) :
    ((coxeterGraph M).induce (β.support : Set B)).Connected := by
  have hβ_eq : CoxeterSystem.geometricRepresentation cs (cs.simple j) β' = β := by
    rw [← hβ']
    exact Glue.simple_apply_simple_apply cs j β
  have hoff : ∀ x, x ≠ j → β' x = β x := fun x hx => by
    rw [← hβ']
    exact Glue.simple_apply_apply_of_ne cs j β hx
  by_cases h0 : β' j = 0
  · have hadj : ∃ k ∈ β'.support, (coxeterGraph M).Adj k j := by
      by_contra hno
      push Not at hno
      have hB0 : CoxeterMatrix.geometricForm M (simpleRoot j) β' = 0 := by
        rw [Glue.geometricForm_comm, Glue.form_eq_sum]
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hkj : k ≠ j := fun h => (Finsupp.mem_support_iff.mp hk) (by rw [h]; exact h0)
        rw [Glue.geometricForm_simpleRoot_of_not_adj hkj (hno k hk), mul_zero]
      have h1 := Glue.simple_apply_apply_self cs j β'
      rw [hβ_eq, h0, hB0] at h1
      exact hj (by linarith)
    obtain ⟨k, hk, hkj⟩ := hadj
    have hsupp : (β.support : Set B) = (β'.support : Set B) ∪ {j} := by
      ext x
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_union, Set.mem_singleton_iff]
      by_cases hx : x = j
      · rw [hx]
        exact ⟨fun _ => Or.inr rfl, fun _ => hj⟩
      · rw [hoff x hx]
        exact ⟨fun h => Or.inl h, fun h => h.resolve_right hx⟩
    rw [hsupp]
    exact SimpleGraph.connected_induce_union hconn.preconnected
      (induce_singleton_preconnected _ j) hk (Set.mem_singleton j) hkj
  · have hsupp : β.support = β'.support := by
      ext x
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_cases hx : x = j
      · rw [hx]
        exact ⟨fun _ => h0, fun _ => hj⟩
      · rw [hoff x hx]
    rw [hsupp]
    exact hconn

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` the set `Φ⁺` is finite. `μ(β) = #{γ ∈ Φ⁺ : ht γ < ht β}` (a natural number; `ht γ = ∑_i γ_i`) drops strictly along `desc_step`. -/
theorem positiveRoots_finite [Finite W] (cs : CoxeterSystem M W) : (positiveRoots cs).Finite := by
  have := Glue.finite_index cs
  refine (Set.finite_range (fun x : W × B =>
    CoxeterSystem.geometricRepresentation cs x.1 (simpleRoot x.2))).subset ?_
  rintro β ⟨⟨w, i, rfl⟩, -⟩
  exact ⟨(w, i), rfl⟩

/-- a positive root `β` that is not
simple has a coordinate `j` in its support with `B(α_j, β) > 0` (from `B(β, β) = 1`, (U), and `β ≥ 0`), and then
`σ(s_j) β = β - 2 B(α_j, β) α_j` is a positive root ((SP)): the height drops by `2 B(α_j, β) > 0` and the support
does not grow. -/
theorem desc_step (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hne : ∀ k, β ≠ simpleRoot k) :
    ∃ j, β j ≠ 0 ∧ 0 < CoxeterMatrix.geometricForm M (simpleRoot j) β ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs := by
  exact exists_desc_step cs hβ hne

/-- For finite `W`: every positive root `β` is
`σ(s_{j_1} ⋯ s_{j_m}) α_k` with every letter `j_l` and `k` in `supp β`. -/
theorem supp_desc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ positiveRoots cs, ∃ (l : List B) (k : B), (∀ j ∈ l, β j ≠ 0) ∧ β k ≠ 0 ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot k) = β := by
  have := Glue.finite_index cs
  have := Fintype.ofFinite B
  refine descent_induction cs (positiveRoots_finite cs).toFinset
    (fun γ => (positiveRoots_finite cs).mem_toFinset)
    (fun β => ∃ (l : List B) (k : B), (∀ j ∈ l, β j ≠ 0) ∧ β k ≠ 0 ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot k) = β) (fun k => ?_) ?_
  · refine ⟨[], k, fun j hj => by simp at hj, ?_, ?_⟩
    · rw [Glue.simpleRoot_apply_self]
      exact one_ne_zero
    · rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  · rintro β - j hj - - ⟨l, k, hl, hk, hw⟩
    refine ⟨j :: l, k, fun x hx => ?_, coord_ne_zero_of_simple_apply cs hj hk, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hj
      · exact coord_ne_zero_of_simple_apply cs hj (hl x hx)
    · rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply, hw,
        Glue.simple_apply_simple_apply]

/-- {beta in roots cs : supp beta in J} = {sigma(u) alpha_j : For finite `W` and every `J ⊆ B`: the roots
supported in `J` are exactly the `σ(u) α_j`, `u ∈ W_J`, `j ∈ J` (`Φ ∩ V_J = Φ_J`). -/
theorem supp_a [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} =
      {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J,
        CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β} := by
  ext β
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hβ, hJ⟩
    rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
    · obtain ⟨l, k, hl, hk, hw⟩ := supp_desc cs β ((Glue.mem_positiveRoots_iff cs β).mpr ⟨hβ, hnn⟩)
      exact ⟨cs.wordProd l, (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mpr
        ⟨l, fun i hi => hJ i (hl i hi), rfl⟩, k, hJ k hk, hw⟩
    · obtain ⟨l, k, hl, hk, hw⟩ := supp_desc cs (-β) (neg_mem_positiveRoots_of_nonpos cs hβ hnp)
      have hl' : ∀ i ∈ l, i ∈ J := by
        intro i hi
        have h := hl i hi
        rw [Finsupp.neg_apply, neg_ne_zero] at h
        exact hJ i h
      have hkJ : k ∈ J := by
        rw [Finsupp.neg_apply, neg_ne_zero] at hk
        exact hJ k hk
      refine ⟨cs.wordProd l * cs.simple k, Subgroup.mul_mem _
        ((Glue.mem_parabolic_iff_exists_wordProd_eq cs).mpr ⟨l, hl', rfl⟩)
        (Glue.simple_mem_parabolic cs hkJ), k, hkJ, ?_⟩
      rw [Glue.geometricRepresentation_mul_simple_simpleRoot, hw, neg_neg]
  · rintro ⟨u, hu, j, hj, rfl⟩
    refine ⟨⟨u, j, rfl⟩, ?_⟩
    obtain ⟨ω, hω, rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hu
    exact support_wordProd_subset cs hj ω hω

/-- For finite `W`: the support of every root induces a connected subgraph of the Coxeter graph
(Mathlib's `Connected` includes `Nonempty`). -/
theorem supp_b [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((coxeterGraph M).induce (β.support : Set B)).Connected := by
  have := Glue.finite_index cs
  have := Fintype.ofFinite B
  have hpos : ∀ β ∈ positiveRoots cs, ((coxeterGraph M).induce (β.support : Set B)).Connected :=
    descent_induction cs (positiveRoots_finite cs).toFinset
      (fun γ => (positiveRoots_finite cs).mem_toFinset)
      (fun β => ((coxeterGraph M).induce (β.support : Set B)).Connected)
      (fun k => connected_simpleRoot k)
      (fun _ _ _ hj _ _ hconn => connected_step cs hj rfl hconn)
  intro β hβ
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · exact hpos β ((Glue.mem_positiveRoots_iff cs β).mpr ⟨hβ, hnn⟩)
  · have h := hpos (-β) (neg_mem_positiveRoots_of_nonpos cs hβ hnp)
    rwa [Finsupp.support_neg] at h

/-- a root whose support is pairwise non-adjacent is `α_k` or `-α_k`. -/
theorem supp_c (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  intro β hβ hind
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · obtain ⟨k, hk⟩ := supp_c_pos cs ((Glue.mem_positiveRoots_iff cs β).mpr ⟨hβ, hnn⟩) hind
    exact ⟨k, Or.inl hk⟩
  · have hind' : ∀ i j, (-β) i ≠ 0 → (-β) j ≠ 0 → ¬ (coxeterGraph M).Adj i j := by
      intro i j hi hj
      rw [Finsupp.neg_apply, neg_ne_zero] at hi hj
      exact hind i j hi hj
    obtain ⟨k, hk⟩ := supp_c_pos cs (neg_mem_positiveRoots_of_nonpos cs hβ hnp) hind'
    refine ⟨k, Or.inr ?_⟩
    rw [← hk, neg_neg]

end Exports

end Supp

end F19
