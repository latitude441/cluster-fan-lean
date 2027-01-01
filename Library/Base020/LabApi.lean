/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Basic
public import Library.Base020.Glue
public import Library.Base020.TauApi
public import Library.Base020.L0Api
public import Library.Base020.PathApi
public import Library.Base020.OrbApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F20

namespace LabApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- [lab-1] `0 < h` for finite `W`. -/
theorem order_pos [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    0 < χ.order := by
  unfold Bicolouring.order
  exact orderOf_pos _

theorem not_isNonneg_negSimple (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have h1 := h i
  rw [Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h1
  linarith

/-- `α_j` is nonnegative. -/
theorem isNonneg_simpleRoot (j : B) : IsNonneg (simpleRoot j) := by
  intro l
  classical
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_refl 0

/-- `α_j ≠ -α_i`. -/
theorem simpleRoot_ne_neg (i j : B) : simpleRoot j ≠ -simpleRoot i := by
  intro h
  exact not_isNonneg_negSimple i (h ▸ isNonneg_simpleRoot j)

/-- [lab-2] On `Φ_{≥-1}` the label map of `F` is `τ_{F.colour}` (`TauApi.tau_eq`). -/
theorem Flab_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (a : B →₀ ℝ) (ha : a ∈ aPos cs) : Flab χ F a = tauC χ F.colour a := by
  cases F
  · exact (TauApi.tau_eq cs χ).1 a
  · exact (TauApi.tau_eq cs χ).2.2.1 a ha

theorem step_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_right (show ¬ ((k + 1) % 2 = 0) by omega), ite_eq_left h]
  · rw [ite_eq_left (show (k + 1) % 2 = 0 by omega), ite_eq_right (show ¬ (k % 2 = 0) by omega), Bool.not_not]

/-- [lab-3] For `h = r + r` (so `L = r + 1`): the step colour `e_r(t)` at the middle is `F.colour` iff `t` has the
colour `κ(F)`. -/
theorem step_eq_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (r : ℕ)
    (hr : χ.order = r + r) (t : B) :
    (if r % 2 = 0 then χ.colour t else !χ.colour t) = F.colour ↔ χ.colour t = kapF χ F := by
  unfold kapF
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have h1 : (χ.order + 2) / 2 % 2 = 1 := by omega
    rw [ite_eq_left h, ite_eq_left h1]
  · have h1 : ¬ ((χ.order + 2) / 2 % 2 = 1) := by omega
    have h2 : ¬ (r % 2 = 0) := by omega
    rw [ite_eq_right h2, ite_eq_right h1]
    generalize χ.colour t = x
    generalize F.colour = y
    cases x <;> cases y <;> decide

/-- `τ_{colour i}` sends `-α_i` to `α_i` (`TauApi.qWalk_one`: `q_2(i) = α_i`). -/
theorem tauC_negSimple_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    tauC χ (χ.colour i) (-simpleRoot i) = simpleRoot i := by
  have h := TauApi.qWalk_one cs χ i
  have h0 : qWalk χ i 1 = tauC χ (if 0 % 2 = 0 then χ.colour i else !χ.colour i) (-simpleRoot i) := rfl
  rw [h0, ite_eq_left (Nat.zero_mod 2)] at h
  exact h

theorem tauC_negSimple_ne [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B)
    (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [ite_eq_left ⟨i, hi, rfl⟩]

/-- One step of a walk: `τ_e` moves `qWalk χ t (k + 1)` forward if `e` is the step colour at `k + 1`, and
backward otherwise (`TauApi.qWalk_back`; relative to (HSC)). -/
theorem tauC_qWalk_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (e : Bool) (t : B) (k : ℕ) :
    (e = (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) →
        tauC χ e (qWalk χ t (k + 1)) = qWalk χ t (k + 1 + 1)) ∧
      (e ≠ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) →
        tauC χ e (qWalk χ t (k + 1)) = qWalk χ t k) := by
  constructor
  · intro he
    rw [he]
    rfl
  · intro he
    rw [step_succ (χ.colour t) k] at he
    have he' : e = (if k % 2 = 0 then χ.colour t else !χ.colour t) := by
      revert he
      generalize (if k % 2 = 0 then χ.colour t else !χ.colour t) = x
      cases e <;> cases x <;> decide
    rw [he']
    exact TauApi.qWalk_back cs χ hSC t k

/-- `q_{h+2-k}(t) = q_{k+1}(ι t)` for `k ≤ h + 1` (`PathApi.twPath_b` at `j = k + 1`). -/
theorem twPath_b' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) (k : ℕ) (hk : k ≤ χ.order + 1) :
    qWalk χ t (χ.order + 1 - k) = qWalk χ (opp cs Set.univ t) k := by
  have h := PathApi.twPath_b cs hirr χ hRED hSC t (k + 1) (by omega) (by omega)
  rw [show χ.order + 3 - (k + 1) - 1 = χ.order + 1 - k by omega, show k + 1 - 1 = k by omega] at h
  exact h

theorem qWalk_eq_iff' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t t' : B) (k l : ℕ) (hk : k ≤ χ.order + 1)
    (hl : l ≤ χ.order + 1) :
    qWalk χ t k = qWalk χ t' l ↔
      (t' = t ∧ k = l) ∨ (t' = opp cs Set.univ t ∧ k + l = χ.order + 1) := by
  have h := OrbApi.qWalk_eq_iff cs hirr χ hRED hSC t t' (k + 1) (l + 1) (by omega) (by omega) (by omega)
    (by omega)
  rw [show k + 1 - 1 = k by omega, show l + 1 - 1 = l by omega] at h
  rw [h]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩

/-- `t ↦ q_L(t)` is injective (`2 L - 2 ≠ h + 1`; for every `h`). -/
theorem qMid_injective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    Function.Injective (qMid χ) := by
  intro t t' heq
  have h := (qWalk_eq_iff' cs hirr χ hRED hSC t t' ((χ.order + 2) / 2 - 1) ((χ.order + 2) / 2 - 1)
    (by omega) (by omega)).1 heq
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1.symm
  · omega

/-- `q_L(t)` is a positive root when `h` is even (`PathApi.path_P` at `j = L`, `2 ≤ L ≤ h + 1`). -/
theorem qMid_mem_positiveRoots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (heven : Even χ.order) (t : B) :
    qMid χ t ∈ positiveRoots cs := by
  obtain ⟨r, hr⟩ := heven
  have hpos := order_pos χ
  exact (PathApi.path_P cs hirr χ hRED hSC t).1 ((χ.order + 2) / 2) (by omega) (by omega)

/-- BCH (ii), `F`-part: `F q_L(t) = q_L(ι t)` for `t` of colour `κ(F)` (`h` even). -/
theorem Flab_qMid [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (heven : Even χ.order) (F : Refl) (t : B)
    (ht : χ.colour t = kapF χ F) :
    Flab χ F (qMid χ t) = qMid χ (opp cs Set.univ t) := by
  obtain ⟨r, hr⟩ := heven
  have hk : (χ.order + 2) / 2 - 1 = r := by omega
  unfold qMid
  rw [hk, Flab_eq cs χ F _ (TauApi.qWalk_mem_aPos cs χ hSC t r), ← (step_eq_iff χ F r hr t).2 ht]
  show qWalk χ t (r + 1) = _
  rw [← twPath_b' cs hirr χ hRED hSC t r (by omega)]
  congr 1
  omega

/-- BCH (iv): `Mid_F` is pairwise compatible (`OrbApi.Rphi_lockstep` at `k = L - 1` for two starts of colour
`κ(F)`). -/
theorem midF_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (F : Refl) :
    ∀ a ∈ midF χ F, ∀ b ∈ midF χ F, a ≠ b → Compat χ a b := by
  intro a ha b hb hab
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨t', ht', rfl⟩ := hb
  have ht1 : χ.colour t = kapF χ F := ht
  have ht1' : χ.colour t' = kapF χ F := ht'
  have htt : t ≠ t' := fun h => hab (h ▸ rfl)
  have hcol : χ.colour t' = χ.colour t := ht1'.trans ht1.symm
  obtain ⟨n, hn⟩ := OrbApi.Rphi_lockstep cs hirr χ hRED hSC t t' hcol ((χ.order + 2) / 2 - 1) (by omega)
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨n, t, h1, ?_⟩
    rw [show (Rphi χ)^[n] (qMid χ t') = -simpleRoot t' from h2, Finsupp.neg_apply, simpleRoot,
      Finsupp.single_eq_of_ne htt, neg_zero]
  · refine ⟨n, opp cs Set.univ t, h1, ?_⟩
    have hι : opp cs Set.univ t ≠ opp cs Set.univ t' := fun h =>
      htt ((Glue.opp_univ_involutive cs).1.injective h)
    rw [show (Rphi χ)^[n] (qMid χ t') = -simpleRoot (opp cs Set.univ t') from h2, Finsupp.neg_apply,
      simpleRoot, Finsupp.single_eq_of_ne hι, neg_zero]

/-- a fixed negative simple label lies in `A^θ_F`. -/
theorem twLabels_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (F : Refl) (i : B)
    (hfix : tauC χ F.colour (thetaV θ (-simpleRoot i)) = -simpleRoot i) :
    -simpleRoot i ∈ Aset χ θ F := by
  rw [map_neg, Glue.thetaV_simpleRoot] at hfix
  by_cases hc : χ.colour i = F.colour
  · have hc' : χ.colour (θ i) = F.colour := by rw [hχ]; exact hc
    rw [← hc', tauC_negSimple_self cs χ (θ i)] at hfix
    exact absurd hfix (simpleRoot_ne_neg i (θ i))
  · have hc' : χ.colour (θ i) ≠ F.colour := by rw [hχ]; exact hc
    rw [tauC_negSimple_ne χ F.colour (θ i) hc'] at hfix
    have hθ : θ i = i := by
      have h1 := neg_inj.mp hfix
      unfold simpleRoot at h1
      exact (Finsupp.single_left_inj one_ne_zero).mp h1
    have hc2 : χ.colour i = !F.colour := by
      revert hc
      generalize χ.colour i = x
      generalize F.colour = y
      cases x <;> cases y <;> decide
    simp only [Aset, Set.mem_ofPred_eq]
    exact ⟨i, hc2, hθ, rfl⟩

/-- a fixed positive label lies in `B^θ_F` (`PathApi.walk_cover`, `OrbApi.qWalk_eq_iff`). -/
theorem twLabels_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (F : Refl) (a : B →₀ ℝ) (ha : a ∈ aPos cs) (hpos : a ∈ positiveRoots cs)
    (hfix : tauC χ F.colour (thetaV θ a) = a) : a ∈ Bset χ θ F := by
  obtain ⟨t, j, hj1, hj2, rfl⟩ := PathApi.walk_cover cs hirr χ hRED hSC a ha
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hpos hfix ⊢
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact not_isNonneg_negSimple t hpos.2
  have hkh : k ≠ χ.order + 1 := by
    rintro rfl
    have h1 := (PathApi.path_P cs hirr χ hRED hSC t).2
    rw [show χ.order + 2 - 1 = χ.order + 1 by omega] at h1
    rw [h1] at hpos
    exact not_isNonneg_negSimple _ hpos.2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [L0Api.twPath_a cs χ θ hM hχ t (m + 1)] at hfix
  have hcolθ : χ.colour (θ t) = χ.colour t := hχ t
  have hcolι := (PathApi.path_COR cs hirr χ).2.1
  by_cases he : F.colour = (if (m + 1) % 2 = 0 then χ.colour (θ t) else !χ.colour (θ t))
  · -- forward step: `τ_f q_{m+2}(θ t) = q_{m+3}(θ t)`, so `h = 2 (m + 1)`, `θ t = ι t`, `a = q_L(t)`
    rw [(tauC_qWalk_step cs χ hSC F.colour (θ t) m).1 he] at hfix
    have h := (qWalk_eq_iff' cs hirr χ hRED hSC t (θ t) (m + 1) (m + 1 + 1) (by omega) (by omega)).1
      hfix.symm
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · omega
    · have hr : χ.order = (m + 1) + (m + 1) := by omega
      unfold Bset
      rw [ite_eq_left (show χ.order % 2 = 0 by omega)]
      refine ⟨t, ⟨?_, h1⟩, ?_⟩
      · apply (step_eq_iff χ F (m + 1) hr t).1
        rw [he, hcolθ]
      · show qWalk χ t ((χ.order + 2) / 2 - 1) = qWalk χ t (m + 1)
        congr 1
        omega
  · -- backward step: `τ_f q_{m+2}(θ t) = q_{m+1}(θ t)`, so `h = 2 m`, `θ t = ι t`, `a = q_{L+1}(t) = q_L(ι t)`
    rw [(tauC_qWalk_step cs χ hSC F.colour (θ t) m).2 he] at hfix
    have h := (qWalk_eq_iff' cs hirr χ hRED hSC t (θ t) (m + 1) m (by omega) (by omega)).1 hfix.symm
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · omega
    · have hr : χ.order = m + m := by omega
      have heven : Even χ.order := ⟨m, hr⟩
      unfold Bset
      rw [ite_eq_left (show χ.order % 2 = 0 by omega)]
      refine ⟨opp cs Set.univ t, ⟨?_, ?_⟩, ?_⟩
      · apply (step_eq_iff χ F m hr _).1
        rw [hcolι.1 heven, ← hcolθ]
        rw [step_succ (χ.colour (θ t)) m] at he
        revert he
        generalize (if m % 2 = 0 then χ.colour (θ t) else !χ.colour (θ t)) = x
        generalize F.colour = y
        cases x <;> cases y <;> decide
      · rw [← (L0Api.lemma0_w0 cs θ hM).2, h1]
      · show qWalk χ (opp cs Set.univ t) ((χ.order + 2) / 2 - 1) = qWalk χ t (m + 1)
        rw [show (χ.order + 2) / 2 - 1 = m by omega, ← twPath_b' cs hirr χ hRED hSC t m (by omega)]
        congr 1
        omega

/-- every label of `B^θ_F` is fixed by `τ_f ∘ θ`. -/
theorem twLabels_B_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (F : Refl) (a : B →₀ ℝ) (hB : a ∈ Bset χ θ F) : tauC χ F.colour (thetaV θ a) = a := by
  unfold Bset at hB
  split_ifs at hB with h0
  · obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hB
    obtain ⟨r, hr⟩ : ∃ r, χ.order = r + r := ⟨χ.order / 2, by omega⟩
    show tauC χ F.colour (thetaV θ (qWalk χ s ((χ.order + 2) / 2 - 1))) = qWalk χ s ((χ.order + 2) / 2 - 1)
    rw [show (χ.order + 2) / 2 - 1 = r by omega, L0Api.twPath_a cs χ θ hM hχ s r, hs2,
      ← twPath_b' cs hirr χ hRED hSC s r (by omega), show χ.order + 1 - r = r + 1 by omega,
      ← (step_eq_iff χ F r hr s).2 hs1]
    exact TauApi.qWalk_back cs χ hSC s r
  · exact absurd hB (Set.notMem_empty a)

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for `σ = F θ` (`θ` colour-preserving,
any order; `F ∈ {S, SR}`), the almost positive roots `a` with `σ a = a` are exactly `A^θ_F ∪ B^θ_F` (`A^θ_F`: the
sign `+1` labels, `B^θ_F`: the sign `-1` labels). -/
theorem twLabels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (F : Refl) :
    ∀ a ∈ aPos cs, (Flab χ F (thetaV θ a) = a ↔ a ∈ Aset χ θ F ∪ Bset χ θ F) := by
  intro a ha
  have hθa : thetaV θ a ∈ aPos cs := by
    have h1 := (L0Api.lemma0_stable cs χ θ hM hχ).1
    have h2 : thetaV θ a ∈ (aPos cs : Set (B →₀ ℝ)) := by
      rw [← h1]
      exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
    exact Finset.mem_coe.mp h2
  rw [Flab_eq cs χ F _ hθa]
  constructor
  · intro hfix
    rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
    · exact Set.mem_union_right _ (twLabels_pos cs hirr χ hRED hSC θ hM hχ F a ha hpos hfix)
    · exact Set.mem_union_left _ (twLabels_neg cs χ θ hχ F i hfix)
  · rintro (hA | hB)
    · obtain ⟨i, hi1, hi2, rfl⟩ := hA
      rw [map_neg, Glue.thetaV_simpleRoot, hi2]
      exact tauC_negSimple_ne χ F.colour i (by rw [hi1]; exact Bool.not_ne_self _)
    · exact twLabels_B_fix cs hirr χ hRED hSC θ hM hχ F a hB

/-- `h` even): the SIX conjuncts
of the theorem of record `bch` other than (iii), in the library's order (`VecApi.bch_xv` is (iii)). -/
theorem bch_comb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (F : Refl) :
    Set.InjOn (qMid χ) {t | χ.colour t = kapF χ F} ∧
      (midF χ F).ncard = (Finset.univ.filter fun t => χ.colour t = kapF χ F).card ∧
      midF χ F ⊆ positiveRoots cs ∧
      (∀ t, χ.colour t = kapF χ F → Flab χ F (qMid χ t) = qMid χ (opp cs Set.univ t)) ∧
      (∀ a ∈ midF χ F, ∀ b ∈ midF χ F, a ≠ b → Compat χ a b) ∧
      Set.InjOn (mF χ F) {t | χ.colour t = kapF χ F} := by
  have hinj := qMid_injective cs hirr χ hRED hSC
  have hinjOn : Set.InjOn (qMid χ) {t | χ.colour t = kapF χ F} := hinj.injOn
  refine ⟨hinjOn, ?_, ?_, ?_, midF_compat cs hirr χ hRED hSC F, ?_⟩
  · unfold midF
    rw [hinjOn.ncard_image, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  · rintro a ⟨t, _, rfl⟩
    exact qMid_mem_positiveRoots cs hirr χ hRED hSC heven t
  · intro t ht
    exact Flab_qMid cs hirr χ hRED hSC heven F t ht
  · cases F
    · intro s _ s' _ h
      have h' : qMid χ (opp cs Set.univ s) = qMid χ (opp cs Set.univ s') := h
      exact (Glue.opp_univ_involutive cs).1.injective (hinj h')
    · intro s _ s' _ h
      have h' : qMid χ s = qMid χ s' := h
      exact hinj h'

/-- `h` even): `B^θ_F = m_F '' J_B^θ(F)` with
`J_B^θ(F) = {s ∈ κ(F) : θ s = ι s}`. -/
theorem bch_theta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (F : Refl) :
    (∀ t, thetaV θ (qMid χ t) = qMid χ (θ t)) ∧
      Bset χ θ F = mF χ F '' {s | χ.colour s = kapF χ F ∧ θ s = opp cs Set.univ s} := by
  refine ⟨fun t => L0Api.twPath_a cs χ θ hM hχ t ((χ.order + 2) / 2 - 1), ?_⟩
  have h0 : χ.order % 2 = 0 := Nat.even_iff.mp heven
  have hcol := (PathApi.path_COR cs hirr χ).2.1.mp heven
  have hinv := (Glue.opp_univ_involutive cs).1
  have hw0 := (L0Api.lemma0_w0 cs θ hM).2
  unfold Bset
  rw [ite_eq_left h0]
  cases F
  · ext a
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨opp cs Set.univ t, ⟨?_, ?_⟩, ?_⟩
      · rw [hcol]
        exact ht1
      · rw [← hw0, ht2]
      · show qMid χ (opp cs Set.univ (opp cs Set.univ t)) = qMid χ t
        rw [hinv t]
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨opp cs Set.univ s, ⟨?_, ?_⟩, rfl⟩
      · rw [hcol]
        exact hs1
      · rw [← hw0, hs2]
  · rfl

end Exports

end LabApi

end F20
