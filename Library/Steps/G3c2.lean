/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G3c1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G3C2

open F26

/-- if `T` is empty (then `n = 2`), (a) and (b) hold for `T`. -/
def UNIT_G3C2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)), G3C.Hyp χ T →
      T = ∅ → G3C.Good χ e T

end G3C2

namespace HXG3C2Aux

open F26
open Classical

section Gen

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem simple_nonneg (i : B) : IsNonneg (simpleRoot i) := by
  intro j
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

theorem simple_pos (i : B) : simpleRoot i ∈ positiveRoots cs :=
  ⟨F26.Glue.simpleRoot_mem_roots cs i, simple_nonneg i⟩

theorem simple_coord (i j : B) : simpleRoot i j = if i = j then 1 else 0 := by
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem eq_smul_simple {β : B →₀ ℝ} (i : B) (hz : ∀ j, j ≠ i → β j = 0) : β = β i • simpleRoot i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [simple_coord]
  · simp [simple_coord, hz j hj, Ne.symm hj]

theorem not_basic_of_not_simple [Finite W] {Ψ : Set (B →₀ ℝ)} (hΨ : ∀ β ∈ positiveRoots cs, β ∈ Ψ)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) (hns : ∀ i, γ ≠ simpleRoot i) : ¬ G1.IsBasic cs Ψ γ := by
  rintro ⟨-, -, hnot⟩
  have hroot := hγ.1
  have hnonneg := hγ.2
  have hnorm := HXG1Aux.root_self hroot
  have hexp : CoxeterMatrix.geometricForm M γ γ =
      ∑ i, γ i * CoxeterMatrix.geometricForm M (simpleRoot i) γ := HXE1Aux.expandL γ γ
  obtain ⟨i, hi⟩ : ∃ i, 0 < γ i * CoxeterMatrix.geometricForm M (simpleRoot i) γ := by
    by_contra hcon
    push_neg at hcon
    have : ∑ i, γ i * CoxeterMatrix.geometricForm M (simpleRoot i) γ ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hcon i)
    linarith
  have hγi : 0 < γ i := by
    rcases (hnonneg i).lt_or_eq with h | h
    · exact h
    · rw [← h] at hi
      simp at hi
  have hg : 0 < CoxeterMatrix.geometricForm M (simpleRoot i) γ := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hαi : simpleRoot i ∈ roots cs := F26.Glue.simpleRoot_mem_roots cs i
  have hs : γ - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) γ) • simpleRoot i ∈ roots cs :=
    HXG1Aux.refl_root hαi hroot
  generalize ht : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) γ = t at hs
  have htpos : 0 < t := by rw [← ht]; linarith
  have hsnn : IsNonneg (γ - t • simpleRoot i) := by
    rcases HXG1Aux.pos_or_neg hs with h | h
    · exact h
    · exfalso
      have hz : ∀ j, j ≠ i → γ j = 0 := by
        intro j hj
        have h1 := h j
        have h2 := hnonneg j
        simp [simple_coord, Ne.symm hj] at h1
        linarith
      exact hns i (HXG1Aux.prop_eq hαi hroot hγi.le (eq_smul_simple i hz))
  have hsne : γ - t • simpleRoot i ≠ simpleRoot i := by
    intro h
    have : γ = (1 + t) • simpleRoot i := by
      calc γ = simpleRoot i + t • simpleRoot i := sub_eq_iff_eq_add.mp h
        _ = (1 + t) • simpleRoot i := by rw [add_smul, one_smul]
    exact hns i (HXG1Aux.prop_eq hαi hroot (by linarith) this)
  have hsγ : γ - t • simpleRoot i ≠ γ := by
    intro h
    have h2 : t • simpleRoot i = 0 := by
      have := congrArg (fun v => γ - v) h
      simpa using this
    have h3 := congrArg (fun v => v i) h2
    simp [simple_coord] at h3
    linarith
  apply hnot
  refine ⟨{γ - t • simpleRoot i, simpleRoot i}, fun β => if β = simpleRoot i then t else 1, ?_, ?_⟩
  · intro β hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl
    · exact ⟨hΨ _ ⟨hs, hsnn⟩, ⟨hs, hsnn⟩, hsγ, by simp [hsne]⟩
    · exact ⟨hΨ _ (simple_pos i), simple_pos i, (hns i).symm, by simp [htpos.le]⟩
  · rw [Finset.sum_pair hsne]
    simp [hsne]

theorem basic_simple [Finite W] {Ψ : Set (B →₀ ℝ)} (hΨ : ∀ β ∈ positiveRoots cs, β ∈ Ψ) (i : B) :
    G1.IsBasic cs Ψ (simpleRoot i) := by
  refine ⟨hΨ _ (simple_pos i), simple_pos i, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  have hcoord : ∀ j : B, simpleRoot i j = ∑ β ∈ T, c β * β j := by
    intro j
    have := congrArg (fun v => v j) hsum
    simpa [Finsupp.finsetSum_apply] using this
  have hi : (1 : ℝ) = ∑ β ∈ T, c β * β i := by
    rw [← hcoord i]; simp [simple_coord]
  obtain ⟨β, hβT, hβpos⟩ : ∃ β ∈ T, 0 < c β * β i := by
    by_contra hcon
    push_neg at hcon
    have : ∑ β ∈ T, c β * β i ≤ 0 := Finset.sum_nonpos hcon
    linarith
  have hcb := hT β hβT
  have hcpos : 0 < c β := by
    rcases hcb.2.2.2.lt_or_eq with h | h
    · exact h
    · rw [← h] at hβpos; simp at hβpos
  have hβ0 : ∀ j, j ≠ i → β j = 0 := by
    intro j hj
    have hj0 : (0 : ℝ) = ∑ x ∈ T, c x * x j := by
      rw [← hcoord j]; simp [simple_coord, Ne.symm hj]
    have hnn : ∀ x ∈ T, 0 ≤ c x * x j := fun x hx =>
      mul_nonneg (hT x hx).2.2.2 ((hT x hx).2.1.2 j)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hj0.symm β hβT
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hβeq : β = β i • simpleRoot i := eq_smul_simple i hβ0
  exact hcb.2.2.1 (HXG1Aux.prop_eq (F26.Glue.simpleRoot_mem_roots cs i) hcb.2.1.1
    (hcb.2.1.2 i) hβeq)

end Gen

section Swap

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (σ : B ≃ B) (hσ : ∀ a b, M (σ a) (σ b) = M a b)
include hσ

theorem form_swap (x y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.domLCongr (R := ℝ) σ x) (Finsupp.domLCongr (R := ℝ) σ y) =
      CoxeterMatrix.geometricForm M x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | single b s =>
      simp [CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, Finsupp.domLCongr_single, hσ]

theorem refl_swap (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple (σ i)) (Finsupp.domLCongr (R := ℝ) σ v) =
      Finsupp.domLCongr (R := ℝ) σ (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) := by
  rw [F26.Glue.geometricRepresentation_simple_apply, F26.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
  have h1 : Finsupp.domLCongr (R := ℝ) σ (simpleRoot i) = simpleRoot (σ i) := by
    simp [simpleRoot, Finsupp.domLCongr_single]
  rw [h1, ← h1, form_swap σ hσ]

theorem swap_roots [Finite W] {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    Finsupp.domLCongr (R := ℝ) σ γ ∈ roots cs := by
  have hf : M.IsLiftable (fun i => cs.simple (σ i)) := by
    intro i i'
    rw [← hσ i i']
    exact cs.simple_mul_simple_pow (σ i) (σ i')
  let φ : W →* W := cs.lift ⟨fun i => cs.simple (σ i), hf⟩
  have hφ : ∀ i, φ (cs.simple i) = cs.simple (σ i) := fun i => cs.lift_apply_simple hf i
  have key : ∀ (w : W) (v : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (φ w) (Finsupp.domLCongr (R := ℝ) σ v) =
      Finsupp.domLCongr (R := ℝ) σ (CoxeterSystem.geometricRepresentation cs w v) := by
    intro w
    induction w using cs.simple_induction with
    | simple i =>
      intro v
      rw [hφ]
      exact refl_swap σ hσ cs i v
    | one =>
      intro v
      simp
    | mul w1 w2 h1 h2 =>
      intro v
      rw [map_mul, F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply, h2, h1]
  obtain ⟨w, k, rfl⟩ := hγ
  refine ⟨φ w, σ k, ?_⟩
  have h1 : Finsupp.domLCongr (R := ℝ) σ (simpleRoot k) = simpleRoot (σ k) := by
    simp [simpleRoot, Finsupp.domLCongr_single]
  rw [← h1, key]

end Swap

end HXG3C2Aux

namespace HXG3C2Aux

open F26
open Classical

section Main

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem hF (χ' : F16.Bicolouring cs) (e : Bool) (γ b : B →₀ ℝ) :
    E1.formP M γ (E1.lamP χ' e b) = ∑ k, (if χ'.colour k = e then b k * γ k else -(b k * γ k)) := by
  rw [HXE1Aux.fsymm]
  exact HXE1Aux.lamPair χ' e b γ

theorem fo_simple (χ' : F16.Bicolouring cs) (e : Bool) (x y : B) (c : ℝ) :
    E1.formP M (simpleRoot x) (E1.lamP χ' e (c • simpleRoot y)) =
      if y = x then (if χ'.colour x = e then c else -c) else 0 := by
  rw [hF, Finset.sum_eq_single x]
  · by_cases hyx : y = x <;> by_cases hc : χ'.colour x = e <;> simp [simple_coord, hyx, hc]
  · intro k _ hk
    have : ¬ (x = k) := fun h => hk h.symm
    by_cases hc : χ'.colour k = e <;> simp [simple_coord, hc, this]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem single_mem_gammaC (χ' : F16.Bicolouring cs) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) :
    ({b} : Finset (B →₀ ℝ)) ∈ F16.gammaC χ' := by
  unfold F16.gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨by simpa using hb, ?_⟩
  intro a ha c hc hac
  simp only [Finset.mem_singleton] at ha hc
  exact absurd (ha.trans hc.symm) hac

theorem pos_mem_aPos {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs) : a ∈ F16.aPos cs :=
  (F16.CpfApi.mem_aPos cs a).2 (Or.inl ha)

theorem neg_simple_mem_aPos (y : B) : -simpleRoot y ∈ F16.aPos cs :=
  (F16.CpfApi.mem_aPos cs _).2 (Or.inr ⟨y, rfl⟩)

theorem labels_pair (χ' : F16.Bicolouring cs) (e : Bool) {x y : B} (hxy : x ≠ y) :
    ∃ b b' : B →₀ ℝ, b ∈ F16.aPos cs ∧ b' ∈ F16.aPos cs ∧
      E1.formP M (simpleRoot x) (E1.lamP χ' e b) = 0 ∧ E1.formP M (simpleRoot x) (E1.lamP χ' e b') = 0 ∧
      E1.formP M (simpleRoot y) (E1.lamP χ' e b) < 0 ∧ 0 < E1.formP M (simpleRoot y) (E1.lamP χ' e b') := by
  have hyx : ¬ (y = x) := fun h => hxy h.symm
  have hp : simpleRoot y ∈ F16.aPos cs := pos_mem_aPos (simple_pos y)
  have hn : -simpleRoot y ∈ F16.aPos cs := neg_simple_mem_aPos y
  by_cases hc : χ'.colour y = e
  · refine ⟨(-1 : ℝ) • simpleRoot y, (1 : ℝ) • simpleRoot y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hn
    · simpa using hp
    · rw [fo_simple]; simp [hyx]
    · rw [fo_simple]; simp [hyx]
    · rw [fo_simple]; simp [hc]
    · rw [fo_simple]; simp [hc]
  · refine ⟨(1 : ℝ) • simpleRoot y, (-1 : ℝ) • simpleRoot y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hp
    · simpa using hn
    · rw [fo_simple]; simp [hyx]
    · rw [fo_simple]; simp [hyx]
    · rw [fo_simple]; simp [hc]
    · rw [fo_simple]; simp [hc]

theorem bool_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

end Main

end HXG3C2Aux

theorem G3C2.unitProof_G3C2 : G3C2.UNIT_G3C2 := by
  classical
  intro B W _ M _ _ cs χ e T hHyp hT
  subst hT
  obtain ⟨h2, -, hcard⟩ := hHyp
  have hn : Fintype.card B = 2 := by
    simp only [Finset.card_empty] at hcard
    omega
  obtain ⟨a, d, had, huniv⟩ := (Finset.card_eq_two (s := (Finset.univ : Finset B))).1 (by rw [Finset.card_univ]; exact hn)
  have hall : ∀ x : B, x = a ∨ x = d := by
    intro x
    have : x ∈ (Finset.univ : Finset B) := Finset.mem_univ x
    rw [huniv] at this
    simpa using this
  have hPhi : G3.PhiS χ e (∅ : Finset (B →₀ ℝ)) = F26.roots cs := by
    ext x
    simp [G3.PhiS]
  have hΨ : ∀ β ∈ F26.positiveRoots cs, β ∈ F26.roots cs := fun β h => h.1
  have hins : ∀ b : B →₀ ℝ, (insert b (∅ : Finset (B →₀ ℝ))) = {b} := fun b => by simp
  have hmem : ∀ b : B →₀ ℝ, b ∈ F16.aPos cs → (insert b (∅ : Finset (B →₀ ℝ))) ∈ F16.gammaC (F26.Glue.toF16 χ) := by
    intro b hb
    rw [hins]
    exact HXG3C2Aux.single_mem_gammaC _ hb
  have hcard1 : ∀ b : B →₀ ℝ, (insert b (∅ : Finset (B →₀ ℝ))).card = Fintype.card B - 1 := by
    intro b
    rw [hins, Finset.card_singleton, hn]
  have hsimple : ∀ γ : B →₀ ℝ, G1.IsBasic cs (F26.roots cs) γ → ∃ i, γ = F26.simpleRoot i := by
    intro γ hγ
    by_contra hne
    push_neg at hne
    exact HXG3C2Aux.not_basic_of_not_simple hΨ (by obtain ⟨_, h, _⟩ := hγ; exact h) hne hγ
  unfold G3C.Good G3C.PartA G3C.PartB
  rw [hPhi]
  refine ⟨?_, ?_⟩
  · intro γ γm hγ hγm hne
    obtain ⟨x, rfl⟩ := hsimple γ hγ
    obtain ⟨y, rfl⟩ := hsimple γm hγm
    have hxy : x ≠ y := by
      intro h
      exact hne (by rw [h])
    obtain ⟨b, b', hb, hb', h1, h2', h3, h4⟩ := HXG3C2Aux.labels_pair (F26.Glue.toF16 χ) e hxy
    refine ⟨b, b', ?_, hcard1 b, ?_, hcard1 b', h1, h2', h3, h4⟩
    · exact hmem b hb
    · exact hmem b' hb'
  · rintro γ β₁ ⟨hγΨ, hγpos, hγnb⟩ ⟨hβ1b, β₂, hβ2b, hβne, hE⟩
    obtain ⟨c, rfl⟩ := hsimple β₁ hβ1b
    obtain ⟨d', rfl⟩ := hsimple β₂ hβ2b
    have hcd : c ≠ d' := fun h => hβne (by rw [h])
    have hall2 : ∀ x : B, x = c ∨ x = d' := by
      intro x
      by_contra hx
      push_neg at hx
      have h3 : ({x, c, d'} : Finset B).card = 3 :=
        Finset.card_eq_three.2 ⟨x, c, d', hx.1, hx.2, hcd, rfl⟩
      have := Finset.card_le_univ ({x, c, d'} : Finset B)
      omega
    have huniv2 : (Finset.univ : Finset B) = {c, d'} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall2 x
    have hcolc : (F26.Glue.toF16 χ).colour c = !e := by
      apply HXG3C2Aux.bool_ne
      intro hc
      have : E1.Eform (F26.Glue.toF16 χ) e (F26.simpleRoot d') (F26.simpleRoot c) = (F26.simpleRoot d') c :=
        HXE1Aux.partB3 (F26.Glue.toF16 χ) e c (F26.simpleRoot d') hc
      have h0 : (F26.simpleRoot d') c = 0 := by simp [HXG3C2Aux.simple_coord, Ne.symm hcd]
      rw [h0] at this
      linarith
    have hcold : (F26.Glue.toF16 χ).colour d' = e := by
      by_contra hc
      have hc' := HXG3C2Aux.bool_ne hc
      have : E1.Eform (F26.Glue.toF16 χ) e (F26.simpleRoot d') (F26.simpleRoot c) = (F26.simpleRoot c) d' :=
        HXE1Aux.partB1 (F26.Glue.toF16 χ) e d' (F26.simpleRoot c) hc'
      have h0 : (F26.simpleRoot c) d' = 0 := by simp [HXG3C2Aux.simple_coord, hcd]
      rw [h0] at this
      linarith
    have hcolc' : ¬ ((F26.Glue.toF16 χ).colour c = e) := by
      rw [hcolc]; cases e <;> simp
    obtain ⟨σ, hσc, hσd⟩ : ∃ σ : B ≃ B, σ c = d' ∧ σ d' = c :=
      ⟨Equiv.swap c d', Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩
    have hσ : ∀ x y : B, M (σ x) (σ y) = M x y := by
      intro x y
      rcases hall2 x with hx | hx <;> rcases hall2 y with hy | hy <;>
        simp [hx, hy, hσc, hσd, M.symmetric c d']
    have hsc : σ.symm c = d' := σ.symm_apply_eq.2 hσd.symm
    have hsd : σ.symm d' = c := σ.symm_apply_eq.2 hσc.symm
    have hroot : γ ∈ F26.roots cs := hγΨ
    have hbroot : Finsupp.domLCongr (R := ℝ) σ γ ∈ F26.roots cs := HXG3C2Aux.swap_roots σ hσ hroot
    have hbcoord : ∀ k, (Finsupp.domLCongr (R := ℝ) σ γ) k = γ (σ.symm k) := by
      intro k
      simp [Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]
    have hbnn : F26.IsNonneg (Finsupp.domLCongr (R := ℝ) σ γ) := by
      intro k
      rw [hbcoord]
      exact hγpos.2 _
    have hbc : (Finsupp.domLCongr (R := ℝ) σ γ) c = γ d' := by
      rw [hbcoord, hsc]
    have hbd : (Finsupp.domLCongr (R := ℝ) σ γ) d' = γ c := by
      rw [hbcoord, hsd]
    have hγd : 0 < γ d' := by
      rcases (hγpos.2 d').lt_or_eq with h | h
      · exact h
      · exfalso
        have hz : ∀ j, j ≠ c → γ j = 0 := by
          intro j hj
          rcases hall2 j with rfl | rfl
          · exact absurd rfl hj
          · exact h.symm
        have hγeq : γ = F26.simpleRoot c :=
          HXG1Aux.prop_eq (F26.Glue.simpleRoot_mem_roots cs c) hroot (hγpos.2 c)
            (HXG3C2Aux.eq_smul_simple c hz)
        exact hγnb (by rw [hγeq]; exact HXG3C2Aux.basic_simple hΨ c)
    refine ⟨Finsupp.domLCongr (R := ℝ) σ γ, ?_, ?_, ?_, ?_⟩
    · exact hmem _ (HXG3C2Aux.pos_mem_aPos ⟨hbroot, hbnn⟩)
    · exact hcard1 _
    · rw [HXG3C2Aux.hF, huniv2, Finset.sum_pair hcd]
      simp only [hcolc', hcold, if_false, if_true, hbc, hbd]
      ring
    · rw [HXG3C2Aux.hF, huniv2, Finset.sum_pair hcd]
      simp only [hbc, hbd]
      simp [HXG3C2Aux.simple_coord, hcolc', hcold, hcd, hγd]
