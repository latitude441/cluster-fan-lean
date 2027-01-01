/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G3c2
public import Library.Steps.G3c3
public import Library.Steps.G3c4
public import Library.Steps.W3
public import Library.Steps.E3a
public import Library.Steps.E1
public import Library.Steps.W6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G3A

def UNIT_G3A : Prop :=
  G3C1.UNIT_G3C1 → G3C2.UNIT_G3C2 → G3C3.UNIT_G3C3 →
    G3C4.UNIT_G3C4 → G3.UNIT_G3

end G3A

namespace HXG3Aux

open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

open G3C

/-- the label sets after `k` steps of `F', F, F', ...` (all labels together). -/
noncomputable def altSet (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (k : ℕ) : Finset (B →₀ ℝ) := by
  classical exact T.image (fun b => W6.altSeq (Glue.toF16 χ) e b k)

/-- T reaches a set containing a negative simple root after `k` steps. -/
def Reach (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (k : ℕ) : Prop :=
  ∃ i : B, -F16.simpleRoot i ∈ altSet χ e T k

theorem altSeq_succ (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (k : ℕ) :
    W6.altSeq (Glue.toF16 χ) e b (k + 1) = W6.altSeq (Glue.toF16 χ) (!e) (W6.Flab' (Glue.toF16 χ) e b) k := by
  induction k with
  | zero => simp [W6.altSeq]
  | succ k ih =>
    have h1 : W6.Flab' (Glue.toF16 χ) (!e) = W6.Flab (Glue.toF16 χ) e := by
      funext x; simp [W6.Flab', W6.Flab]
    have h2 : W6.Flab (Glue.toF16 χ) (!e) = W6.Flab' (Glue.toF16 χ) e := by
      funext x; simp [W6.Flab', W6.Flab]
    rw [W6.altSeq, ih, W6.altSeq]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, this, h1]
    · have : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, this, h2]

theorem reach_shift (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (k : ℕ) (h : Reach χ e T (k + 1)) :
    Reach χ (!e) (Fp χ e T) k := by
  classical
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  unfold altSet at hi ⊢
  unfold Fp
  rw [Finset.mem_image] at hi ⊢
  obtain ⟨b, hb, hbe⟩ := hi
  refine ⟨W6.Flab' (Glue.toF16 χ) e b, Finset.mem_image.2 ⟨b, hb, rfl⟩, ?_⟩
  rw [← altSeq_succ]; exact hbe

/-- F' of a cluster face is a cluster face with the same number of labels. -/
theorem fp_hyp (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (h : Hyp χ T) :
    Hyp χ (Fp χ e T) := by
  classical
  obtain ⟨h2, hT, hc⟩ := h
  have hTa : ∀ b ∈ T, b ∈ F16.aPos cs := fun b hb => (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) hb
  have hTc : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → F16.Compat (Glue.toF16 χ) a b := (Finset.mem_filter.1 hT).2
  have feq : ∀ b, W6.Flab' (Glue.toF16 χ) e b = F49.tauC (Glue.toF16 χ) e b :=
    HXW6Aux.flab'_eq (Glue.toF16 χ) e
  refine ⟨h2, ?_, ?_⟩
  · rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      unfold Fp at hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      rw [feq]; exact HXE3AAux.tau_mem _ e (hTa b hb)
    · intro a ha b hb hab
      unfold Fp at ha hb
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hb
      rw [feq, feq] at hab ⊢
      have : a0 ≠ b0 := fun h => hab (by rw [h])
      exact (HXE3AAux.tau_compat _ e (hTa a0 ha0) (hTa b0 hb0)).2 (hTc a0 ha0 b0 hb0 this)
  · unfold Fp
    rw [Finset.card_image_of_injOn]
    · exact hc
    · intro a ha b hb hab
      simp only [feq] at hab
      by_contra hne
      exact HXE3AAux.tau_ne _ e (hTa a (Finset.mem_coe.1 ha)) (hTa b (Finset.mem_coe.1 hb)) hne hab

/-- `c_{J'}` acting on `V` (`J'` = the class `!e`). -/
noncomputable abbrev cK (χ : Bicolouring cs) (e : Bool) : (B →₀ ℝ) → (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e))

theorem cK_sq (χ : Bicolouring cs) (e : Bool) :
    (Glue.toF16 χ).prod (!e) * (Glue.toF16 χ).prod (!e) = 1 :=
  F49.BaseApi.prod_mul_self16 cs (Glue.toF16 χ) (!e)

theorem form_fp (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs)
    (hnb : ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b = -F16.simpleRoot i) (γ : B →₀ ℝ) :
    E1.formP M γ (E1.lamP (Glue.toF16 χ) (!e) (W6.Flab' (Glue.toF16 χ) e b)) =
      E1.formP M (cK χ e γ) (E1.lamP (Glue.toF16 χ) e b) := by
  have h3 : W3.lamP (Glue.toF16 χ) e (W3.Flab' (Glue.toF16 χ) e b) =
      -cK χ e (W3.lamP (Glue.toF16 χ) e b) :=
    (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.2.1 b hb hnb
  have h4 : E1.lamP (Glue.toF16 χ) (!e) (W6.Flab' (Glue.toF16 χ) e b) =
      cK χ e (E1.lamP (Glue.toF16 χ) e b) := by
    rw [HXE1Aux.lamP_not]
    have h5 : E1.lamP (Glue.toF16 χ) e (W6.Flab' (Glue.toF16 χ) e b) =
        -cK χ e (E1.lamP (Glue.toF16 χ) e b) := h3
    rw [h5, neg_neg]
  rw [h4]
  exact (HXE1Aux.form_inv cs _ (cK_sq χ e) γ _).symm

/-- `Φ_{F'T}` for the exchanged pair is `c_{J'} Φ_T`, for a cluster face with no negative simple root. -/
theorem phi_fp (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hT : T ∈ F16.gammaC (Glue.toF16 χ))
    (hneg : ∀ i, -F16.simpleRoot i ∉ T) (γ : B →₀ ℝ) :
    γ ∈ G3.PhiS χ (!e) (Fp χ e T) ↔ cK χ e γ ∈ G3.PhiS χ e T := by
  classical
  have hTa : ∀ b ∈ T, b ∈ F16.aPos cs := fun b hb => (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) hb
  have hroot : γ ∈ roots cs ↔ cK χ e γ ∈ roots cs := by
    constructor
    · intro h; exact F26.Glue.geometricRepresentation_mem_roots cs _ h
    · intro h
      have e2 : F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)) (cK χ e γ) = γ := by
        have := (F16.Glue.geometricRepresentation_mul_apply cs ((Glue.toF16 χ).prod (!e))
          ((Glue.toF16 χ).prod (!e)) γ).symm
        rw [cK_sq, F16.Glue.geometricRepresentation_one_apply] at this
        exact this
      rw [← e2]
      exact F26.Glue.geometricRepresentation_mem_roots cs ((Glue.toF16 χ).prod (!e)) h
  have hnb : ∀ b ∈ T, ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b = -F16.simpleRoot i :=
    fun b hb ⟨i, _, hi⟩ => hneg i (hi ▸ hb)
  unfold G3.PhiS
  simp only [Set.mem_setOf_eq]
  rw [hroot]
  apply and_congr_right
  intro _
  constructor
  · intro H b hb
    rw [← form_fp χ e b (hTa b hb) (hnb b hb)]
    exact H _ (Finset.mem_image.2 ⟨b, hb, rfl⟩)
  · intro H b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [form_fp χ e b (hTa b hb) (hnb b hb)]
    exact H b hb

theorem case1 (c1 : G3C1.UNIT_G3C1) (n : ℕ) (IH : IHrank n) (hn : Fintype.card B = n) (χ : Bicolouring cs) (e : Bool)
    (T : Finset (B →₀ ℝ)) (h : Hyp χ T) (hneg : ∃ i, -F16.simpleRoot i ∈ T) : Good χ e T :=
  c1 B W M cs n IH hn χ e T h hneg

theorem case2 (c2 : G3C2.UNIT_G3C2) (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (h : Hyp χ T) (hT : T = ∅) :
    Good χ e T :=
  c2 B W M cs χ e T h hT

theorem case3 (c3 : G3C3.UNIT_G3C3) (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (h : Hyp χ T)
    (hneg : ∀ i, -F16.simpleRoot i ∉ T) (hne : T ≠ ∅)
    (hα : ∀ i, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (IH' : Good χ (!e) (Fp χ e T)) :
    Good χ e T :=
  c3 B W M cs χ e T h hneg hne hα IH'

theorem case4 (c4 : G3C4.UNIT_G3C4) (n : ℕ) (IH : IHrank n) (hn : Fintype.card B = n) (χ : Bicolouring cs) (e : Bool)
    (T : Finset (B →₀ ℝ)) (h : Hyp χ T) (hneg : ∀ i, -F16.simpleRoot i ∉ T) (hne : T ≠ ∅)
    (hα : ∃ i, χ.colour i = !e ∧ F16.simpleRoot i ∈ G3.PhiS χ e T) (IH' : Good χ (!e) (Fp χ e T)) :
    Good χ e T :=
  c4 B W M cs n IH hn χ e T h hneg hne hα IH'

theorem key (c1 : G3C1.UNIT_G3C1) (c3 : G3C3.UNIT_G3C3) (c4 : G3C4.UNIT_G3C4) (n : ℕ) (IH : IHrank n) (hn : Fintype.card B = n) (χ : Bicolouring cs) :
    ∀ (k : ℕ) (e : Bool) (T : Finset (B →₀ ℝ)), Hyp χ T → Reach χ e T k → Good χ e T := by
  intro k
  induction k with
  | zero =>
    intro e T h hr
    obtain ⟨i, hi⟩ := hr
    have : -F16.simpleRoot i ∈ T := by
      classical
      unfold altSet at hi
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hi
      simpa [W6.altSeq, ← hbe] using hb
    exact case1 c1 n IH hn χ e T h ⟨i, this⟩
  | succ k ihk =>
    intro e T h hr
    by_cases hneg : ∃ i, -F16.simpleRoot i ∈ T
    · exact case1 c1 n IH hn χ e T h hneg
    · push_neg at hneg
      have hne : T ≠ ∅ := by
        rintro rfl
        obtain ⟨i, hi⟩ := hr
        simp [altSet] at hi
      have h' := fp_hyp χ e T h
      have IH' : Good χ (!e) (Fp χ e T) := ihk (!e) (Fp χ e T) h' (reach_shift χ e T k hr)
      by_cases hα : ∃ i, χ.colour i = !e ∧ F16.simpleRoot i ∈ G3.PhiS χ e T
      · exact case4 c4 n IH hn χ e T h hneg hne hα IH'
      · push_neg at hα
        exact case3 c3 χ e T h hneg hne hα IH'

end HXG3Aux

open G3C HXG3Aux in
theorem G3A.unitProof_G3A : G3A.UNIT_G3A := by
  intro c1 c2 c3 c4
  have main : ∀ n : ℕ, IHrank n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro B' W' _ M' _ _ cs' χ' e' T' hlt h2 hT hcard
      have IH : IHrank (Fintype.card B') := fun B'' W'' _ M'' _ _ cs'' χ'' e'' T'' hlt'' h2'' hT'' hc'' =>
        ihn _ hlt B'' W'' M'' cs'' χ'' e'' T'' (lt_of_lt_of_le hlt'' le_rfl) h2'' hT'' hc''
      have hh : Hyp χ' T' := ⟨h2, hT, hcard⟩
      by_cases hemp : T' = ∅
      · exact case2 c2 χ' e' T' hh hemp
      · classical
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hemp
        have hbm : b ∈ F16.aPos cs' := by
          have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) hb
          exact this
        obtain ⟨m, i, hmi⟩ := W6.unitProof_W6 B' W' M' cs' (F26.Glue.toF16 χ') e' b hbm
        exact key c1 c3 c4 (Fintype.card B') IH rfl χ' m e' T' hh ⟨i, Finset.mem_image.2 ⟨b, hb, hmi⟩⟩
  intro B W _ M _ _ cs χ e T h2 hT hcard
  exact main (Fintype.card B + 1) B W M cs χ e T (Nat.lt_succ_self _) h2 hT hcard
