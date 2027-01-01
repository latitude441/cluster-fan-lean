/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E3A

open F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The map `F` of the labels for `J` = the class `e`: `F b = b` if `b = -α_j` with `j ∈ J`, and `F b = c_{J'} b`
otherwise (`c_{J'} = χ.prod (!e)`). -/
noncomputable def Flab [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j then b
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) b

open Classical in
/-- The map `F'` of the labels for `J` = the class `e`: `F' b = b` if `b = -α_i` with `i ∈ J'`, and `F' b = c_J b`
otherwise (`c_J = χ.prod e`). -/
noncomputable def Flab' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i : B, χ.colour i = !e ∧ b = -simpleRoot i then b
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) b

/-- A compatibility relation for the pair `(J, J')`, `J` = the class `e` (Part I, Section 1): -/
def IsCompatRel [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)
    (r : (B →₀ ℝ) → (B →₀ ℝ) → Prop) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (r a b ↔ r b a)) ∧
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (r (Flab χ e a) (Flab χ e b) ↔ r a b)) ∧
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (r (Flab' χ e a) (Flab' χ e b) ↔ r a b)) ∧
  (∀ (i : B), ∀ b ∈ aPos cs, b ≠ -simpleRoot i → (r (-simpleRoot i) b ↔ b i = 0))

end Defs

/-- for every finite Coxeter system (irreducible or not), every colouring and both
orders of the pair, there is exactly one compatibility relation: -/
def UNIT_E3A : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    IsCompatRel χ e (fun a b => F16.Compat χ a b) ∧
    ∀ r : (B →₀ ℝ) → (B →₀ ℝ) → Prop, IsCompatRel χ e r →
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (r a b ↔ F16.Compat χ a b)

end E3A

namespace HXE3AAux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem flab_eq (e : Bool) (b : B →₀ ℝ) : E3A.Flab χ e b = F49.tauC χ (!e) b := by
  unfold E3A.Flab F49.tauC
  have hc : (∃ j : B, χ.colour j = e ∧ b = -simpleRoot j) ↔ (∃ i : B, χ.colour i ≠ !e ∧ b = -simpleRoot i) := by
    constructor
    · rintro ⟨j, hj, hb⟩
      exact ⟨j, by rw [hj]; cases e <;> decide, hb⟩
    · rintro ⟨j, hj, hb⟩
      refine ⟨j, ?_, hb⟩
      cases h : χ.colour j <;> cases e <;> simp_all
  by_cases h : ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem flab'_eq (e : Bool) (b : B →₀ ℝ) : E3A.Flab' χ e b = F49.tauC χ e b := by
  unfold E3A.Flab' F49.tauC
  have hc : (∃ j : B, χ.colour j = !e ∧ b = -simpleRoot j) ↔ (∃ i : B, χ.colour i ≠ e ∧ b = -simpleRoot i) := by
    constructor
    · rintro ⟨j, hj, hb⟩
      exact ⟨j, by rw [hj]; cases e <;> decide, hb⟩
    · rintro ⟨j, hj, hb⟩
      refine ⟨j, ?_, hb⟩
      cases h : χ.colour j <;> cases e <;> simp_all
  by_cases h : ∃ j : B, χ.colour j = !e ∧ b = -simpleRoot j
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem tau_mem (e : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : F49.tauC χ e a ∈ aPos cs :=
  (F49.BaseApi.tau_aPos16 cs χ).1 e a ha

theorem tau_ne (e : Bool) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    F49.tauC χ e a ≠ F49.tauC χ e b := by
  intro h
  apply hab
  have h1 := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e a ha
  have h2 := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e b hb
  rw [← h1, ← h2, h]

theorem compat_iff (a b : B →₀ ℝ) (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ a b ↔ (F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) a b = 0 ∧ a ≠ b) :=
  F49.C1Api.compat_iff_fzDC cs χ ⟨χ.colour, χ.comm⟩ rfl a ha b hb

theorem tau_compat (e : Bool) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ (F49.tauC χ e a) (F49.tauC χ e b) ↔ Compat χ a b := by
  let χ26 : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hta := tau_mem χ e ha
  have htb := tau_mem χ e hb
  rw [compat_iff χ _ _ hta htb, compat_iff χ _ _ ha hb]
  have hfz : F26.fzDC χ26 (F49.tauC χ e a) (F49.tauC χ e b) = F26.fzDC χ26 a b :=
    (F26.hfz_fzDC cs χ26).2.2 e a ha b hb
  have hinj : F49.tauC χ e a ≠ F49.tauC χ e b ↔ a ≠ b := by
    constructor
    · intro h hab
      exact h (by rw [hab])
    · exact tau_ne χ e ha hb
  rw [hfz, hinj]

theorem neg_mem (i : B) : -simpleRoot i ∈ aPos cs := by
  classical
  unfold F16.aPos
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem coeff_nonneg (i : B) {b : B →₀ ℝ} (hb : b ∈ aPos cs) (hne : b ≠ -simpleRoot i) : 0 ≤ b i := by
  classical
  unfold F16.aPos at hb
  rcases Finset.mem_union.mp hb with h | h
  · exact (Finset.mem_filter.mp h).2 i
  · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h
    have hli : l ≠ i := by
      intro h'
      exact hne (by rw [h'])
    simp [F16.simpleRoot, Finsupp.single_apply, hli]

/-- The library's relation is a compatibility relation. -/
theorem exists_part (e : Bool) : E3A.IsCompatRel χ e (fun a b => Compat χ a b) := by
  let χ26 : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  refine ⟨fun a ha b hb _ => ?_, fun a ha b hb _ => ?_, fun a ha b hb _ => ?_, fun i b hb hne => ?_⟩
  · show Compat χ a b ↔ Compat χ b a
    rw [compat_iff χ _ _ ha hb, compat_iff χ _ _ hb ha]
    rw [(F26.hfz_fzDC cs χ26).2.1 a ha b hb]
    exact ⟨fun h => ⟨h.1, Ne.symm h.2⟩, fun h => ⟨h.1, Ne.symm h.2⟩⟩
  · simp only
    rw [flab_eq, flab_eq]
    exact tau_compat χ (!e) ha hb
  · simp only
    rw [flab'_eq, flab'_eq]
    exact tau_compat χ e ha hb
  · simp only
    rw [compat_iff χ _ _ (neg_mem i) hb]
    have h1 : F26.fzDC χ26 (-simpleRoot i) b = max (b i) 0 := (F26.hfz_fzDC cs χ26).1 i b hb
    rw [h1]
    have h0 := coeff_nonneg i hb hne
    constructor
    · rintro ⟨h, _⟩
      have := le_max_left (b i) 0
      linarith [max_eq_left h0]
    · intro h
      refine ⟨by rw [h]; simp, Ne.symm hne⟩

/-- Invariance under `R = τ_b τ_w` of any compatibility relation. -/
theorem rot_step (e : Bool) (r : (B →₀ ℝ) → (B →₀ ℝ) → Prop) (hr : E3A.IsCompatRel χ e r)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    r (Rphi χ a) (Rphi χ b) ↔ r a b := by
  rw [(F49.BaseApi.tau_eq16 cs χ).2.1 a, (F49.BaseApi.tau_eq16 cs χ).2.1 b]
  cases e
  · -- J = white: F = tauC true, F' = tauC false
    have hF := hr.2.1
    have hF' := hr.2.2.1
    have h1 := hF' a ha b hb hab
    rw [flab'_eq, flab'_eq] at h1
    have ha' := tau_mem χ false ha
    have hb' := tau_mem χ false hb
    have h2 := hF _ ha' _ hb' (tau_ne χ false ha hb hab)
    rw [flab_eq, flab_eq] at h2
    exact h2.trans h1
  · -- J = black: F = tauC false, F' = tauC true
    have hF := hr.2.1
    have hF' := hr.2.2.1
    have h1 := hF a ha b hb hab
    rw [flab_eq, flab_eq] at h1
    have ha' := tau_mem χ false ha
    have hb' := tau_mem χ false hb
    have h2 := hF' _ ha' _ hb' (tau_ne χ false ha hb hab)
    rw [flab'_eq, flab'_eq] at h2
    exact h2.trans h1

theorem rot_mem {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs :=
  (F49.BaseApi.tau_aPos16 cs χ).2.mapsTo ha

theorem rot_ne {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) : Rphi χ a ≠ Rphi χ b :=
  fun h => hab ((F49.BaseApi.tau_aPos16 cs χ).2.injOn ha hb h)

theorem iter_props (k : ℕ) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    (Rphi χ)^[k] a ∈ aPos cs ∧ (Rphi χ)^[k] b ∈ aPos cs ∧ (Rphi χ)^[k] a ≠ (Rphi χ)^[k] b := by
  induction k with
  | zero => exact ⟨ha, hb, hab⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨rot_mem χ ih.1, rot_mem χ ih.2.1, rot_ne χ ih.1 ih.2.1 ih.2.2⟩

theorem rot_iter (e : Bool) (r : (B →₀ ℝ) → (B →₀ ℝ) → Prop) (hr : E3A.IsCompatRel χ e r) (k : ℕ)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    r ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ r a b := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hp := iter_props χ k ha hb hab
    exact (rot_step χ e r hr hp.1 hp.2.1 hp.2.2).trans ih

/-- Any two compatibility relations agree on pairs of different labels. -/
theorem unique_part (e : Bool) (r s : (B →₀ ℝ) → (B →₀ ℝ) → Prop) (hr : E3A.IsCompatRel χ e r)
    (hs : E3A.IsCompatRel χ e s) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    r a b ↔ s a b := by
  obtain ⟨k, i, hk⟩ := F49.C1Api.iterate_neg cs χ a ha
  have hp := iter_props χ k ha hb hab
  rw [← rot_iter χ e r hr k ha hb hab, ← rot_iter χ e s hs k ha hb hab, hk]
  rw [hk] at hp
  have hne : (Rphi χ)^[k] b ≠ -simpleRoot i := fun h => hp.2.2 h.symm
  rw [hr.2.2.2 i _ hp.2.1 hne, hs.2.2.2 i _ hp.2.1 hne]

end HXE3AAux

theorem E3A.unitProof_E3A : E3A.UNIT_E3A := by
  intro B W _ M _ _ cs χ e
  exact ⟨HXE3AAux.exists_part χ e, fun r hr a ha b hb hab =>
    HXE3AAux.unique_part χ e r (fun a b => F16.Compat χ a b) hr (HXE3AAux.exists_part χ e) ha hb hab⟩
