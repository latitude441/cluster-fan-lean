/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Orb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.OppAux

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Toolbox

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mapDomain_neg' {α β : Type} (f : α → β) (v : α →₀ ℝ) :
    Finsupp.mapDomain f (-v) = -Finsupp.mapDomain f v := by
  rw [← neg_one_smul ℝ v, Finsupp.mapDomain_smul, neg_one_smul]

theorem mapDomain_simpleRoot {α β : Type} (θ : α → β) (i : α) :
    Finsupp.mapDomain θ (F16.simpleRoot i : α →₀ ℝ) = F16.simpleRoot (θ i) := by
  unfold F16.simpleRoot
  rw [Finsupp.mapDomain_single]

open Classical in
/-- `σ(c_b)` commutes with a colour-preserving diagram automorphism. -/
theorem prod_comm_theta [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (Finsupp.mapDomain θ v) =
      Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) := by
  have h := F49.BaseApi.prod_mapDomain cs χ cs χ θ θ.injective (fun k l => (hθM k l).symm)
    (fun k => (hθc k).symm) b v
  rw [h]
  refine sub_eq_self.mpr (Finset.sum_eq_zero (fun l hl => ?_))
  exfalso
  exact (Finset.mem_filter.mp hl).2.2 (θ.symm l) (by simp)

theorem tauC_theta [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (e : Bool) (a : B →₀ ℝ) :
    F49.tauC χ e (Finsupp.mapDomain θ a) = Finsupp.mapDomain θ (F49.tauC χ e a) := by
  unfold F49.tauC
  have hiff : (∃ i, χ.colour i ≠ e ∧ Finsupp.mapDomain θ a = -simpleRoot i) ↔
      (∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨θ.symm i, ?_, ?_⟩
      · have := hθc (θ.symm i)
        rw [Equiv.apply_symm_apply] at this
        rw [← this]
        exact hi
      · apply Finsupp.mapDomain_injective θ.injective
        rw [h, mapDomain_neg', mapDomain_simpleRoot]
        simp
    · rintro ⟨i, hi, h⟩
      refine ⟨θ i, ?_, ?_⟩
      · rw [hθc]
        exact hi
      · rw [h, mapDomain_neg', mapDomain_simpleRoot]
  by_cases h : ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
    exact prod_comm_theta χ θ hθM hθc e a

theorem Rphi_eq_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = F49.tauC χ true (F49.tauC χ false a) :=
  (F49.BaseApi.tau_eq16 cs χ).2.1 a

theorem Rphi_theta [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (a : B →₀ ℝ) :
    Rphi χ (Finsupp.mapDomain θ a) = Finsupp.mapDomain θ (Rphi χ a) := by
  rw [Rphi_eq_tauC cs χ, Rphi_eq_tauC cs χ, tauC_theta χ θ hθM hθc, tauC_theta χ θ hθM hθc]

theorem Riter_theta [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (k : ℕ) (a : B →₀ ℝ) :
    (Rphi χ)^[k] (Finsupp.mapDomain θ a) = Finsupp.mapDomain θ ((Rphi χ)^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Rphi_theta χ θ hθM hθc, ih]

theorem theta_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B)
    (hθM : ∀ i i', M (θ i) (θ i') = M i i') {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Finsupp.mapDomain θ a ∈ aPos cs :=
  F49.BaseApi.mapDomain_mem_aPos cs cs θ (fun k l => (hθM k l).symm) a ha

theorem flab_eq_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F39.flab χ F a = F49.tauC χ (F39.reflColour F) a := by
  obtain ⟨h1, h2, h3, h4⟩ := F49.BaseApi.tau_eq16 cs χ
  cases F
  · exact h1 a
  · exact h3 a ha

theorem tauC_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : F49.tauC χ e a ∈ aPos cs :=
  (F49.BaseApi.tau_aPos16 cs χ).1 e a ha

theorem tauC_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : F49.tauC χ e (F49.tauC χ e a) = a :=
  (F49.BaseApi.tau_eq16 cs χ).2.2.2 e a ha

theorem flab_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : F39.flab χ F a ∈ aPos cs := by
  rw [flab_eq_tauC cs χ F ha]
  exact tauC_mem cs χ _ ha

theorem Rphi_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs :=
  (F49.BaseApi.tau_aPos16 cs χ).2.mapsTo ha

theorem Rphi_inj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : Rphi χ a = Rphi χ b) : a = b :=
  (F49.BaseApi.tau_aPos16 cs χ).2.injOn ha hb h

theorem Riter_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (n : ℕ) : (Rphi χ)^[n] a ∈ aPos cs := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Rphi_mem cs χ ih

theorem Riter_inj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (n : ℕ) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : (Rphi χ)^[n] a = (Rphi χ)^[n] b) : a = b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact Rphi_inj cs χ ha hb (ih (Rphi_mem cs χ ha) (Rphi_mem cs χ hb) h)

/-- KEY: `R F R = F` on `Φ_{≥-1}` (`F = τ_e`, `R = τ_b τ_w`). -/
theorem R_flab_R [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ (F39.flab χ F (Rphi χ a)) = F39.flab χ F a := by
  have hRa := Rphi_mem cs χ ha
  rw [flab_eq_tauC cs χ F hRa, flab_eq_tauC cs χ F ha]
  have h1 : F49.tauC χ false a ∈ aPos cs := tauC_mem cs χ false ha
  have h2 : F49.tauC χ true (F49.tauC χ false a) ∈ aPos cs := tauC_mem cs χ true h1
  simp only [Rphi_eq_tauC cs χ]
  generalize F39.reflColour F = e
  cases e with
  | true =>
    rw [tauC_tauC cs χ true h1, tauC_tauC cs χ false ha]
  | false =>
    rw [tauC_tauC cs χ false h2, tauC_tauC cs χ true h1]

theorem Riter_flab_Riter [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (n : ℕ) :
    (Rphi χ)^[n] (F39.flab χ F ((Rphi χ)^[n] a)) = F39.flab χ F a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (Rphi χ) n (F39.flab χ F ((Rphi χ)^[n+1] a)),
      Function.iterate_succ_apply' (Rphi χ) n a]
    rw [R_flab_R cs χ F (Riter_mem cs χ ha n)]
    exact ih

theorem flab_theta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F39.flab χ F (Finsupp.mapDomain θ a) = Finsupp.mapDomain θ (F39.flab χ F a) := by
  rw [flab_eq_tauC cs χ F (theta_mem_aPos cs θ hθM ha), flab_eq_tauC cs χ F ha,
    tauC_theta χ θ hθM hθc]

theorem mapDomain_theta_theta (θ : Equiv.Perm B) (hθ2 : θ * θ = 1) (a : B →₀ ℝ) :
    Finsupp.mapDomain θ (Finsupp.mapDomain θ a) = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (⇑θ ∘ ⇑θ) = id := by
    funext x
    have := congrArg (fun p : Equiv.Perm B => p x) hθ2
    simpa using this
  rw [this, Finsupp.mapDomain_id]

theorem Fp_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Fp χ F θ a ∈ aPos cs :=
  flab_mem cs χ F (theta_mem_aPos cs θ hθM ha)

theorem Fp_Fp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (hθ2 : θ * θ = 1) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Fp χ F θ (Fp χ F θ a) = a := by
  unfold Fp
  rw [← flab_theta cs χ F θ hθM hθc (theta_mem_aPos cs θ hθM ha), mapDomain_theta_theta θ hθ2]
  rw [flab_eq_tauC cs χ F ha]
  rw [flab_eq_tauC cs χ F (tauC_mem cs χ _ ha)]
  exact tauC_tauC cs χ _ ha

theorem neg_simple_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs := by
  rw [F16.mem_aPos]
  exact Or.inr ⟨i, rfl⟩

/-- compatibility is invariant under `R`. -/
theorem compat_R [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b := by
  constructor
  · rintro ⟨k, i, h1, h2⟩
    refine ⟨k + 1, i, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]; exact h1
    · rw [Function.iterate_succ_apply]; exact h2
  · intro hab
    obtain ⟨k, i, hk⟩ := (F49.rot_neg cs χ).1 (Rphi χ a) (Rphi_mem cs χ ha)
    have h := ((F49.compat_c1 cs χ).2 a ha b hb (k + 1) i
      (by rw [Function.iterate_succ_apply]; exact hk)).1 hab
    refine ⟨k, i, hk, ?_⟩
    rw [Function.iterate_succ_apply] at h
    exact h

theorem compat_Riter [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (n : ℕ)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ ((Rphi χ)^[n] a) ((Rphi χ)^[n] b) ↔ Compat χ a b := by
  induction n generalizing a b with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [ih (Rphi_mem cs χ ha) (Rphi_mem cs χ hb)]
    exact compat_R cs χ ha hb

theorem compat_neg_simple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B)
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) : Compat χ (-simpleRoot j) b ↔ b j = 0 :=
  (F49.compat_c1 cs χ).2 (-simpleRoot j) (neg_simple_mem_aPos cs j) b hb 0 j rfl

theorem compat_symm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) : Compat χ a b ↔ Compat χ b a :=
  (F49.compat_c1 cs χ).1 a ha b hb

/-- coordinates of `σ(c_b) v`. -/
theorem prod_coeff [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) (j : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) j =
      v j - (if χ.colour j = b then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else 0) := by
  rw [F49.BaseApi.prod_apply16 cs χ b v, Finsupp.sub_apply, Finset.sum_apply']
  congr 1
  by_cases hj : χ.colour j = b
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp [hj, simpleRoot]
    · intro i _ hij
      simp [simpleRoot, Finsupp.single_apply, hij]
    · intro hnot
      exact absurd (by simp [hj]) hnot
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := by
      rintro rfl
      exact hj (Finset.mem_filter.mp hi).2
    simp [simpleRoot, Finsupp.single_apply, hij]

/-- `σ(c_e) α_k = -α_k` for `k` of colour `e`. -/
theorem prod_simpleRoot_same [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {e : Bool} {k : B} (hk : χ.colour k = e) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot k) = -simpleRoot k := by
  rw [F49.BaseApi.prod_apply16 cs χ e (simpleRoot k)]
  rw [Finset.sum_eq_single k]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro i hi hik
    have h0 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hik
        (by rw [hk]; exact (Finset.mem_filter.mp hi).2)
    rw [h0]; simp
  · intro hnot
    exact absurd (by simp [hk]) hnot

/-- `σ(c_e) ω_m = ω_m - [colour m = e] 2 α_m`. -/
theorem prod_fundWt [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (e : Bool) (m : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω m) =
      ω m - (if χ.colour m = e then (2 : ℝ) • simpleRoot m else 0) := by
  rw [F49.BaseApi.prod_apply16 cs χ e (ω m)]
  congr 1
  by_cases hm : χ.colour m = e
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp [hω m m]
    · intro i _ him
      simp [hω m i, him]
    · intro hnot
      exact absurd (by simp [hm]) hnot
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i hi
    have him : i ≠ m := by
      rintro rfl
      exact hm (Finset.mem_filter.mp hi).2
    simp [hω m i, him]

theorem Rphi_neg_simple_black [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {k : B}
    (hk : χ.colour k = true) : Rphi χ (-simpleRoot k) = simpleRoot k := by
  unfold Rphi
  have h1 : ¬ ∃ i, χ.colour i = false ∧ (-simpleRoot k : B →₀ ℝ) = simpleRoot i := by
    rintro ⟨i, -, h⟩
    have h2 := congrArg (fun f : B →₀ ℝ => f k) h
    by_cases hik : i = k
    · subst hik
      simp [simpleRoot] at h2
      linarith
    · simp [simpleRoot, Finsupp.single_apply, hik] at h2
  rw [if_neg h1, if_pos ⟨k, hk, rfl⟩, neg_neg]

theorem Rphi_neg_simple_white [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {k : B}
    (hk : χ.colour k = false) :
    Rphi χ (-simpleRoot k) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (-simpleRoot k) := by
  unfold Rphi
  have h1 : ¬ ∃ i, χ.colour i = false ∧ (-simpleRoot k : B →₀ ℝ) = simpleRoot i := by
    rintro ⟨i, -, h⟩
    have h2 := congrArg (fun f : B →₀ ℝ => f k) h
    by_cases hik : i = k
    · subst hik
      simp [simpleRoot] at h2
      linarith
    · simp [simpleRoot, Finsupp.single_apply, hik] at h2
  have h2 : ¬ ∃ i, χ.colour i = true ∧ (-simpleRoot k : B →₀ ℝ) = -simpleRoot i := by
    rintro ⟨i, hi, h⟩
    have h3 : (simpleRoot k : B →₀ ℝ) = simpleRoot i := neg_injective h
    have h4 : k = i := by
      have := congrArg (fun f : B →₀ ℝ => f k) h3
      by_cases hik : i = k
      · exact hik.symm
      · simp [simpleRoot, Finsupp.single_apply, hik] at this
    rw [← h4, hk] at hi
    exact absurd hi (by simp)
  rw [if_neg h1, if_neg h2]

theorem Rneg_coeff [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {j k : B} (hkj : k ≠ j) (h : χ.colour k = true ∨ χ.colour j = false) :
    (Rphi χ (-simpleRoot k)) j = 0 := by
  by_cases hk : χ.colour k = true
  · rw [Rphi_neg_simple_black χ hk]
    simp [simpleRoot, Finsupp.single_apply, hkj]
  · have hkw : χ.colour k = false := by simpa using hk
    have hjw : χ.colour j = false := by
      rcases h with h | h
      · exact absurd h hk
      · exact h
    rw [Rphi_neg_simple_white χ hkw, F16.Glue.geometricRepresentation_mul_apply, map_neg,
      prod_simpleRoot_same χ hkw, neg_neg, prod_coeff χ true (simpleRoot k) j, if_neg (by simp [hjw])]
    simp [simpleRoot, Finsupp.single_apply, hkj]

theorem frame_exists [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) {m1 m2 : B} (h12 : m2 ≠ m1)
    (hcol : χ.colour m2 = true ∨ χ.colour m1 = false) :
    ∃ g : W, F16.CoxeterSystem.geometricRepresentation cs g (ω m1) = ω m1 ∧
      F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (ω m2)) = ω m2 := by
  have hs1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple m2) (ω m1) = ω m1 := by
    rw [F16.Glue.geometricRepresentation_simple_apply, hω m1 m2, if_neg h12]
    simp
  have hs2 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple m2) (ω m2) =
      ω m2 - (2 : ℝ) • simpleRoot m2 := by
    rw [F16.Glue.geometricRepresentation_simple_apply, hω m2 m2, if_pos rfl]
    simp
  have hss : ∀ v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple m2)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.simple m2) v) = v := by
    intro v
    rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hbb : ∀ v, F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v) = v := by
    intro v
    rw [← F16.Glue.geometricRepresentation_mul_apply, F49.BaseApi.prod_mul_self16 cs χ true,
      F16.Glue.geometricRepresentation_one_apply]
  by_cases hc2 : χ.colour m2 = true
  · refine ⟨cs.simple m2, hs1, ?_⟩
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω m2) = ω m2 := by
      rw [prod_fundWt χ hω false m2, if_neg (by simp [hc2]), sub_zero]
    rw [F16.Glue.geometricRepresentation_mul_apply, hw, prod_fundWt χ hω true m2, if_pos hc2, ← hs2, hss]
  · have hc2' : χ.colour m2 = false := by simpa using hc2
    have hc1 : χ.colour m1 = false := by
      rcases hcol with h | h
      · exact absurd h hc2
      · exact h
    refine ⟨cs.simple m2 * χ.prod true, ?_, ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply, prod_fundWt χ hω true m1,
        if_neg (by simp [hc1]), sub_zero, hs1]
    · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hbb,
        prod_fundWt χ hω false m2, if_pos hc2', ← hs2, hss]

end Toolbox

section CaseY

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem pair_mem_gammaC [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {c d : B →₀ ℝ} (hc : c ∈ aPos cs) (hd : d ∈ aPos cs) (hne : c ≠ d) (h1 : Compat χ c d)
    (h2 : Compat χ d c) : ({c, d} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  unfold gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hd
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h1
    · exact h2
    · exact absurd rfl hab

/-- from the orbit data at two nodes `j ≠ k` (`k = ν j`) and the
relation `F(-α_{θ j}) = R^{i+p}(-α_k)`, the pair `c = R^i(-α_j)`, `d = R^p(-α_k)` is a cap label pair with the frame
`σ(v) x_c = (1/2) ω_j`, `σ(v) x_d = (1/2) ω_k`. -/
theorem caseY_abstract [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (F : Refl) (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω)
    (j k : B) (hkj : k ≠ j) (i p : ℕ) (hi : 1 ≤ i) (hp : 1 ≤ p)
    (hc : (Rphi χ)^[i] (-simpleRoot j) ∈ aPos cs ∧ IsNonneg ((Rphi χ)^[i] (-simpleRoot j)) ∧
      xv χ ((Rphi χ)^[i] (-simpleRoot j)) =
        F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (i - 1))
          ((1 / 2 : ℝ) • ω j))
    (hd : (Rphi χ)^[p] (-simpleRoot k) ∈ aPos cs ∧ IsNonneg ((Rphi χ)^[p] (-simpleRoot k)) ∧
      xv χ ((Rphi χ)^[p] (-simpleRoot k)) =
        F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (p - 1))
          ((1 / 2 : ℝ) • ω k))
    (hF : F39.flab χ F (-simpleRoot (θ j)) = (Rphi χ)^[i + p] (-simpleRoot k))
    (hcomp : p = i ∨ (p = i + 1 ∧ (χ.colour k = true ∨ χ.colour j = false)) ∨
      (i = p + 1 ∧ (χ.colour j = true ∨ χ.colour k = false))) :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation cs v (xv χ c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (xv χ d) = κ • ω k := by
  obtain ⟨hcA, hcN, hcx⟩ := hc
  obtain ⟨hdA, hdN, hdx⟩ := hd
  have hjA := neg_simple_mem_aPos cs j
  have hkA := neg_simple_mem_aPos cs k
  have hRjA := Rphi_mem cs χ hjA
  have hRkA := Rphi_mem cs χ hkA
  -- compatibility
  have hcompat : Compat χ ((Rphi χ)^[i] (-simpleRoot j)) ((Rphi χ)^[p] (-simpleRoot k)) := by
    rcases hcomp with h | ⟨h, hcol⟩ | ⟨h, hcol⟩
    · rw [h, compat_Riter cs χ i hjA hkA, compat_neg_simple cs χ j hkA]
      simp [simpleRoot, Finsupp.single_apply, hkj]
    · rw [h, Function.iterate_succ_apply, compat_Riter cs χ i hjA hRkA, compat_neg_simple cs χ j hRkA]
      exact Rneg_coeff χ hkj hcol
    · rw [h, Function.iterate_succ_apply, compat_Riter cs χ p hRjA hkA,
        compat_symm cs χ hRjA hkA, compat_neg_simple cs χ k hRjA]
      exact Rneg_coeff χ hkj.symm hcol
  have hcompat' : Compat χ ((Rphi χ)^[p] (-simpleRoot k)) ((Rphi χ)^[i] (-simpleRoot j)) :=
    (compat_symm cs χ hcA hdA).1 hcompat
  -- the frame
  have hframe : ∃ v : W,
      F16.CoxeterSystem.geometricRepresentation cs v (xv χ ((Rphi χ)^[i] (-simpleRoot j))) =
        (1 / 2 : ℝ) • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (xv χ ((Rphi χ)^[p] (-simpleRoot k))) =
        (1 / 2 : ℝ) • ω k := by
    rcases hcomp with h | ⟨h, hcol⟩ | ⟨h, hcol⟩
    · refine ⟨((χ.prod true * χ.prod false) ^ (i - 1))⁻¹, ?_, ?_⟩
      · rw [hcx, F16.Glue.geometricRepresentation_inv_apply_apply]
      · rw [hdx, h, F16.Glue.geometricRepresentation_inv_apply_apply]
    · obtain ⟨g, hg1, hg2⟩ := frame_exists χ hω hkj hcol
      have hp1 : p - 1 = (i - 1) + 1 := by omega
      refine ⟨g * ((χ.prod true * χ.prod false) ^ (i - 1))⁻¹, ?_, ?_⟩
      · rw [F16.Glue.geometricRepresentation_mul_apply, hcx,
          F16.Glue.geometricRepresentation_inv_apply_apply, map_smul, hg1]
      · rw [F16.Glue.geometricRepresentation_mul_apply, hdx, hp1, pow_succ,
          F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
          map_smul, map_smul, hg2]
    · obtain ⟨g, hg1, hg2⟩ := frame_exists χ hω (m1 := k) (m2 := j) hkj.symm hcol
      have hi1 : i - 1 = (p - 1) + 1 := by omega
      refine ⟨g * ((χ.prod true * χ.prod false) ^ (p - 1))⁻¹, ?_, ?_⟩
      · rw [F16.Glue.geometricRepresentation_mul_apply, hcx, hi1, pow_succ,
          F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
          map_smul, map_smul, hg2]
      · rw [F16.Glue.geometricRepresentation_mul_apply, hdx,
          F16.Glue.geometricRepresentation_inv_apply_apply, map_smul, hg1]
  obtain ⟨v, hv1, hv2⟩ := hframe
  have hne : (Rphi χ)^[i] (-simpleRoot j) ≠ (Rphi χ)^[p] (-simpleRoot k) := by
    intro hcd
    have h1 : (1 / 2 : ℝ) • ω j = (1 / 2 : ℝ) • ω k := by rw [← hv1, ← hv2, hcd]
    have h2 := congrArg (fun x => F16.CoxeterMatrix.geometricForm M (simpleRoot j) x) h1
    simp only [map_smul, hω j j, hω k j] at h2
    have hjk : ¬ (j = k) := fun h => hkj h.symm
    simp [hjk] at h2
  -- Fp
  have hFpc : Fp χ F θ ((Rphi χ)^[i] (-simpleRoot j)) = (Rphi χ)^[p] (-simpleRoot k) := by
    unfold Fp
    have h1 : Finsupp.mapDomain θ ((Rphi χ)^[i] (-simpleRoot j)) = (Rphi χ)^[i] (-simpleRoot (θ j)) := by
      rw [← Riter_theta χ θ hθM hθc i, mapDomain_neg', mapDomain_simpleRoot]
    rw [h1]
    apply Riter_inj cs χ i (flab_mem cs χ F (Riter_mem cs χ (neg_simple_mem_aPos cs (θ j)) i)) hdA
    rw [Riter_flab_Riter cs χ F (neg_simple_mem_aPos cs (θ j)) i, hF, Function.iterate_add_apply]
  have hFpd : Fp χ F θ ((Rphi χ)^[p] (-simpleRoot k)) = (Rphi χ)^[i] (-simpleRoot j) := by
    have := Fp_Fp cs χ F θ hθM hθc hθ2 hcA
    rw [hFpc] at this
    exact this
  exact ⟨(Rphi χ)^[i] (-simpleRoot j), (Rphi χ)^[p] (-simpleRoot k), v, 1 / 2, by norm_num,
    ⟨hne, pair_mem_gammaC χ hcA hdA hne hcompat hcompat', hFpc, hFpd⟩, F59.BaseApi.labSign_of_isNonneg χ F hcN,
    F59.BaseApi.labSign_of_isNonneg χ F hdN, hv1, hv2⟩

end CaseY

section YParams

theorem ynum_even (h : ℕ) (a : ℤ) (T : ℕ) (h2 : h % 2 = 0) (h4 : 4 ≤ h) (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hT : (T : ℤ) = (((h + 2) / 2 : ℕ) : ℤ) + a) :
    1 ≤ T / 2 ∧ 1 ≤ T - T / 2 ∧ T / 2 < (h + 2) / 2 ∧ T - T / 2 < (h + 2) / 2 := by omega

theorem ynum_wb (h : ℕ) (a : ℤ) (T : ℕ) (h2 : h % 2 = 1) (h3 : 3 ≤ h) (ha1 : -1 ≤ a) (ha2 : a ≤ 0)
    (hT : (T : ℤ) = (((h + 3) / 2 : ℕ) : ℤ) + a) :
    1 ≤ T / 2 ∧ 1 ≤ T - T / 2 ∧ T / 2 < (h + 1) / 2 ∧ T - T / 2 < (h + 3) / 2 := by omega

theorem ynum_bw (h : ℕ) (a : ℤ) (T : ℕ) (h2 : h % 2 = 1) (h3 : 3 ≤ h) (ha1 : 0 ≤ a) (ha2 : a ≤ 1)
    (hT : (T : ℤ) = (((h + 1) / 2 : ℕ) : ℤ) + a) :
    1 ≤ T - T / 2 ∧ 1 ≤ T / 2 ∧ T - T / 2 < (h + 3) / 2 ∧ T / 2 < (h + 1) / 2 := by omega

theorem yparams (h : ℕ) (cj ck : Bool) (a : ℤ) (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hj : cj = false → a ≤ 0) (hj' : cj = true → 0 ≤ a)
    (hcase : (h % 2 = 0 ∧ ck = cj ∧ 4 ≤ h) ∨ (h % 2 = 1 ∧ ck = !cj ∧ 3 ≤ h)) :
    ∃ i p : ℕ, 1 ≤ i ∧ 1 ≤ p ∧
      i < (if h % 2 = 0 then (h + 2) / 2 else if cj = false then (h + 1) / 2 else (h + 3) / 2) ∧
      p < (if h % 2 = 0 then (h + 2) / 2 else if ck = false then (h + 1) / 2 else (h + 3) / 2) ∧
      (((i + p : ℕ) : ℤ) =
        ((if h % 2 = 0 then (h + 2) / 2 else if ck = false then (h + 1) / 2 else (h + 3) / 2 : ℕ) : ℤ) + a) ∧
      (p = i ∨ (p = i + 1 ∧ (ck = true ∨ cj = false)) ∨ (i = p + 1 ∧ (cj = true ∨ ck = false))) := by
  rcases hcase with ⟨h2, hck, h4⟩ | ⟨h2, hck, h3⟩
  · subst hck
    simp only [h2, if_true]
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = (((h + 2) / 2 : ℕ) : ℤ) + a :=
      ⟨(((h + 2) / 2 : ℕ) + a).toNat, by omega⟩
    obtain ⟨n1, n2, n3, n4⟩ := ynum_even h a T h2 h4 ha1 ha2 hT
    have hc : ck = true ∨ ck = false := by cases ck <;> simp
    refine ⟨T / 2, T - T / 2, n1, n2, n3, n4, by omega, ?_⟩
    have : T - T / 2 = T / 2 ∨ T - T / 2 = T / 2 + 1 := by omega
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, hc⟩)
  · have hn : ¬ h % 2 = 0 := by omega
    simp only [hn, if_false]
    cases cj <;> cases ck
    · exact absurd hck (by decide)
    · -- cj = false, ck = true : j white, k black
      simp only [Bool.true_eq_false, if_true, if_false, Bool.false_eq_true]
      have haj := hj rfl
      obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = (((h + 3) / 2 : ℕ) : ℤ) + a :=
        ⟨(((h + 3) / 2 : ℕ) + a).toNat, by omega⟩
      obtain ⟨n1, n2, n3, n4⟩ := ynum_wb h a T h2 h3 ha1 haj hT
      refine ⟨T / 2, T - T / 2, n1, n2, n3, n4, by omega, ?_⟩
      have : T - T / 2 = T / 2 ∨ T - T / 2 = T / 2 + 1 := by omega
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, Or.inl trivial⟩)
    · -- cj = true, ck = false : j black, k white
      simp only [Bool.true_eq_false, if_true, if_false, Bool.false_eq_true]
      have haj := hj' rfl
      obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = (((h + 1) / 2 : ℕ) : ℤ) + a :=
        ⟨(((h + 1) / 2 : ℕ) + a).toNat, by omega⟩
      obtain ⟨n1, n2, n3, n4⟩ := ynum_bw h a T h2 h3 haj ha2 hT
      refine ⟨T - T / 2, T / 2, n1, n2, n3, n4, by omega, ?_⟩
      have : T / 2 = T - T / 2 ∨ T - T / 2 = T / 2 + 1 := by omega
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, Or.inl trivial⟩)
    · exact absurd hck (by decide)

end YParams

section Irr

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem simpleRoot_inj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  unfold simpleRoot at h
  exact (Finsupp.single_left_inj one_ne_zero).mp h

theorem simple_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    (simpleRoot i : B →₀ ℝ) ∈ aPos cs := by
  rw [F16.mem_aPos]
  refine Or.inl ⟨F16.Glue.simpleRoot_mem_roots cs i, ?_⟩
  intro k
  by_cases hk : i = k
  · subst hk
    simp [simpleRoot]
  · simp [simpleRoot, Finsupp.single_apply, hk]

theorem Rphi_simple_white [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {u : B}
    (hu : χ.colour u = false) : Rphi χ (simpleRoot u) = -simpleRoot u := by
  unfold Rphi
  rw [if_pos ⟨u, hu, rfl⟩]

theorem flab_orbit [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (F : Refl) {u k : B} (N : ℕ) (hret : (Rphi χ)^[N] (-simpleRoot k) = -simpleRoot u) (T : ℕ)
    (hT : (T : ℤ) = N + (if χ.colour u = F39.reflColour F then (if χ.colour u = true then 1 else -1) else 0)) :
    F39.flab χ F (-simpleRoot u) = (Rphi χ)^[T] (-simpleRoot k) := by
  rw [flab_eq_tauC cs χ F (neg_simple_mem_aPos cs u)]
  unfold F49.tauC
  by_cases hue : χ.colour u = F39.reflColour F
  · have hcond : ¬ ∃ i, χ.colour i ≠ F39.reflColour F ∧ (-simpleRoot u : B →₀ ℝ) = -simpleRoot i := by
      rintro ⟨i, hi, h⟩
      have hui : u = i := simpleRoot_inj (neg_injective h)
      exact hi (hui ▸ hue)
    rw [if_neg hcond, map_neg, prod_simpleRoot_same χ hue, neg_neg]
    by_cases hub : χ.colour u = true
    · have hT' : T = N + 1 := by
        rw [if_pos hue, if_pos hub] at hT
        omega
      rw [hT', Function.iterate_succ_apply', hret, Rphi_neg_simple_black χ hub]
    · have hub' : χ.colour u = false := by simpa using hub
      have hT' : N = T + 1 := by
        rw [if_pos hue, if_neg hub] at hT
        omega
      apply Rphi_inj cs χ (simple_mem_aPos cs u) (Riter_mem cs χ (neg_simple_mem_aPos cs k) T)
      rw [Rphi_simple_white χ hub', ← Function.iterate_succ_apply' (Rphi χ) T (-simpleRoot k),
        show T.succ = N by omega, hret]
  · have hcond : ∃ i, χ.colour i ≠ F39.reflColour F ∧ (-simpleRoot u : B →₀ ℝ) = -simpleRoot i :=
      ⟨u, hue, rfl⟩
    rw [if_pos hcond]
    have hT' : T = N := by
      rw [if_neg hue] at hT
      omega
    rw [hT', hret]

theorem three_le_order_wb [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {p q : B} (hp : χ.colour p = false) (hq : χ.colour q = true)
    (hadj : (coxeterGraph M).Adj p q) : 3 ≤ χ.order := by
  by_contra hlt
  have hlt' : χ.order < 3 := by omega
  have hpq : p ≠ q ∧ M p q ≠ 2 := (F13.Glue.coxeterGraph_adj_iff M p q).mp hadj
  have hpos : 0 < χ.order := orderOf_pos _
  have h2 : χ.order ∣ 2 := by
    have : χ.order = 1 ∨ χ.order = 2 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  have hCC : (χ.prod true * χ.prod false) * (χ.prod true * χ.prod false) = 1 := by
    rw [← pow_two]
    exact orderOf_dvd_iff_pow_eq_one.mp h2
  have hbb := F49.BaseApi.prod_mul_self16 cs χ true
  have hww := F49.BaseApi.prod_mul_self16 cs χ false
  have hcomm : χ.prod true * χ.prod false = χ.prod false * χ.prod true := by
    have h1 : (χ.prod true * χ.prod false)⁻¹ = χ.prod true * χ.prod false :=
      inv_eq_of_mul_eq_one_right hCC
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hww, inv_eq_of_mul_eq_one_right hbb] at h1
    exact h1.symm
  have hq0 : (simpleRoot p : B →₀ ℝ) q = 0 := by simp [simpleRoot, Finsupp.single_apply, hpq.1]
  have hBle : F16.CoxeterMatrix.geometricForm M (simpleRoot p) (simpleRoot q) ≤ -(1 / 2) :=
    F13.Glue.geometricForm_simpleRoot_le_neg_half hpq.1 hpq.2
  have hBc : F16.CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot p) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot p) (simpleRoot q) := F16.Glue.geometricForm_comm _ _
  have hL : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (simpleRoot p)) q =
      2 * F16.CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot p) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, prod_simpleRoot_same χ hp, map_neg, Finsupp.neg_apply,
      prod_coeff χ true (simpleRoot p) q, if_pos hq, hq0]
    ring
  have hR : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (simpleRoot p)) q =
      -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot p)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, prod_coeff χ false _ q, if_neg (by simp [hq]),
      prod_coeff χ true (simpleRoot p) q, if_pos hq, hq0]
    ring
  rw [hcomm] at hL
  linarith

theorem three_le_order [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {p q : B} (hadj : (coxeterGraph M).Adj p q) : 3 ≤ χ.order := by
  have hne := F16.Glue.colour_ne_of_adj χ hadj
  cases hp : χ.colour p <;> cases hq : χ.colour q
  · exact absurd (hp.trans hq.symm) hne
  · exact three_le_order_wb χ hp hq hadj
  · exact three_le_order_wb χ hq hp hadj.symm
  · exact absurd (hp.trans hq.symm) hne

end Irr

section Opp

theorem exists_adj (Q : CoxFactor) {j k : Q.B} (hjk : j ≠ k) : ∃ p q, (coxeterGraph Q.M).Adj p q := by
  obtain ⟨w⟩ := Q.irr.2.preconnected j k
  cases w with
  | nil => exact absurd rfl hjk
  | cons h _ => exact ⟨_, _, h⟩

theorem orbit_ret (Q : CoxFactor) (k : Q.B) :
    (Rphi Q.chi)^[if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour k = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2]
        (-simpleRoot k) = -simpleRoot (F16.opp Q.cs Set.univ k) := by
  by_cases he : Q.chi.order % 2 = 0
  · rw [if_pos he]
    have hL := F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi
    have := F47.rhalf Q.cs Q.irr Q.chi hL (Nat.even_iff.mpr he) (-simpleRoot k)
      (neg_simple_mem_aPos Q.cs k)
    rw [this, map_neg, neg_neg, F59.BaseApi.longest_simpleRoot Q.cs Set.univ (Set.mem_univ k)]
  · rw [if_neg he]
    exact F59.Orb.orb_b_odd Q (by omega) k

theorem opp_colour_odd (Q : CoxFactor) (ho : Q.chi.order % 2 = 1) (m : Q.B) :
    Q.chi.colour (F16.opp Q.cs Set.univ m) ≠ Q.chi.colour m := by
  have h := (F9.lemmaCC Q.cs ((F16.Glue.isIrreducible_iff_F9 Q.M).mp Q.irr) (F16.Glue.toF9 Q.chi)).2.1
  rw [← F16.Glue.order_eq_F9] at h
  exact (h.mp (Nat.odd_iff.mpr ho)) m

theorem opp_cap_irr (Q : CoxFactor) (F : Refl) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (j : Q.B)
    (hj : F16.opp Q.cs Set.univ (θ j) ≠ j) :
    ∃ (c d : Q.B →₀ ℝ) (v : Q.G) (κ : ℝ), 0 < κ ∧ IsCapLabelPair Q.chi F θ c d ∧
      labSign Q.chi F c = -1 ∧ labSign Q.chi F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs v (xv Q.chi c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs v (xv Q.chi d) =
        κ • ω (F16.opp Q.cs Set.univ (θ j)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = F16.opp Q.cs Set.univ (θ j) := ⟨_, rfl⟩
  rw [← hk] at hj ⊢
  have hkj : k ≠ j := hj
  have h3 : 3 ≤ Q.chi.order := by
    obtain ⟨p, q, hpq⟩ := exists_adj Q hkj
    exact three_le_order Q.chi hpq
  have hcolθ : Q.chi.colour (θ j) = Q.chi.colour j := hθ.2 j
  have hcase : (Q.chi.order % 2 = 0 ∧ Q.chi.colour k = Q.chi.colour j ∧ 4 ≤ Q.chi.order) ∨
      (Q.chi.order % 2 = 1 ∧ Q.chi.colour k = !Q.chi.colour j ∧ 3 ≤ Q.chi.order) := by
    by_cases he : Q.chi.order % 2 = 0
    · left
      refine ⟨he, ?_, by omega⟩
      rw [hk, (F59.Orb.orb_c Q).2 he (θ j), hcolθ]
    · right
      have ho : Q.chi.order % 2 = 1 := by omega
      refine ⟨ho, ?_, h3⟩
      have h1 := opp_colour_odd Q ho (θ j)
      rw [← hk, hcolθ] at h1
      revert h1
      cases Q.chi.colour k <;> cases Q.chi.colour j <;> simp
  obtain ⟨i, p, hi1, hp1, hiN, hpN, hsum, hcomp⟩ :=
    yparams Q.chi.order (Q.chi.colour j) (Q.chi.colour k)
      (if Q.chi.colour j = F39.reflColour F then (if Q.chi.colour j = true then 1 else -1) else 0)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      (by intro h; split_ifs <;> simp_all) (by intro h; split_ifs <;> simp_all) hcase
  have hc := F59.Orb.orb_a Q ω hω j i hi1 hiN
  have hd := F59.Orb.orb_a Q ω hω k p hp1 hpN
  have hret := orbit_ret Q k
  have hoppk : F16.opp Q.cs Set.univ k = θ j := by
    rw [hk]
    exact F59.BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ _)
  rw [hoppk] at hret
  have hF : F39.flab Q.chi F (-simpleRoot (θ j)) = (Rphi Q.chi)^[i + p] (-simpleRoot k) := by
    refine flab_orbit Q.cs Q.chi F _ hret (i + p) ?_
    rw [hcolθ]
    exact hsum
  exact caseY_abstract Q.cs Q.chi F θ hθ.1 hθ.2 hθ2 ω hω j k hkj i p hi1 hp1 hc hd hF hcomp

end Opp

section Closed

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- no Coxeter edge leaves `S` (`M k l = 2` across the boundary). -/
theorem closed_orth [DecidableEq B] (S : Set B) (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) {l : B} (hl : l ∉ S)
    {y : B →₀ ℝ} (hy : ∀ i, i ∉ S → y i = 0) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot l) y = 0 := by
  have h : y = ∑ i ∈ y.support, y i • simpleRoot i := F13.Glue.eq_sum_simpleRoot y
  calc F16.CoxeterMatrix.geometricForm M (simpleRoot l) y
      = F16.CoxeterMatrix.geometricForm M (simpleRoot l) (∑ i ∈ y.support, y i • simpleRoot i) := by
        rw [← h]
    _ = ∑ i ∈ y.support, y i * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot i) := by
        simp [map_sum, map_smul]
    _ = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        by_cases hiS : i ∈ S
        · have h2 : M l i = 2 := by
            rw [M.symmetric]
            exact hS i hiS l hl
          have h3 : F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot i) = 0 :=
            F13.Glue.geometricForm_simpleRoot_of_eq_two h2
          rw [h3, mul_zero]
        · rw [hy i hiS, zero_mul]

theorem closed_compl (S : Set B) (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) :
    ∀ k ∈ Sᶜ, ∀ l ∉ Sᶜ, M k l = 2 := by
  intro k hk l hl
  have hl' : l ∈ S := by simpa using hl
  rw [M.symmetric]
  exact hS l hl' k hk

theorem supp_prod [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (S : Set B)
    (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) (b : Bool) {y : B →₀ ℝ} (hy : ∀ i, i ∉ S → y i = 0) :
    ∀ l, l ∉ S → (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) y) l = 0 := by
  intro l hl
  rw [prod_coeff χ b y l, hy l hl, closed_orth S hS hl hy]
  simp

theorem supp_tauC [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (S : Set B)
    (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) (e : Bool) {y : B →₀ ℝ} (hy : ∀ i, i ∉ S → y i = 0) :
    ∀ l, l ∉ S → (F49.tauC χ e y) l = 0 := by
  intro l hl
  unfold F49.tauC
  split_ifs with h
  · exact hy l hl
  · exact supp_prod χ S hS e hy l hl

theorem supp_Rphi [Fintype B] [Finite W] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (S : Set B) (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) {y : B →₀ ℝ} (hy : ∀ i, i ∉ S → y i = 0) :
    ∀ l, l ∉ S → (Rphi χ y) l = 0 := by
  rw [Rphi_eq_tauC cs χ]
  exact supp_tauC χ S hS true (supp_tauC χ S hS false hy)

theorem supp_Riter [Fintype B] [Finite W] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (S : Set B) (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) (n : ℕ) {y : B →₀ ℝ} (hy : ∀ i, i ∉ S → y i = 0) :
    ∀ l, l ∉ S → ((Rphi χ)^[n] y) l = 0 := by
  induction n generalizing y with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (supp_Rphi χ S hS hy)

theorem supp_rep [DecidableEq B] {cs : CoxeterSystem M W} (S : Set B) (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2)
    (w : W) {y : B →₀ ℝ} (hy : ∀ i, i ∉ S → y i = 0) :
    ∀ l, l ∉ S → (F16.CoxeterSystem.geometricRepresentation cs w y) l = 0 := by
  induction w using CoxeterSystem.simple_induction_left cs generalizing y with
  | one =>
    intro l hl
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact hy l hl
  | mul_simple_left w k ih =>
    intro l hl
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply]
    have hz := ih hy
    rw [Finsupp.sub_apply, hz l hl]
    by_cases hk : k ∈ S
    · have hkl : k ≠ l := fun h => hl (h ▸ hk)
      simp [simpleRoot, Finsupp.single_apply, hkl]
    · rw [closed_orth S hS hk hz]
      simp

theorem supp_exists [DecidableEq B] (cs : CoxeterSystem M W) (S : Set B)
    (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) (w : W) :
    ∃ w' ∈ F16.parabolic cs S, ∀ y : B →₀ ℝ, (∀ i, i ∉ S → y i = 0) →
      F16.CoxeterSystem.geometricRepresentation cs w y =
        F16.CoxeterSystem.geometricRepresentation cs w' y := by
  induction w using CoxeterSystem.simple_induction_left cs with
  | one =>
    exact ⟨1, Subgroup.one_mem _, fun y _ => rfl⟩
  | mul_simple_left w k ih =>
    obtain ⟨w', hw', h⟩ := ih
    by_cases hk : k ∈ S
    · refine ⟨cs.simple k * w', Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic cs hk) hw', fun y hy => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h y hy]
    · refine ⟨w', hw', fun y hy => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, h y hy,
        F16.Glue.geometricRepresentation_simple_apply,
        closed_orth S hS hk (supp_rep S hS w' hy)]
      simp

theorem omega_supp [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (S : Set B)
    (hS : ∀ k ∈ S, ∀ l ∉ S, M k l = 2) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) {m : B} (hm : m ∈ S) :
    ∀ l, l ∉ S → (ω m) l = 0 := by
  classical
  set y : B →₀ ℝ := Finsupp.filter (fun i => i ∈ S) (ω m) with hy
  set y' : B →₀ ℝ := Finsupp.filter (fun i => ¬ i ∈ S) (ω m) with hy'
  have hsum : y + y' = ω m := Finsupp.filter_pos_add_filter_neg _ _
  have hyS : ∀ i, i ∉ S → y i = 0 := fun i hi => by
    rw [hy, Finsupp.filter_apply_neg _ _ hi]
  have hy'S : ∀ i, i ∉ Sᶜ → y' i = 0 := fun i hi => by
    have hi' : i ∈ S := by simpa using hi
    rw [hy', Finsupp.filter_apply_neg _ _ (by simpa using hi')]
  have hEq : y = ω m := by
    apply F59.BaseApi.eq_of_form_simpleRoot cs
    intro l
    by_cases hl : l ∈ S
    · have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot l) y' = 0 :=
        closed_orth Sᶜ (closed_compl S hS) (by simpa using hl) hy'S
      have h2 := congrArg (fun v => F16.CoxeterMatrix.geometricForm M (simpleRoot l) v) hsum
      simp only [map_add, h1, add_zero] at h2
      exact h2
    · have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot l) y = 0 := closed_orth S hS hl hyS
      rw [h1, hω m l]
      have : l ≠ m := fun h => hl (h ▸ hm)
      simp [this]
  intro l hl
  rw [← hEq]
  exact hyS l hl

end Closed

section Embed

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
variable {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'}

/-- B' → B`: injective, the inherited matrix and
colouring, and every simple root outside `e(B')` is orthogonal to `e_*(V')` (closed components; for `W_{S-t}` the
outside is the single node `t`, whose colour is the other one). -/
structure IsEmb {cs : CoxeterSystem M W} {cs' : CoxeterSystem M' W'} (χ : Bicolouring cs)
    (χ' : Bicolouring cs') (e : B' → B) : Prop where
  inj : Function.Injective e
  mat : ∀ k l, M' k l = M (e k) (e l)
  col : ∀ k, χ'.colour k = χ.colour (e k)

/-- the outside nodes of colour `ε` are orthogonal to `e_*(V')`. -/
def EmbVan {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B' → B) (ε : Bool) : Prop :=
  ∀ l, (∀ k, e k ≠ l) → χ.colour l = ε → ∀ a' : B' →₀ ℝ,
    F16.CoxeterMatrix.geometricForm M (simpleRoot l) (Finsupp.mapDomain e a') = 0

variable {cs : CoxeterSystem M W} {cs' : CoxeterSystem M' W'} {χ : Bicolouring cs} {χ' : Bicolouring cs'}
  {e : B' → B}

theorem IsEmb.neg_simple_iff (h : IsEmb χ χ' e) (P : Bool → Prop) (a' : B' →₀ ℝ) :
    (∃ i, P (χ.colour i) ∧ Finsupp.mapDomain e a' = -simpleRoot i) ↔
      (∃ k, P (χ'.colour k) ∧ a' = -simpleRoot k) := by
  constructor
  · rintro ⟨i, hi, hia⟩
    by_cases hr : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hr
      refine ⟨k, by rw [h.col]; exact hi, ?_⟩
      apply Finsupp.mapDomain_injective h.inj
      rw [hia, mapDomain_neg', mapDomain_simpleRoot]
    · exfalso
      have h2 : (Finsupp.mapDomain e a') i = 0 :=
        Finsupp.mapDomain_notin_range a' i (by rintro ⟨k, hk⟩; exact hr ⟨k, hk⟩)
      have h1 := congrArg (fun f : B →₀ ℝ => f i) hia
      simp only [h2, Finsupp.neg_apply] at h1
      simp [simpleRoot] at h1
  · rintro ⟨k, hk, ha⟩
    refine ⟨e k, by rw [← h.col]; exact hk, ?_⟩
    rw [ha, mapDomain_neg', mapDomain_simpleRoot]

open Classical in
theorem IsEmb.prod_apply [Fintype B] [Fintype B'] (h : IsEmb χ χ' e) (b : Bool) (hv : EmbVan χ e b)
    (v : B' →₀ ℝ) :
    Sg cs (χ.prod b) (Finsupp.mapDomain e v) = Finsupp.mapDomain e (Sg cs' (χ'.prod b) v) := by
  rw [F49.BaseApi.prod_mapDomain cs χ cs' χ' e h.inj h.mat h.col b v]
  refine sub_eq_self.mpr (Finset.sum_eq_zero (fun l hl => ?_))
  have hl' := Finset.mem_filter.mp hl
  rw [hv l (fun k hk => hl'.2.2 k hk) hl'.2.1 v]
  simp

theorem IsEmb.tauC [Fintype B] [Fintype B'] (h : IsEmb χ χ' e) (ε : Bool) (hv : EmbVan χ e ε)
    (a' : B' →₀ ℝ) :
    F49.tauC χ ε (Finsupp.mapDomain e a') = Finsupp.mapDomain e (F49.tauC χ' ε a') := by
  unfold F49.tauC
  have hiff := h.neg_simple_iff (fun c => c ≠ ε) a'
  by_cases hc : ∃ k, χ'.colour k ≠ ε ∧ a' = -simpleRoot k
  · rw [if_pos (hiff.2 hc), if_pos hc]
  · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]
    exact h.prod_apply ε hv a'

theorem IsEmb.rphi_eq [Fintype B] [Fintype B'] [Finite W] [Finite W'] (h : IsEmb χ χ' e)
    (hv : ∀ b, EmbVan χ e b) (a' : B' →₀ ℝ) :
    Rphi χ (Finsupp.mapDomain e a') = Finsupp.mapDomain e (Rphi χ' a') := by
  rw [Rphi_eq_tauC cs χ, Rphi_eq_tauC cs' χ', h.tauC _ (hv _), h.tauC _ (hv _)]

theorem IsEmb.riter_eq [Fintype B] [Fintype B'] [Finite W] [Finite W'] (h : IsEmb χ χ' e)
    (hv : ∀ b, EmbVan χ e b) (n : ℕ) (a' : B' →₀ ℝ) :
    (Rphi χ)^[n] (Finsupp.mapDomain e a') = Finsupp.mapDomain e ((Rphi χ')^[n] a') := by
  induction n generalizing a' with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h.rphi_eq hv, ih]

theorem IsEmb.xv_eq [Fintype B] [Fintype B'] [Finite W] [Finite W'] (h : IsEmb χ χ' e)
    (hv : ∀ b, EmbVan χ e b) (a' : B' →₀ ℝ) :
    F16.xv χ (Finsupp.mapDomain e a') = Finsupp.mapDomain e (F16.xv χ' a') := by
  rw [F49.BaseApi.xv_eq_iff16 cs χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e (F16.xv χ' a'))]
  have hxv := (F49.BaseApi.xv_eq_iff16 cs' χ' a' (F16.xv χ' a')).mp rfl
  have hC : Sg cs (χ.prod true * χ.prod false) (Finsupp.mapDomain e (F16.xv χ' a')) =
      Finsupp.mapDomain e (Sg cs' (χ'.prod true * χ'.prod false) (F16.xv χ' a')) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, h.prod_apply false (hv _), h.prod_apply true (hv _),
      ← F16.Glue.geometricRepresentation_mul_apply cs']
  rw [hC, ← Finsupp.mapDomain_sub, hxv]

theorem IsEmb.flab_eq [Fintype B] [Fintype B'] [Finite W] [Finite W'] (h : IsEmb χ χ' e) (F : Refl)
    (hv : EmbVan χ e (F39.reflColour F)) {a' : B' →₀ ℝ} (ha' : a' ∈ aPos cs') :
    F39.flab χ F (Finsupp.mapDomain e a') = Finsupp.mapDomain e (F39.flab χ' F a') := by
  rw [flab_eq_tauC cs χ F (F49.BaseApi.mapDomain_mem_aPos cs cs' e h.mat a' ha'),
    flab_eq_tauC cs' χ' F ha', h.tauC _ hv]

theorem IsEmb.labSign_eq [Fintype B] [Fintype B'] [Finite W] [Finite W'] (h : IsEmb χ χ' e) (F : Refl)
    (a' : B' →₀ ℝ) : labSign χ F (Finsupp.mapDomain e a') = labSign χ' F a' := by
  unfold labSign
  have hiff := h.neg_simple_iff (fun c => c = !F39.reflColour F) a'
  have hiff' : InAset χ F (Finsupp.mapDomain e a') ↔ InAset χ' F a' := hiff
  by_cases hc : InAset χ' F a'
  · rw [if_pos (hiff'.2 hc), if_pos hc]
  · rw [if_neg (fun h' => hc (hiff'.1 h')), if_neg hc]

theorem IsEmb.compat_lift [Fintype B] [Fintype B'] [Finite W] [Finite W'] (h : IsEmb χ χ' e)
    (hv : ∀ b, EmbVan χ e b) {a' b' : B' →₀ ℝ} (hc : Compat χ' a' b') : Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') := by
  obtain ⟨k, i, h1, h2⟩ := hc
  refine ⟨k, e i, ?_, ?_⟩
  · rw [h.riter_eq hv k a', h1, mapDomain_neg', mapDomain_simpleRoot]
  · rw [h.riter_eq hv k b', Finsupp.mapDomain_apply_of_injective h.inj]
    exact h2

theorem IsEmb.omega_eq [Fintype B] [DecidableEq B] [DecidableEq B'] [Finite W] (h : IsEmb χ χ' e)
    (hv : ∀ b, EmbVan χ e b) {ω : B → B →₀ ℝ} {ω' : B' → B' →₀ ℝ} (hω : IsFundWt M ω)
    (hω' : IsFundWt M' ω') (k : B') :
    Finsupp.mapDomain e (ω' k) = ω (e k) := by
  apply F59.BaseApi.eq_of_form_simpleRoot cs
  intro l
  by_cases hr : ∃ m, e m = l
  · obtain ⟨m, rfl⟩ := hr
    rw [F49.BaseApi.form_mapDomain e h.mat m (ω' k), hω' k m, hω (e k) (e m)]
    simp [h.inj.eq_iff]
  · have hr' : ∀ m, e m ≠ l := fun m hm => hr ⟨m, hm⟩
    rw [hv _ l hr' rfl (ω' k), hω (e k) l]
    have : l ≠ e k := fun h' => hr' k h'.symm
    simp [this]

open Classical in
theorem capPair_elim [Fintype B] [Finite W] {θ : Equiv.Perm B} {F : Refl} {c d : B →₀ ℝ}
    (hp : IsCapLabelPair χ F θ c d) :
    c ∈ aPos cs ∧ d ∈ aPos cs ∧ c ≠ d ∧ Compat χ c d ∧ Compat χ d c ∧ Fp χ F θ c = d ∧
      Fp χ F θ d = c := by
  obtain ⟨hne, hmem, h1, h2⟩ := hp
  unfold gammaC at hmem
  rw [Finset.mem_filter, Finset.mem_powerset] at hmem
  obtain ⟨hsub, hall⟩ := hmem
  have hc : c ∈ aPos cs := hsub (by simp)
  have hd : d ∈ aPos cs := hsub (by simp)
  exact ⟨hc, hd, hne, hall c (by simp) d (by simp) hne, hall d (by simp) c (by simp) hne.symm, h1, h2⟩

theorem cap_transport [Fintype B] [DecidableEq B] [Finite W] [Fintype B'] [DecidableEq B'] [Finite W']
    (F : Refl) (θ : Equiv.Perm B) (θ' : Equiv.Perm B') (h : IsEmb χ χ' e) (hv : ∀ b, EmbVan χ e b)
    (hθ'M : ∀ i i', M' (θ' i) (θ' i') = M' i i')
    (hθe : ∀ k, e (θ' k) = θ (e k)) (φ : W' →* W) (hφ : ∀ k, φ (cs'.simple k) = cs.simple (e k))
    {ω : B → B →₀ ℝ} {ω' : B' → B' →₀ ℝ} (hω : IsFundWt M ω) (hω' : IsFundWt M' ω') (j' k' : B')
    (H : ∃ (c' d' : B' →₀ ℝ) (v' : W') (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ' F θ' c' d' ∧
      labSign χ' F c' = -1 ∧ labSign χ' F d' = -1 ∧
      Sg cs' v' (F16.xv χ' c') = κ • ω' j' ∧ Sg cs' v' (F16.xv χ' d') = κ • ω' k') :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧ Sg cs v (F16.xv χ c) = κ • ω (e j') ∧ Sg cs v (F16.xv χ d) = κ • ω (e k') := by
  obtain ⟨c', d', v', κ, hκ, hp, hs1, hs2, hx1, hx2⟩ := H
  obtain ⟨hc'A, hd'A, hne', hcd', hdc', hFp1, hFp2⟩ := capPair_elim hp
  have hFp : ∀ a' ∈ aPos cs', Fp χ F θ (Finsupp.mapDomain e a') =
      Finsupp.mapDomain e (Fp χ' F θ' a') := by
    intro a' ha'
    unfold Fp
    have hθ : Finsupp.mapDomain θ (Finsupp.mapDomain e a') =
        Finsupp.mapDomain e (Finsupp.mapDomain θ' a') := by
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext k
      exact (hθe k).symm
    rw [hθ]
    exact h.flab_eq F (hv _) (theta_mem_aPos cs' θ' hθ'M ha')
  have hcA := F49.BaseApi.mapDomain_mem_aPos cs cs' e h.mat c' hc'A
  have hdA := F49.BaseApi.mapDomain_mem_aPos cs cs' e h.mat d' hd'A
  have hne : Finsupp.mapDomain e c' ≠ Finsupp.mapDomain e d' :=
    fun hh => hne' (Finsupp.mapDomain_injective h.inj hh)
  refine ⟨Finsupp.mapDomain e c', Finsupp.mapDomain e d', φ v', κ, hκ,
    ⟨hne, pair_mem_gammaC χ hcA hdA hne (h.compat_lift hv hcd') (h.compat_lift hv hdc'), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hFp c' hc'A, hFp1]
  · rw [hFp d' hd'A, hFp2]
  · rw [h.labSign_eq, hs1]
  · rw [h.labSign_eq, hs2]
  · rw [h.xv_eq hv, F49.BaseApi.transport_apply cs cs' e h.mat φ hφ v', hx1, Finsupp.mapDomain_smul,
      h.omega_eq hv hω hω' j']
  · rw [h.xv_eq hv, F49.BaseApi.transport_apply cs cs' e h.mat φ hφ v', hx2, Finsupp.mapDomain_smul,
      h.omega_eq hv hω hω' k']

/-- `ι` of the sub-system computed in the embedded system agrees with `ι` of the big one (weights + type uniqueness). -/
theorem opp_embed [Fintype B] [DecidableEq B] [Finite W] [Fintype B'] [DecidableEq B'] [Finite W']
    (h : IsEmb χ χ' e) (hv : ∀ b, EmbVan χ e b) (φ : W' →* W) (hφ : ∀ k, φ (cs'.simple k) = cs.simple (e k))
    {ω : B → B →₀ ℝ} {ω' : B' → B' →₀ ℝ} (hω : IsFundWt M ω) (hω' : IsFundWt M' ω') (u' : B') :
    e (F16.opp cs' Set.univ u') = F16.opp cs Set.univ (e u') := by
  have hQ := F59.BaseApi.longest_fundWt cs' hω' u'
  have hQe : Sg cs (φ (F16.longest cs' Set.univ)) (ω (e u')) = -ω (e (F16.opp cs' Set.univ u')) := by
    rw [← h.omega_eq hv hω hω' u', F49.BaseApi.transport_apply cs cs' e h.mat φ hφ, hQ, mapDomain_neg',
      h.omega_eq hv hω hω']
  have hW := F59.BaseApi.longest_fundWt cs hω (e u')
  have hW2 : Sg cs (F16.longest cs Set.univ) (ω (F16.opp cs Set.univ (e u'))) = -ω (e u') := by
    have h1 := congrArg (Sg cs (F16.longest cs Set.univ)) hW
    rw [← F16.Glue.geometricRepresentation_mul_apply, F59.BaseApi.longest_mul_self,
      F16.Glue.geometricRepresentation_one_apply, map_neg] at h1
    rw [h1, neg_neg]
  have key : Sg cs (φ (F16.longest cs' Set.univ) * F16.longest cs Set.univ)
      ((1 : ℝ) • ω (F16.opp cs Set.univ (e u'))) = (1 : ℝ) • ω (e (F16.opp cs' Set.univ u')) := by
    rw [one_smul, one_smul, F16.Glue.geometricRepresentation_mul_apply, hW2, map_neg, hQe, neg_neg]
  exact ((F59.BaseApi.fundWt_type_unique cs hω one_pos one_pos key).1).symm

end Embed

section Comp

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the connected component of `j` in the Coxeter graph. -/
def compSet (M : CoxeterMatrix B) (j : B) : Set B := {k | (coxeterGraph M).Reachable j k}

theorem compSet_closed (M : CoxeterMatrix B) (j : B) :
    ∀ k ∈ compSet M j, ∀ l ∉ compSet M j, M k l = 2 := by
  intro k hk l hl
  by_contra hne
  have hk' : k ≠ l := fun h => hl (h ▸ hk)
  have hadj : (coxeterGraph M).Adj k l := (F13.Glue.coxeterGraph_adj_iff M k l).mpr ⟨hk', hne⟩
  exact hl (hk.trans hadj.reachable)

theorem compSet_irr (M : CoxeterMatrix B) (j : B) :
    F16.IsIrreducible (F13.restrictMatrix M (compSet M j)) := by
  classical
  refine ⟨⟨⟨j, SimpleGraph.Reachable.refl j⟩⟩, ?_⟩
  have hg : F16.coxeterGraph (F13.restrictMatrix M (compSet M j)) =
      (F16.coxeterGraph M).induce (compSet M j) := F13.Glue.coxeterGraph_restrict M (compSet M j)
  rw [hg]
  apply SimpleGraph.induce_connected_of_patches j (SimpleGraph.Reachable.refl j)
  intro v hv
  obtain ⟨p⟩ := hv
  refine ⟨{x | x ∈ p.support}, ?_, p.start_mem_support, p.end_mem_support, ?_⟩
  · intro x hx
    exact (p.takeUntil x hx).reachable
  · exact ((p.connected_induce_support).preconnected _ _)

noncomputable def compCs [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    CoxeterSystem (F13.restrictMatrix M K) (F13.parabolic cs K) :=
  Classical.choose (F13.parabolicCoxeter_fact cs K)

theorem compCs_simple [Finite W] (cs : CoxeterSystem M W) (K : Set B) (i : K) :
    ((compCs cs K).simple i : W) = cs.simple i :=
  (Classical.choose_spec (F13.parabolicCoxeter_fact cs K)).1 i

noncomputable def compChi [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) :
    Bicolouring (compCs cs K) where
  colour k := χ.colour k.1
  comm i k h := by
    show (compCs cs K).simple i * (compCs cs K).simple k = (compCs cs K).simple k * (compCs cs K).simple i
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, compCs_simple cs K i, compCs_simple cs K k]
    exact χ.comm i.1 k.1 h

open Classical in
noncomputable def compFactor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B) : CoxFactor where
  B := ↥(compSet M j)
  M := F13.restrictMatrix M (compSet M j)
  G := ↥(F13.parabolic cs (compSet M j))
  cs := compCs cs (compSet M j)
  chi := compChi cs χ (compSet M j)
  irr := compSet_irr M j

theorem comp_isEmb [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B) :
    IsEmb χ (compFactor cs χ j).chi (Subtype.val : (compFactor cs χ j).B → B) where
  inj := Subtype.val_injective
  mat := fun k l => rfl
  col := fun k => rfl

theorem comp_van [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B)
    (b : Bool) :
    EmbVan χ (Subtype.val : (compFactor cs χ j).B → B) b := by
  intro l hl _ a'
  have hlK : l ∉ compSet M j := fun hlK => hl ⟨l, hlK⟩ rfl
  apply closed_orth (compSet M j) (compSet_closed M j) hlK
  intro i hi
  exact Finsupp.mapDomain_notin_range a' i (by rintro ⟨k, hk⟩; exact hi (hk ▸ k.2))

theorem theta_reach [DecidableEq B] (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') {a b : B}
    (h : (coxeterGraph M).Reachable a b) : (coxeterGraph M).Reachable (θ a) (θ b) := by
  let θhom : (coxeterGraph M) →g (coxeterGraph M) :=
    { toFun := θ
      map_rel' := fun {x y} hxy => by
        obtain ⟨hne, hM⟩ := (F13.Glue.coxeterGraph_adj_iff M x y).mp hxy
        exact (F13.Glue.coxeterGraph_adj_iff M (θ x) (θ y)).mpr ⟨θ.injective.ne hne, by rw [hθM]; exact hM⟩ }
  exact h.map θhom

/-- OPP-CAP, case Y: `θ j` lies in the component of `j`. -/
theorem opp_cap_Y [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (F : Refl) (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω)
    (j : B) (hj : F16.opp cs Set.univ (θ j) ≠ j) (hθj : θ j ∈ compSet M j) :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ d) = κ • ω (F16.opp cs Set.univ (θ j)) := by
  classical
  have hθθ : ∀ x, θ (θ x) = x := fun x => by
    simpa using congrArg (fun p : Equiv.Perm B => p x) hθ2
  have hKθ : ∀ x, x ∈ compSet M j ↔ θ x ∈ compSet M j := by
    intro x
    constructor
    · intro hx
      exact hθj.trans (theta_reach θ hθM hx)
    · intro hx
      have h1 := theta_reach θ hθM hx
      rw [hθθ] at h1
      exact hθj.trans h1
  set Q := compFactor cs χ j with hQ
  let θQ : Equiv.Perm Q.B := θ.subtypePerm (fun x => (hKθ x).symm)
  have hθQ : IsColDiag Q θQ := ⟨fun i i' => hθM i.1 i'.1, fun i => hθc i.1⟩
  have hθQ2 : θQ * θQ = 1 := by
    ext i
    apply Subtype.ext
    exact hθθ i.1
  obtain ⟨ωQ, hωQ⟩ := F59.BaseApi.exists_isFundWt Q.cs
  let j' : Q.B := ⟨j, SimpleGraph.Reachable.refl j⟩
  have hemb := comp_isEmb cs χ j
  let φ : Q.G →* W := (F13.parabolic cs (compSet M j)).subtype
  have hφ : ∀ k : Q.B, φ (Q.cs.simple k) = cs.simple k.1 := compCs_simple cs (compSet M j)
  have hopp := opp_embed hemb (comp_van cs χ j) φ hφ hω hωQ (θQ j')
  have hj' : F16.opp Q.cs Set.univ (θQ j') ≠ j' := by
    intro heq
    apply hj
    have h1 := congrArg Subtype.val heq
    rw [hopp] at h1
    exact h1
  have H := opp_cap_irr Q F θQ hθQ hθQ2 ωQ hωQ j' hj'
  have H2 := cap_transport F θ θQ hemb (comp_van cs χ j) hθQ.1 (fun k => rfl) φ hφ hω hωQ j'
    (F16.opp Q.cs Set.univ (θQ j')) H
  rw [hopp] at H2
  exact H2

end Comp

section CaseX

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem simple_nonneg (i : B) : IsNonneg (simpleRoot i : B →₀ ℝ) := by
  intro k
  by_cases hk : i = k
  · subst hk
    simp [simpleRoot]
  · simp [simpleRoot, Finsupp.single_apply, hk]

theorem cb_simple_nonneg [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)
    (j : B) (hj : χ.colour j ≠ e) : IsNonneg (Sg cs (χ.prod e) (simpleRoot j)) := by
  intro l
  rw [prod_coeff χ e (simpleRoot j) l]
  by_cases hlj : l = j
  · subst hlj
    rw [if_neg hj]
    simp [simpleRoot]
  · have h0 : (simpleRoot j : B →₀ ℝ) l = 0 := by simp [simpleRoot, Finsupp.single_apply, Ne.symm hlj]
    rw [h0]
    split_ifs
    · have h : F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot j) ≤ 0 :=
        F13.Glue.geometricForm_simpleRoot_nonpos hlj
      linarith
    · simp

theorem R_neg_simple_props [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (j : B) :
    IsNonneg (Rphi χ (-simpleRoot j)) ∧ F16.xv χ (Rphi χ (-simpleRoot j)) = (1 / 2 : ℝ) • ω j := by
  by_cases hj : χ.colour j = true
  · rw [Rphi_neg_simple_black χ hj]
    exact ⟨simple_nonneg j, ((F41.xv_simpleRoot cs ⟨χ.colour, χ.comm⟩ ω hω).1 j hj).1⟩
  · have hjw : χ.colour j = false := by simpa using hj
    have hR : Rphi χ (-simpleRoot j) = Sg cs (χ.prod true) (simpleRoot j) := by
      rw [Rphi_neg_simple_white χ hjw, F16.Glue.geometricRepresentation_mul_apply, map_neg,
        prod_simpleRoot_same χ hjw, neg_neg]
    rw [hR]
    exact ⟨cb_simple_nonneg χ true j (by simp [hjw]),
      ((F41.xv_simpleRoot cs ⟨χ.colour, χ.comm⟩ ω hω).2 j hjw).1⟩

theorem labSign_flab_nonneg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hn : IsNonneg a) : labSign χ F (F39.flab χ F a) = -1 := by
  unfold labSign
  rw [if_neg]
  rintro ⟨i, hi, hdi⟩
  have h1 : F39.flab χ F a = F49.tauC χ (F39.reflColour F) a := flab_eq_tauC cs χ F ha
  have h2 : F49.tauC χ (F39.reflColour F) (F39.flab χ F a) = a := by
    rw [h1]
    exact tauC_tauC cs χ _ ha
  rw [hdi] at h2
  have hne : χ.colour i ≠ F39.reflColour F := by
    rw [hi]
    cases F39.reflColour F <;> simp
  have h3 : F49.tauC χ (F39.reflColour F) (-simpleRoot i) = -simpleRoot i := by
    unfold F49.tauC
    rw [if_pos ⟨i, hne, rfl⟩]
  rw [h3] at h2
  have h4 := hn i
  rw [← h2] at h4
  simp [simpleRoot] at h4
  linarith

theorem mapDomain_perm_apply (θ : Equiv.Perm B) (a : B →₀ ℝ) (l : B) :
    (Finsupp.mapDomain θ a) l = a (θ.symm l) := by
  have := Finsupp.mapDomain_apply_of_injective θ.injective a (θ.symm l)
  simpa using this

theorem opp_cap_X_aux [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (F : Refl) (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω)
    (j : B) (hj : F16.opp cs Set.univ (θ j) ≠ j) (K K1 : Set B) (hK : ∀ k ∈ K, ∀ l ∉ K, M k l = 2)
    (hK1 : ∀ k ∈ K1, ∀ l ∉ K1, M k l = 2) (hjK : j ∈ K) (hθjK1 : θ j ∈ K1) (hdisj : ∀ i, i ∈ K → i ∉ K1)
    (hθK : ∀ x ∈ K, θ x ∈ K1) :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ d) = κ • ω (F16.opp cs Set.univ (θ j)) := by
  classical
  have hjK1 : j ∉ K1 := hdisj j hjK
  obtain ⟨hcN, hcx⟩ := R_neg_simple_props χ hω j
  have hcA : Rphi χ (-simpleRoot j) ∈ aPos cs := Rphi_mem cs χ (neg_simple_mem_aPos cs j)
  have hcsupp : ∀ i, i ∉ K → (Rphi χ (-simpleRoot j)) i = 0 := by
    apply supp_Rphi χ K hK
    intro i hi
    have hij : j ≠ i := fun h => hi (h ▸ hjK)
    simp [simpleRoot, Finsupp.single_apply, hij]
  have hθcA : Finsupp.mapDomain θ (Rphi χ (-simpleRoot j)) ∈ aPos cs := theta_mem_aPos cs θ hθM hcA
  have hθcN : IsNonneg (Finsupp.mapDomain θ (Rphi χ (-simpleRoot j))) := fun l => by
    rw [mapDomain_perm_apply]
    exact hcN _
  have hdA : Fp χ F θ (Rphi χ (-simpleRoot j)) ∈ aPos cs := Fp_mem cs χ F θ hθM hcA
  have hdsign : labSign χ F (Fp χ F θ (Rphi χ (-simpleRoot j))) = -1 :=
    labSign_flab_nonneg cs χ F hθcA hθcN
  have hθcsupp : ∀ i, i ∉ K1 → (Finsupp.mapDomain θ (Rphi χ (-simpleRoot j))) i = 0 := by
    intro l hl
    rw [mapDomain_perm_apply]
    apply hcsupp
    intro hx
    apply hl
    have := hθK _ hx
    simpa using this
  have hdsupp : ∀ i, i ∉ K1 → (Fp χ F θ (Rphi χ (-simpleRoot j))) i = 0 := by
    intro i hi
    show (F39.flab χ F (Finsupp.mapDomain θ (Rphi χ (-simpleRoot j)))) i = 0
    rw [flab_eq_tauC cs χ F hθcA]
    exact supp_tauC χ K1 hK1 _ hθcsupp i hi
  have hcd : Compat χ (Rphi χ (-simpleRoot j)) (Fp χ F θ (Rphi χ (-simpleRoot j))) := by
    obtain ⟨k, i, hk⟩ := (F49.rot_neg cs χ).1 _ hcA
    have hiK : i ∈ K := by
      by_contra hiK
      have h1 := supp_Riter χ K hK k hcsupp i hiK
      rw [hk] at h1
      simp [simpleRoot] at h1
    rw [(F49.compat_c1 cs χ).2 _ hcA _ hdA k i hk]
    exact supp_Riter χ K1 hK1 k hdsupp i (hdisj i hiK)
  have hdc := (compat_symm cs χ hcA hdA).1 hcd
  have hFpd : Fp χ F θ (Fp χ F θ (Rphi χ (-simpleRoot j))) = Rphi χ (-simpleRoot j) :=
    Fp_Fp cs χ F θ hθM hθc hθ2 hcA
  -- the frame
  obtain ⟨w, hw⟩ := F59.BaseApi.xv_Fp cs χ F θ hθM hθc hcA
  have hsc : labSign χ F (Rphi χ (-simpleRoot j)) = -1 := F59.BaseApi.labSign_of_isNonneg χ F hcN
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = F16.opp cs Set.univ (θ j) := ⟨_, rfl⟩
  rw [← hk0] at hj ⊢
  have hxd : F16.xv χ (Fp χ F θ (Rphi χ (-simpleRoot j))) = (1 / 2 : ℝ) • (-(Sg cs w (ω (θ j)))) := by
    rw [hw, hsc, hcx, Finsupp.mapDomain_smul, F59.BaseApi.mapDomain_fundWt cs hω θ hθM j, map_smul]
    module
  have hωθ : ∀ i, i ∉ K1 → ω (θ j) i = 0 := omega_supp cs K1 hK1 hω hθjK1
  have hyS : ∀ i, i ∉ K1 → (-(Sg cs w (ω (θ j)))) i = 0 := by
    intro i hi
    rw [Finsupp.neg_apply, supp_rep K1 hK1 w hωθ i hi]
    simp
  have hopp : F16.opp cs Set.univ k0 = θ j := by
    rw [hk0]
    exact F59.BaseApi.opp_opp cs Set.univ (Set.mem_univ _)
  have hyorb : -(Sg cs w (ω (θ j))) = Sg cs (w * F16.longest cs Set.univ) (ω k0) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F59.BaseApi.longest_fundWt cs hω k0, hopp, map_neg]
  obtain ⟨g, hg⟩ := F8.exists_mem_closedChamber cs (-(Sg cs w (ω (θ j))))
  have hωk0 : ω k0 ∈ F8.closedChamber M := fun i => by
    show 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω k0)
    rw [hω k0 i]
    split_ifs <;> norm_num
  have hh : Sg cs (g * (w * F16.longest cs Set.univ)) (ω k0) = ω k0 := by
    refine F8.eq_of_mem_closedChamber cs hωk0 ?_
    change Sg cs (g * (w * F16.longest cs Set.univ)) (ω k0) ∈ F8.closedChamber M
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hyorb]
    exact hg
  have hgω : Sg cs g (-(Sg cs w (ω (θ j)))) = ω k0 := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hyorb] at hh
    exact hh
  obtain ⟨g', hg', hgg'⟩ := supp_exists cs K1 hK1 g
  have hgy : Sg cs g' (-(Sg cs w (ω (θ j)))) = ω k0 := by
    rw [← hgg' _ hyS]
    exact hgω
  have hg'j : Sg cs g' (ω j) = ω j := by
    have hmem : g' ∈ F16.parabolic cs ({j}ᶜ : Set B) := by
      refine (Subgroup.closure_mono ?_) hg'
      refine Set.image_mono (fun i hi => ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      exact hjK1 hi
    exact (F59.BaseApi.fixer_fundWt cs hω {j} g').mpr hmem j rfl
  have e1 : Sg cs g' (F16.xv χ (Rphi χ (-simpleRoot j))) = (1 / 2 : ℝ) • ω j := by
    rw [hcx, map_smul, hg'j]
  have e2 : Sg cs g' (F16.xv χ (Fp χ F θ (Rphi χ (-simpleRoot j)))) = (1 / 2 : ℝ) • ω k0 := by
    rw [hxd, map_smul, hgy]
  have hne : Rphi χ (-simpleRoot j) ≠ Fp χ F θ (Rphi χ (-simpleRoot j)) := by
    intro hcd'
    have h1 : (1 / 2 : ℝ) • ω j = (1 / 2 : ℝ) • ω k0 := by
      have h0 : Sg cs g' (F16.xv χ (Rphi χ (-simpleRoot j))) =
          Sg cs g' (F16.xv χ (Fp χ F θ (Rphi χ (-simpleRoot j)))) :=
        congrArg (fun x => Sg cs g' (F16.xv χ x)) hcd'
      rw [e1, e2] at h0
      exact h0
    have h2 := congrArg (fun x => F16.CoxeterMatrix.geometricForm M (simpleRoot j) x) h1
    simp only [map_smul, hω j j, hω k0 j] at h2
    have hjk : ¬ (j = k0) := fun h => hj h.symm
    simp [hjk] at h2
  exact ⟨Rphi χ (-simpleRoot j), Fp χ F θ (Rphi χ (-simpleRoot j)), g', 1 / 2, by norm_num,
    ⟨hne, pair_mem_gammaC χ hcA hdA hne hcd hdc, rfl, hFpd⟩, hsc, hdsign, e1, e2⟩

/-- OPP-CAP, case X: `θ j` lies outside the component of `j`. -/
theorem opp_cap_X [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (F : Refl) (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω)
    (j : B) (hj : F16.opp cs Set.univ (θ j) ≠ j) (hθj : θ j ∉ compSet M j) :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ d) = κ • ω (F16.opp cs Set.univ (θ j)) :=
  opp_cap_X_aux cs χ F θ hθM hθc hθ2 ω hω j hj (compSet M j) (compSet M (θ j)) (compSet_closed M j)
    (compSet_closed M (θ j)) (SimpleGraph.Reachable.refl j) (SimpleGraph.Reachable.refl (θ j))
    (fun i hiK hiK1 => hθj (hiK.trans hiK1.symm)) (fun x hx => theta_reach θ hθM hx)

end CaseX

end F59.OppAux
