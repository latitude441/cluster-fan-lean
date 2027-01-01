/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3s93
public import Library.Steps.P3s91

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3S93X

open F16 S93

/-- The word theorem (Reading 2007, Remark 6.8), for every Coxeter element: let `c` be the product, in the order of the list `l`, of distinct
simple reflections. Then every `π ≤_T c` has a reduced word in reflections in which the reflection of each simple root of `Φ_π⁺` occurs exactly
once and no other letter occurs. (`l` need not contain every simple reflection.) -/
def UNIT_READ68 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (l : List B), l.Nodup →
    ∀ π : W, PRINTBR.absOrd cs π (l.map cs.simple).prod →
      ∃ (r : List (B →₀ ℝ)) (ts : List W), r.Nodup ∧ (∀ γ, γ ∈ r ↔ γ ∈ simpleOf cs π) ∧ List.Forall₂ (IsRootReflection cs) r ts ∧
        ts.prod = π ∧ PRINTBR.reflLen cs π = r.length

/-- **Lemma 9.3 of the earlier paper on the shellability of reflection-fixed complexes**, with no cited theorem as a premise. -/
def UNIT_S93X : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) (m : W),
    ∀ π ∈ PRINTBR.NC cs χ,
      (∀ v ∈ PRINTBR.fixSp cs π, ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs m v) = 0) →
      (∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar cs π), cs.length m ≤ cs.length x) →
        ∃ ξ ∈ PRINTBR.NC cs χ, {x : W | ∃ u ∈ parabolic cs K, x = m⁻¹ * u * m} = PRINTBR.ncPar cs ξ

end P3S93X

namespace R68

open F16 S93 S9NC

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

/-- The conclusion of the cited theorem for one element `π`. -/
def Good (cs : CoxeterSystem M W) (π : W) : Prop :=
  ∃ (l : List (B →₀ ℝ)) (ts : List W), l.Nodup ∧ (∀ γ, γ ∈ l ↔ γ ∈ simpleOf cs π) ∧ List.Forall₂ (IsRootReflection cs) l ts ∧
    ts.prod = π ∧ PRINTBR.reflLen cs π = l.length

/-- The product of the simple reflections of a word. -/
def cl (cs : CoxeterSystem M W) (l : List B) : W := (l.map cs.simple).prod

theorem form_symm (u v : B →₀ ℝ) : Bf M u v = Bf M v u := F9.Glue.geometricForm_comm (M := M) u v

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (h : β ∈ roots cs) : β ≠ 0 := by
  rintro rfl
  have := form_root cs h
  simp at this

theorem simple_nonneg (i : B) : IsNonneg (simpleRoot i : B →₀ ℝ) := fun j => by
  classical
  unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem simple_self (i : B) : (simpleRoot i : B →₀ ℝ) i = 1 := by simp [simpleRoot]

theorem simple_ne {i j : B} (h : j ≠ i) : (simpleRoot i : B →₀ ℝ) j = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne h]

/-- A simple reflection keeps each other positive root positive. -/
theorem simple_pos (cs : CoxeterSystem M W) (i : B) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) (hne : γ ≠ simpleRoot i) :
    ρ cs (cs.simple i) γ ∈ positiveRoots cs := by
  refine ⟨rho_roots cs _ hγ.1, ?_⟩
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ (rho_roots cs (cs.simple i) hγ.1)).1 with a | a
  · exact a
  · exfalso
    refine hne (single_root cs hγ.1 hγ.2 i fun j hj => le_antisymm ?_ (hγ.2 j))
    have h := a j
    rw [simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simple_ne hj, smul_zero, sub_zero] at h
    exact h

theorem posOf_ne (cs : CoxeterSystem M W) {γ : B →₀ ℝ} {π : W} (h : γ ∈ posOf cs π) : γ ≠ 0 := root_ne_zero cs h.1.1

section Conj

variable (cs : CoxeterSystem M W) (i : B)

theorem ss (v : B →₀ ℝ) : ρ cs (cs.simple i) (ρ cs (cs.simple i) v) = v := by
  rw [← rho_mul, cs.simple_mul_simple_self, rho_one]

theorem form_ss (u v : B →₀ ℝ) : Bf M (ρ cs (cs.simple i) u) v = Bf M u (ρ cs (cs.simple i) v) := by
  rw [← form_rho cs (cs.simple i), ss]

theorem conj_conj (π : W) : cs.simple i * (cs.simple i * π * cs.simple i) * cs.simple i = π := by
  have h := cs.simple_mul_simple_self i
  calc cs.simple i * (cs.simple i * π * cs.simple i) * cs.simple i = (cs.simple i * cs.simple i) * π * (cs.simple i * cs.simple i) := by group
    _ = π := by rw [h, one_mul, mul_one]

theorem conj_eq (π : W) : cs.simple i * π * cs.simple i = cs.simple i * π * (cs.simple i)⁻¹ := by rw [cs.inv_simple]

theorem fix_conj {π : W} {v : B →₀ ℝ} (hv : v ∈ PRINTBR.fixSp cs (cs.simple i * π * cs.simple i)) :
    ρ cs (cs.simple i) v ∈ PRINTBR.fixSp cs π := by
  rw [mf] at hv ⊢
  have h := congrArg (ρ cs (cs.simple i)) hv
  rwa [rho_mul, rho_mul, ss] at h

theorem posOf_conj {π : W} (hi : simpleRoot i ∉ posOf cs π) {γ : B →₀ ℝ} (hγ : γ ∈ posOf cs π) :
    ρ cs (cs.simple i) γ ∈ posOf cs (cs.simple i * π * cs.simple i) :=
  ⟨simple_pos cs i hγ.1 fun e => hi (e ▸ hγ), fun v hv => by rw [form_ss]; exact hγ.2 _ (fix_conj cs i hv)⟩

theorem not_posOf_conj {π : W} (hi : simpleRoot i ∉ posOf cs π) : simpleRoot i ∉ posOf cs (cs.simple i * π * cs.simple i) := by
  intro h
  refine hi ⟨⟨simple_roots cs i, simple_nonneg i⟩, fun v hv => ?_⟩
  have h1 := h.2 (ρ cs (cs.simple i) v) (by
    apply fix_conj cs i (π := cs.simple i * π * cs.simple i)
    rwa [conj_conj])
  rw [simple_apply, map_sub, map_smul, form_simple, smul_eq_mul] at h1
  linarith

theorem simpleOf_conj {π : W} (hi : simpleRoot i ∉ posOf cs π) {γ : B →₀ ℝ} (hγ : γ ∈ simpleOf cs π) :
    ρ cs (cs.simple i) γ ∈ simpleOf cs (cs.simple i * π * cs.simple i) := by
  refine ⟨posOf_conj cs i hi hγ.1, fun β₁ h1 β₂ h2 a b ha hb e => ?_⟩
  have k1 := posOf_conj cs i (not_posOf_conj cs i hi) h1
  have k2 := posOf_conj cs i (not_posOf_conj cs i hi) h2
  rw [conj_conj] at k1 k2
  have e' := congrArg (ρ cs (cs.simple i)) e
  rw [ss, map_add, map_smul, map_smul] at e'
  obtain ⟨r1, r2⟩ := hγ.2 _ k1 _ k2 a b ha hb e'
  exact ⟨by rw [← r1, ss], by rw [← r2, ss]⟩

theorem good_conj {π : W} (hi : simpleRoot i ∉ posOf cs π) (h : Good cs (cs.simple i * π * cs.simple i)) : Good cs π := by
  obtain ⟨l, ts, h1, h2, h3, h4, h5⟩ := h
  have hinj : Function.Injective (ρ cs (cs.simple i)) := fun u v e => by rw [← ss cs i u, e, ss]
  have hw : ∀ {l : List (B →₀ ℝ)} {ts : List W}, List.Forall₂ (IsRootReflection cs) l ts →
      List.Forall₂ (IsRootReflection cs) (l.map (ρ cs (cs.simple i))) (ts.map fun t => cs.simple i * t * (cs.simple i)⁻¹) ∧
      (ts.map fun t => cs.simple i * t * (cs.simple i)⁻¹).prod = cs.simple i * ts.prod * (cs.simple i)⁻¹ := by
    intro l ts h
    induction h with
    | nil => exact ⟨.nil, by simp⟩
    | @cons γ t l ts a _ ih =>
      refine ⟨.cons ?_ ih.1, ?_⟩
      · obtain ⟨w, j, rfl, rfl⟩ := a
        exact ⟨cs.simple i * w, j, rho_mul cs _ _ _, by group⟩
      · rw [List.map_cons, List.prod_cons, ih.2, List.prod_cons]; group
  refine ⟨l.map (ρ cs (cs.simple i)), _, h1.map hinj, fun γ => ?_, (hw h3).1, ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      have := simpleOf_conj cs i (not_posOf_conj cs i hi) ((h2 δ).1 hδ)
      rwa [conj_conj] at this
    · exact fun hγ => ⟨_, (h2 _).2 (simpleOf_conj cs i hi hγ), ss cs i γ⟩
  · rw [(hw h3).2, h4, ← conj_eq, conj_conj]
  · rw [List.length_map, ← h5, conj_eq, HXPRINTBR.reflLen_conj]

end Conj

section Fin

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W)

include cs in
theorem orth_orth (S : Submodule ℝ (B →₀ ℝ)) {γ : B →₀ ℝ} (h : ∀ v, (∀ δ ∈ S, Bf M δ v = 0) → Bf M γ v = 0) : γ ∈ S := by
  let G := CoxeterMatrix.geometricForm M
  have hG : LinearMap.BilinForm.Nondegenerate G := F73.RootApi.geometricForm_nondegenerate cs
  have hs : LinearMap.BilinForm.IsRefl G := fun u v e => by rw [show G v u = G u v from form_symm v u]; exact e
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hG hs S, LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  change G v γ = 0
  rw [show G v γ = G γ v from form_symm v γ]
  exact h v fun δ hδ => LinearMap.BilinForm.mem_orthogonal_iff.1 hv δ hδ

/-- If the root `α_i` is orthogonal to `Fix(π)`, then `s_i π` is shorter than `π`. -/
theorem len_drop {π : W} {i : B} (hi : simpleRoot i ∈ posOf cs π) :
    PRINTBR.reflLen cs (cs.simple i * π) + 1 ≤ PRINTBR.reflLen cs π := by
  have hR : simpleRoot i ∈ LinearMap.range (ρ cs π - LinearMap.id) := by
    refine orth_orth cs _ fun v hv => hi.2 v ?_
    have h1 : ρ cs π⁻¹ v - v = 0 := by
      refine (F73.RootApi.geometricForm_nondegenerate cs).2 _ fun u => ?_
      have h2 := hv (ρ cs π u - u) ⟨u, rfl⟩
      rw [map_sub, LinearMap.sub_apply] at h2
      change Bf M u (ρ cs π⁻¹ v - v) = 0
      rw [map_sub, ← form_rho cs π u, rho_inv']
      exact h2
    rw [mf]
    have h2 := congrArg (ρ cs π) (sub_eq_zero.1 h1)
    rw [rho_inv'] at h2
    exact h2.symm
  obtain ⟨u, hu⟩ := hR
  have hu' : ρ cs π u = u + simpleRoot i := by rw [← hu]; simp
  have hin : ∀ v ∈ PRINTBR.fixSp cs π, v ∈ PRINTBR.fixSp cs (cs.simple i * π) := fun v hv => by
    rw [mf, rho_mul, (mf cs π v).1 hv, simple_apply, hi.2 v hv]; simp
  have h1 : 2 * Bf M (simpleRoot i) u = -1 := by
    have h := form_rho cs π u u
    rw [hu', map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, form_simple, form_symm u (simpleRoot i)] at h
    linarith
  have hu2 : u ∈ PRINTBR.fixSp cs (cs.simple i * π) := by
    rw [mf, rho_mul, hu', simple_apply, map_add, form_simple, mul_add, h1]
    module
  have hu3 : u ∉ PRINTBR.fixSp cs π := fun h => by
    rw [mf, hu'] at h
    exact root_ne_zero cs (simple_roots cs i) (by simpa using h)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show PRINTBR.fixSp cs π ≤ PRINTBR.fixSp cs (cs.simple i * π) from hin)
    fun e => hu3 (e ▸ hu2))
  have c1 := carter cs π
  have c2 := carter cs (cs.simple i * π)
  omega

omit [Fintype B] [Finite W] in
theorem len_simple (i : B) : PRINTBR.reflLen cs (cs.simple i) ≤ 1 := len_le cs [cs.simple i] (by simpa using cs.isReflection_simple i) (by simp)

omit [Fintype B] [Finite W] in
theorem cl_cons (i : B) (l : List B) : cl cs (i :: l) = cs.simple i * cl cs l := by simp [cl]

omit [Fintype B] [Finite W] in
theorem cl_append (l l' : List B) : cl cs (l ++ l') = cl cs l * cl cs l' := by simp [cl]

/-- The step of the order when the first letter lies in `W_π`. -/
theorem step_ord {π : W} {i : B} {l : List B} (hi : simpleRoot i ∈ posOf cs π) (h : PRINTBR.absOrd cs π (cl cs (i :: l))) :
    PRINTBR.absOrd cs (cs.simple i * π) (cl cs l) ∧ PRINTBR.reflLen cs π = PRINTBR.reflLen cs (cs.simple i * π) + 1 := by
  have h0 : PRINTBR.reflLen cs π + PRINTBR.reflLen cs (π⁻¹ * cl cs (i :: l)) = PRINTBR.reflLen cs (cl cs (i :: l)) := h
  have h1 := len_drop cs hi
  have h2 := len_simple cs i
  have h3 := len_mul cs (cs.simple i) (cl cs l)
  have h4 := len_mul cs (cs.simple i * π) ((cs.simple i * π)⁻¹ * cl cs l)
  have h5 := len_mul cs (cs.simple i) (cs.simple i * π)
  rw [← mul_assoc, cs.simple_mul_simple_self, one_mul] at h5
  have e : (cs.simple i * π)⁻¹ * cl cs l = π⁻¹ * cl cs (i :: l) := by rw [cl_cons, mul_inv_rev, cs.inv_simple, mul_assoc]
  rw [mul_inv_cancel_left] at h4
  rw [← cl_cons] at h3
  constructor
  · change PRINTBR.reflLen cs _ + PRINTBR.reflLen cs _ = _
    rw [e] at h4 ⊢
    omega
  · omega

/-- The coefficient of `α_i` as a product with a fixed vector of each word without the letter `i`. -/
theorem weight (i : B) : ∃ ω : B →₀ ℝ, (∀ γ : B →₀ ℝ, Bf M γ ω = γ i) ∧ ∀ l : List B, i ∉ l → ρ cs (cl cs l) ω = ω := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hω' : ∀ i j, Bf M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have h1 : ∀ γ : B →₀ ℝ, Bf M γ (ω i) = γ i := by
    intro γ
    have e : γ = ∑ j, γ j • simpleRoot j := by
      ext k
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
      · simp [simpleRoot]
      · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
      · simp
    conv_lhs => rw [e]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, hω', ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j _ hj; rw [map_smul, LinearMap.smul_apply, hω', ite_eq_right hj, smul_zero]
    · simp
  refine ⟨ω i, h1, fun l => ?_⟩
  induction l with
  | nil => intro _; exact rho_one cs _
  | cons j l ih =>
    intro hj
    rw [List.mem_cons, not_or] at hj
    rw [cl_cons, rho_mul, ih hj.2, simple_apply, h1, simple_ne hj.1]
    simp

omit [Fintype B] in
theorem comb_sum_nonpos {S T : Finset (B →₀ ℝ)} {f g : (B →₀ ℝ) → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) (hg : ∀ x ∈ T, 0 ≤ g x)
    (h : ∀ x ∈ S, ∀ y ∈ T, Bf M x y ≤ 0) : Bf M (∑ x ∈ S, f x • x) (∑ y ∈ T, g y • y) ≤ 0 := by
  rw [map_sum (Bf M) (fun x => f x • x) S, LinearMap.sum_apply]
  refine Finset.sum_nonpos fun x hx => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (hf x hx) (Finset.sum_nonpos fun y hy => ?_)
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hg y hy) (h x hx y hy)

omit [Fintype B] [Finite W] in
/-- Two different simple roots of `Φ_π⁺` have an obtuse or a right angle. -/
theorem obtuse {π : W} {γ δ : B →₀ ℝ} (hγ : γ ∈ simpleOf cs π) (hδ : δ ∈ simpleOf cs π) (hne : γ ≠ δ) : Bf M γ δ ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht⟩ := exists_refl cs hδ.1.1.1
  have hr := rho_roots cs t hγ.1.1.1
  have e := refl_apply cs ht γ
  set ε := ρ cs t γ with hε
  have hk : 0 < 2 * Bf M δ γ := by rw [form_symm]; linarith
  have ho : ∀ v ∈ PRINTBR.fixSp cs π, Bf M ε v = 0 := fun v hv => by
    rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hγ.1.2 v hv, hδ.1.2 v hv]; simp
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with a | a
  · exact hne (hγ.2 ε ⟨⟨hr, a⟩, ho⟩ δ hδ.1 1 _ one_pos hk (by rw [e]; module)).2.symm
  · have hn : -ε ∈ posOf cs π := ⟨⟨(F16.Glue.neg_mem_roots_iff cs _).2 hr, fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)⟩,
      fun v hv => by rw [map_neg, LinearMap.neg_apply, ho v hv, neg_zero]⟩
    have hk' := inv_pos.2 hk
    refine hne (hδ.2 γ hγ.1 (-ε) hn _ _ hk' hk' ?_).1
    rw [e, ← smul_add]
    have : γ + -(γ - (2 * Bf M δ γ) • δ) = (2 * Bf M δ γ) • δ := by module
    rw [this, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- The step of the induction: the first letter of the word lies in `W_π`. -/
theorem good_step {π : W} {i : B} {l : List B} (hil : i ∉ l) (hi : simpleRoot i ∈ posOf cs π)
    (h : PRINTBR.absOrd cs (cs.simple i * π) (cl cs l)) (hlen : PRINTBR.reflLen cs π = PRINTBR.reflLen cs (cs.simple i * π) + 1)
    (hg : Good cs (cs.simple i * π)) : Good cs π := by
  classical
  obtain ⟨ω, hω, hωl⟩ := weight cs i
  have hω' : ω ∈ PRINTBR.fixSp cs (cs.simple i * π) := fix_anti cs h ((mf cs _ _).2 (hωl l hil))
  have hback : ∀ v, ρ cs π v = ρ cs (cs.simple i) (ρ cs (cs.simple i * π) v) := fun v => by rw [rho_mul, ss]
  have p1 : ∀ γ ∈ posOf cs (cs.simple i * π), γ i = 0 := fun γ hγ => by rw [← hω]; exact hγ.2 _ hω'
  have p2 : ∀ γ ∈ posOf cs (cs.simple i * π), γ ∈ posOf cs π := fun γ hγ => ⟨hγ.1, fun v hv => hγ.2 v (by
    rw [mf, rho_mul, (mf cs π v).1 hv, simple_apply, hi.2 v hv]; simp)⟩
  have p3 : ∀ γ ∈ posOf cs π, γ i = 0 → γ ∈ posOf cs (cs.simple i * π) := by
    intro γ hγ h0
    refine ⟨hγ.1, fun v hv => ?_⟩
    have h1 : v - (Bf M (simpleRoot i) v) • ω ∈ PRINTBR.fixSp cs π := by
      rw [mf, hback, (mf cs _ _).1 (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hω')), simple_apply, map_sub, map_smul, hω, simple_self]
      simp
    have h2 := hγ.2 _ h1
    rw [map_sub, map_smul, hω, h0, smul_zero, sub_zero] at h2
    exact h2
  obtain ⟨l1, ts1, g1, g2, g3, g4, g5⟩ := hg
  have hai : simpleRoot i ∉ l1 := fun hm => by
    have := p1 _ ((g2 _).1 hm).1
    rw [simple_self] at this; exact one_ne_zero this
  have zero2 : ∀ {β₁ β₂ : B →₀ ℝ} {a b : ℝ}, IsNonneg β₁ → IsNonneg β₂ → 0 < a → 0 < b → ∀ j, (a • β₁ + b • β₂) j = 0 → β₁ j = 0 ∧ β₂ j = 0 := by
    intro β₁ β₂ a b n1 n2 ha hb j e
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at e
    have q1 := mul_nonneg ha.le (n1 j)
    have q2 := mul_nonneg hb.le (n2 j)
    exact ⟨(mul_eq_zero.1 (by linarith : a * β₁ j = 0)).resolve_left ha.ne', (mul_eq_zero.1 (by linarith : b * β₂ j = 0)).resolve_left hb.ne'⟩
  have s1 : simpleRoot i ∈ simpleOf cs π := by
    refine ⟨hi, fun β₁ h1 β₂ h2 a b ha hb e => ?_⟩
    have hz : ∀ j, j ≠ i → β₁ j = 0 ∧ β₂ j = 0 := fun j hj => zero2 h1.1.2 h2.1.2 ha hb j (by rw [← e]; exact simple_ne hj)
    exact ⟨single_root cs h1.1.1 h1.1.2 i fun j hj => (hz j hj).1, single_root cs h2.1.1 h2.1.2 i fun j hj => (hz j hj).2⟩
  have s2 : ∀ γ ∈ simpleOf cs (cs.simple i * π), γ ∈ simpleOf cs π := by
    intro γ hγ
    refine ⟨p2 γ hγ.1, fun β₁ h1 β₂ h2 a b ha hb e => ?_⟩
    have hz := zero2 h1.1.2 h2.1.2 ha hb i (by rw [← e]; exact p1 γ hγ.1)
    exact hγ.2 β₁ (p3 _ h1 hz.1) β₂ (p3 _ h2 hz.2) a b ha hb e
  have hsr : IsRootReflection cs (simpleRoot i) (cs.simple i) := ⟨1, i, rho_one cs _, by simp⟩
  have hw : List.Forall₂ (IsRootReflection cs) (simpleRoot i :: l1) (cs.simple i :: ts1) := .cons hsr g3
  have hprod : (cs.simple i :: ts1).prod = π := by rw [List.prod_cons, g4, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hll : PRINTBR.reflLen cs (cs.simple i :: ts1).prod = (simpleRoot i :: l1).length := by rw [hprod, hlen, g5]; rfl
  have hall : ∀ δ ∈ simpleRoot i :: l1, δ ∈ simpleOf cs π := by
    intro δ hδ
    rcases List.mem_cons.1 hδ with rfl | hδ
    · exact s1
    · exact s2 δ ((g2 δ).1 hδ)
  refine ⟨simpleRoot i :: l1, cs.simple i :: ts1, List.nodup_cons.2 ⟨hai, g1⟩, fun γ => ⟨hall γ, fun hγ => ?_⟩, hw, hprod, by rw [← hll, hprod]⟩
  by_contra hnot
  have hγi : γ i ≠ 0 := by
    intro h0
    refine hnot (List.mem_cons_of_mem _ ((g2 γ).2 ⟨p3 γ hγ.1 h0, fun β₁ h1 β₂ h2 => hγ.2 β₁ (p2 _ h1) β₂ (p2 _ h2)⟩))
  let S : Finset (B →₀ ℝ) := (simpleRoot i :: l1).toFinset
  have hS : ∀ δ, δ ∈ S ↔ δ ∈ simpleRoot i :: l1 := fun δ => List.mem_toFinset
  have hspan : γ ∈ Submodule.span ℝ (S : Set (B →₀ ℝ)) := by
    refine orth_orth cs _ fun v hv => hγ.1.2 v ?_
    rw [← hprod]
    exact (fix_eq cs hw hll v).2 fun δ hδ => hv δ (Submodule.subset_span ((hS δ).2 hδ))
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hspan
  let P := S.filter fun δ => 0 < f δ
  let Q := S.filter fun δ => ¬ 0 < f δ
  set p := ∑ δ ∈ P, f δ • δ with hp
  set q := ∑ δ ∈ Q, (-f δ) • δ with hq
  have hpq : γ + q = p := by
    have h1 := Finset.sum_filter_add_sum_filter_not S (fun δ => 0 < f δ) fun δ => f δ • δ
    rw [hf] at h1
    rw [← h1, hq, hp, add_assoc, ← Finset.sum_add_distrib]
    simp [P]
  have hSs : ∀ δ ∈ S, δ ∈ simpleOf cs π := fun δ hδ => hall δ ((hS δ).1 hδ)
  have b1 : Bf M γ p ≤ 0 := by
    rw [hp, map_sum]
    refine Finset.sum_nonpos fun δ hδ => ?_
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hδ
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos d2.le (obtuse cs hγ (hSs δ d1) fun e => hnot (e ▸ (hS δ).1 d1))
  have b2 : Bf M q p ≤ 0 := by
    rw [hp, hq]
    refine comb_sum_nonpos (fun x hx => ?_) (fun x hx => (Finset.mem_filter.1 hx).2.le) fun x hx y hy => ?_
    · have := (Finset.mem_filter.1 hx).2; linarith
    · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
      exact obtuse cs (hSs x x1) (hSs y y1) fun e => x2 (e ▸ y2)
  have b3 : Bf M p p ≤ 0 := by
    nth_rw 1 [← hpq]
    rw [map_add, LinearMap.add_apply]
    exact add_nonpos b1 b2
  have b4 : p = 0 := by
    by_contra h0
    exact absurd (F9.Glue.geometricForm_pos cs _ h0) (not_lt.2 b3)
  have b5 : 0 ≤ q i := by
    rw [hq, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun δ hδ => ?_
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hδ
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) ((hSs δ d1).1.1.2 i)
  have b6 := DFunLike.congr_fun hpq i
  rw [b4, Finsupp.add_apply, Finsupp.zero_apply] at b6
  exact hγi (le_antisymm (by linarith) (hγ.1.1.2 i))

/-- `k` rotations of the word, applied to a vector. -/
noncomputable def rot (cs : CoxeterSystem M W) : ℕ → List B → (B →₀ ℝ) → (B →₀ ℝ)
  | 0, _, γ => γ
  | _ + 1, [], γ => γ
  | k + 1, i :: l, γ => rot cs k (l ++ [i]) (ρ cs (cs.simple i) γ)

omit [Fintype B] [Finite W] in
theorem rot_append (k : ℕ) : ∀ (a b : List B) (γ : B →₀ ℝ), rot cs (a.length + k) (a ++ b) γ = rot cs k (b ++ a) (ρ cs (cl cs a)⁻¹ γ) := by
  intro a
  induction a with
  | nil => intro b γ; simp [cl, rho_one]
  | cons i a ih =>
    intro b γ
    have e : (i :: a).length + k = (a.length + k) + 1 := by simp only [List.length_cons]; omega
    rw [e, List.cons_append]
    change rot cs (a.length + k) ((a ++ b) ++ [i]) (ρ cs (cs.simple i) γ) = _
    rw [List.append_assoc, ih, cl_cons, mul_inv_rev, cs.inv_simple, rho_mul, List.append_assoc]
    rfl

omit [Fintype B] [Finite W] in
theorem rot_full (l : List B) (γ : B →₀ ℝ) (j : ℕ) : rot cs (l.length * j) l γ = ρ cs ((cl cs l)⁻¹ ^ j) γ := by
  induction j generalizing γ with
  | zero => rw [Nat.mul_zero, pow_zero, rho_one]; rfl
  | succ j ih =>
    have h := rot_append cs (l.length * j) l [] γ
    rw [List.append_nil, List.nil_append] at h
    rw [Nat.mul_succ, Nat.add_comm, h, ih, ← rho_mul, pow_succ]

/-- Some rotation makes a root of `Φ_π` negative. -/
theorem exists_neg {l : List B} {π : W} (h : PRINTBR.absOrd cs π (cl cs l)) {γ : B →₀ ℝ} (hγ : γ ∈ posOf cs π) :
    ∃ k, ¬ IsNonneg (rot cs k l γ) := by
  by_contra hc
  push Not at hc
  set c := (cl cs l)⁻¹ with hcdef
  have hn : ∀ j : ℕ, IsNonneg (ρ cs (c ^ j) γ) := fun j => by rw [← rot_full]; exact hc _
  let N := orderOf c
  have hN : 0 < N := orderOf_pos c
  let v := ∑ j ∈ Finset.range N, ρ cs (c ^ j) γ
  have hv : ρ cs c v = v := by
    change ρ cs c (∑ j ∈ Finset.range N, ρ cs (c ^ j) γ) = ∑ j ∈ Finset.range N, ρ cs (c ^ j) γ
    rw [map_sum]
    have h1 := Finset.sum_range_succ (fun j => ρ cs (c ^ j) γ) N
    have h2 := Finset.sum_range_succ' (fun j => ρ cs (c ^ j) γ) N
    rw [h1, pow_orderOf_eq_one, pow_zero] at h2
    rw [add_right_cancel h2]
    exact Finset.sum_congr rfl fun j _ => by rw [← rho_mul, ← pow_succ']
  have hfix : v ∈ PRINTBR.fixSp cs π := fix_anti cs h ((mf cs _ _).2 (by
    have := congrArg (ρ cs (cl cs l)) hv
    rw [hcdef, rho_inv'] at this
    exact this.symm))
  have hpow : ∀ j : ℕ, ρ cs (c ^ j)⁻¹ v = v := by
    intro j
    have h1 : ρ cs (c ^ j) v = v := by
      induction j with
      | zero => rw [pow_zero, rho_one]
      | succ j ih => rw [pow_succ, rho_mul, hv, ih]
    have := rho_inv cs (c ^ j) v
    rwa [h1] at this
  have h0 : Bf M v v = 0 := by
    change Bf M (∑ j ∈ Finset.range N, ρ cs (c ^ j) γ) v = 0
    rw [map_sum (Bf M) (fun j => ρ cs (c ^ j) γ) (Finset.range N), LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := form_adj cs (c ^ j)⁻¹ γ v
    rw [inv_inv, hpow] at h1
    rw [h1]; exact hγ.2 v hfix
  have hv0 : v = 0 := by
    by_contra hne
    exact absurd (F9.Glue.geometricForm_pos cs _ hne) (by rw [show F9.CoxeterMatrix.geometricForm M v v = Bf M v v from rfl, h0]; exact lt_irrefl _)
  refine posOf_ne cs hγ ?_
  ext i
  have h1 := DFunLike.congr_fun hv0 i
  change (∑ j ∈ Finset.range N, ρ cs (c ^ j) γ) i = 0 at h1
  rw [Finsupp.finsetSum_apply] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn j i).1 h1 0 (Finset.mem_range.2 hN)
  rwa [pow_zero, rho_one] at h2

omit [Fintype B] [Finite W] in
theorem good_one : Good cs (1 : W) := by
  have hl : PRINTBR.reflLen cs (1 : W) = 0 := Nat.le_zero.1 (len_le cs [] (by simp) rfl)
  refine ⟨[], [], List.nodup_nil, fun γ => ⟨fun h => by simp at h, fun h => ?_⟩, .nil, rfl, hl⟩
  exfalso
  have := h.1.2 γ ((mf cs _ _).2 (rho_one cs γ))
  rw [form_root cs h.1.1.1] at this
  exact one_ne_zero this

/-- **The simple word of a noncrossing partition, for every Coxeter element of every standard parabolic subgroup.** -/
theorem good_all : ∀ (n : ℕ) (l : List B), l.length = n → l.Nodup → ∀ π, PRINTBR.absOrd cs π (cl cs l) → Good cs π := by
  intro n
  induction n with
  | zero =>
    intro l hl _ π h
    rw [List.length_eq_zero_iff.1 hl] at h
    have h0 : PRINTBR.reflLen cs π + PRINTBR.reflLen cs (π⁻¹ * 1) = PRINTBR.reflLen cs (1 : W) := h
    have h1 : PRINTBR.reflLen cs (1 : W) = 0 := Nat.le_zero.1 (len_le cs [] (by simp) rfl)
    obtain ⟨w, w1, -, w3⟩ := len_exists cs π
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    rw [this, List.prod_nil] at w3
    rw [← w3]; exact good_one cs
  | succ n ih =>
    have key : ∀ (k : ℕ) (l : List B), l.length = n + 1 → l.Nodup → ∀ π, PRINTBR.absOrd cs π (cl cs l) → ∀ γ ∈ posOf cs π,
        ¬ IsNonneg (rot cs k l γ) → Good cs π := by
      intro k
      induction k with
      | zero => exact fun l _ _ π _ γ hγ hneg => absurd hγ.1.2 hneg
      | succ k ihk =>
        intro l hl hnd π h γ hγ hneg
        obtain ⟨i, l', rfl⟩ : ∃ i l', l = i :: l' := by
          cases l with
          | nil => simp at hl
          | cons i l' => exact ⟨i, l', rfl⟩
        have hnd' := List.nodup_cons.1 hnd
        have hl' : l'.length = n := by simpa using hl
        by_cases hi : simpleRoot i ∈ posOf cs π
        · obtain ⟨o1, o2⟩ := step_ord cs hi h
          exact good_step cs hnd'.1 hi o1 o2 (ih l' hl' hnd'.2 _ o1)
        · refine good_conj cs i hi (ihk (l' ++ [i]) (by simp [hl']) ?_ _ ?_ _ (posOf_conj cs i hi hγ) hneg)
          · rw [List.nodup_append_comm]; simpa using hnd
          · have h0 : PRINTBR.reflLen cs π + PRINTBR.reflLen cs (π⁻¹ * cl cs (i :: l')) = PRINTBR.reflLen cs (cl cs (i :: l')) := h
            have e1 : cl cs (l' ++ [i]) = cs.simple i * cl cs (i :: l') * (cs.simple i)⁻¹ := by
              rw [cl_cons, cl_append, cs.inv_simple, ← mul_assoc, cs.simple_mul_simple_self, one_mul]; simp [cl]
            change PRINTBR.reflLen cs (cs.simple i * π * cs.simple i) + PRINTBR.reflLen cs ((cs.simple i * π * cs.simple i)⁻¹ * cl cs (l' ++ [i])) =
              PRINTBR.reflLen cs (cl cs (l' ++ [i]))
            have e2 : (cs.simple i * π * (cs.simple i)⁻¹)⁻¹ * (cs.simple i * cl cs (i :: l') * (cs.simple i)⁻¹) =
                cs.simple i * (π⁻¹ * cl cs (i :: l')) * (cs.simple i)⁻¹ := by group
            rw [e1, conj_eq, e2, HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj]
            exact h0
    intro l hl hnd π h
    by_cases hp : ∃ γ, γ ∈ posOf cs π
    · obtain ⟨γ, hγ⟩ := hp
      obtain ⟨k, hk⟩ := exists_neg cs h hγ
      exact key k l hl hnd π h γ hγ hk
    · have h1 : ∀ v, v ∈ PRINTBR.fixSp cs π := fun v => fix_of_orth cs π v fun γ hγ => absurd ⟨γ, hγ⟩ hp
      have h2 : PRINTBR.reflLen cs π = 0 := by
        have c1 := carter cs π
        have : PRINTBR.fixSp cs π = ⊤ := eq_top_iff.2 fun v _ => h1 v
        rw [this, finrank_top, Module.finrank_finsupp_self] at c1
        omega
      obtain ⟨w, w1, -, w3⟩ := len_exists cs π
      have : w = [] := List.length_eq_zero_iff.1 (by omega)
      rw [this, List.prod_nil] at w3
      rw [← w3]; exact good_one cs

end Fin

theorem reading68 : S93.CITED_READING68 := by
  intro B W _ M _ _ cs χ π hπ
  obtain ⟨l, h1, -, h3⟩ := coxC_elt χ
  exact good_all cs l.length l rfl h1 π (by
    change PRINTBR.absOrd cs π ((l.map cs.simple).prod)
    rw [← h3]; exact hπ)

end R68

theorem P3S93X.unitProof_READ68 : P3S93X.UNIT_READ68 := by
  intro B W _ M _ _ cs l hl π hπ
  exact R68.good_all cs l.length l rfl hl π hπ

theorem P3S93X.unitProof_S93X : P3S93X.UNIT_S93X := by
  intro B W _ M _ _ cs χ K m π hπ h1 h2
  exact S9NC.unitProof_S93 R68.reading68 B W M cs χ K m π hπ h1 h2
