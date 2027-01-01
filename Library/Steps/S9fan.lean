/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Carter
public import Library.Steps.S9top
public import Library.Steps.G4
public import Library.Steps.P1a
public import Library.Steps.P6i3
public import Library.Steps.Kpncf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Tools for statement 9.3: roots, the length criterion, subwords of reduced reflection words. -/

namespace S9NC

open F16

section

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "Bf" => CoxeterMatrix.geometricForm

theorem form_simple (i : B) : Bf M (simpleRoot i) (simpleRoot i) = 1 := by
  have h := F9.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [M.diagonal i] at h
  have h2 : F9.CoxeterMatrix.geometricForm M (F9.simpleRoot i) (F9.simpleRoot i) = 1 := by simpa using h
  exact h2

theorem form_root (cs : CoxeterSystem M W) {β : B →₀ ℝ} (h : β ∈ roots cs) : Bf M β β = 1 := by
  obtain ⟨w, i, rfl⟩ := h
  exact (F9.Glue.geometricForm_geometricRepresentation cs w _ _).trans (form_simple i)

theorem rho_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs (a * b) v =
    CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) := by
  rw [map_mul]; rfl

theorem rho_one (cs : CoxeterSystem M W) (v : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one]; rfl

theorem rho_inv (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs a⁻¹ (CoxeterSystem.geometricRepresentation cs a v) = v := by
  rw [← rho_mul, inv_mul_cancel, rho_one]

theorem rho_inv' (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs a⁻¹ v) = v := by
  rw [← rho_mul, mul_inv_cancel, rho_one]

theorem form_rho (cs : CoxeterSystem M W) (a : W) (u v : B →₀ ℝ) :
    Bf M (CoxeterSystem.geometricRepresentation cs a u) (CoxeterSystem.geometricRepresentation cs a v) = Bf M u v :=
  F9.Glue.geometricForm_geometricRepresentation cs a u v

theorem form_adj (cs : CoxeterSystem M W) (a : W) (u v : B →₀ ℝ) :
    Bf M (CoxeterSystem.geometricRepresentation cs a⁻¹ u) v = Bf M u (CoxeterSystem.geometricRepresentation cs a v) := by
  rw [← form_rho cs a, rho_inv']

theorem simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v = v - (2 * Bf M (simpleRoot i) v) • simpleRoot i := by
  unfold CoxeterSystem.geometricRepresentation
  rw [CoxeterSystem.lift_apply_simple]
  rfl

theorem refl_apply (cs : CoxeterSystem M W) {β : B →₀ ℝ} {t : W} (h : IsRootReflection cs β t) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs t v = v - (2 * Bf M β v) • β := by
  obtain ⟨w, i, rfl, rfl⟩ := h
  rw [rho_mul, rho_mul, simple_apply, map_sub, rho_inv', map_smul]
  congr 3
  rw [← form_rho cs w, rho_inv']

theorem isRefl {cs : CoxeterSystem M W} {β : B →₀ ℝ} {t : W} (h : IsRootReflection cs β t) : cs.IsReflection t := by
  obtain ⟨w, i, -, rfl⟩ := h
  exact ⟨w, i, rfl⟩

theorem exists_refl (cs : CoxeterSystem M W) {β : B →₀ ℝ} (h : β ∈ roots cs) : ∃ t, IsRootReflection cs β t := by
  obtain ⟨w, i, h⟩ := h
  exact ⟨_, w, i, h, rfl⟩

theorem rho_roots (cs : CoxeterSystem M W) (a : W) {β : B →₀ ℝ} (h : β ∈ roots cs) :
    CoxeterSystem.geometricRepresentation cs a β ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨a * w, i, rho_mul cs _ _ _⟩

theorem simple_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs := ⟨1, i, rho_one cs _⟩

/-- A nonnegative root on the line of `α_i` is `α_i`. -/
theorem single_root (cs : CoxeterSystem M W) {β : B →₀ ℝ} (h : β ∈ roots cs) (hn : IsNonneg β) (i : B) (hz : ∀ j, j ≠ i → β j = 0) :
    β = simpleRoot i := by
  have e : β = β i • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [simpleRoot]
    · rw [hz j hj]; simp [simpleRoot, Finsupp.single_eq_of_ne hj]
  have h1 := form_root cs h
  rw [e, map_smul, map_smul, LinearMap.smul_apply, form_simple, smul_eq_mul, smul_eq_mul, mul_one] at h1
  have h2 : β i = 1 := by nlinarith [hn i]
  rw [e, h2, one_smul]

/-- The deletion form of the length criterion. -/
theorem delete (cs : CoxeterSystem M W) {β : B →₀ ℝ} {t : W} (hβ : β ∈ positiveRoots cs) (ht : IsRootReflection cs β t) :
    ∀ ω : List B, IsNonneg (-(CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) β)) →
      ∃ ω' : List B, ω'.length + 1 = ω.length ∧ cs.wordProd ω * t = cs.wordProd ω' := by
  classical
  intro ω
  induction ω with
  | nil =>
    intro h
    exfalso
    rw [cs.wordProd_nil, rho_one] at h
    have h1 := form_root cs hβ.1
    have h0 : β = 0 := by
      ext i
      have a := h i
      have b := hβ.2 i
      rw [Finsupp.neg_apply] at a
      exact le_antisymm (neg_nonneg.1 a) b
    rw [h0] at h1
    simp at h1
  | cons i ω ih =>
    intro h
    rw [cs.wordProd_cons, rho_mul] at h
    set γ := CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) β with hγ
    have hγr : γ ∈ roots cs := rho_roots cs _ hβ.1
    by_cases hn : IsNonneg (-γ)
    · obtain ⟨ω', h1, h2⟩ := ih hn
      exact ⟨i :: ω', by simp [← h1], by rw [cs.wordProd_cons, cs.wordProd_cons, mul_assoc, h2]⟩
    · have hp : IsNonneg γ := by
        rcases (F9.Glue.root_nonneg_or_nonpos cs γ hγr).1 with a | a
        · exact a
        · exact absurd (fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)) hn
      have e : γ = simpleRoot i := by
        refine single_root cs hγr hp i fun j hj => le_antisymm ?_ (hp j)
        have a := h j
        rw [simple_apply] at a
        simp [simpleRoot, Finsupp.single_eq_of_ne hj] at a
        exact a
      have hr : IsRootReflection cs (simpleRoot i) (cs.wordProd ω * t * (cs.wordProd ω)⁻¹) := by
        obtain ⟨w, j, h1, h2⟩ := ht
        exact ⟨cs.wordProd ω * w, j, by rw [rho_mul, h1, ← e], by rw [h2]; group⟩
      have hs : IsRootReflection cs (simpleRoot i) (cs.simple i) := ⟨1, i, rho_one cs _, by simp⟩
      have hu := ((F16.Glue.rootReflection_bijective cs).1 (simpleRoot i) ⟨simple_roots cs i, fun j => by
        unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩).unique hr hs
      refine ⟨ω, rfl, ?_⟩
      rw [cs.wordProd_cons]
      have h3 : cs.wordProd ω * t = cs.simple i * cs.wordProd ω := by rw [← hu]; group
      rw [mul_assoc, h3, ← mul_assoc, cs.simple_mul_simple_self, one_mul]

/-- If `ℓ(m t_β) ≥ ℓ(m)` for a positive root `β`, then `m β` is positive. -/
theorem pos_of_len (cs : CoxeterSystem M W) {β : B →₀ ℝ} {t : W} (hβ : β ∈ positiveRoots cs) (ht : IsRootReflection cs β t) (m : W)
    (h : cs.length m ≤ cs.length (m * t)) : IsNonneg (CoxeterSystem.geometricRepresentation cs m β) := by
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ (rho_roots cs m hβ.1)).1 with a | a
  · exact a
  · exfalso
    obtain ⟨ω, h1, rfl⟩ := cs.exists_isReduced m
    obtain ⟨ω', h2, h3⟩ := delete cs hβ ht ω fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)
    rw [h3] at h
    have h4 := cs.length_wordProd_le ω'
    have h5 : cs.length (cs.wordProd ω) = ω.length := h1
    omega

theorem len_exists (cs : CoxeterSystem M W) (w : W) : ∃ ts : List W, ts.length = PRINTBR.reflLen cs w ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w :=
  F9.Carter.exists_list_reflLength cs w

theorem len_le (cs : CoxeterSystem M W) {w : W} (ts : List W) (h : ∀ t ∈ ts, cs.IsReflection t) (hp : ts.prod = w) : PRINTBR.reflLen cs w ≤ ts.length :=
  F9.Carter.reflLength_le_length cs ts h hp

theorem len_mul (cs : CoxeterSystem M W) (a b : W) : PRINTBR.reflLen cs (a * b) ≤ PRINTBR.reflLen cs a + PRINTBR.reflLen cs b := by
  obtain ⟨s, h1, h2, h3⟩ := len_exists cs a
  obtain ⟨t, h4, h5, h6⟩ := len_exists cs b
  rw [← h1, ← h4, ← List.length_append]
  exact len_le cs _ (fun x hx => (List.mem_append.1 hx).elim (h2 x) (h5 x)) (by rw [List.prod_append, h3, h6])

/-- Subwords of a word of reflections of roots: the letters with `p` can be moved to the front. -/
theorem subword (cs : CoxeterSystem M W) (p : (B →₀ ℝ) → Prop) {l : List (B →₀ ℝ)} {ts : List W} (h : List.Forall₂ (IsRootReflection cs) l ts) :
    ∃ (l' : List (B →₀ ℝ)) (ts' rs : List W), List.Forall₂ (IsRootReflection cs) l' ts' ∧ (∀ γ, γ ∈ l' ↔ γ ∈ l ∧ p γ) ∧
      (∀ r ∈ rs, cs.IsReflection r) ∧ l'.length + rs.length = l.length ∧ ts.prod = ts'.prod * rs.prod := by
  classical
  induction h with
  | nil => exact ⟨[], [], [], .nil, by simp, by simp, rfl, by simp⟩
  | @cons γ t l ts h1 h2 ih =>
    obtain ⟨l', ts', rs, a, b, c, d, e⟩ := ih
    by_cases hp : p γ
    · refine ⟨γ :: l', t :: ts', rs, .cons h1 a, fun δ => ?_, c, by simp only [List.length_cons]; omega, by simp [e, mul_assoc]⟩
      rw [List.mem_cons, List.mem_cons, b]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hp⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h'⟩
    · refine ⟨l', ts', (ts'.prod⁻¹ * t * ts'.prod) :: rs, a, fun δ => ?_, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · rw [List.mem_cons, b]
        constructor
        · exact fun h => ⟨Or.inr h.1, h.2⟩
        · rintro ⟨rfl | h, h'⟩
          · exact absurd h' hp
          · exact ⟨h, h'⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | h
        · have := (isRefl h1).conj ts'.prod⁻¹
          simpa using this
        · exact c r h
      · rw [List.prod_cons, List.prod_cons, e]; group

theorem fix_word (cs : CoxeterSystem M W) {l : List (B →₀ ℝ)} {ts : List W} (h : List.Forall₂ (IsRootReflection cs) l ts) (v : B →₀ ℝ)
    (hv : ∀ γ ∈ l, Bf M γ v = 0) : CoxeterSystem.geometricRepresentation cs ts.prod v = v := by
  induction h with
  | nil => exact rho_one cs v
  | @cons γ t l ts h1 h2 ih =>
    rw [List.prod_cons, rho_mul, ih fun δ hδ => hv δ (List.mem_cons_of_mem _ hδ), refl_apply cs h1, hv γ List.mem_cons_self]
    simp

/-- For a word of reflections of roots whose length is the reflection length, the fixed space of the product is the common orthogonal space. -/
theorem fix_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) {l : List (B →₀ ℝ)} {ts : List W} (h : List.Forall₂ (IsRootReflection cs) l ts)
    (hl : PRINTBR.reflLen cs ts.prod = l.length) (v : B →₀ ℝ) : v ∈ PRINTBR.fixSp cs ts.prod ↔ ∀ γ ∈ l, Bf M γ v = 0 := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (Fin l.length → ℝ) := LinearMap.pi fun j => Bf M (l.get j)
  have hL : ∀ v, v ∈ LinearMap.ker L ↔ ∀ γ ∈ l, Bf M γ v = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro h γ hγ
      obtain ⟨j, rfl⟩ := List.get_of_mem hγ
      exact congrFun h j
    · exact fun h => funext fun j => h _ (List.get_mem l j)
  have hle : LinearMap.ker L ≤ PRINTBR.fixSp cs ts.prod := by
    intro v hv
    change v ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs ts.prod - LinearMap.id)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, fix_word cs h v ((hL v).1 hv)]
    exact sub_self v
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤ l.length := by
    have := Submodule.finrank_le (LinearMap.range L)
    simpa using this
  have h3 := (CARTER.unitProof_CARTER.2.1) B W M cs ts.prod
  have h4 : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := by simp
  have e := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [← e]
  exact hL v

end

end S9NC

/-! The fibres of statement 9.4: positive cluster faces with all points in `Fix(π)`. -/

namespace S9NC

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

/-- The positive roots orthogonal to `Fix(π)`. -/
def pOf (cs : CoxeterSystem M W) (π : W) : Set (B →₀ ℝ) := {γ | γ ∈ positiveRoots cs ∧ ∀ v ∈ PRINTBR.fixSp cs π, Bf M γ v = 0}

theorem mf (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) : v ∈ PRINTBR.fixSp cs w ↔ ρ cs w v = v := HXPRINTBR.mem_fix

theorem word_roots (cs : CoxeterSystem M W) (ts : List W) (h : ∀ t ∈ ts, cs.IsReflection t) :
    ∃ l : List (B →₀ ℝ), List.Forall₂ (IsRootReflection cs) l ts ∧ ∀ γ ∈ l, γ ∈ positiveRoots cs := by
  induction ts with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons t ts ih =>
    obtain ⟨l, h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨β, ⟨hβ, hr⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).2 t (h t List.mem_cons_self)
    refine ⟨β :: l, .cons hr h1, fun γ hγ => ?_⟩
    rcases List.mem_cons.1 hγ with rfl | hγ
    · exact hβ
    · exact h2 γ hγ

theorem f2_len {cs : CoxeterSystem M W} {l : List (B →₀ ℝ)} {ts : List W} (h : List.Forall₂ (IsRootReflection cs) l ts) : ts.length = l.length :=
  h.length_eq.symm

/-- `Fix(π)` is the common orthogonal space of the positive roots of `Φ_π`. -/
theorem fix_of_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (π : W) (v : B →₀ ℝ) (h : ∀ γ ∈ pOf cs π, Bf M γ v = 0) : v ∈ PRINTBR.fixSp cs π := by
  obtain ⟨ts, h1, h2, h3⟩ := len_exists cs π
  obtain ⟨l, h4, h5⟩ := word_roots cs ts h2
  have h6 : PRINTBR.reflLen cs ts.prod = l.length := by rw [h3, ← h1, f2_len h4]
  have h7 := fix_eq cs h4 h6
  rw [h3] at h7
  exact (h7 v).2 fun γ hγ => h γ ⟨h5 γ hγ, fun u hu => (h7 u).1 hu γ hγ⟩

theorem x_lam [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B →₀ ℝ) :
    xv χ b = ρ cs (χ.prod false) (E1.lamP χ true b) := HXP6I3Aux.xv_eq_white_lamP χ b

theorem x_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B →₀ ℝ) :
    xv χ b - ρ cs (PRINTBR.coxC χ) (xv χ b) = b := F44.Bridge.xv_sub cs χ b

theorem x_form [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    2 * Bf M b (xv χ b) = 1 := by
  have h1 := x_sub cs χ b
  have h2 := form_rho cs (PRINTBR.coxC χ) (xv χ b) (xv χ b)
  have h3 : ρ cs (PRINTBR.coxC χ) (xv χ b) = xv χ b - b := by nth_rw 3 [← h1]; abel
  have h4 : Bf M (xv χ b) b = Bf M b (xv χ b) := F9.Glue.geometricForm_comm (M := M) _ _
  have h5 := form_root cs hb
  rw [h3, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h4, h5] at h2
  linarith

/-- For a noncrossing partition `π ≠ c` some point of a positive root is fixed by `π`. -/
theorem exists_pt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {π : W} (hπ : π ∈ PRINTBR.NC cs χ)
    (hne : π ≠ PRINTBR.coxC χ) : ∃ b ∈ positiveRoots cs, xv χ b ∈ PRINTBR.fixSp cs π := by
  set c := PRINTBR.coxC χ with hc
  have h0 : PRINTBR.reflLen cs π + PRINTBR.reflLen cs (π⁻¹ * c) = PRINTBR.reflLen cs c := hπ
  have hq : PRINTBR.reflLen cs (c * π⁻¹) = PRINTBR.reflLen cs (π⁻¹ * c) := by
    rw [← HXPRINTBR.reflLen_conj cs π (π⁻¹ * c)]; congr 1; group
  obtain ⟨ts, h1, h2, h3⟩ := len_exists cs (c * π⁻¹)
  obtain ⟨ps, k1, k2, k3⟩ := len_exists cs π
  cases ts with
  | nil =>
    exfalso
    apply hne
    rw [List.prod_nil] at h3
    exact (mul_inv_eq_one.1 h3.symm).symm
  | cons t R =>
    obtain ⟨l, h4, h5⟩ := word_roots cs (t :: R) h2
    obtain ⟨lp, k4, k5⟩ := word_roots cs ps k2
    cases h4 with
    | @cons β _ lR _ hβ hR =>
      have hβp := h5 β List.mem_cons_self
      refine ⟨β, hβp, ?_⟩
      have hw : List.Forall₂ (IsRootReflection cs) (lR ++ lp) (R ++ ps) := List.rel_append hR k4
      have hu : (R ++ ps).prod = t * c := by
        have ht : t * t = 1 := (h2 t List.mem_cons_self).mul_self
        have e : t * R.prod * π = c := by rw [← List.prod_cons, h3]; group
        rw [List.prod_append, k3, ← e, mul_assoc, ← mul_assoc t t, ht, one_mul]
      have hlen : PRINTBR.reflLen cs (R ++ ps).prod = (lR ++ lp).length := by
        apply le_antisymm
        · rw [← f2_len hw]
          exact len_le cs _ (fun x hx => (List.mem_append.1 hx).elim (fun h => h2 x (List.mem_cons_of_mem _ h)) (k2 x)) rfl
        · have a1 := len_mul cs t (t * c)
          have ht : t * t = 1 := (h2 t List.mem_cons_self).mul_self
          rw [← mul_assoc, ht, one_mul] at a1
          have a2 : PRINTBR.reflLen cs t ≤ 1 := len_le cs [t] (by simpa using h2 t List.mem_cons_self) (by simp)
          rw [hu, List.length_append, ← f2_len hR, ← f2_len k4]
          rw [List.length_cons] at h1
          omega
      have hx : xv χ β ∈ PRINTBR.fixSp cs (R ++ ps).prod := by
        rw [mf, hu, rho_mul, refl_apply cs hβ]
        have e1 := x_sub cs χ β
        have e2 := x_form cs χ hβp.1
        have e3 : ρ cs c (xv χ β) = xv χ β - β := by
          have e := sub_sub_cancel (xv χ β) (ρ cs c (xv χ β))
          rw [← e]; exact congrArg _ e1
        have e4 := form_root cs hβp.1
        rw [e3, map_sub, e4]
        have e5 : 2 * (Bf M β (xv χ β) - 1) = -1 := by linarith
        rw [e5]; module
      have hx2 := (fix_eq cs hw hlen _).1 hx
      rw [mf, ← k3]
      exact fix_word cs k4 _ fun γ hγ => hx2 γ (List.mem_append_right _ hγ)

theorem mem_gC [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  unfold gammaC
  simp only [Finset.mem_filter, Finset.mem_powerset]

section Fan

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem carrier (y : B →₀ ℝ) : ∃ S ∈ gammaC χ, ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • b := by
  obtain ⟨S, hS, t, ht, h⟩ := (F2A.unitProof_F2A B W M cs χ true).1 (E1.lamP χ true y)
  refine ⟨S, hS, t, ht, ?_⟩
  have e : HXF2AAux.lamL χ true (y - ∑ b ∈ S, t b • b) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero, HXF2AAux.lamL_apply, h]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, HXF2AAux.lamL_apply]
  exact sub_eq_zero.1 (HXF2AAux.lamL_inj χ true _ e)

theorem lam_sum (S : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ) : E1.lamP χ true (∑ b ∈ S, t b • b) = ∑ b ∈ S, t b • E1.lamP χ true b := by
  rw [← HXF2AAux.lamL_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, HXF2AAux.lamL_apply]

theorem fan_uniq {S S' : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (hS' : S' ∈ gammaC χ) (t t' : (B →₀ ℝ) → ℝ) (h0 : ∀ v, 0 ≤ t v) (h0' : ∀ v, 0 ≤ t' v)
    (hz : ∀ v, v ∉ S → t v = 0) (hz' : ∀ v, v ∉ S' → t' v = 0) (h : ∑ b ∈ S, t b • b = ∑ b ∈ S', t' b • b) : t = t' := by
  classical
  have red : ∀ {S : Finset (B →₀ ℝ)} (_ : S ∈ gammaC χ) (t : (B →₀ ℝ) → ℝ) (_ : ∀ v, 0 ≤ t v) (_ : ∀ v, v ∉ S → t v = 0),
      ∃ T ∈ gammaC χ, (∀ b ∈ T, 0 < t b) ∧ (∀ b, b ∉ T → t b = 0) ∧ ∑ b ∈ S, t b • b = ∑ b ∈ T, t b • b := by
    intro S hS t h0 hz
    refine ⟨S.filter fun b => 0 < t b, (gammaC_isComplex cs χ).2 S hS _ (Finset.filter_subset _ _), fun b hb => (Finset.mem_filter.1 hb).2,
      fun b hb => ?_, ?_⟩
    · by_cases hbS : b ∈ S
      · exact le_antisymm (not_lt.1 fun h => hb (Finset.mem_filter.2 ⟨hbS, h⟩)) (h0 b)
      · exact hz b hbS
    · symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hbS hb => ?_
      have : t b = 0 := le_antisymm (not_lt.1 fun h => hb (Finset.mem_filter.2 ⟨hbS, h⟩)) (h0 b)
      rw [this, zero_smul]
  obtain ⟨T, hT, p1, p2, p3⟩ := red hS t h0 hz
  obtain ⟨T', hT', q1, q2, q3⟩ := red hS' t' h0' hz'
  rw [p3, q3] at h
  have e := congrArg (E1.lamP χ true) h
  rw [lam_sum, lam_sum] at e
  obtain ⟨rfl, r⟩ := (F2A.unitProof_F2A B W M cs χ true).2 T hT T' hT' t t' p1 q1 e
  funext b
  by_cases hb : b ∈ T
  · exact r b hb
  · rw [p2 b hb, q2 b hb]

/-- The carrier of a nonnegative vector has positive roots only. -/
theorem carrier_pos (hirr : IsIrreducible M) {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hn : IsNonneg (∑ b ∈ S, t b • b)) : ∀ b ∈ S, b ∈ positiveRoots cs := by
  classical
  intro b hb
  obtain ⟨hs, hc⟩ := (mem_gC χ S).1 hS
  rcases (F16.mem_aPos cs b).1 (hs hb) with h | ⟨i, rfl⟩
  · exact h
  · exfalso
    have h := hn i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (-simpleRoot i)] at h
    · have h2 := ht _ hb
      simp only [simpleRoot] at h h2
      simp at h
      linarith
    · intro a ha hne
      rcases (F16.mem_aPos cs a).1 (hs ha) with h' | ⟨j, rfl⟩
      · have := (F44.Bridge.compat_neg_simpleRoot cs hirr χ i h').1 (hc _ hb _ ha hne.symm)
        simp [this]
      · have hij : j ≠ i := fun e => hne (by rw [e])
        simp [simpleRoot, Finsupp.single_eq_of_ne hij.symm]
    · exact fun h => absurd hb h

open Classical in
/-- The positive cluster faces with all points in `Fix(π)`. -/
noncomputable def Kf (π : W) : Finset (Finset (B →₀ ℝ)) :=
  (gammaC χ).filter fun f => ∀ b ∈ f, b ∈ positiveRoots cs ∧ xv χ b ∈ PRINTBR.fixSp cs π

theorem mem_Kf {π : W} {f : Finset (B →₀ ℝ)} : f ∈ Kf cs χ π ↔ f ∈ gammaC χ ∧ ∀ b ∈ f, b ∈ positiveRoots cs ∧ xv χ b ∈ PRINTBR.fixSp cs π := by
  classical
  unfold Kf; rw [Finset.mem_filter]

theorem Kf_cx (π : W) : F1.IsComplex (Kf cs χ π) :=
  ⟨(mem_Kf cs χ).2 ⟨(gammaC_isComplex cs χ).1, by simp⟩, fun s hs t hts => (mem_Kf cs χ).2
    ⟨(gammaC_isComplex cs χ).2 s ((mem_Kf cs χ).1 hs).1 t hts, fun b hb => ((mem_Kf cs χ).1 hs).2 b (hts hb)⟩⟩

theorem fib_contr (hirr : IsIrreducible M) {π : W} (hπ : π ∈ PRINTBR.NC cs χ) (hne : π ≠ PRINTBR.coxC χ) :
    ContractibleSpace (S9Top.R (Kf cs χ π)) := by
  classical
  let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ fun _ => LinearMap.id
  have hφ : ∀ v, φ v = ∑ i, v i := by
    intro v
    change v.sum (fun _ r => r) = _
    exact Finsupp.sum_fintype _ _ fun _ => rfl
  let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  refine S9Top.conv_contr (Kf_cx cs χ π) id φ ?_ ?_ ?_ ?_
  · intro σ hσ v hv
    have hp := (((mem_Kf cs χ).1 hσ).2 v hv).1
    rw [id, hφ]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp.2 i) fun h => ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp.2 i).1 h.symm
    have hv0 : v = 0 := by ext i; exact h0 i (Finset.mem_univ i)
    have h1 := form_root cs hp.1
    rw [hv0] at h1
    simp at h1
  · intro σ hσ τ hτ t t' h0 h0' hz hz' h
    exact fan_uniq cs χ ((mem_Kf cs χ).1 hσ).1 ((mem_Kf cs χ).1 hτ).1 t t' h0 h0' hz hz' h
  · intro σ hσ τ hτ t t' h0 h0' hz hz'
    obtain ⟨T, hT, s, hs, hy⟩ := carrier cs χ (∑ v ∈ σ, t v • id v + ∑ v ∈ τ, t' v • id v)
    have hnn : ∀ {σ : Finset (B →₀ ℝ)} (_ : σ ∈ Kf cs χ π) {t : (B →₀ ℝ) → ℝ} (_ : ∀ v, 0 ≤ t v), IsNonneg (∑ v ∈ σ, t v • id v) := by
      intro σ hσ t h0 i
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun v hv => mul_nonneg (h0 v) ((((mem_Kf cs χ).1 hσ).2 v hv).1.2 i)
    have hTp : ∀ b ∈ T, b ∈ positiveRoots cs := carrier_pos cs χ hirr hT hs (by
      rw [← hy]; intro i; exact add_nonneg (hnn hσ h0 i) (hnn hτ h0' i))
    refine ⟨T, (mem_Kf cs χ).2 ⟨hT, fun b hb => ⟨hTp b hb, fix_of_orth cs π _ fun γ hγ => ?_⟩⟩, fun b => if b ∈ T then s b else 0,
      fun v => ?_, fun v hv => if_neg hv, ?_⟩
    · -- the walls
      have hr : ρ cs (χ.prod false)⁻¹ γ ∈ roots cs := rho_roots cs _ hγ.1.1
      have key : ∀ δ ∈ positiveRoots cs, (∀ v, v ∈ PRINTBR.fixSp cs π → Bf M δ (ρ cs (χ.prod false)⁻¹ v) = 0) → Bf M δ (E1.lamP χ true b) = 0 := by
        intro δ hδ hδ0
        have hcar : G4.IsCarrier χ' true (E1.lamP χ true (∑ b ∈ T, s b • b)) T := ⟨hT, s, hs, lam_sum cs χ T s⟩
        have hw := ((G4.unitProof_G4 B W M cs χ' true δ hδ).1 _ T hcar).2 (by
          have hone : ∀ {σ : Finset (B →₀ ℝ)} (_ : σ ∈ Kf cs χ π), ∀ v ∈ σ, E1.lamP χ true v ∈ G2.Wall χ' true δ := by
            intro σ hσ v hv
            have h1 := (mem_Kf cs χ).1 hσ
            refine G2.unitProof_G2 B W M cs χ' true δ v hδ (((mem_gC χ σ).1 h1.1).1 hv) ?_
            have h2 := hδ0 _ (h1.2 v hv).2
            rw [x_lam, rho_inv] at h2
            change 2 * Bf M δ (E1.lamP χ true v) = 0
            rw [h2, mul_zero]
          have hsum : ∀ {σ : Finset (B →₀ ℝ)} (_ : σ ∈ Kf cs χ π) {t : (B →₀ ℝ) → ℝ} (_ : ∀ v, 0 ≤ t v),
              E1.lamP χ true (∑ v ∈ σ, t v • id v) ∈ G2.Wall χ' true δ := by
            intro σ hσ t h0
            have e : E1.lamP χ true (∑ v ∈ σ, t v • id v) = ∑ v ∈ σ, t v • E1.lamP χ true v := lam_sum cs χ σ t
            have fs : ∀ β : B →₀ ℝ, E1.formP M β (∑ v ∈ σ, t v • E1.lamP χ true v) = ∑ v ∈ σ, t v * E1.formP M β (E1.lamP χ true v) :=
              fun β => HXG4aAux.formP_sum β σ t _
            rw [e]
            refine ⟨?_, fun Ψ h1 h2 β₁ h3 => ?_⟩
            · rw [fs]; exact Finset.sum_eq_zero fun v hv => by rw [(hone hσ v hv).1, mul_zero]
            · rw [fs]; exact Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (h0 v) ((hone hσ v hv).2 Ψ h1 h2 β₁ h3)
          rw [← hy]
          have ea : E1.lamP χ true (∑ v ∈ σ, t v • id v + ∑ v ∈ τ, t' v • id v) =
              E1.lamP χ true (∑ v ∈ σ, t v • id v) + E1.lamP χ true (∑ v ∈ τ, t' v • id v) := HXF2AAux.lamP_add χ true _ _
          have fa : ∀ β u v : B →₀ ℝ, E1.formP M β (u + v) = E1.formP M β u + E1.formP M β v := by
            intro β u v; unfold E1.formP; rw [map_add, mul_add]
          have w1 := hsum hσ h0
          have w2 := hsum hτ h0'
          rw [ea]
          exact ⟨by rw [fa, w1.1, w2.1, add_zero], fun Ψ h1 h2 β₁ h3 => by rw [fa]; exact add_nonpos (w1.2 Ψ h1 h2 β₁ h3) (w2.2 Ψ h1 h2 β₁ h3)⟩)
        have h5 : 2 * Bf M δ (E1.lamP χ true b) = 0 := hw.2 b hb
        linarith
      rw [x_lam]
      have ad : ∀ u v : B →₀ ℝ, Bf M (ρ cs (χ.prod false)⁻¹ u) v = Bf M u (ρ cs (χ.prod false) v) := fun u v => form_adj cs _ u v
      rw [← ad]
      have orth : ∀ v, v ∈ PRINTBR.fixSp cs π → Bf M (ρ cs (χ.prod false)⁻¹ γ) (ρ cs (χ.prod false)⁻¹ v) = 0 := fun v hv => by
        rw [form_rho]; exact hγ.2 v hv
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with a | a
      · exact key _ ⟨hr, a⟩ orth
      · have h := key (-(ρ cs (χ.prod false)⁻¹ γ)) ⟨(F16.Glue.neg_mem_roots_iff cs _).2 hr, fun j => by
          rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)⟩ fun v hv => by rw [map_neg, LinearMap.neg_apply, orth v hv, neg_zero]
        rw [map_neg, LinearMap.neg_apply, neg_eq_zero] at h
        exact h
    · dsimp only
      split_ifs with h
      · exact (hs v h).le
      · exact le_rfl
    · rw [hy]
      exact Finset.sum_congr rfl fun b hb => by dsimp only; rw [if_pos hb]; rfl
  · obtain ⟨b, hb, hx⟩ := exists_pt cs χ hπ hne
    refine ⟨b, (mem_Kf cs χ).2 ⟨(mem_gC χ _).2 ⟨?_, ?_⟩, ?_⟩⟩
    · intro a ha
      rw [Finset.mem_singleton.1 ha]
      exact (F16.mem_aPos cs b).2 (Or.inl hb)
    · intro a ha a' ha' h
      exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 ha').symm) h
    · intro a ha
      rw [Finset.mem_singleton.1 ha]
      exact ⟨hb, hx⟩

end Fan

end S9NC

namespace S9NC

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem fan_facts (hirr : IsIrreducible M) (π : W) : ∃ φ : (B →₀ ℝ) →ₗ[ℝ] ℝ,
    (∀ σ ∈ Kf cs χ π, ∀ v ∈ σ, 0 < φ (id v)) ∧
    (∀ σ ∈ Kf cs χ π, ∀ τ ∈ Kf cs χ π, ∀ t t' : (B →₀ ℝ) → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∑ v ∈ σ, t v • id v = ∑ v ∈ τ, t' v • id v → t = t') ∧
    (∀ σ ∈ Kf cs χ π, ∀ τ ∈ Kf cs χ π, ∀ t t' : (B →₀ ℝ) → ℝ, (∀ v, 0 ≤ t v) → (∀ v, 0 ≤ t' v) → (∀ v, v ∉ σ → t v = 0) → (∀ v, v ∉ τ → t' v = 0) →
      ∃ κ ∈ Kf cs χ π, ∃ r : (B →₀ ℝ) → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ κ → r v = 0) ∧
        ∑ v ∈ κ, r v • id v = ∑ v ∈ σ, t v • id v + ∑ v ∈ τ, t' v • id v) := by
  classical
  let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ fun _ => LinearMap.id
  have hφ : ∀ v, φ v = ∑ i, v i := by
    intro v
    change v.sum (fun _ r => r) = _
    exact Finsupp.sum_fintype _ _ fun _ => rfl
  let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro σ hσ v hv
    have hp := (((mem_Kf cs χ).1 hσ).2 v hv).1
    rw [id, hφ]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp.2 i) fun h => ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp.2 i).1 h.symm
    have hv0 : v = 0 := by ext i; exact h0 i (Finset.mem_univ i)
    have h1 := form_root cs hp.1
    rw [hv0] at h1
    simp at h1
  · intro σ hσ τ hτ t t' h0 h0' hz hz' h
    exact fan_uniq cs χ ((mem_Kf cs χ).1 hσ).1 ((mem_Kf cs χ).1 hτ).1 t t' h0 h0' hz hz' h
  · intro σ hσ τ hτ t t' h0 h0' hz hz'
    obtain ⟨T, hT, s, hs, hy⟩ := carrier cs χ (∑ v ∈ σ, t v • id v + ∑ v ∈ τ, t' v • id v)
    have hnn : ∀ {σ : Finset (B →₀ ℝ)} (_ : σ ∈ Kf cs χ π) {t : (B →₀ ℝ) → ℝ} (_ : ∀ v, 0 ≤ t v), IsNonneg (∑ v ∈ σ, t v • id v) := by
      intro σ hσ t h0 i
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun v hv => mul_nonneg (h0 v) ((((mem_Kf cs χ).1 hσ).2 v hv).1.2 i)
    have hTp : ∀ b ∈ T, b ∈ positiveRoots cs := carrier_pos cs χ hirr hT hs (by
      rw [← hy]; intro i; exact add_nonneg (hnn hσ h0 i) (hnn hτ h0' i))
    refine ⟨T, (mem_Kf cs χ).2 ⟨hT, fun b hb => ⟨hTp b hb, fix_of_orth cs π _ fun γ hγ => ?_⟩⟩, fun b => if b ∈ T then s b else 0,
      fun v => ?_, fun v hv => if_neg hv, ?_⟩
    · -- the walls
      have hr : ρ cs (χ.prod false)⁻¹ γ ∈ roots cs := rho_roots cs _ hγ.1.1
      have key : ∀ δ ∈ positiveRoots cs, (∀ v, v ∈ PRINTBR.fixSp cs π → Bf M δ (ρ cs (χ.prod false)⁻¹ v) = 0) → Bf M δ (E1.lamP χ true b) = 0 := by
        intro δ hδ hδ0
        have hcar : G4.IsCarrier χ' true (E1.lamP χ true (∑ b ∈ T, s b • b)) T := ⟨hT, s, hs, lam_sum cs χ T s⟩
        have hw := ((G4.unitProof_G4 B W M cs χ' true δ hδ).1 _ T hcar).2 (by
          have hone : ∀ {σ : Finset (B →₀ ℝ)} (_ : σ ∈ Kf cs χ π), ∀ v ∈ σ, E1.lamP χ true v ∈ G2.Wall χ' true δ := by
            intro σ hσ v hv
            have h1 := (mem_Kf cs χ).1 hσ
            refine G2.unitProof_G2 B W M cs χ' true δ v hδ (((mem_gC χ σ).1 h1.1).1 hv) ?_
            have h2 := hδ0 _ (h1.2 v hv).2
            rw [x_lam, rho_inv] at h2
            change 2 * Bf M δ (E1.lamP χ true v) = 0
            rw [h2, mul_zero]
          have hsum : ∀ {σ : Finset (B →₀ ℝ)} (_ : σ ∈ Kf cs χ π) {t : (B →₀ ℝ) → ℝ} (_ : ∀ v, 0 ≤ t v),
              E1.lamP χ true (∑ v ∈ σ, t v • id v) ∈ G2.Wall χ' true δ := by
            intro σ hσ t h0
            have e : E1.lamP χ true (∑ v ∈ σ, t v • id v) = ∑ v ∈ σ, t v • E1.lamP χ true v := lam_sum cs χ σ t
            have fs : ∀ β : B →₀ ℝ, E1.formP M β (∑ v ∈ σ, t v • E1.lamP χ true v) = ∑ v ∈ σ, t v * E1.formP M β (E1.lamP χ true v) :=
              fun β => HXG4aAux.formP_sum β σ t _
            rw [e]
            refine ⟨?_, fun Ψ h1 h2 β₁ h3 => ?_⟩
            · rw [fs]; exact Finset.sum_eq_zero fun v hv => by rw [(hone hσ v hv).1, mul_zero]
            · rw [fs]; exact Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (h0 v) ((hone hσ v hv).2 Ψ h1 h2 β₁ h3)
          rw [← hy]
          have ea : E1.lamP χ true (∑ v ∈ σ, t v • id v + ∑ v ∈ τ, t' v • id v) =
              E1.lamP χ true (∑ v ∈ σ, t v • id v) + E1.lamP χ true (∑ v ∈ τ, t' v • id v) := HXF2AAux.lamP_add χ true _ _
          have fa : ∀ β u v : B →₀ ℝ, E1.formP M β (u + v) = E1.formP M β u + E1.formP M β v := by
            intro β u v; unfold E1.formP; rw [map_add, mul_add]
          have w1 := hsum hσ h0
          have w2 := hsum hτ h0'
          rw [ea]
          exact ⟨by rw [fa, w1.1, w2.1, add_zero], fun Ψ h1 h2 β₁ h3 => by rw [fa]; exact add_nonpos (w1.2 Ψ h1 h2 β₁ h3) (w2.2 Ψ h1 h2 β₁ h3)⟩)
        have h5 : 2 * Bf M δ (E1.lamP χ true b) = 0 := hw.2 b hb
        linarith
      rw [x_lam]
      have ad : ∀ u v : B →₀ ℝ, Bf M (ρ cs (χ.prod false)⁻¹ u) v = Bf M u (ρ cs (χ.prod false) v) := fun u v => form_adj cs _ u v
      rw [← ad]
      have orth : ∀ v, v ∈ PRINTBR.fixSp cs π → Bf M (ρ cs (χ.prod false)⁻¹ γ) (ρ cs (χ.prod false)⁻¹ v) = 0 := fun v hv => by
        rw [form_rho]; exact hγ.2 v hv
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with a | a
      · exact key _ ⟨hr, a⟩ orth
      · have h := key (-(ρ cs (χ.prod false)⁻¹ γ)) ⟨(F16.Glue.neg_mem_roots_iff cs _).2 hr, fun j => by
          rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)⟩ fun v hv => by rw [map_neg, LinearMap.neg_apply, orth v hv, neg_zero]
        rw [map_neg, LinearMap.neg_apply, neg_eq_zero] at h
        exact h
    · dsimp only
      split_ifs with h
      · exact (hs v h).le
      · exact le_rfl
    · rw [hy]
      exact Finset.sum_congr rfl fun b hb => by dsimp only; rw [if_pos hb]; rfl

end S9NC
