/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux1

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Basic

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-- Membership in `Γ`: a subset of `Φ_{≥-1}` whose distinct elements are pairwise compatible. -/
theorem mem_gammaC {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

theorem negSimple_mem_aPos (cs : CoxeterSystem M W) (i : B) : -simpleRoot i ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

theorem negSimple_apply_self (i : B) : (-simpleRoot i : B →₀ ℝ) i = -1 := by
  simp [simpleRoot]

theorem negSimple_apply_ne {i j : B} (h : j ≠ i) : (-simpleRoot i : B →₀ ℝ) j = 0 := by
  simp [simpleRoot, Finsupp.single_apply, Ne.symm h]

open Classical in
/-- `{a, b}` is a face of `Γ` iff `a ∥ b` (the relation is symmetric by `hC1`). -/
theorem pair_mem_gammaC_iff {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ) {a b : B →₀ ℝ}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    ({a, b} : Finset (B →₀ ℝ)) ∈ gammaC χ ↔ Compat χ a b := by
  classical
  rw [mem_gammaC]
  constructor
  · rintro ⟨-, h⟩
    exact h a (by simp) b (by simp) hab
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h
      · exact (hC1.1 _ ha _ hb).1 h
      · exact absurd rfl hxy

/-- `-α_i ∥ b` iff `b_i = 0`. -/
theorem compat_negSimple_iff {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ) (i : B)
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) : Compat χ (-simpleRoot i) b ↔ b i = 0 := by
  have h := hC1.2 (-simpleRoot i) (negSimple_mem_aPos cs i) b hb 0 i (by simp)
  simpa using h

/-- Two distinct negative simple roots are compatible. -/
theorem compat_negSimple_negSimple {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ) {i j : B}
    (hij : j ≠ i) : Compat χ (-simpleRoot i) (-simpleRoot j) :=
  (compat_negSimple_iff hC1 i (negSimple_mem_aPos cs j)).2 (negSimple_apply_ne hij.symm)

end Basic

section Iso

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]

open Classical in
/-- `F` is an isomorphism of cluster complexes `Γ(χ) → Γ(χ₂)` (the hypotheses `hF`, `hface` of `iso_dih_diag`). -/
def GIso {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} (χ : Bicolouring cs) (χ₂ : Bicolouring cs₂)
    (F : (B →₀ ℝ) → (B₂ →₀ ℝ)) : Prop :=
  Set.BijOn F (aPos cs : Set (B →₀ ℝ)) (aPos cs₂ : Set (B₂ →₀ ℝ)) ∧
    ∀ f : Finset (B →₀ ℝ), f ⊆ aPos cs → (f ∈ gammaC χ ↔ f.image F ∈ gammaC χ₂)

variable {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}
  {F : (B →₀ ℝ) → (B₂ →₀ ℝ)}

open Classical in
/-- An isomorphism of complexes is an isomorphism of compatibility graphs (`Γ` is the flag complex of `∥`). -/
theorem GIso.compat_iff (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) (h : GIso χ χ₂ F) {a b : B →₀ ℝ}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) : Compat χ a b ↔ Compat χ₂ (F a) (F b) := by
  have hFa : F a ∈ aPos cs₂ := h.1.mapsTo ha
  have hFb : F b ∈ aPos cs₂ := h.1.mapsTo hb
  have hne : F a ≠ F b := fun e => hab (h.1.injOn ha hb e)
  have hsub : ({a, b} : Finset (B →₀ ℝ)) ⊆ aPos cs := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := h.2 _ hsub
  rw [pair_mem_gammaC_iff hC1 ha hb hab, mem_gammaC] at h1
  rw [h1]
  constructor
  · rintro ⟨-, hpair⟩
    refine hpair (F a) ?_ (F b) ?_ hne
    · rw [Finset.mem_image]; exact ⟨a, by simp, rfl⟩
    · rw [Finset.mem_image]; exact ⟨b, by simp, rfl⟩
  · intro hc
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [hFa, hFb]
    · intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨z', hz', rfl⟩ := hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
      · exact absurd rfl hxy
      · exact hc
      · exact (hC1₂.1 _ hFa _ hFb).1 hc
      · exact absurd rfl hxy

end Iso

section Roots

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

theorem root_form_self {cs : CoxeterSystem M W} {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    F16.CoxeterMatrix.geometricForm M β β = 1 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact F16.Glue.geometricForm_root_self cs w i

theorem mem_aPos_of_pos {cs : CoxeterSystem M W} {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) : β ∈ aPos cs :=
  (F16.mem_aPos cs β).2 (Or.inl hβ)

/-- A positive root supported at one index is that simple root. -/
theorem eq_simple_of_support {cs : CoxeterSystem M W} {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (p : B)
    (h : ∀ j, j ≠ p → β j = 0) : β = simpleRoot p := by
  have hsq : F16.CoxeterMatrix.geometricForm M β β = 1 := root_form_self hβ.1
  have hβeq : β = (β p) • simpleRoot p := by
    ext j
    by_cases hj : j = p
    · subst hj; simp [simpleRoot]
    · simp [simpleRoot, Finsupp.single_apply, hj, h j hj, Ne.symm hj]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, β = c • simpleRoot p := ⟨β p, hβeq⟩
  subst hc
  have h1 : c * c = 1 := by
    have h2 := hsq
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at h2
    linarith
  have h0 : 0 ≤ c := by
    have h3 : 0 ≤ (c • simpleRoot p) p := hβ.2 p
    simpa [simpleRoot] using h3
  have hc1 : c = 1 := by nlinarith
  rw [hc1, one_smul]

/-- A nonnegative vector has no negative coordinate, so it is not `-α_j`. -/
theorem ne_negSimple_of_nonneg {v : B →₀ ℝ} (hv : IsNonneg v) (j : B) : v ≠ -simpleRoot j := by
  intro e
  have h := hv j
  rw [e, negSimple_apply_self] at h
  linarith

theorem negSimple_ne_negSimple {i j : B} (h : j ≠ i) : (-simpleRoot j : B →₀ ℝ) ≠ -simpleRoot i := by
  intro e
  apply h
  have := neg_inj.1 e
  exact (Finsupp.single_left_inj (one_ne_zero)).1 this

/-- If `x = -α_p` and `y` is a positive root, `x ≠ y`, in the link of `-β`, incompatible, and every other vertex of
the link is compatible with both, then `y = α_p` and `p` is isolated in `I - β`. -/
theorem two_point_aux {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ) (β p : B)
    (y : B →₀ ℝ) (hy : y ∈ positiveRoots cs) (hpβ : p ≠ β) (hyβ : y β = 0)
    (hall : ∀ z ∈ aPos cs, z β = 0 → z ≠ -simpleRoot p → z ≠ y →
      Compat χ (-simpleRoot p) z ∧ Compat χ y z) :
    y = simpleRoot p ∧ ∀ j, j ≠ p → j ≠ β → M p j = 2 := by
  classical
  have hyA : y ∈ aPos cs := mem_aPos_of_pos hy
  have hsupp : ∀ j, j ≠ p → y j = 0 := by
    intro j hjp
    by_cases hjβ : j = β
    · rw [hjβ]; exact hyβ
    have hz := negSimple_mem_aPos cs j
    have hzβ : (-simpleRoot j : B →₀ ℝ) β = 0 := negSimple_apply_ne (Ne.symm hjβ)
    have hz1 : (-simpleRoot j : B →₀ ℝ) ≠ -simpleRoot p := negSimple_ne_negSimple hjp
    have hz2 : (-simpleRoot j : B →₀ ℝ) ≠ y := fun e => ne_negSimple_of_nonneg hy.2 j e.symm
    have hc := (hall _ hz hzβ hz1 hz2).2
    have hc' : Compat χ (-simpleRoot j) y := (hC1.1 y hyA _ hz).1 hc
    exact (compat_negSimple_iff hC1 j hyA).1 hc'
  have hyp : y = simpleRoot p := eq_simple_of_support hy p hsupp
  refine ⟨hyp, fun j hjp hjβ => ?_⟩
  by_contra hM
  -- z = s_j α_p = α_p + 2 cos(π / m) α_j
  have hMjp : M j p ≠ 2 := by
    intro e; apply hM; have hs : M p j = M j p := M.symmetric p j; rw [hs]; exact e
  have hM0 : M j p ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs j p
  have hM1 : M j p ≠ 1 := M.off_diagonal j p hjp
  have hM3 : 3 ≤ M j p := by omega
  have hcos : 0 < Real.cos (Real.pi / (M j p : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hm3 : (3 : ℝ) ≤ (M j p : ℝ) := by exact_mod_cast hM3
    have hmpos : (0 : ℝ) < (M j p : ℝ) := by linarith
    constructor
    · have : 0 < Real.pi / (M j p : ℝ) := div_pos Real.pi_pos hmpos
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ hmpos]
      nlinarith [Real.pi_pos]
  set z : B →₀ ℝ := F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot p) with hzdef
  have hzeq : z = simpleRoot p + (2 * Real.cos (Real.pi / (M j p : ℝ))) • simpleRoot j := by
    rw [hzdef, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    simp [sub_eq_add_neg, neg_neg, mul_neg, neg_mul]
  have hzroot : z ∈ roots cs := ⟨cs.simple j, p, rfl⟩
  have hzcoord : ∀ i, z i = (if i = p then 1 else 0) + (2 * Real.cos (Real.pi / (M j p : ℝ))) * (if i = j then 1 else 0) := by
    intro i
    rw [hzeq]
    simp [simpleRoot, Finsupp.single_apply, eq_comm]
  have hznn : IsNonneg z := by
    intro i
    rw [hzcoord i]
    have : 0 ≤ 2 * Real.cos (Real.pi / (M j p : ℝ)) := by positivity
    split_ifs <;> nlinarith
  have hzpos : z ∈ positiveRoots cs := ⟨hzroot, hznn⟩
  have hzA : z ∈ aPos cs := mem_aPos_of_pos hzpos
  have hzp : z p = 1 := by rw [hzcoord p]; simp [Ne.symm hjp]
  have hzj : z j = 2 * Real.cos (Real.pi / (M j p : ℝ)) := by rw [hzcoord j]; simp [hjp]
  have hzβ : z β = 0 := by
    rw [hzcoord β]
    have h1 : β ≠ p := Ne.symm hpβ
    have h2 : β ≠ j := Ne.symm hjβ
    simp [h1, h2]
  have hz1 : z ≠ -simpleRoot p := fun e => ne_negSimple_of_nonneg hznn p e
  have hz2 : z ≠ y := by
    intro e
    have : y j = 0 := hsupp j hjp
    rw [← e, hzj] at this
    linarith
  have hc := (hall z hzA hzβ hz1 hz2).1
  have := (compat_negSimple_iff hC1 p hzA).1 hc
  rw [hzp] at this
  exact one_ne_zero this

/-- in the link of
`-β`, a pair of incompatible vertices that are compatible with every other vertex of the link is `{-γ, γ}`, for a
node `γ` of `I - β` isolated in `I - β` (so a leaf of the irreducible diagram, joined to `β` only). -/
theorem two_point_factor {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ) (β : B)
    (x y : B →₀ ℝ) (hx : x ∈ aPos cs) (hy : y ∈ aPos cs) (hxβ : x β = 0) (hyβ : y β = 0) (hxy : x ≠ y)
    (hinc : ¬ Compat χ x y)
    (hall : ∀ z ∈ aPos cs, z β = 0 → z ≠ x → z ≠ y → Compat χ x z ∧ Compat χ y z) :
    ∃ γ, γ ≠ β ∧ (∀ j, j ≠ γ → j ≠ β → M γ j = 2) ∧
      ((x = -simpleRoot γ ∧ y = simpleRoot γ) ∨ (x = simpleRoot γ ∧ y = -simpleRoot γ)) := by
  rcases (F16.mem_aPos cs x).1 hx with hxp | ⟨p, rfl⟩
  · rcases (F16.mem_aPos cs y).1 hy with hyp | ⟨q, rfl⟩
    · -- both positive roots: x vanishes
      exfalso
      have hx0 : ∀ j, x j = 0 := by
        intro j
        by_cases hjβ : j = β
        · rw [hjβ]; exact hxβ
        have hz := negSimple_mem_aPos cs j
        have hzβ : (-simpleRoot j : B →₀ ℝ) β = 0 := negSimple_apply_ne (Ne.symm hjβ)
        have hz1 : (-simpleRoot j : B →₀ ℝ) ≠ x := fun e => ne_negSimple_of_nonneg hxp.2 j e.symm
        have hz2 : (-simpleRoot j : B →₀ ℝ) ≠ y := fun e => ne_negSimple_of_nonneg hyp.2 j e.symm
        have hc := (hall _ hz hzβ hz1 hz2).1
        have hc' : Compat χ (-simpleRoot j) x := (hC1.1 x hx _ hz).1 hc
        exact (compat_negSimple_iff hC1 j hx).1 hc'
      apply F16.Glue.root_ne_zero cs hxp.1
      ext j
      simpa using hx0 j
    · -- x positive, y = -α_q
      have hqβ : q ≠ β := by
        intro e; rw [e, negSimple_apply_self] at hyβ; norm_num at hyβ
      obtain ⟨hxq, hiso⟩ := two_point_aux hC1 β q x hxp hqβ hxβ (fun z hz hzβ hz1 hz2 => by
        have := hall z hz hzβ hz2 hz1
        exact ⟨this.2, this.1⟩)
      exact ⟨q, hqβ, fun j hjq hjβ => hiso j hjq hjβ, Or.inr ⟨hxq, rfl⟩⟩
  · rcases (F16.mem_aPos cs y).1 hy with hyp | ⟨q, rfl⟩
    · -- x = -α_p, y positive
      have hpβ : p ≠ β := by
        intro e; rw [e, negSimple_apply_self] at hxβ; norm_num at hxβ
      obtain ⟨hyp', hiso⟩ := two_point_aux hC1 β p y hyp hpβ hyβ hall
      exact ⟨p, hpβ, fun j hjp hjβ => hiso j hjp hjβ, Or.inl ⟨rfl, hyp'⟩⟩
    · -- both negative simple roots: compatible, contradiction
      exfalso
      have hpq : q ≠ p := by
        intro e; apply hxy; rw [e]
      exact hinc (compat_negSimple_negSimple hC1 hpq)

end Roots

end IsoApiAux1

end F51
