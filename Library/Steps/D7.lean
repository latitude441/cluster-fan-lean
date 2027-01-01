/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D5
public import Library.Steps.D3
public import Library.Steps.R7
public import Library.Steps.D4
public import Library.Steps.D6
public import Library.Steps.E2
public import Library.Steps.Lyr
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D7

open F26

open Classical in
/-- every finite
irreducible Coxeter system of rank `n ≥ 2` (`1 < Fintype.card B`), every colouring `χ`, both orders `e` (`J` = the class `e`,
`h = χ.order`, `m = ⌊h/2⌋`), every `q` with `(α_j, q) = 0` for `j ∈ J`, every elliptic `u ∈ G = Stab(q)`; the roots index themselves: `δ_i` is `i`), `e_i = ev i ∈ V_q` dual to them; -δ_i has the layer m}` for even `h`); `D` a chamber of `L`, `g ∈ G` and `T ⊆ Δ` with `g⁻¹ D` the cone on the
`e_i`, `i ∈ T`; `C` (the paper's `B`) `⊆ D` a chart cone that holds a new realised cell of the face `S` in its relative interior;
`v = ŷ` for a point `y` of the relative interior of this cell; `Δ_Ψ = {δ_i : (δ_i, v) = 0}`.
(b) for `i ≠ l` with `δ_i, δ_l ∈ Δ_Ψ`, `i^* = i`, `l^* = l` and `(δ_i, δ_l) ≠ 0`, exactly one of `i, l` is in `Δ₀`. -/
def UNIT_D7 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)),
    S4.IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) →
    ∀ wq : W, D3.IsLongestG χ e q wq →
    let star : (B →₀ ℝ) → (B →₀ ℝ) := fun i => -(CoxeterSystem.geometricRepresentation cs wq i)
    let Δ₀ : Finset (B →₀ ℝ) :=
      if χ.order % 2 = 1 then ∅ else Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2))

    ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D →
    ∀ g ∈ R0B.Stab cs q, ∀ T ⊆ Δ,
    (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D =
      {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ c i) ∧ x = ∑ i ∈ T, c i • ev i} →
    -- the chart cone `C` (the paper's `B`) and its new realised cell
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C → C ⊆ D →
    ∀ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S → R7.IsNew χ e q S →
    g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S →
    (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) →
    ∀ y ∈ R6.CellInt χ e g' S, ∀ v : B →₀ ℝ, R6.IsHat χ e q y v →
    let ΔΨ : Finset (B →₀ ℝ) := Δ.filter (fun i => E1.formP M i v = 0)
    -- item (a)
    D5.Oriented (Glue.toF16 χ) e (↑ΔΨ : Set (B →₀ ℝ)) ∧
    (∀ i ∈ Δ₀, D5.IsSink (Glue.toF16 χ) e (↑ΔΨ : Set (B →₀ ℝ)) i) ∧
    -- item (b)
    (∀ i ∈ ΔΨ, ∀ l ∈ ΔΨ, i ≠ l → star i = i → star l = l → E1.formP M i l ≠ 0 → ((i ∈ Δ₀ ∧ l ∉ Δ₀) ∨ (l ∈ Δ₀ ∧ i ∉ Δ₀)))

end D7

namespace HXD7C1

open F26

section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- hypotheses on a set `Ψ` of roots: closed under negation and under the reflections in its elements. -/
structure PsiOK (cs : CoxeterSystem M W) (Ψ : Set (B →₀ ℝ)) : Prop where
  r_sub : Ψ ⊆ roots cs
  r_neg : ∀ γ ∈ Ψ, -γ ∈ Ψ
  r_refl : ∀ a ∈ Ψ, ∀ γ ∈ Ψ, D2.refl M a γ ∈ Ψ

/-- the positive system of `Ψ` for a linear functional `g` -/
def Pg (Ψ : Set (B →₀ ℝ)) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) : Set (B →₀ ℝ) := {γ | γ ∈ Ψ ∧ 0 < g γ}

theorem refl_pos_aux {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hg0 : ∀ γ ∈ Ψ, g γ ≠ 0) {a : B →₀ ℝ} (ha : a ∈ D4.SimpleOf (Pg Ψ g)) {β : B →₀ ℝ}
    (hβ : β ∈ Pg Ψ g) (hne : β ≠ a) : D2.refl M a β ∈ Pg Ψ g := by
  classical
  have haP : a ∈ Pg Ψ g := ha.1
  have haΨ : a ∈ Ψ := haP.1
  have hga : 0 < g a := haP.2
  have hr : D2.refl M a β ∈ Ψ := hΨ.r_refl a haΨ β hβ.1
  refine ⟨hr, ?_⟩
  by_contra hcon
  have hlt : g (D2.refl M a β) < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hg0 _ hr)
  obtain ⟨γ', hγ'⟩ : ∃ γ' : B →₀ ℝ, γ' = -(D2.refl M a β) := ⟨_, rfl⟩
  have hγ'Ψ : γ' ∈ Ψ := by rw [hγ']; exact hΨ.r_neg _ hr
  have hgγ' : 0 < g γ' := by rw [hγ', map_neg]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = E1.formP M a β := ⟨_, rfl⟩
  have hrefl : D2.refl M a β = β - c • a := by
    rw [HXD3Lib.refl_apply_root (hΨ.r_sub haΨ) β, hc]
  have hsum : β + γ' = c • a := by rw [hγ', hrefl]; abel
  have hcpos : 0 < c := by
    have h1 : g β + g γ' = c * g a := by rw [← map_add, hsum, map_smul]; rfl
    have h2 : 0 < c * g a := by linarith [hβ.2]
    by_contra hc0
    push_neg at hc0
    nlinarith [mul_nonneg (neg_nonneg.2 hc0) hga.le]
  by_cases hγa : γ' = a
  · rw [hγa] at hsum
    have hβe : β = c • a - a := eq_sub_of_add_eq hsum
    have hβ2 : E1.formP M β β = 2 := HXD3Lib.formP_root_two (hΨ.r_sub hβ.1)
    have haa : E1.formP M a a = 2 := HXD3Lib.formP_root_two (hΨ.r_sub haΨ)
    have hβa : E1.formP M β a = c := by rw [HXR5.fP_symm, hc]
    have hβe' : β = (c - 1) • a := by rw [hβe, sub_smul, one_smul]
    have h3 : E1.formP M β β = (c - 1) * c := by
      have h6 := HXR5.fP_smul (M := M) β a (c - 1)
      rw [← hβe', hβa] at h6
      exact h6
    have h4 : (c - 2) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · apply hne
      rw [hβe', show c - 1 = 1 by linarith, one_smul]
    · linarith
  · apply ha.2
    refine ⟨{β, γ'}, fun x => (if x = β then 1 / c else 0) + (if x = γ' then 1 / c else 0), ?_, ?_⟩
    · intro x hx
      have hc1 : 0 < 1 / c := one_div_pos.2 hcpos
      have hnn : ∀ y : B →₀ ℝ, 0 ≤ (if y = β then 1 / c else 0) + (if y = γ' then 1 / c else 0) := by
        intro y
        split_ifs <;> linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact ⟨hβ, hne, hnn _⟩
      · rw [h]; exact ⟨⟨hγ'Ψ, hgγ'⟩, hγa, hnn _⟩
    · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ite_true]
      rw [← smul_add, hsum, smul_smul, one_div, inv_mul_cancel₀ hcpos.ne', one_smul]

theorem refl_image {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hg0 : ∀ γ ∈ Ψ, g γ ≠ 0) {a : B →₀ ℝ} (ha : a ∈ D4.SimpleOf (Pg Ψ g)) :
    D2.refl M a '' Pg Ψ g = insert (-a) (Pg Ψ g \ {a}) := by
  have haP : a ∈ Pg Ψ g := ha.1
  have har : a ∈ roots cs := hΨ.r_sub haP.1
  ext x
  constructor
  · rintro ⟨β, hβ, rfl⟩
    by_cases hβa : β = a
    · left; rw [hβa]; exact HXD3Lib.refl_self har
    · right
      refine ⟨refl_pos_aux hΨ g hg0 ha hβ hβa, ?_⟩
      intro hx
      rw [Set.mem_singleton_iff] at hx
      have h1 : β = -a := by
        have := congrArg (D2.refl M a) hx
        rw [HXD3Lib.refl_invol har, HXD3Lib.refl_self har] at this
        exact this
      have := hβ.2
      rw [h1, map_neg] at this
      linarith [haP.2]
  · intro hx
    rcases hx with rfl | ⟨hxP, hxa⟩
    · exact ⟨a, haP, HXD3Lib.refl_self har⟩
    · refine ⟨D2.refl M a x, refl_pos_aux hΨ g hg0 ha hxP hxa, HXD3Lib.refl_invol har x⟩

theorem refl_image_Pg {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    {a : B →₀ ℝ} (haΨ : a ∈ Ψ) :
    D2.refl M a '' Pg Ψ g = Pg Ψ (g.comp (D2.refl M a)) := by
  have har : a ∈ roots cs := hΨ.r_sub haΨ
  ext x
  constructor
  · rintro ⟨β, ⟨hβΨ, hβg⟩, rfl⟩
    refine ⟨hΨ.r_refl a haΨ β hβΨ, ?_⟩
    show 0 < g (D2.refl M a (D2.refl M a β))
    rw [HXD3Lib.refl_invol har]; exact hβg
  · rintro ⟨hxΨ, hxg⟩
    refine ⟨D2.refl M a x, ⟨hΨ.r_refl a haΨ x hxΨ, hxg⟩, HXD3Lib.refl_invol har x⟩

theorem refl_inj {a : B →₀ ℝ} (har : a ∈ roots cs) : Function.Injective (D2.refl M a) :=
  Function.LeftInverse.injective (fun x => HXD3Lib.refl_invol har x)

theorem Eform_neg_left (χ : F16.Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e (-x) y = -E1.Eform χ e x y := by
  simp [E1.Eform, Finset.sum_neg_distrib]
  abel

theorem Eform_neg_right (χ : F16.Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e x (-y) = -E1.Eform χ e x y := by
  simp [E1.Eform, Finset.sum_neg_distrib]
  abel

/-- the positive system after the reflections in the list `l` (the head is the last one applied) -/
noncomputable def Qs (M : CoxeterMatrix B) (Ψ : Set (B →₀ ℝ)) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) : List (B →₀ ℝ) → Set (B →₀ ℝ)
  | [] => Pg Ψ g
  | a :: l => D2.refl M a '' Qs M Ψ g l

theorem qs_form {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) (hg0 : ∀ γ ∈ Ψ, g γ ≠ 0) :
    ∀ l : List (B →₀ ℝ), (∀ a ∈ l, a ∈ Ψ) →
      ∃ g' : (B →₀ ℝ) →ₗ[ℝ] ℝ, (∀ γ ∈ Ψ, g' γ ≠ 0) ∧ Qs M Ψ g l = Pg Ψ g' := by
  intro l
  induction l with
  | nil => intro _; exact ⟨g, hg0, rfl⟩
  | cons a l ih =>
    intro hl
    obtain ⟨g', h0, h⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have haΨ : a ∈ Ψ := hl a (List.mem_cons_self ..)
    refine ⟨g'.comp (D2.refl M a), ?_, ?_⟩
    · intro γ hγ
      exact h0 _ (hΨ.r_refl a haΨ γ hγ)
    · show D2.refl M a '' Qs M Ψ g l = _
      rw [h]
      exact refl_image_Pg hΨ g' haΨ

theorem iter (hD5 : D5.UNIT_D5) {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) (χ : F16.Bicolouring cs) (e : Bool)
    (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) (hg0 : ∀ γ ∈ Ψ, g γ ≠ 0) (A : Set (B →₀ ℝ)) (hAP : A ⊆ Pg Ψ g)
    (hAorth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → E1.formP M a b = 0)
    (hX0 : D5.Oriented χ e (D4.SimpleOf (Pg Ψ g)))
    (hsrc : ∀ a ∈ A, D5.IsSource χ e (D4.SimpleOf (Pg Ψ g)) a) :
    ∀ l : List (B →₀ ℝ), l.Nodup → (∀ a ∈ l, a ∈ A) →
      D5.Oriented χ e (D4.SimpleOf (Qs M Ψ g l)) ∧
      (∀ b ∈ l, D5.IsSink χ e (D4.SimpleOf (Qs M Ψ g l)) (-b)) ∧
      (∀ a ∈ A, a ∉ l → D5.IsSource χ e (D4.SimpleOf (Qs M Ψ g l)) a) ∧
      (∀ γ, γ ∈ Qs M Ψ g l ↔ ((γ ∈ Pg Ψ g ∧ γ ∉ l) ∨ -γ ∈ l)) := by
  classical
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨hX0, by simp, fun a ha _ => hsrc a ha, ?_⟩
    intro γ
    simp [Qs]
  | cons a l ih =>
    intro hnd hlA
    obtain ⟨hnd1, hnd2⟩ := List.nodup_cons.1 hnd
    have haA : a ∈ A := hlA a (List.mem_cons_self ..)
    have hlA' : ∀ b ∈ l, b ∈ A := fun b hb => hlA b (List.mem_cons_of_mem _ hb)
    obtain ⟨hOri, hSink, hSrc, hset⟩ := ih hnd2 hlA'
    obtain ⟨g', hg0', hQ⟩ := qs_form hΨ g hg0 l (fun b hb => (hAP (hlA' b hb)).1)
    have haΨ : a ∈ Ψ := (hAP haA).1
    have har : a ∈ roots cs := hΨ.r_sub haΨ
    have hXroots : D4.SimpleOf (Qs M Ψ g l) ⊆ F16.roots cs := by
      intro x hx
      have h1 : x ∈ Qs M Ψ g l := hx.1
      rw [hQ] at h1
      exact hΨ.r_sub h1.1
    have hasrc := hSrc a haA hnd1
    have haX : a ∈ D4.SimpleOf (Qs M Ψ g l) := hasrc.1
    obtain ⟨hOri', hsinkA, hinv, hprop⟩ :=
      (hD5 B W M cs χ e (D4.SimpleOf (Qs M Ψ g l)) a hXroots hOri).1 hasrc
    have himg : D4.SimpleOf (D2.refl M a '' Qs M Ψ g l) = D2.refl M a '' D4.SimpleOf (Qs M Ψ g l) :=
      HXD6Aux.ind_image (D2.refl M a) (refl_inj har) (Qs M Ψ g l)
    have hX' : D4.SimpleOf (Qs M Ψ g (a :: l)) = D5.reflSet M a (D4.SimpleOf (Qs M Ψ g l)) := by
      show D4.SimpleOf (D2.refl M a '' Qs M Ψ g l) = _
      rw [himg]
      ext y
      simp only [D5.reflSet]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxa : x = a
        · left; rw [hxa]; exact HXD3Lib.refl_self har
        · right; exact ⟨x, ⟨hx, hxa⟩, rfl⟩
      · rintro (rfl | ⟨x, ⟨hx, _⟩, rfl⟩)
        · exact ⟨a, haX, HXD3Lib.refl_self har⟩
        · exact ⟨x, hx, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hX']; exact hOri'
    · intro b hb
      rw [hX']
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hsinkA
      · have hbA : b ∈ A := hlA' b hb'
        have hab : a ≠ b := fun h => hnd1 (h ▸ hb')
        have horth : E1.formP M a b = 0 := hAorth a haA b hbA hab
        have hsb := hSink b hb'
        have hb' : D2.refl M a (-b) = -b := by
          rw [HXD3Lib.refl_apply_root har, HXR5.fP_neg, horth]; simp
        have hbX : -b ∈ D4.SimpleOf (Qs M Ψ g l) := hsb.1
        have hbne : -b ≠ a := by
          intro h
          have h2 : b = -a := neg_eq_iff_eq_neg.1 h
          rw [h2, HXR5.fP_neg, HXD3Lib.formP_root_two har] at horth
          linarith
        refine ⟨Or.inr ⟨-b, ⟨hbX, hbne⟩, hb'⟩, ?_⟩
        rintro y (rfl | ⟨z, ⟨hzX, hza⟩, rfl⟩) hyb
        · rw [Eform_neg_left, hasrc.2 (-b) hbX hbne]; simp
        · have hzne : z ≠ -b := by
            intro h; apply hyb; rw [h, hb']
          have h3 := hinv z ⟨hzX, hza⟩ (-b) ⟨hbX, hbne⟩
          rw [hb'] at h3
          rw [h3]
          exact hsb.2 z hzX hzne
    · intro a' ha' hna'
      rw [hX']
      have h1 : a' ≠ a ∧ a' ∉ l := by
        constructor
        · intro h; exact hna' (h ▸ List.mem_cons_self ..)
        · intro h; exact hna' (List.mem_cons_of_mem _ h)
      exact hprop a' (hSrc a' ha' h1.2) h1.1 (hAorth a haA a' ha' (Ne.symm h1.1))
    · intro γ
      have hset2 : Qs M Ψ g (a :: l) = insert (-a) (Pg Ψ g' \ {a}) := by
        show D2.refl M a '' Qs M Ψ g l = _
        rw [hQ]
        rw [hQ] at haX
        exact refl_image hΨ g' hg0' haX
      rw [hset2]
      have hna : ¬ (-a ∈ A) := by
        intro h
        have h1 := (hAP h).2
        have h2 := (hAP haA).2
        rw [map_neg] at h1
        linarith
      constructor
      · rintro (rfl | ⟨hγ, hγa⟩)
        · right; simp
        · rw [← hQ, hset] at hγ
          rcases hγ with ⟨h1, h2⟩ | h1
          · left; exact ⟨h1, by simp only [List.mem_cons, not_or]; exact ⟨hγa, h2⟩⟩
          · right; exact List.mem_cons_of_mem _ h1
      · rintro (⟨h1, h2⟩ | h1)
        · simp only [List.mem_cons, not_or] at h2
          right
          refine ⟨?_, h2.1⟩
          rw [← hQ, hset]
          left; exact ⟨h1, h2.2⟩
        · rcases List.mem_cons.1 h1 with h2 | h2
          · left; exact (neg_eq_iff_eq_neg.1 h2)
          · right
            refine ⟨?_, ?_⟩
            · rw [← hQ, hset]; right; exact h2
            · intro hγa
              apply hna
              rw [hγa] at h2
              exact hlA' _ h2

end Gen

section C2

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

noncomputable def hL : (B →₀ ℝ) →ₗ[ℝ] ℝ := ∑ k : B, Finsupp.lapply k

theorem hL_apply (v : B →₀ ℝ) : hL v = ∑ k, v k := by
  simp [hL, LinearMap.sum_apply]

theorem hL_nonneg_of_nonneg {β : B →₀ ℝ} (h : IsNonneg β) : 0 ≤ hL β := by
  rw [hL_apply]; exact Finset.sum_nonneg (fun i _ => h i)

theorem hL_pos_of_nonneg {β : B →₀ ℝ} (hne : β ≠ 0) (h : IsNonneg β) : 0 < hL β := by
  rw [hL_apply]
  refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => h i)) ?_
  intro h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 h0.symm
  apply hne
  ext i
  simpa using h1 i (Finset.mem_univ i)

theorem root_cases {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    (0 < hL β ∧ IsNonneg β) ∨ (hL β < 0 ∧ IsNonneg (-β)) := by
  have hne := F26.Glue.root_ne_zero cs hβ
  rcases (F26.Glue.root_nonneg_or_nonpos cs β hβ).1 with h | h
  · left; exact ⟨hL_pos_of_nonneg hne h, h⟩
  · right
    have h' : IsNonneg (-β) := fun i => by simp only [Finsupp.coe_neg, Pi.neg_apply]; linarith [h i]
    refine ⟨?_, h'⟩
    have := hL_pos_of_nonneg (neg_ne_zero.2 hne) h'
    rw [map_neg] at this; linarith

theorem pos_iff {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ∈ positiveRoots cs ↔ 0 < hL β := by
  constructor
  · intro h
    rcases root_cases hβ with h1 | h1
    · exact h1.1
    · have := hL_nonneg_of_nonneg h.2; linarith [h1.1]
  · intro h
    refine ⟨hβ, ?_⟩
    rcases root_cases hβ with h1 | h1
    · exact h1.2
    · linarith [h1.1]

theorem negnn_iff {β : B →₀ ℝ} (hβ : β ∈ roots cs) : IsNonneg (-β) ↔ hL β < 0 := by
  constructor
  · intro h
    rcases root_cases hβ with h1 | h1
    · have := hL_nonneg_of_nonneg h; rw [map_neg] at this; linarith [h1.1]
    · exact h1.1
  · intro h
    rcases root_cases hβ with h1 | h1
    · linarith [h1.1]
    · exact h1.2

/-- the functional `γ ↦ ht(w⁻¹ γ)` -/
noncomputable def fw (cs : CoxeterSystem M W) (w : W) : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  hL.comp (CoxeterSystem.geometricRepresentation cs w⁻¹)

theorem fw_apply (w : W) (γ : B →₀ ℝ) :
    fw cs w γ = hL (CoxeterSystem.geometricRepresentation cs w⁻¹ γ) := rfl

theorem fw_ne {w : W} {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : fw cs w γ ≠ 0 := by
  rw [fw_apply]
  have hr := F26.Glue.geometricRepresentation_mem_roots cs w⁻¹ hγ
  rcases root_cases hr with h | h
  · exact h.1.ne'
  · exact h.1.ne

theorem inv_iff {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) (w : W) :
    γ ∈ W4B.invSet cs w ↔ fw cs w γ < 0 := by
  have hr := F26.Glue.geometricRepresentation_mem_roots cs w⁻¹ hγ.1
  constructor
  · rintro ⟨_, h⟩
    rw [fw_apply]; exact (negnn_iff hr).1 h
  · intro h
    exact ⟨hγ, (negnn_iff hr).2 h⟩

theorem fw_neg (w : W) (γ : B →₀ ℝ) : fw cs w (-γ) = - fw cs w γ := map_neg _ _

theorem fw_pos_iff {w : W} {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    0 < fw cs w γ ↔ CoxeterSystem.geometricRepresentation cs w⁻¹ γ ∈ positiveRoots cs := by
  rw [fw_apply]
  exact (pos_iff (F26.Glue.geometricRepresentation_mem_roots cs w⁻¹ hγ)).symm

variable (χ : Bicolouring cs) (e : Bool)

/-- `xx_k = c_{J'} c_J c_{J'} ⋯` (`k` factors) -/
noncomputable abbrev xx (k : ℕ) : W := F9.altProd (χ.prod (!e)) (χ.prod e) k

theorem layer_signs {a : B →₀ ℝ} {k : ℕ} (hl : W4B.IsLayer χ e a (k + 1)) :
    a ∈ positiveRoots cs ∧ 0 < fw cs (xx χ e k) a ∧ fw cs (xx χ e (k + 1)) a < 0 ∧ k + 1 ≤ χ.order := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  rw [Nat.add_sub_cancel] at h4
  have hpos : a ∈ positiveRoots cs := h3.1
  refine ⟨hpos, ?_, (inv_iff hpos _).1 h3, h2⟩
  have h5 : ¬ fw cs (xx χ e k) a < 0 := fun h => h4 ((inv_iff hpos _).2 h)
  exact lt_of_le_of_ne (not_lt.1 h5) (fw_ne hpos.1).symm

theorem layer_of_signs {a : B →₀ ℝ} {k : ℕ} (hpos : a ∈ positiveRoots cs) (h1 : 0 < fw cs (xx χ e k) a)
    (h2 : fw cs (xx χ e (k + 1)) a < 0) (hk : k + 1 ≤ χ.order) : W4B.IsLayer χ e a (k + 1) := by
  refine ⟨by omega, hk, (inv_iff hpos _).2 h2, ?_⟩
  rw [Nat.add_sub_cancel]
  intro h
  have := (inv_iff hpos _).1 h
  linarith

theorem layer_le_iff (hLY : LYR.UNIT_LYR) (hirr : IsIrreducible M) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) {t : ℕ}
    (ht : W4B.IsLayer χ e γ t) {s : ℕ} (hs : s ≤ χ.order) : t ≤ s ↔ fw cs (xx χ e s) γ < 0 := by
  obtain ⟨-, -, -, hiff⟩ := hLY B W M cs hirr χ e
  refine (hiff γ t ht s hs).trans ?_
  rw [fw_apply]
  exact negnn_iff (F26.Glue.geometricRepresentation_mem_roots cs _ hγ)

theorem set_formula (hLY : LYR.UNIT_LYR) (hirr : IsIrreducible M) {k : ℕ} (hk : k + 1 ≤ χ.order)
    {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    0 < fw cs (xx χ e (k + 1)) γ ↔
      ((0 < fw cs (xx χ e k) γ ∧ ¬ W4B.IsLayer χ e γ (k + 1)) ∨ W4B.IsLayer χ e (-γ) (k + 1)) := by
  obtain ⟨-, -, hex, -⟩ := hLY B W M cs hirr χ e
  have hkh : k ≤ χ.order := by omega
  have hnγ : -γ ∈ roots cs := (F26.Glue.neg_mem_roots_iff cs γ).2 hγ
  rcases root_cases hγ with ⟨hp, -⟩ | ⟨hp, -⟩
  · -- γ positive
    have hpos : γ ∈ positiveRoots cs := (pos_iff hγ).2 hp
    obtain ⟨t, ht, huniq⟩ := hex γ hpos
    have hlay : W4B.IsLayer χ e γ (k + 1) ↔ t = k + 1 := by
      constructor
      · intro h; exact (huniq (k + 1) h).symm
      · intro h; rw [← h]; exact ht
    have hneg : ¬ W4B.IsLayer χ e (-γ) (k + 1) := by
      intro h
      have h1 := (pos_iff hnγ).1 (layer_signs χ e h).1
      rw [map_neg] at h1; linarith
    have a1 : 0 < fw cs (xx χ e (k + 1)) γ ↔ ¬ t ≤ k + 1 := by
      rw [layer_le_iff χ e hLY hirr hγ ht hk]
      constructor
      · intro h h'; linarith
      · intro h; exact lt_of_le_of_ne (not_lt.1 h) (fw_ne hγ).symm
    have a2 : 0 < fw cs (xx χ e k) γ ↔ ¬ t ≤ k := by
      rw [layer_le_iff χ e hLY hirr hγ ht hkh]
      constructor
      · intro h h'; linarith
      · intro h; exact lt_of_le_of_ne (not_lt.1 h) (fw_ne hγ).symm
    rw [a1, a2, hlay]
    simp only [hneg, or_false]
    omega
  · -- γ negative
    have hpos : -γ ∈ positiveRoots cs := (pos_iff hnγ).2 (by rw [map_neg]; linarith)
    obtain ⟨t, ht, huniq⟩ := hex (-γ) hpos
    have hlay : W4B.IsLayer χ e (-γ) (k + 1) ↔ t = k + 1 := by
      constructor
      · intro h; exact (huniq (k + 1) h).symm
      · intro h; rw [← h]; exact ht
    have hneg : ¬ W4B.IsLayer χ e γ (k + 1) := by
      intro h
      have h1 := (pos_iff hγ).1 (layer_signs χ e h).1
      linarith
    have b : ∀ s, s ≤ χ.order → (t ≤ s ↔ 0 < fw cs (xx χ e s) γ) := by
      intro s hs
      refine (layer_le_iff χ e hLY hirr hnγ ht hs).trans ?_
      rw [fw_neg]; exact neg_lt_zero
    rw [← b _ hk, ← b _ hkh, hlay]
    simp only [hneg, not_false_eq_true, and_true]
    omega

theorem layer_orth {a b : B →₀ ℝ} {s : ℕ} (ha : W4B.IsLayer χ e a s) (hb : W4B.IsLayer χ e b s) (hab : a ≠ b) :
    E1.formP M a b = 0 := by
  obtain ⟨i, hi, hai⟩ := HXE2Aux.layer_form cs χ e a s ha
  obtain ⟨j, hj, hbj⟩ := HXE2Aux.layer_form cs χ e b s hb
  have hij : i ≠ j := fun h => hab (by rw [hai, hbj, h])
  have hcol : χ.colour i = χ.colour j := hi.trans hj.symm
  rw [hai, hbj, HXR5.fP_rep]
  have h0 := F26.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hcol
  show 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0
  rw [h0]; ring

theorem root_supp_one {β : B →₀ ℝ} (hβ : β ∈ roots cs) (hnn : IsNonneg β) {i : B}
    (h0 : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i := by
  have h1 : β = β i • simpleRoot i := by
    ext l
    by_cases hl : l = i
    · subst hl; simp [F26.simpleRoot, Finsupp.single_apply]
    · simp [h0 l hl, F26.simpleRoot, Finsupp.single_apply, hl]
  have key : ∀ x : ℝ, E1.formP M (x • simpleRoot i) (x • simpleRoot i) = x * x * 2 := by
    intro x
    rw [HXR5.fP_smul, HXR5.fP_symm (x • simpleRoot i) (simpleRoot i), HXR5.fP_smul,
      HXD3Lib.formP_root_two (F26.Glue.simpleRoot_mem_roots cs i)]
    ring
  have h2 : E1.formP M β β = 2 := HXD3Lib.formP_root_two hβ
  have h3 : β i * β i * 2 = 2 := by
    rw [← key (β i), ← h1]; exact h2
  have h4 : β i = 1 := by
    have := hnn i
    nlinarith
  rw [h1, h4, one_smul]

theorem layer_indec {Ψ : Set (B →₀ ℝ)} (hΨsub : Ψ ⊆ roots cs) {k : ℕ} {a : B →₀ ℝ}
    (haΨ : a ∈ Ψ) (hl : W4B.IsLayer χ e a (k + 1)) :
    a ∈ D4.SimpleOf (Pg Ψ (fw cs (xx χ e k))) := by
  classical
  have hsig := layer_signs χ e hl
  have haP : a ∈ Pg Ψ (fw cs (xx χ e k)) := ⟨haΨ, hsig.2.1⟩
  refine ⟨haP, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  obtain ⟨i, -, hai⟩ := HXE2Aux.layer_form cs χ e a (k + 1) hl
  rw [Nat.add_sub_cancel] at hai
  have hinv : ∀ v, CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹
      (CoxeterSystem.geometricRepresentation cs (xx χ e k) v) = v := by
    intro v
    have := F26.Glue.geometricRepresentation_apply_inv_apply cs (xx χ e k)⁻¹ v
    rwa [inv_inv] at this
  have h1 : simpleRoot i = ∑ β ∈ T, c β • CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹ β := by
    have := congrArg (CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹) hsum
    rw [hai, hinv, map_sum] at this
    simpa [map_smul] using this
  have hβ'nn : ∀ β ∈ T, IsNonneg (CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹ β) := by
    intro β hβ
    have hP := (hT β hβ).1
    have := (fw_pos_iff (hΨsub hP.1)).1 hP.2
    exact this.2
  have hβ'root : ∀ β ∈ T, CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹ β ∈ roots cs := by
    intro β hβ
    exact F26.Glue.geometricRepresentation_mem_roots cs _ (hΨsub (hT β hβ).1.1)
  have hcnn : ∀ β ∈ T, 0 ≤ c β := fun β hβ => (hT β hβ).2.2
  have hzero : ∀ β ∈ T, c β = 0 := by
    intro β hβ
    by_contra hcb
    have hcpos : 0 < c β := lt_of_le_of_ne (hcnn β hβ) (Ne.symm hcb)
    have hcoord : ∀ l, l ≠ i → CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹ β l = 0 := by
      intro l hli
      have h2 := congrArg (fun v : B →₀ ℝ => (Finsupp.lapply l : (B →₀ ℝ) →ₗ[ℝ] ℝ) v) h1
      simp only [map_sum, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul] at h2
      rw [F26.Glue.simpleRoot_apply_of_ne hli] at h2
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun β' hβ' =>
        mul_nonneg (hcnn β' hβ') (hβ'nn β' hβ' l))).1 h2.symm β hβ
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hcb
      · exact h4
    have h5 := root_supp_one (hβ'root β hβ) (hβ'nn β hβ) hcoord
    apply (hT β hβ).2.1
    have h7 : CoxeterSystem.geometricRepresentation cs (xx χ e k)
        (CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹ β) = β :=
      F26.Glue.geometricRepresentation_apply_inv_apply cs _ β
    calc β = CoxeterSystem.geometricRepresentation cs (xx χ e k)
          (CoxeterSystem.geometricRepresentation cs (xx χ e k)⁻¹ β) := h7.symm
      _ = CoxeterSystem.geometricRepresentation cs (xx χ e k) (simpleRoot i) := by rw [h5]
      _ = a := hai.symm
  have h6 : simpleRoot i = 0 := by
    rw [h1]; exact Finset.sum_eq_zero (fun β hβ => by rw [hzero β hβ, zero_smul])
  exact F26.Glue.simpleRoot_ne_zero i h6

theorem source_of_layer (hLY : LYR.UNIT_LYR) (hE2 : E2.UNIT_E2) (hirr : IsIrreducible M) {Ψ : Set (B →₀ ℝ)}
    (hΨsub : Ψ ⊆ roots cs) {k : ℕ} (hk : k + 1 ≤ χ.order)
    (hori : D5.Oriented (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e k)))))
    {a : B →₀ ℝ} (haΨ : a ∈ Ψ) (hl : W4B.IsLayer χ e a (k + 1)) :
    D5.IsSource (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e k)))) a := by
  have haX := layer_indec χ e hΨsub haΨ hl
  have hsig := layer_signs χ e hl
  refine ⟨haX, fun y hy hya => ?_⟩
  have hyP : y ∈ Pg Ψ (fw cs (xx χ e k)) := hy.1
  have hyr : y ∈ roots cs := hΨsub hyP.1
  have hle : E1.Eform (Glue.toF16 χ) e a y ≤ 0 := (hori a haX y hy (Ne.symm hya)).1
  have hge : 0 ≤ E1.Eform (Glue.toF16 χ) e a y := by
    obtain ⟨-, -, hex, -⟩ := hLY B W M cs hirr χ e
    rcases root_cases hyr with ⟨hp, -⟩ | ⟨hp, -⟩
    · have hypos : y ∈ positiveRoots cs := (pos_iff hyr).2 hp
      obtain ⟨t, ht, -⟩ := hex y hypos
      have hkt : k + 1 ≤ t := by
        by_contra hcon
        have := (layer_le_iff χ e hLY hirr hyr ht (by omega : k ≤ χ.order)).1 (by omega)
        linarith [hyP.2]
      exact (hE2 B W M cs hirr χ e a hsig.1 y hypos (Ne.symm hya) (k + 1) t hl ht hkt).1
    · have hnyr : -y ∈ roots cs := (F26.Glue.neg_mem_roots_iff cs y).2 hyr
      have hnpos : -y ∈ positiveRoots cs := (pos_iff hnyr).2 (by rw [map_neg]; linarith)
      obtain ⟨t, ht, -⟩ := hex (-y) hnpos
      have htk : t ≤ k :=
        (layer_le_iff χ e hLY hirr hnyr ht (by omega)).2 (by rw [fw_neg]; linarith [hyP.2])
      have hne : -y ≠ a := by
        intro h
        have h1 : y = -a := by rw [← h]; simp
        have h2 := hyP.2
        rw [h1, fw_neg] at h2
        linarith [hsig.2.1]
      have h3 := (hE2 B W M cs hirr χ e (-y) hnpos a hsig.1 hne t (k + 1) ht hl (by omega)).2
      have h4 := Eform_neg_right (Glue.toF16 χ) e a y
      linarith
  exact le_antisymm hle hge

theorem step (hD5 : D5.UNIT_D5) (hLY : LYR.UNIT_LYR) (hE2 : E2.UNIT_E2) (hirr : IsIrreducible M)
    {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) {k : ℕ} (hk : k + 1 ≤ χ.order)
    (hori : D5.Oriented (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e k))))) :
    D5.Oriented (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e (k + 1))))) ∧
      ∀ a ∈ Ψ, W4B.IsLayer χ e a (k + 1) →
        D5.IsSink (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e (k + 1))))) (-a) := by
  classical
  set g := fw cs (xx χ e k) with hg
  have hg0 : ∀ γ ∈ Ψ, g γ ≠ 0 := fun γ hγ => fw_ne (hΨ.r_sub hγ)
  set A : Set (B →₀ ℝ) := {a | a ∈ Ψ ∧ W4B.IsLayer χ e a (k + 1)} with hA
  have hAfin : A.Finite := (D2Aux.roots_finite cs).subset (fun a ha => hΨ.r_sub ha.1)
  have hAP : A ⊆ Pg Ψ g := fun a ha => ⟨ha.1, (layer_signs χ e ha.2).2.1⟩
  have hAorth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → E1.formP M a b = 0 :=
    fun a ha b hb hab => layer_orth χ e ha.2 hb.2 hab
  have hsrc : ∀ a ∈ A, D5.IsSource (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ g)) a :=
    fun a ha => source_of_layer χ e hLY hE2 hirr hΨ.r_sub hk hori ha.1 ha.2
  obtain ⟨hOri, hSink, -, hset⟩ := iter hD5 hΨ (Glue.toF16 χ) e g hg0 A hAP hAorth hori hsrc
    hAfin.toFinset.toList (Finset.nodup_toList _)
    (fun a ha => (Set.Finite.mem_toFinset hAfin).1 (Finset.mem_toList.1 ha))
  have hQ : Qs M Ψ g hAfin.toFinset.toList = Pg Ψ (fw cs (xx χ e (k + 1))) := by
    ext γ
    rw [hset γ]
    have hmem : ∀ x, x ∈ hAfin.toFinset.toList ↔ x ∈ A := fun x => by
      rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    simp only [hmem]
    by_cases hγΨ : γ ∈ Ψ
    · have hγr : γ ∈ roots cs := hΨ.r_sub hγΨ
      have hsf := set_formula χ e hLY hirr hk hγr
      have hnΨ : -γ ∈ Ψ := hΨ.r_neg γ hγΨ
      constructor
      · rintro (⟨h1, h2⟩ | h2)
        · refine ⟨hγΨ, hsf.2 (Or.inl ⟨h1.2, fun h => h2 ⟨hγΨ, h⟩⟩)⟩
        · exact ⟨hγΨ, hsf.2 (Or.inr h2.2)⟩
      · rintro ⟨-, h1⟩
        rcases hsf.1 h1 with ⟨h2, h3⟩ | h2
        · left; exact ⟨⟨hγΨ, h2⟩, fun h => h3 h.2⟩
        · right; exact ⟨hnΨ, h2⟩
    · constructor
      · rintro (⟨h1, -⟩ | h2)
        · exact absurd h1.1 hγΨ
        · exact absurd (by simpa using hΨ.r_neg _ h2.1) hγΨ
      · rintro ⟨h1, -⟩
        exact absurd h1 hγΨ
  rw [hQ] at hOri hSink
  refine ⟨hOri, fun a haΨ hl => ?_⟩
  exact hSink a (by rw [Finset.mem_toList, Set.Finite.mem_toFinset]; exact ⟨haΨ, hl⟩)

end C2

section C3

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem induct (hD5 : D5.UNIT_D5) (hLY : LYR.UNIT_LYR) (hE2 : E2.UNIT_E2) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ)
    (hX0 : D5.Oriented (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e 0))))) :
    ∀ k : ℕ, k ≤ χ.order →
      D5.Oriented (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e k)))) ∧
      ∀ a ∈ Ψ, W4B.IsLayer χ e a k →
        D5.IsSink (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e k)))) (-a) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hX0, fun a _ hl => ?_⟩
    exact absurd hl.1 (by omega)
  | succ k ih =>
    intro hk
    exact step χ e hD5 hLY hE2 hirr hΨ hk (ih (by omega)).1

theorem fw_one (γ : B →₀ ℝ) : fw cs 1 γ = hL γ := by
  simp [fw]

theorem simple_eq (P : Set (B →₀ ℝ)) (hP : P ⊆ roots cs) (Δ : Finset (B →₀ ℝ)) (hΔP : (↑Δ : Set (B →₀ ℝ)) ⊆ P)
    (hli : LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ)))
    (hgen : ∀ γ ∈ P, ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ) :
    D4.SimpleOf P = ↑Δ := by
  classical
  ext γ
  constructor
  · rintro ⟨hγP, hnd⟩
    by_contra hγΔ
    obtain ⟨c, hc0, hc⟩ := hgen γ hγP
    apply hnd
    refine ⟨Δ, c, fun β hβ => ⟨hΔP hβ, fun h => hγΔ (h ▸ hβ), hc0 β hβ⟩, hc⟩
  · intro hδ
    have hδΔ : γ ∈ Δ := hδ
    refine ⟨hΔP hδ, ?_⟩
    rintro ⟨T, c, hT, hsum⟩
    choose! b hb0 hb using hgen
    have hexp : γ = ∑ δ' ∈ Δ, (∑ β ∈ T, c β * b β δ') • δ' := by
      calc γ = ∑ β ∈ T, c β • β := hsum
        _ = ∑ β ∈ T, c β • ∑ δ' ∈ Δ, b β δ' • δ' := by
          refine Finset.sum_congr rfl (fun β hβ => ?_)
          rw [← hb β (hT β hβ).1]
        _ = ∑ δ' ∈ Δ, (∑ β ∈ T, c β * b β δ') • δ' := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
    have hind : γ = ∑ δ' ∈ Δ, (if δ' = γ then (1 : ℝ) else 0) • δ' := by
      simp [Finset.sum_ite_eq', hδΔ]
    have hdiff : ∑ δ' ∈ Δ, ((∑ β ∈ T, c β * b β δ') - (if δ' = γ then (1 : ℝ) else 0)) • δ' = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [← hexp, ← hind, sub_self]
    have hcoef := HXD3Lib.coef_zero Δ hli _ hdiff
    have hS : ∀ δ' ∈ Δ, (∑ β ∈ T, c β * b β δ') = if δ' = γ then 1 else 0 := fun δ' hδ' => by
      have := hcoef δ' hδ'
      linarith
    have hSγ := hS γ hδΔ
    simp only [if_true] at hSγ
    have hzero : ∀ β ∈ T, c β = 0 := by
      intro β hβ
      by_contra hcb
      have hcpos : 0 < c β := lt_of_le_of_ne (hT β hβ).2.2 (Ne.symm hcb)
      have hbo : ∀ δ' ∈ Δ, δ' ≠ γ → b β δ' = 0 := by
        intro δ' hδ' hne
        have h1 := hS δ' hδ'
        rw [if_neg hne] at h1
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun β' hβ' =>
          mul_nonneg (hT β' hβ').2.2 (hb0 β' (hT β' hβ').1 δ' hδ'))).1 h1 β hβ
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hcb
        · exact h3
      have hβe : β = b β γ • γ := by
        calc β = ∑ δ' ∈ Δ, b β δ' • δ' := hb β (hT β hβ).1
          _ = b β γ • γ := Finset.sum_eq_single γ
            (fun δ' hδ' hne => by rw [hbo δ' hδ' hne, zero_smul]) (fun h => absurd hδΔ h)
      have hβr : β ∈ roots cs := hP (hT β hβ).1
      have hγr : γ ∈ roots cs := hP (hΔP hδ)
      have key : E1.formP M (b β γ • γ) (b β γ • γ) = b β γ * b β γ * 2 := by
        rw [HXR5.fP_smul, HXR5.fP_symm (b β γ • γ) γ, HXR5.fP_smul, HXD3Lib.formP_root_two hγr]
        ring
      have h2 : E1.formP M β β = 2 := HXD3Lib.formP_root_two hβr
      have h3 : b β γ * b β γ * 2 = 2 := by rw [← key, ← hβe]; exact h2
      have h4 : b β γ = 1 := by
        have := hb0 β (hT β hβ).1 γ hδΔ
        nlinarith
      apply (hT β hβ).2.1
      rw [hβe, h4, one_smul]
    have h5 : (∑ β ∈ T, c β * b β γ) = 0 :=
      Finset.sum_eq_zero (fun β hβ => by rw [hzero β hβ, zero_mul])
    linarith

end C3

section C4

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem Eform_add_left (χ : F16.Bicolouring cs) (e : Bool) (x y z : B →₀ ℝ) :
    E1.Eform χ e (x + y) z = E1.Eform χ e x z + E1.Eform χ e y z := by
  simp only [E1.Eform, Finsupp.coe_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem Eform_add_right (χ : F16.Bicolouring cs) (e : Bool) (x y z : B →₀ ℝ) :
    E1.Eform χ e x (y + z) = E1.Eform χ e x y + E1.Eform χ e x z := by
  simp only [E1.Eform, Finsupp.coe_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem Eform_smul_left (χ : F16.Bicolouring cs) (e : Bool) (c : ℝ) (x z : B →₀ ℝ) :
    E1.Eform χ e (c • x) z = c * E1.Eform χ e x z := by
  simp only [E1.Eform, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => by ring)
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem Eform_smul_right (χ : F16.Bicolouring cs) (e : Bool) (c : ℝ) (x z : B →₀ ℝ) :
    E1.Eform χ e x (c • z) = c * E1.Eform χ e x z := by
  simp only [E1.Eform, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => by ring)
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- `E` as a bilinear map -/
noncomputable def EB (χ : F16.Bicolouring cs) (e : Bool) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (E1.Eform χ e) (Eform_add_left χ e) (Eform_smul_left χ e) (Eform_add_right χ e)
    (Eform_smul_right χ e)

theorem EB_apply (χ : F16.Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) : EB χ e x y = E1.Eform χ e x y := rfl

theorem EB_sum_left (χ : F16.Bicolouring cs) (e : Bool) (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ)
    (z : B →₀ ℝ) : E1.Eform χ e (∑ a ∈ s, c a • a) z = ∑ a ∈ s, c a * E1.Eform χ e a z := by
  rw [← EB_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

theorem EB_sum_right (χ : F16.Bicolouring cs) (e : Bool) (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ)
    (z : B →₀ ℝ) : E1.Eform χ e z (∑ a ∈ s, c a • a) = ∑ a ∈ s, c a * E1.Eform χ e z a := by
  rw [← EB_apply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, smul_eq_mul]; rfl

theorem Eform_sub_left (χ : F16.Bicolouring cs) (e : Bool) (x y z : B →₀ ℝ) :
    E1.Eform χ e (x - y) z = E1.Eform χ e x z - E1.Eform χ e y z := by
  rw [← EB_apply, map_sub, LinearMap.sub_apply]; rfl

theorem Eform_sub_right (χ : F16.Bicolouring cs) (e : Bool) (x y z : B →₀ ℝ) :
    E1.Eform χ e x (y - z) = E1.Eform χ e x y - E1.Eform χ e x z := by
  rw [← EB_apply, map_sub]; rfl

theorem tkey (hE1 : E1.UNIT_E1) (χ : F16.Bicolouring cs) (e : Bool) (X : Set (B →₀ ℝ)) (Δ0 : Finset (B →₀ ℝ))
    (hΔ0X : (↑Δ0 : Set (B →₀ ℝ)) ⊆ X) (hroot : ∀ a ∈ Δ0, a ∈ roots cs)
    (hsink : ∀ a ∈ Δ0, D5.IsSink χ e X a)
    {x y : B →₀ ℝ} (hx : x ∈ X) (hy : y ∈ X) (hxn : x ∉ Δ0) (hyn : y ∉ Δ0) :
    E1.Eform χ e (x - ∑ a ∈ Δ0, E1.formP M a x • a) (y - ∑ a ∈ Δ0, E1.formP M a y • a) =
      E1.Eform χ e x y := by
  classical
  obtain ⟨-, -, hsum, hdiag, -⟩ := hE1 B W M cs χ e
  have h_xb : ∀ b ∈ Δ0, E1.Eform χ e x b = 0 := fun b hb =>
    (hsink b hb).2 x hx (fun h => hxn (h ▸ hb))
  have h_ay : ∀ a ∈ Δ0, E1.Eform χ e a y = E1.formP M a y := fun a ha => by
    have h1 := hsum a y
    have h2 : E1.Eform χ e y a = 0 := (hsink a ha).2 y hy (fun h => hyn (h ▸ ha))
    linarith
  have h_ab : ∀ a ∈ Δ0, ∀ b ∈ Δ0, E1.Eform χ e a b = if a = b then 1 else 0 := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, hdiag a, HXD3Lib.formP_root_two (hroot a ha)]; norm_num
    · rw [if_neg hab]
      exact (hsink b hb).2 a (hΔ0X ha) hab
  have e1 : E1.Eform χ e x (∑ a ∈ Δ0, E1.formP M a y • a) = 0 := by
    rw [EB_sum_right]
    exact Finset.sum_eq_zero (fun b hb => by rw [h_xb b hb, mul_zero])
  have e2 : E1.Eform χ e (∑ a ∈ Δ0, E1.formP M a x • a) y = ∑ a ∈ Δ0, E1.formP M a x * E1.formP M a y := by
    rw [EB_sum_left]
    exact Finset.sum_congr rfl (fun a ha => by rw [h_ay a ha])
  have e3 : E1.Eform χ e (∑ a ∈ Δ0, E1.formP M a x • a) (∑ a ∈ Δ0, E1.formP M a y • a) =
      ∑ a ∈ Δ0, E1.formP M a x * E1.formP M a y := by
    rw [EB_sum_left]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [EB_sum_right, Finset.sum_eq_single a, h_ab a ha a ha, if_pos rfl]
    · ring
    · intro b hb hba
      rw [h_ab a ha b hb, if_neg (fun h => hba h.symm), mul_zero]
    · intro h; exact absurd ha h
  rw [Eform_sub_left, Eform_sub_right, Eform_sub_right, e1, e2, e3]
  ring

theorem item_b (hE1 : E1.UNIT_E1) (χ : F16.Bicolouring cs) (e : Bool) (ΔΨ Δ0 : Finset (B →₀ ℝ))
    (hsub : Δ0 ⊆ ΔΨ) (hroot : ∀ a ∈ ΔΨ, a ∈ roots cs)
    (hori : D5.Oriented χ e (↑ΔΨ : Set (B →₀ ℝ)))
    (hsink : ∀ a ∈ Δ0, D5.IsSink χ e (↑ΔΨ : Set (B →₀ ℝ)) a)
    (horth : ∀ a ∈ Δ0, ∀ b ∈ Δ0, a ≠ b → E1.formP M a b = 0)
    (cJ t : (B →₀ ℝ) → (B →₀ ℝ)) (hcJ : ∀ x y, E1.Eform χ e (cJ x) (cJ y) = E1.Eform χ e y x)
    (ht : ∀ x, t x = x - ∑ a ∈ Δ0, E1.formP M a x • a)
    {i l : B →₀ ℝ} (hi : i ∈ ΔΨ) (hl : l ∈ ΔΨ) (hil : i ≠ l) (hne : E1.formP M i l ≠ 0)
    (hci : -(cJ i) = t i) (hcl : -(cJ l) = t l) :
    (i ∈ Δ0 ∧ l ∉ Δ0) ∨ (l ∈ Δ0 ∧ i ∉ Δ0) := by
  classical
  by_cases hi0 : i ∈ Δ0
  · by_cases hl0 : l ∈ Δ0
    · exact absurd (horth i hi0 l hl0 hil) hne
    · exact Or.inl ⟨hi0, hl0⟩
  · by_cases hl0 : l ∈ Δ0
    · exact Or.inr ⟨hl0, hi0⟩
    · exfalso
      obtain ⟨-, -, hsum, -⟩ := hE1 B W M cs χ e
      have h1 := tkey hE1 χ e (↑ΔΨ : Set (B →₀ ℝ)) Δ0 (fun a ha => hsub ha) (fun a ha => hroot a (hsub ha))
        hsink (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hl) hi0 hl0
      rw [← ht, ← ht, ← hci, ← hcl, Eform_neg_left, Eform_neg_right, neg_neg, hcJ] at h1
      -- h1 : E l i = E i l
      obtain ⟨hA1, hA2, hA3⟩ := hori i (Finset.mem_coe.2 hi) l (Finset.mem_coe.2 hl) hil
      have h2 := hsum i l
      have h3 : E1.Eform χ e i l = 0 := by
        rcases hA3 with h | h
        · exact h
        · linarith
      have h4 : E1.Eform χ e l i = 0 := by linarith
      apply hne
      linarith

end C4

section C5

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem psiOK (q v : B →₀ ℝ) :
    PsiOK cs {γ : B →₀ ℝ | γ ∈ R0.PhiQ cs q ∧ E1.formP M γ v = 0} := by
  refine ⟨fun γ hγ => hγ.1.1, ?_, ?_⟩
  · intro γ hγ
    refine ⟨HXR6.neg_phiq hγ.1, ?_⟩
    rw [HXR5.fP_symm, HXR5.fP_neg, HXR5.fP_symm, hγ.2, neg_zero]
  · intro a ha γ hγ
    refine ⟨HXD3Lib.refl_mem_PhiQ q ha.1 hγ.1, ?_⟩
    rw [HXD3Lib.refl_apply_root ha.1.1 γ, HXR5.fP_symm, HXR5.fP_sub, HXR5.fP_smul, HXR5.fP_symm v γ,
      hγ.2, HXR5.fP_symm v a, ha.2]
    ring

end C5

end HXD7C1

open F26 HXD7C1

theorem D7.unitProof_D7 : D7.UNIT_D7 := by
  intro B W instB M instG instF cs hirr hcard χ e q hq u hu Δ ev hΔ hΔev hdual wq hwq star Δ₀ D hD g hg T hT hDT
    C hC hCD S g' hfree hnew hg' hreal hcell y hy v hhat ΔΨ
  have hD4 := D4.unitProof_D4 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hΔev hdual D hD g hg T hT hDT
    C hC hCD S g' hfree hnew hg' hreal hcell y hy v hhat
  dsimp only at hD4
  obtain ⟨hreal2, hv, hvD, hΨeq, ⟨hΔΨsub, hΔΨli, hΔΨgen⟩, hZ, hΔ0, hcS⟩ := hD4
  have hD3 := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hΔev hdual wq hwq
  dsimp only at hD3
  obtain ⟨h1a, h1b, h2a, h2b, h2c, h3, -⟩ := hD3
  classical
  have hΨok := psiOK (cs := cs) (M := M) q v
  set Ψ : Set (B →₀ ℝ) := {γ | γ ∈ R0.PhiQ cs q ∧ E1.formP M γ v = 0} with hΨdef
  have hPi := D6.unitProof_D6 B W M cs χ e S hfree.1
  have hf0 : ∀ γ, fw cs (xx χ e 0) γ = hL γ := fun γ => by
    show fw cs 1 γ = hL γ
    exact fw_one γ
  have hP0 : Pg Ψ (fw cs (xx χ e 0)) = Ψ ∩ positiveRoots cs := by
    ext γ
    constructor
    · rintro ⟨hγΨ, h⟩
      exact ⟨hγΨ, (pos_iff (hΨok.r_sub hγΨ)).2 (by rw [← hf0]; exact h)⟩
    · rintro ⟨hγΨ, h⟩
      exact ⟨hγΨ, by rw [hf0]; exact (pos_iff (hΨok.r_sub hγΨ)).1 h⟩
  have hX0 : D5.Oriented (Glue.toF16 χ) e (D4.SimpleOf (Pg Ψ (fw cs (xx χ e 0)))) := by
    intro x hx y hy hxy
    rw [hP0] at hx hy
    exact hPi x (hcS hx) y (hcS hy) hxy
  have hm : χ.order / 2 ≤ χ.order := Nat.div_le_self _ _
  have hind := induct D5.unitProof_D5 LYR.unitProof_LYR E2.unitProof_E2 hirr χ e hΨok hX0 (χ.order / 2) hm
  have hPm : Pg Ψ (fw cs (xx χ e (χ.order / 2))) = Ψ ∩ R2.PosSys χ e q := by
    ext γ
    constructor
    · rintro ⟨hγΨ, h⟩
      exact ⟨hγΨ, hγΨ.1, (fw_pos_iff (hΨok.r_sub hγΨ)).1 h⟩
    · rintro ⟨hγΨ, h⟩
      exact ⟨hγΨ, (fw_pos_iff (hΨok.r_sub hγΨ)).2 h.2⟩
  have hXm : D4.SimpleOf (Pg Ψ (fw cs (xx χ e (χ.order / 2)))) = ↑ΔΨ := by
    rw [hPm]
    exact simple_eq (Ψ ∩ R2.PosSys χ e q) (fun γ hγ => hΨok.r_sub hγ.1) ΔΨ hΔΨsub hΔΨli hΔΨgen
  have hori : D5.Oriented (Glue.toF16 χ) e (↑ΔΨ : Set (B →₀ ℝ)) := by
    rw [← hXm]; exact hind.1
  have hsinkΔ0 : ∀ i ∈ Δ₀, D5.IsSink (Glue.toF16 χ) e (↑ΔΨ : Set (B →₀ ℝ)) i := by
    intro i hi
    have hi' : i ∈ Δ ∧ W4B.IsLayer χ e (-i) (χ.order / 2) := by
      simp only [Δ₀] at hi
      split_ifs at hi with hodd
      · simp at hi
      · exact Finset.mem_filter.1 hi
    have hiΨ : i ∈ ΔΨ := hΔ0 i hi
    have hniΨ : -i ∈ Ψ := hΨok.r_neg i (hΔΨsub (Finset.mem_coe.2 hiΨ)).1
    have h5 := hind.2 (-i) hniΨ hi'.2
    rw [neg_neg, hXm] at h5
    exact h5
  refine ⟨hori, hsinkΔ0, ?_⟩
  intro i hi l hl hil hsi hsl hne
  have hroot : ∀ a ∈ ΔΨ, a ∈ roots cs := fun a ha => hΨok.r_sub (hΔΨsub (Finset.mem_coe.2 ha)).1
  have horth : ∀ a ∈ Δ₀, ∀ b ∈ Δ₀, a ≠ b → E1.formP M a b = 0 := by
    intro a ha b hb hab
    by_cases hodd : χ.order % 2 = 1
    · exfalso
      have : Δ₀ = ∅ := by simp [Δ₀, hodd]
      rw [this] at ha
      simp at ha
    · exact (h1b (by omega)).1 a ha b hb hab
  have ht : ∀ x, D3.tProd M Δ₀ x = x - ∑ a ∈ Δ₀, E1.formP M a x • a := fun x =>
    HXD3Lib.tProd_apply (cs := cs) Δ₀ (fun a ha => hroot a (hΔ0 a ha)) horth x
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hiΔ : i ∈ Δ := (Finset.mem_filter.1 hi).1
  have hlΔ : l ∈ Δ := (Finset.mem_filter.1 hl).1
  have hsi' : -(CoxeterSystem.geometricRepresentation cs wq i) = i := hsi
  have hsl' : -(CoxeterSystem.geometricRepresentation cs wq l) = l := hsl
  have hci : -(CoxeterSystem.geometricRepresentation cs (χ.prod e) i) = D3.tProd M Δ₀ i := by
    have := (h2b i hiΔ).1
    rw [hsi'] at this
    exact this
  have hcl : -(CoxeterSystem.geometricRepresentation cs (χ.prod e) l) = D3.tProd M Δ₀ l := by
    have := (h2b l hlΔ).1
    rw [hsl'] at this
    exact this
  exact item_b E1.unitProof_E1 (Glue.toF16 χ) e ΔΨ Δ₀ (fun a ha => hΔ0 a ha) hroot hori hsinkΔ0 horth
    (fun x => CoxeterSystem.geometricRepresentation cs (χ.prod e) x) (fun x => D3.tProd M Δ₀ x) hd ht hi hl hil
    hne hci hcl
