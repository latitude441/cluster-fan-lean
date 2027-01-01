/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D1
public import Library.Steps.D3
public import Library.Steps.R7
public import Library.Steps.D7
public import Library.Steps.D10

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXD11T

open F26

section Basic

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `Δ` is a simple system (cone sense) of the set `P`. -/
def CS (P : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) : Prop :=
  (↑Δ : Set (B →₀ ℝ)) ⊆ P ∧ LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ)) ∧
    ∀ γ ∈ P, ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ

theorem fP_def (x y : B →₀ ℝ) : E1.formP M x y = 2 * CoxeterMatrix.geometricForm M x y := rfl

theorem fP_add_r (x y z : B →₀ ℝ) : E1.formP M x (y + z) = E1.formP M x y + E1.formP M x z := by
  simp only [fP_def, map_add]; ring

theorem fP_sub_r (x y z : B →₀ ℝ) : E1.formP M x (y - z) = E1.formP M x y - E1.formP M x z := by
  simp only [fP_def, map_sub]; ring

theorem fP_smul_r (x y : B →₀ ℝ) (c : ℝ) : E1.formP M x (c • y) = c * E1.formP M x y := by
  simp only [fP_def, map_smul, smul_eq_mul]; ring

theorem fP_comm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  simp only [fP_def, Glue.geometricForm_comm (M := M) x y]

theorem fP_smul_l (c : ℝ) (x y : B →₀ ℝ) : E1.formP M (c • x) y = c * E1.formP M x y := by
  rw [fP_comm, fP_smul_r, fP_comm]

theorem fP_sub_l (x y z : B →₀ ℝ) : E1.formP M (x - y) z = E1.formP M x z - E1.formP M y z := by
  rw [fP_comm, fP_sub_r, fP_comm, fP_comm z y]

/-- the reflection in a root is an isometry of the form. -/
theorem refl_isometry {a : B →₀ ℝ} (ha : a ∈ roots cs) (x y : B →₀ ℝ) :
    E1.formP M (D2.refl M a x) (D2.refl M a y) = E1.formP M x y := by
  rw [HXD3Lib.refl_apply_root ha, HXD3Lib.refl_apply_root ha, fP_sub_r, fP_sub_l, fP_sub_l, fP_smul_r, fP_smul_l,
    fP_smul_r, fP_smul_l, HXD3Lib.formP_root_two ha]
  rw [fP_comm a y, fP_comm x a]; ring

theorem CS_unique {P : Set (B →₀ ℝ)} (hP2 : ∀ γ ∈ P, E1.formP M γ γ = 2) {Δ Δ' : Finset (B →₀ ℝ)}
    (h : CS P Δ) (h' : CS P Δ') : Δ = Δ' := by
  apply Finset.Subset.antisymm
  · exact HXD3Lib.simple_sub P Δ' Δ h'.1 h.1 hP2 h.2.1 h'.2.2 h.2.2
  · exact HXD3Lib.simple_sub P Δ Δ' h.1 h'.1 hP2 h'.2.1 h.2.2 h'.2.2

open Classical in
theorem CS_map {P : Set (B →₀ ℝ)} {Δ : Finset (B →₀ ℝ)} (h : CS P Δ) (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hT : Function.Injective T) : CS (T '' P) (Δ.image T) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨d, h.1 hd, rfl⟩
  · have h1 := h.2.1.map' T (LinearMap.ker_eq_bot.mpr hT)
    let e : Δ ≃ (Δ.image T) := Equiv.ofBijective (fun x => ⟨T x, Finset.mem_image_of_mem T x.2⟩)
      ⟨fun a b hab => Subtype.ext (hT (congrArg Subtype.val hab)), fun y => by
        obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨d, hd⟩, Subtype.ext hdy⟩⟩
    exact (linearIndependent_equiv e).mp h1
  · intro γ hγ
    obtain ⟨p, hp, rfl⟩ := hγ
    obtain ⟨c, hc, hsum⟩ := h.2.2 p hp
    refine ⟨fun y => c (Function.invFun T y), ?_, ?_⟩
    · intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      show 0 ≤ c (Function.invFun T (T d))
      rw [Function.leftInverse_invFun hT d]; exact hc d hd
    · rw [Finset.sum_image (fun a _ b _ hab => hT hab), hsum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      show T (c d • d) = c (Function.invFun T (T d)) • T d
      rw [Function.leftInverse_invFun hT d, map_smul]

theorem Delta_simple {P : Set (B →₀ ℝ)} (hP2 : ∀ γ ∈ P, E1.formP M γ γ = 2) {Δ : Finset (B →₀ ℝ)}
    (h : CS P Δ) {a : B →₀ ℝ} (ha : a ∈ Δ) : a ∈ D4.SimpleOf P := by
  classical
  refine ⟨h.1 ha, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  choose! d hd0 hdsum using fun β (hβ : β ∈ T) => h.2.2 β (hT β hβ).1
  have h1 : ∑ δ ∈ Δ, (∑ β ∈ T, c β * d β δ) • δ = a := by
    calc ∑ δ ∈ Δ, (∑ β ∈ T, c β * d β δ) • δ
        = ∑ δ ∈ Δ, ∑ β ∈ T, (c β * d β δ) • δ := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_smul]
      _ = ∑ β ∈ T, ∑ δ ∈ Δ, (c β * d β δ) • δ := Finset.sum_comm
      _ = ∑ β ∈ T, c β • β := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          have e := hdsum β hβ
          calc ∑ δ ∈ Δ, (c β * d β δ) • δ = c β • ∑ δ ∈ Δ, d β δ • δ := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun δ _ => by rw [mul_smul]
            _ = c β • β := by rw [← e]
      _ = a := hsum.symm
  have h2 : ∑ δ ∈ Δ, (if δ = a then (1:ℝ) else 0) • δ = a := by
    simp [ite_smul, ha]
  have key : ∑ δ ∈ Δ, ((∑ β ∈ T, c β * d β δ) - (if δ = a then (1:ℝ) else 0)) • δ = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h1, h2, sub_self]
  have hz := HXD3Lib.coef_zero Δ h.2.1 _ key
  have hnn : ∀ β ∈ T, ∀ δ ∈ Δ, 0 ≤ c β * d β δ := fun β hβ δ hδ => mul_nonneg (hT β hβ).2.2 (hd0 β hβ δ hδ)
  have hzero : ∀ δ ∈ Δ, δ ≠ a → ∀ β ∈ T, c β * d β δ = 0 := by
    intro δ hδ hne
    have := hz δ hδ
    rw [if_neg hne, sub_zero] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => hnn β hβ δ hδ)).mp this
  have hone := hz a ha
  rw [if_pos rfl, sub_eq_zero] at hone
  obtain ⟨β, hβ, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := T) (f := fun β => c β * d β a)
    (by rw [hone]; exact one_ne_zero)
  have hcpos : 0 < c β := lt_of_le_of_ne (hT β hβ).2.2 (fun h0 => hβne (by rw [← h0]; ring))
  have hdpos : 0 < d β a := lt_of_le_of_ne (hd0 β hβ a ha) (fun h0 => hβne (by rw [← h0]; ring))
  have hβa : β = d β a • a := by
    have e := hdsum β hβ
    calc β = ∑ δ ∈ Δ, d β δ • δ := e
      _ = d β a • a := by
        apply Finset.sum_eq_single a
        · intro δ hδ hne
          have := hzero δ hδ hne β hβ
          have hd : d β δ = 0 := by
            rcases mul_eq_zero.mp this with h0 | h0
            · exact absurd h0 hcpos.ne'
            · exact h0
          rw [hd, zero_smul]
        · intro hna; exact absurd ha hna
  have hf := hP2 β (hT β hβ).1
  rw [hβa, fP_smul_l, fP_smul_r, hP2 a (h.1 ha)] at hf
  have hd1 : d β a = 1 := by
    have : d β a * d β a = 1 := by linarith
    nlinarith
  exact (hT β hβ).2.1 (by rw [hβa, hd1, one_smul])

open HXD7C1 in
theorem conj_pos {Ψ : Set (B →₀ ℝ)} (hΨ : PsiOK cs Ψ) (g' : (B →₀ ℝ) →ₗ[ℝ] ℝ) (hg0' : ∀ γ ∈ Ψ, g' γ ≠ 0) :
    ∀ n : ℕ, ∀ (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) (Δ : Finset (B →₀ ℝ)), (∀ γ ∈ Ψ, g γ ≠ 0) → CS (Pg Ψ g) Δ →
      {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0}.ncard = n →
      ∃ T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), Function.Injective T ∧
        (∀ x y, E1.formP M (T x) (T y) = E1.formP M x y) ∧ T '' Pg Ψ g = Pg Ψ g' := by
  classical
  have hfin : Ψ.Finite := (HXG5Aux.roots_fin cs).subset hΨ.r_sub
  intro n
  induction n with
  | zero =>
    intro g Δ hg0 hCS hn
    have hsub : {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0} ⊆ Ψ := fun γ hγ => hγ.1
    have hS : {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0} = ∅ :=
      (Set.ncard_eq_zero (hfin.subset hsub)).mp hn
    have hnone : ∀ γ, γ ∈ Ψ → 0 < g γ → ¬ g' γ < 0 := fun γ h1 h2 h3 => by
      have : γ ∈ {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0} := ⟨h1, h2, h3⟩
      rw [hS] at this; exact this
    refine ⟨LinearMap.id, Function.injective_id, fun x y => rfl, ?_⟩
    rw [LinearMap.id_coe, Set.image_id]
    ext γ
    constructor
    · intro hm
      have hγ : γ ∈ Ψ := hm.1
      have hg : 0 < g γ := hm.2
      exact ⟨hγ, lt_of_le_of_ne (not_lt.mp (hnone γ hγ hg)) (Ne.symm (hg0' γ hγ))⟩
    · intro hm
      have hγ : γ ∈ Ψ := hm.1
      have hg' : 0 < g' γ := hm.2
      refine ⟨hγ, ?_⟩
      by_contra hneg
      have hlt : g γ < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hg0 γ hγ)
      have := hnone (-γ) (hΨ.r_neg γ hγ) (by rw [map_neg]; linarith)
      apply this; rw [map_neg]; linarith
  | succ n ih =>
    intro g Δ hg0 hCS hn
    have hSne : {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hn]; omega)
    obtain ⟨γ0, hγ0Ψ, hγ0g, hγ0g'⟩ := hSne
    obtain ⟨c, hc, hsum⟩ := hCS.2.2 γ0 ⟨hγ0Ψ, hγ0g⟩
    have hex : ∃ a ∈ Δ, g' a < 0 := by
      by_contra hno
      push_neg at hno
      have : 0 ≤ g' γ0 := by
        rw [hsum, map_sum]
        exact Finset.sum_nonneg (fun δ hδ => by rw [map_smul]; exact mul_nonneg (hc δ hδ) (hno δ hδ))
      linarith
    obtain ⟨a, haΔ, hag'⟩ := hex
    have haP : a ∈ Pg Ψ g := hCS.1 haΔ
    have haΨ : a ∈ Ψ := haP.1
    have har : a ∈ roots cs := hΨ.r_sub haΨ
    have hP2 : ∀ γ ∈ Pg Ψ g, E1.formP M γ γ = 2 := fun γ hγ => HXD3Lib.formP_root_two (hΨ.r_sub hγ.1)
    have haS : a ∈ D4.SimpleOf (Pg Ψ g) := Delta_simple hP2 hCS haΔ
    set g₁ : (B →₀ ℝ) →ₗ[ℝ] ℝ := g ∘ₗ D2.refl M a with hg₁
    have hg1 : ∀ γ ∈ Ψ, g₁ γ ≠ 0 := fun γ hγ => hg0 _ (hΨ.r_refl a haΨ γ hγ)
    have himg : D2.refl M a '' Pg Ψ g = Pg Ψ g₁ := refl_image_Pg hΨ g haΨ
    have hCS1 : CS (Pg Ψ g₁) (Δ.image (D2.refl M a)) := by
      rw [← himg]; exact CS_map hCS (D2.refl M a) (refl_inj har)
    have hcount : {γ | γ ∈ Ψ ∧ 0 < g₁ γ ∧ g' γ < 0}.ncard = n := by
      have hset : {γ | γ ∈ Ψ ∧ 0 < g₁ γ ∧ g' γ < 0} =
          {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0} \ {a} := by
        ext γ
        have himg' : γ ∈ Pg Ψ g₁ ↔ γ = -a ∨ (γ ∈ Pg Ψ g ∧ γ ≠ a) := by
          rw [← himg, refl_image hΨ g hg0 haS]
          simp [Set.mem_insert_iff]
        constructor
        · rintro ⟨hγ, hg1', hg'⟩
          have hm : γ ∈ Pg Ψ g₁ := ⟨hγ, hg1'⟩
          rcases himg'.mp hm with h | ⟨h1, h2⟩
          · exfalso; rw [h, map_neg] at hg'; linarith
          · exact ⟨⟨hγ, h1.2, hg'⟩, h2⟩
        · rintro ⟨⟨hγ, hg1', hg'⟩, hne⟩
          have : γ ∈ Pg Ψ g₁ := himg'.mpr (Or.inr ⟨⟨hγ, hg1'⟩, hne⟩)
          exact ⟨hγ, this.2, hg'⟩
      have haS' : a ∈ {γ | γ ∈ Ψ ∧ 0 < g γ ∧ g' γ < 0} := ⟨haΨ, haP.2, hag'⟩
      rw [hset, Set.ncard_diff_singleton_of_mem haS', hn]; rfl
    obtain ⟨T₁, hT1i, hT1f, hT1⟩ := ih g₁ _ hg1 hCS1 hcount
    refine ⟨T₁ ∘ₗ D2.refl M a, hT1i.comp (refl_inj har), fun x y => ?_, ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT1f, refl_isometry har]
    · rw [LinearMap.coe_comp, Set.image_comp, himg, hT1]

theorem simpleRoot_inj : Function.Injective (simpleRoot : B → B →₀ ℝ) :=
  Finsupp.single_left_injective one_ne_zero

theorem simpleRoot_mem_roots (i : B) : (simpleRoot i : B →₀ ℝ) ∈ roots cs :=
  ⟨1, i, by simp⟩

theorem fP_sum_l {ι : Type} (s : Finset ι) (c : ι → ℝ) (v : ι → B →₀ ℝ) (z : B →₀ ℝ) :
    E1.formP M (∑ i ∈ s, c i • v i) z = ∑ i ∈ s, c i * E1.formP M (v i) z := by
  induction s using Finset.cons_induction with
  | empty => simp [fP_def]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp only [fP_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

open HXD7C1 Classical in
theorem dominant_CS [Nonempty B] {q' : B →₀ ℝ}
    (hq : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) q') :
    CS (Pg (R0.PhiQ cs q') hL)
      ((Finset.univ.filter (fun i => E1.formP M (simpleRoot i) q' = 0)).image simpleRoot) := by
  set K : Finset B := Finset.univ.filter (fun i => E1.formP M (simpleRoot i) q' = 0) with hK
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hK, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨⟨simpleRoot_mem_roots i, hi⟩, ?_⟩
    rw [hL_apply]
    simp [simpleRoot, Finsupp.single_apply]
  · have li0 : LinearIndependent ℝ (fun i : B => (simpleRoot i : B →₀ ℝ)) :=
      (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent
    have li1 : LinearIndependent ℝ (fun i : K => (simpleRoot (i : B) : B →₀ ℝ)) :=
      li0.comp (Subtype.val : K → B) Subtype.val_injective
    let e : K ≃ (K.image simpleRoot) := Equiv.ofBijective (fun x => ⟨simpleRoot x, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun a b hab => Subtype.ext (simpleRoot_inj (congrArg Subtype.val hab)), fun y => by
        obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨d, hd⟩, Subtype.ext hdy⟩⟩
    refine (linearIndependent_equiv (R := ℝ) e (f := fun y : K.image simpleRoot => (y : B →₀ ℝ))).mp ?_
    exact li1
  · intro γ hγ
    have hγr : γ ∈ roots cs := hγ.1.1
    have hγq : E1.formP M γ q' = 0 := hγ.1.2
    have hγh : 0 < hL γ := hγ.2
    have hnn : ∀ i, 0 ≤ γ i := by
      rcases HXD7C1.root_cases hγr with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd hγh (not_lt.mpr h.le)
    have hexp : γ = ∑ i : B, γ i • (simpleRoot i : B →₀ ℝ) := by
      ext k
      simp [simpleRoot, Finsupp.single_apply]
    have hsum0 : ∑ i : B, γ i * E1.formP M (simpleRoot i) q' = 0 := by
      rw [← fP_sum_l, ← hexp]; exact hγq
    have hterm : ∀ i ∈ (Finset.univ : Finset B), 0 ≤ γ i * E1.formP M (simpleRoot i) q' := by
      intro i _
      exact mul_nonneg (hnn i) (by rw [fP_def]; exact mul_nonneg (by norm_num) (hq i))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0
    refine ⟨fun δ => γ (Function.invFun simpleRoot δ), ?_, ?_⟩
    · intro δ hδ
      exact hnn _
    · rw [Finset.sum_image (fun a _ b _ hab => simpleRoot_inj hab)]
      have : ∀ i : B, i ∈ K → γ (Function.invFun simpleRoot (simpleRoot i)) • (simpleRoot i : B →₀ ℝ) =
          γ i • simpleRoot i := by
        intro i _
        rw [Function.leftInverse_invFun simpleRoot_inj i]
      rw [Finset.sum_congr rfl this]
      conv_lhs => rw [hexp]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hiK
      have hne : E1.formP M (simpleRoot i) q' ≠ 0 := by
        intro h0; exact hiK (by simp [hK, h0])
      have := hz i (Finset.mem_univ i)
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h hne

open HXD7C1 Classical in
theorem transport_core [Nonempty B] (q : B →₀ ℝ) (g0 : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hg0 : ∀ γ ∈ R0.PhiQ cs q, g0 γ ≠ 0) (Δ : Finset (B →₀ ℝ)) (hΔ : CS (Pg (R0.PhiQ cs q) g0) Δ) :
    ∃ ι : (B →₀ ℝ) → B, Set.InjOn ι (↑Δ : Set (B →₀ ℝ)) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i l = E1.formP M (simpleRoot (ι i)) (simpleRoot (ι l)) := by
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs q
  set z : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w with hz
  set zi : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w⁻¹ with hzi
  have hzz : ∀ x, zi (z x) = x := fun x => by
    rw [hz, hzi, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hzz' : ∀ x, z (zi x) = x := fun x => by
    rw [hz, hzi, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hz_inj : Function.Injective z := Function.LeftInverse.injective hzz
  have hz_iso : ∀ x y, E1.formP M (z x) (z y) = E1.formP M x y := fun x y => by
    rw [fP_def, fP_def, hz]
    exact congrArg (2 * ·) (F26.Glue.geometricForm_geometricRepresentation cs w x y)
  have hz_root : ∀ {γ}, γ ∈ roots cs → z γ ∈ roots cs := fun {γ} h =>
    F26.Glue.geometricRepresentation_mem_roots cs w h
  have hzi_root : ∀ {γ}, γ ∈ roots cs → zi γ ∈ roots cs := fun {γ} h =>
    F26.Glue.geometricRepresentation_mem_roots cs w⁻¹ h
  set q' := z q with hq'
  set Ψ : Set (B →₀ ℝ) := R0.PhiQ cs q' with hΨdef
  have hΨ : PsiOK cs Ψ := by
    refine ⟨fun γ h => h.1, fun γ h => ?_, fun a ha γ hγ => HXD3Lib.refl_mem_PhiQ q' ha hγ⟩
    refine ⟨(F26.Glue.neg_mem_roots_iff cs γ).mpr h.1, ?_⟩
    have : E1.formP M (-γ) q' = - E1.formP M γ q' := by simp [fP_def]
    rw [this, h.2, neg_zero]
  set g1 : (B →₀ ℝ) →ₗ[ℝ] ℝ := g0 ∘ₗ zi with hg1def
  have hmemΨ : ∀ γ', γ' ∈ Ψ → zi γ' ∈ R0.PhiQ cs q := by
    intro γ' hγ'
    refine ⟨hzi_root hγ'.1, ?_⟩
    have := hz_iso (zi γ') q
    rw [hzz'] at this
    rw [← this]
    exact hγ'.2
  have hmemΨ' : ∀ γ, γ ∈ R0.PhiQ cs q → z γ ∈ Ψ := by
    intro γ hγ
    exact ⟨hz_root hγ.1, by rw [hq', hz_iso]; exact hγ.2⟩
  have hPeq : z '' Pg (R0.PhiQ cs q) g0 = Pg Ψ g1 := by
    ext γ'
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨hmemΨ' γ hγ.1, by show 0 < g0 (zi (z γ)); rw [hzz]; exact hγ.2⟩
    · intro h
      have hm : γ' ∈ Ψ := h.1
      have hp : 0 < g1 γ' := h.2
      exact ⟨zi γ', ⟨hmemΨ γ' hm, hp⟩, hzz' γ'⟩
  have hg1 : ∀ γ ∈ Ψ, g1 γ ≠ 0 := fun γ hγ => hg0 _ (hmemΨ γ hγ)
  have hL0 : ∀ γ ∈ Ψ, hL γ ≠ 0 := by
    intro γ hγ
    rcases root_cases hγ.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hCS1 : CS (Pg Ψ g1) (Δ.image z) := by
    rw [← hPeq]; exact CS_map hΔ z hz_inj
  obtain ⟨T, hTi, hTf, hT⟩ := conj_pos hΨ hL hL0 _ g1 (Δ.image z) hg1 hCS1 rfl
  have hCS2 : CS (Pg Ψ hL) ((Δ.image z).image T) := by
    rw [← hT]; exact CS_map hCS1 T hTi
  have hCSK := dominant_CS (cs := cs) (q' := q') (fun i => hw i)
  have hP2 : ∀ γ ∈ Pg Ψ hL, E1.formP M γ γ = 2 := fun γ hγ => HXD3Lib.formP_root_two hγ.1.1
  have hEq := CS_unique hP2 hCS2 hCSK
  have hι : ∀ δ ∈ Δ, simpleRoot (Function.invFun simpleRoot (T (z δ))) = T (z δ) := by
    intro δ hδ
    have hm : T (z δ) ∈ (Δ.image z).image T :=
      Finset.mem_image_of_mem T (Finset.mem_image_of_mem z hδ)
    rw [hEq] at hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact Function.invFun_eq ⟨i, hi⟩
  refine ⟨fun v => Function.invFun simpleRoot (T (z v)), ?_, ?_⟩
  · intro a ha b hb hab
    exact hz_inj (hTi (by rw [← hι a ha, ← hι b hb]; exact congrArg simpleRoot hab))
  · intro i hi l hl
    calc E1.formP M i l = E1.formP M (z i) (z l) := (hz_iso i l).symm
      _ = E1.formP M (T (z i)) (T (z l)) := (hTf _ _).symm
      _ = _ := by rw [hι i hi, hι l hl]

end Basic

end HXD11T

namespace D11

open F26

open Classical in
/-- every finite irreducible Coxeter system of rank `n ≥ 2` (`1 < Fintype.card B`),
every colouring `χ`, both orders `e` (`J` = the class `e`: `i ∈ J` iff `χ.colour i = e`; `h = χ.order`, `m = ⌊h/2⌋`), every `q`
with `(α_j, q) = 0` for `j ∈ J`, every elliptic `u ∈ G = Stab(q)`; the
roots index themselves: `δ_i` is `i`), `e_i = ev i ∈ V_q` dual to them; -δ_i has the layer m}` for even
`h`); `D` a chamber of `L`, `g ∈ G` and `T ⊆ Δ` with `g⁻¹ D` the cone on the `e_i`, `i ∈ T`; `C` (the paper's `B`) `⊆ D` a chart
cone that holds a new realised cell of the face `S` in its relative interior; `v = ŷ` for a point `y` of the relative interior of
this cell; `Δ_Ψ = {δ_i : (δ_i, v) = 0}`.  Let `b_Y ∈ Δ` with `b_Y^* = b_Y` and `δ_{b_Y} ∈ Δ_Ψ`, and let `δ_{b_Y}` have three
neighbours `δ_l` in `Δ_Ψ` (`l ≠ b_Y`, `(δ_{b_Y}, δ_l) ≠ 0`; exactly three), all with `l^* = l`. -/
def UNIT_D11 : Prop :=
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
    -- the node b_Y and its three neighbours in Δ_Ψ
    ∀ bY ∈ Δ, star bY = bY → bY ∈ ΔΨ →
    (ΔΨ.filter (fun l => l ≠ bY ∧ E1.formP M bY l ≠ 0)).card = 3 →
    (∀ l ∈ ΔΨ, l ≠ bY → E1.formP M bY l ≠ 0 → star l = l) →
    ∃ b : B, D1.IsBranch M b ∧ (bY ∈ Δ₀ ↔ χ.colour b ≠ e)

end D11

namespace D11

open F26

open Classical in
/-- Step 0 of the paper proof: the diagram of W has a branch node (open). -/
def BranchD11 : Prop :=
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
    -- the node b_Y and its three neighbours in Δ_Ψ
    ∀ bY ∈ Δ, star bY = bY → bY ∈ ΔΨ →
    (ΔΨ.filter (fun l => l ≠ bY ∧ E1.formP M bY l ≠ 0)).card = 3 →
    (∀ l ∈ ΔΨ, l ≠ bY → E1.formP M bY l ≠ 0 → star l = l) →
    ∃ b : B, D1.IsBranch M b

open Classical in
/-- Steps 1 to 6: -/
def SignD11 : Prop :=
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
    -- the node b_Y and its three neighbours in Δ_Ψ
    ∀ bY ∈ Δ, star bY = bY → bY ∈ ΔΨ →
    (ΔΨ.filter (fun l => l ≠ bY ∧ E1.formP M bY l ≠ 0)).card = 3 →
    (∀ l ∈ ΔΨ, l ≠ bY → E1.formP M bY l ≠ 0 → star l = l) →
    ∀ b : B, D1.IsBranch M b → χ.order % 2 = 0 →
    (∀ l ∈ ΔΨ, l ≠ bY → E1.formP M bY l ≠ 0 → (bY ∈ Δ₀ ↔ l ∉ Δ₀)) →
    (bY ∈ Δ₀ ↔ χ.colour b ≠ e)

/-- The reduction: -/
theorem reduce (hD7 : D7.UNIT_D7) (hD10 : D10.UNIT_D10) (hB : BranchD11) (hS : SignD11) : UNIT_D11 := by
  intro B W hF M hG hFin cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq star Δ₀ D hD g hg T hT hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv ΔΨ bY hbY hstar hbYΨ hcard hl
  have h7 := hD7 B W M cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq D hD g hg T hT hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv
  have hb7 := h7.2.2
  have hdich : ∀ l ∈ ΔΨ, l ≠ bY → E1.formP M bY l ≠ 0 → (bY ∈ Δ₀ ↔ l ∉ Δ₀) := by
    intro l hlΨ hne hform
    have := hb7 bY hbYΨ l hlΨ hne.symm hstar (hl l hlΨ hne hform) hform
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h1 h⟩
  have hbr := hB B W M cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq D hD g hg T hT hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv bY hbY hstar hbYΨ hcard hl
  obtain ⟨b0, hb0⟩ := hbr
  have hev2 := (hD10 B W M cs χ hirr b0 hb0).1
  exact ⟨b0, hb0, hS B W M cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq D hD g hg T hT hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv bY hbY hstar hbYΨ hcard hl b0 hb0 hev2 hdich⟩

/-- Open component of Step 0: the diagram of the simple system `Δ` of `Φ_q` embeds in the diagram of `W`
(the standard fact: `Φ_q` is conjugate to a standard parabolic root system, and simple systems are conjugate). -/
def TransportD : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ (Δ : Finset (B →₀ ℝ)), S4.IsSimpleOfDq χ e q Δ →
    ∃ ι : (B →₀ ℝ) → B, Set.InjOn ι (↑Δ : Set (B →₀ ℝ)) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → (E1.formP M i l ≠ 0 ↔ (coxeterGraph M).Adj (ι i) (ι l))

open Classical in
theorem branch_of_transport (hT : TransportD) : BranchD11 := by
  intro B W hF M hG hFin cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq star Δ₀ D hD g hg T hT' hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv ΔΨ bY hbY hstar hbYΨ hcard hl
  obtain ⟨ι, hinj, hadj⟩ := hT B W M cs hirr hn χ e q hq Δ hSimp
  let N : Finset (B →₀ ℝ) := ΔΨ.filter (fun l => l ≠ bY ∧ E1.formP M bY l ≠ 0)
  have hNΔ : ∀ l ∈ N, l ∈ Δ := by
    intro l hl'
    have h1 : l ∈ ΔΨ := (Finset.mem_filter.mp hl').1
    exact (Finset.mem_filter.mp h1).1
  refine ⟨ι bY, ?_⟩
  unfold D1.IsBranch
  have hsub : (↑(N.image ι) : Set B) ⊆ ((coxeterGraph M).neighborSet (ι bY)) := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨l, hlN, rfl⟩ := hx
    have hl2 := (Finset.mem_filter.mp hlN).2
    have := (hadj bY hbY l (hNΔ l hlN) (Ne.symm hl2.1)).mp hl2.2
    exact this
  have hcardN : N.card = 3 := hcard
  have hci : (N.image ι).card = 3 := by
    rw [Finset.card_image_of_injOn, hcardN]
    intro a ha b hb hab
    exact hinj (hNΔ a ha) (hNΔ b hb) hab
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hci] at this
  exact this

open HXD7C1 HXD11T Classical in
theorem transportD_proof : TransportD := by
  intro B W hF M hG hFin cs hirr hn χ e q hq Δ hSimp
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  set x : W := F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2) with hx
  set g0 : (B →₀ ℝ) →ₗ[ℝ] ℝ := hL ∘ₗ (CoxeterSystem.geometricRepresentation cs x⁻¹) with hg0def
  have hroot : ∀ γ ∈ R0.PhiQ cs q, CoxeterSystem.geometricRepresentation cs x⁻¹ γ ∈ roots cs :=
    fun γ hγ => F26.Glue.geometricRepresentation_mem_roots cs x⁻¹ hγ.1
  have hPos : R2.PosSys χ e q = Pg (R0.PhiQ cs q) g0 := by
    ext γ
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show 0 < hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ)
      exact (pos_iff (hroot γ h1)).mp h2
    · intro h
      have h1 : γ ∈ R0.PhiQ cs q := h.1
      have h2 : 0 < hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) := h.2
      exact ⟨h1, (pos_iff (hroot γ h1)).mpr h2⟩
  have hg0 : ∀ γ ∈ R0.PhiQ cs q, g0 γ ≠ 0 := by
    intro γ hγ
    show hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) ≠ 0
    rcases root_cases (hroot γ hγ) with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hCS : CS (Pg (R0.PhiQ cs q) g0) Δ := by
    rw [← hPos]; exact hSimp
  obtain ⟨ι, hinj, hform⟩ := transport_core (cs := cs) q g0 hg0 Δ hCS
  refine ⟨ι, hinj, fun i hi l hl hil => ?_⟩
  have hne : ι i ≠ ι l := fun h => hil (hinj hi hl h)
  rw [hform i hi l hl, D1Aux.adj_iff]
  have hcos : E1.formP M (simpleRoot (ι i)) (simpleRoot (ι l)) =
      2 * (-Real.cos (Real.pi / (M.M (ι i) (ι l) : ℕ))) := by
    rw [fP_def]
    exact congrArg (2 * ·) (F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) (ι i) (ι l))
  rw [hcos]
  constructor
  · intro h
    refine ⟨hne, fun h2 => h ?_⟩
    rw [h2]; simp [Real.cos_pi_div_two]
  · rintro ⟨_, h2⟩ h0
    apply h2
    have : Real.cos (Real.pi / (M.M (ι i) (ι l) : ℕ)) = 0 := by linarith
    exact (D10.cos_pi_div_eq_zero_iff _).mp this

/--
what is left is the sign component `SignD11`. -/
theorem assembled (hS : SignD11) : UNIT_D11 :=
  reduce D7.unitProof_D7 D10.unitProof_D10 (branch_of_transport transportD_proof) hS

end D11

namespace D11S

open F26

section Defs

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

open Classical in

noncomputable def D0 (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  if χ.order % 2 = 1 then ∅ else Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2))

open Classical in

noncomputable def DPsi (M : CoxeterMatrix B) (Δ : Finset (B →₀ ℝ)) (v : B →₀ ℝ) : Finset (B →₀ ℝ) :=
  Δ.filter (fun i => E1.formP M i v = 0)

noncomputable def starF (cs : CoxeterSystem M W) (wq : W) (i : B →₀ ℝ) : B →₀ ℝ :=
  -(CoxeterSystem.geometricRepresentation cs wq i)

open Classical in
/-- The three neighbours of `b_Y` in `Δ_Ψ`. -/
noncomputable def Nb (M : CoxeterMatrix B) (Δ : Finset (B →₀ ℝ)) (v bY : B →₀ ℝ) : Finset (B →₀ ℝ) :=
  (DPsi M Δ v).filter (fun l => l ≠ bY ∧ E1.formP M bY l ≠ 0)

/-- `xx_m`, `m = h / 2`. -/
noncomputable def xm (χ : Bicolouring cs) (e : Bool) : W := F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2)

/-- `v ↦ xx_m⁻¹ v`. -/
noncomputable def xinv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (z : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (xm χ e)⁻¹ z

/-- The colour of `K₀`, the class of the factor number `m` of `xx_m`: `J'` (colour `!e`) for odd `m`, `J` for even `m`. -/
noncomputable def K0c (χ : Bicolouring cs) (e : Bool) : Bool := if χ.order / 2 % 2 = 1 then !e else e

open Classical in
/-- `A' = {k : xx_m⁻¹ δ_i = α_k for some i ∈ Δ₀}`. -/
noncomputable def Aset (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) : Finset B :=
  Finset.univ.filter (fun k => ∃ i ∈ D0 χ e Δ, xinv cs χ e i = simpleRoot k)

open Classical in

noncomputable def Kc (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) : Finset B :=
  Finset.univ.filter (fun k => χ.colour k = K0c χ e ∧ k ∉ Aset χ e Δ)

/-- `c_K v = v - Σ_{κ ∈ K} (α_κ, v) α_κ` (for a set `K` of pairwise orthogonal nodes, the product of their reflections). -/
noncomputable def cK (M : CoxeterMatrix B) (K : Finset B) (z : B →₀ ℝ) : B →₀ ℝ :=
  z - ∑ k ∈ K, E1.formP M (simpleRoot k) z • simpleRoot k

end Defs

open Classical in

def Ctx (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B) : Prop :=
  IsIrreducible M ∧ 1 < Fintype.card B ∧ R0.IsBlockVec χ e q ∧ R0B.IsElliptic cs q u ∧
  S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
  (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ D3.IsLongestG χ e q wq ∧
  D3.IsLChamber cs q u D ∧ g ∈ R0B.Stab cs q ∧ T ⊆ Δ ∧
  (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D =
    {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ c i) ∧ x = ∑ i ∈ T, c i • ev i} ∧
  R6.IsChartCone χ e q u C ∧ C ⊆ D ∧ R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧
  g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧
  (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) ∧ y ∈ R6.CellInt χ e g' S ∧ R6.IsHat χ e q y v ∧
  bY ∈ Δ ∧ starF cs wq bY = bY ∧ bY ∈ DPsi M Δ v ∧ (Nb M Δ v bY).card = 3 ∧
  (∀ l ∈ DPsi M Δ v, l ≠ bY → E1.formP M bY l ≠ 0 → starF cs wq l = l) ∧
  D1.IsBranch M b ∧ χ.order % 2 = 0 ∧
  (∀ l ∈ DPsi M Δ v, l ≠ bY → E1.formP M bY l ≠ 0 → (bY ∈ D0 χ e Δ ↔ l ∉ D0 χ e Δ))

section Concl

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

open Classical in
/-- Conclusions of Step 1 (the middle frame). -/
def Frame (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) (wq : W) : Prop :=
  -- (a) `xx_m⁻¹` maps `δ_i`, `i ∈ Δ₀`, to simple roots `α_k` with `k ∈ K₀` (so `A' ⊆ K₀`)
  (∀ i ∈ D0 χ e Δ, ∃ k : B, χ.colour k = K0c χ e ∧ xinv cs χ e i = simpleRoot k) ∧
  -- (b) `xx_m⁻¹ Δ` consists of positive roots (so `X` does)
  (∀ i ∈ Δ, xinv cs χ e i ∈ positiveRoots cs) ∧
  -- (c) formula (star16): `xx_m⁻¹ (i^*) = c_{K₀ \ A'} (θ (xx_m⁻¹ δ_i))`, as an identity of maps
  (∀ z : B →₀ ℝ, xinv cs χ e (starF cs wq z) = cK M (Kc χ e Δ) (D10.theta cs (xinv cs χ e z))) ∧
  -- (d) `A'` is stable under the opposition
  (∀ k ∈ Aset χ e Δ, F16.opp cs Set.univ k ∈ Aset χ e Δ) ∧
  -- (e) `xx_m⁻¹` keeps the form
  (∀ z z' : B →₀ ℝ, E1.formP M (xinv cs χ e z) (xinv cs χ e z') = E1.formP M z z') ∧
  -- (f) the diagram of `Δ` embeds in the diagram of `W` (Step 0)
  (∃ ι : (B →₀ ℝ) → B, Set.InjOn ι (↑Δ : Set (B →₀ ℝ)) ∧
    ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → (E1.formP M i l ≠ 0 ↔ (coxeterGraph M).Adj (ι i) (ι l)))

/-- Conclusion of Step 2 (zero): `y_k = 0` for `k ∈ A'`, `y ∈ X`, `y ≠ α_k`. -/
def Zero (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) (v : B →₀ ℝ) : Prop :=
  ∀ k ∈ Aset χ e Δ, ∀ i ∈ DPsi M Δ v, xinv cs χ e i ≠ simpleRoot k → xinv cs χ e i k = 0

/-- Conclusion of Step 3 (paths): a component `Q` of `I \ A'` that is a path with `ī = i` on `Q` carries the support of at
most one `*`-fixed root of `X`. -/
def Paths (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) (wq : W) (v : B →₀ ℝ) : Prop :=
  ∀ Q : Finset B, (∀ k ∈ Q, k ∉ Aset χ e Δ) →
    (∀ i ∈ Q, ∀ j : B, j ∉ Aset χ e Δ → (coxeterGraph M).Adj i j → j ∈ Q) →
    ((coxeterGraph M).induce (↑Q : Set B)).Connected →
    (∀ i ∈ Q, {j | (coxeterGraph M).Adj i j ∧ j ∈ Q}.ncard ≤ 2) →
    (∀ i ∈ Q, F16.opp cs Set.univ i = i) →
    ∀ i ∈ DPsi M Δ v, ∀ l ∈ DPsi M Δ v, starF cs wq i = i → starF cs wq l = l →
      (∀ j : B, xinv cs χ e i j ≠ 0 → j ∈ Q) → (∀ j : B, xinv cs χ e l j ≠ 0 → j ∈ Q) → i = l

/-- Conclusions of Step 4 (neighbours). -/
def Nbrs (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) (v bY : B →₀ ℝ) (b : B) :
    Prop :=
  -- `y₀ = α_k`, `k ∈ A'`: each neighbour `y_t` is not of this form and has exactly one neighbour `ℓ_t` of `k` in its
  -- support, with coefficient `1`
  (∀ k ∈ Aset χ e Δ, xinv cs χ e bY = simpleRoot k → ∀ l ∈ Nb M Δ v bY,
    (∀ k' ∈ Aset χ e Δ, xinv cs χ e l ≠ simpleRoot k') ∧
    ∃ ℓ : B, (coxeterGraph M).Adj k ℓ ∧ xinv cs χ e l ℓ = 1 ∧
      ∀ ℓ' : B, (coxeterGraph M).Adj k ℓ' → xinv cs χ e l ℓ' ≠ 0 → ℓ' = ℓ) ∧
  -- `y₀` not of this form: `b ∉ A'` and the neighbours are `α_{k_t}`, `k_t ∈ A'`, on three different arms of `b`
  ((∀ k ∈ Aset χ e Δ, xinv cs χ e bY ≠ simpleRoot k) →
    b ∉ Aset χ e Δ ∧ ∃ κ : (B →₀ ℝ) → B, (∀ l ∈ Nb M Δ v bY, κ l ∈ Aset χ e Δ ∧ xinv cs χ e l = simpleRoot (κ l)) ∧
      ∀ l ∈ Nb M Δ v bY, ∀ l' ∈ Nb M Δ v bY, l ≠ l' → ∀ p : (coxeterGraph M).Walk (κ l) (κ l'), b ∈ p.support) ∧
  -- the diagram of `xx_m⁻¹ Δ` is a forest: two different roots of it that are not `α_k`, `k ∈ A'`, have no two common
  -- neighbours `α_k`, `k ∈ A'`
  (∀ i ∈ Δ, ∀ i' ∈ Δ, i ≠ i' → (∀ k ∈ Aset χ e Δ, xinv cs χ e i ≠ simpleRoot k) →
    (∀ k ∈ Aset χ e Δ, xinv cs χ e i' ≠ simpleRoot k) →
    ∀ k₁ ∈ Aset χ e Δ, ∀ k₂ ∈ Aset χ e Δ, k₁ ≠ k₂ →
      E1.formP M (xinv cs χ e i) (simpleRoot k₁) ≠ 0 → E1.formP M (xinv cs χ e i') (simpleRoot k₁) ≠ 0 →
      E1.formP M (xinv cs χ e i) (simpleRoot k₂) ≠ 0 → E1.formP M (xinv cs χ e i') (simpleRoot k₂) ≠ 0 → False)

end Concl

def SignS1 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq

def SignS2 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq → Zero cs χ e Δ v

def SignS3 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq → Paths cs χ e Δ wq v

def SignS4 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq → Zero cs χ e Δ v → Nbrs cs χ e Δ v bY b

def SignS5 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq → Zero cs χ e Δ v → Paths cs χ e Δ wq v →
  Nbrs cs χ e Δ v bY b → D10.theta cs = LinearMap.id → (bY ∈ D0 χ e Δ ↔ χ.colour b ≠ e)

def SignS6 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq → Zero cs χ e Δ v → Paths cs χ e Δ wq v →
  Nbrs cs χ e Δ v bY b → D10.theta cs ≠ LinearMap.id → (bY ∈ D0 χ e Δ ↔ χ.colour b ≠ e)

/-- The assembly: the six pieces give the sign component. -/
theorem assembly (h1 : SignS1) (h2 : SignS2) (h3 : SignS3) (h4 : SignS4) (h5 : SignS5) (h6 : SignS6) : D11.SignD11 := by
  intro B W hF M hG hFin cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq star Δ₀ D hD g hg T hT hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv ΔΨ bY hbY hstar hbYΨ hcard hl b hb hev2 hdich
  have hc : Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b :=
    ⟨hirr, hn, hq, hu, hSimp, hev, hdual, hwq, hD, hg, hT, hgT, hC, hCD, hfree, hnew, hg', hreal, hface, hy, hv, hbY,
      hstar, hbYΨ, hcard, hl, hb, hev2, hdich⟩
  have f1 := h1 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc
  have f2 := h2 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1
  have f3 := h3 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1
  have f4 := h4 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1 f2
  by_cases hθ : D10.theta cs = LinearMap.id
  · exact h5 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1 f2 f3 f4 hθ
  · exact h6 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1 f2 f3 f4 hθ

/-- With the scaffold: -/
theorem unit_of_pieces (h1 : SignS1) (h2 : SignS2) (h3 : SignS3) (h4 : SignS4) (h5 : SignS5) (h6 : SignS6) : D11.UNIT_D11 :=
  D11.assembled (assembly h1 h2 h3 h4 h5 h6)

end D11S

namespace D11S

open F26

section S1Proof

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem s1_xm_xinv (χ : Bicolouring cs) (e : Bool) (z : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (xm χ e) (xinv cs χ e z) = z := by
  unfold xinv
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

theorem s1_xinv_inj (χ : Bicolouring cs) (e : Bool) {z z' : B →₀ ℝ} (h : xinv cs χ e z = xinv cs χ e z') :
    z = z' := by
  rw [← s1_xm_xinv χ e z, h, s1_xm_xinv]

theorem s1_form (χ : Bicolouring cs) (e : Bool) (z z' : B →₀ ℝ) :
    E1.formP M (xinv cs χ e z) (xinv cs χ e z') = E1.formP M z z' := by
  unfold xinv
  rw [HXD11T.fP_def, HXD11T.fP_def, Glue.geometricForm_geometricRepresentation]

theorem s1_fP_sum_r {ι : Type} (s : Finset ι) (c : ι → ℝ) (v : ι → B →₀ ℝ) (z : B →₀ ℝ) :
    E1.formP M z (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * E1.formP M z (v i) := by
  rw [HXD11T.fP_comm, HXD11T.fP_sum_l]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [HXD11T.fP_comm]

/-- Simple roots of one colour are orthogonal. -/
theorem s1_orth (χ : Bicolouring cs) {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    E1.formP M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [HXD11T.fP_def, Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h, mul_zero]

theorem s1_self (k : B) : E1.formP M (simpleRoot k) (simpleRoot k) = 2 := HXE1Aux.G_self k

/-- The colour class `K₀` (the class of the factor number `m` of `xx_m`). -/
noncomputable def K0set (χ : Bicolouring cs) (e : Bool) : Finset B :=
  Finset.univ.filter (fun i => χ.colour i = K0c χ e)

theorem mem_K0set (χ : Bicolouring cs) (e : Bool) (k : B) : k ∈ K0set χ e ↔ χ.colour k = K0c χ e := by
  simp [K0set]

/-- `c_d = c_K` for the colour class `K` of `d`. -/
theorem s1_prod_cK (χ : Bicolouring cs) (d : Bool) (u : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod d) u = cK M (Finset.univ.filter (fun i => χ.colour i = d)) u := by
  rw [Glue.prod_apply]; rfl

theorem s1_prod_cK0 (χ : Bicolouring cs) (e : Bool) (u : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod (K0c χ e)) u = cK M (K0set χ e) u :=
  s1_prod_cK χ _ u

/-- The coordinates of `c_K v` outside `K` are those of `v`. -/
theorem s1_cK_apply_out (K : Finset B) (v : B →₀ ℝ) {j : B} (hj : j ∉ K) : cK M K v j = v j := by
  classical
  unfold cK
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  have : ∑ k ∈ K, (E1.formP M (simpleRoot k) v • simpleRoot k) j = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [simpleRoot, Finsupp.single_apply, hkj]
  rw [this, sub_zero]

open Classical in
/-- For `A ⊆ K` with `K` pairwise orthogonal simple roots: `c_A (c_K v) = c_{K \ A} v`. -/
theorem s1_cK_comp (K A : Finset B) (hAK : A ⊆ K)
    (horth : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → E1.formP M (simpleRoot i) (simpleRoot j) = 0) (v : B →₀ ℝ) :
    cK M A (cK M K v) = cK M (K \ A) v := by
  classical
  unfold cK
  have hf : ∀ a ∈ A, E1.formP M (simpleRoot a) (v - ∑ k ∈ K, E1.formP M (simpleRoot k) v • simpleRoot k) =
      -E1.formP M (simpleRoot a) v := by
    intro a ha
    rw [HXD11T.fP_sub_r, s1_fP_sum_r, Finset.sum_eq_single a]
    · rw [s1_self]; ring
    · intro k hk hka
      rw [horth a (hAK ha) k hk (Ne.symm hka), mul_zero]
    · intro h; exact absurd (hAK ha) h
  have hsA : ∑ a ∈ A, E1.formP M (simpleRoot a) (v - ∑ k ∈ K, E1.formP M (simpleRoot k) v • simpleRoot k) •
      simpleRoot a = ∑ a ∈ A, (-E1.formP M (simpleRoot a) v) • simpleRoot a :=
    Finset.sum_congr rfl (fun a ha => by rw [hf a ha])
  rw [hsA]
  have hs := Finset.sum_sdiff (f := fun k => E1.formP M (simpleRoot k) v • simpleRoot k) hAK
  rw [← hs]
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

open Classical in
theorem s1_cK_invol (A : Finset B)
    (horth : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → E1.formP M (simpleRoot i) (simpleRoot j) = 0) (v : B →₀ ℝ) :
    cK M A (cK M A v) = v := by
  rw [s1_cK_comp A A (subset_refl A) horth, Finset.sdiff_self]
  simp [cK]

/-- `θ α_k = α_{k̄}`. -/
theorem s1_theta_simple (k : B) : D10.theta cs (simpleRoot k) = simpleRoot (F16.opp cs Set.univ k) := by
  unfold D10.theta simpleRoot
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `σ(w₀) = -θ`. -/
theorem s1_w0_theta (u : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) u = -(D10.theta cs u) := by
  have h : (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) =
      -(D10.theta cs) := by
    apply Finsupp.lhom_ext
    intro a c
    have h1 : (Finsupp.single a c : B →₀ ℝ) = c • simpleRoot a := by simp [simpleRoot]
    rw [h1, map_smul, map_smul, LinearMap.neg_apply, s1_theta_simple]
    have h2 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot a) =
        -simpleRoot (F16.opp cs Set.univ a) := F9.longest_simpleRoot cs a
    rw [h2, smul_neg]
  rw [h]; rfl

/-- The group identities of the middle frame, for even `h`: -/
theorem s1_group (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool) (heven : χ.order % 2 = 0) :
    xm χ e = F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2 - 1) * χ.prod (K0c χ e) ∧
    (xm χ e)⁻¹ * χ.prod e = χ.prod (K0c χ e) * longest cs Set.univ * (xm χ e)⁻¹ := by
  have hord : 0 < χ.order := by
    show 0 < orderOf (χ.prod true * χ.prod false)
    exact orderOf_pos _
  have hm1 : 1 ≤ χ.order / 2 := by omega
  obtain ⟨xm1, hxm1⟩ : ∃ x : W, x = F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2 - 1) := ⟨_, rfl⟩
  have hd : K0c χ e = if Even (χ.order / 2 - 1) then !e else e := by
    unfold K0c
    by_cases hm : χ.order / 2 % 2 = 1
    · have : Even (χ.order / 2 - 1) := by
        rw [Nat.even_iff]; omega
      rw [if_pos hm, if_pos this]
    · have : ¬ Even (χ.order / 2 - 1) := by
        rw [Nat.even_iff]; omega
      rw [if_neg hm, if_neg this]
  have hsplit : xm χ e = xm1 * χ.prod (K0c χ e) := by
    have h := HXW4BAux.alt_succ_right (χ.prod (!e)) (χ.prod e) (χ.order / 2 - 1)
    rw [Nat.sub_add_cancel hm1] at h
    unfold xm
    rw [h, hxm1, hd]
    split_ifs <;> rfl
  have hw0 : longest cs Set.univ * longest cs Set.univ = 1 := F9.Glue.longest_mul_self cs
  have hw0inv : (longest cs Set.univ)⁻¹ = longest cs Set.univ := F9.Glue.longest_inv cs
  have hx : χ.prod e * χ.prod e = 1 := F26.Glue.prod_mul_self cs χ e
  have hy : χ.prod (!e) * χ.prod (!e) = 1 := F26.Glue.prod_mul_self cs χ (!e)
  have hAW := F26.Glue.altProd_order_eq_longest cs hirr χ
  have hU : F9.altProd (χ.prod e) (χ.prod (!e)) (χ.order / 2 + 1) * longest cs Set.univ =
      F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order - (χ.order / 2 + 1)) := by
    cases e
    · exact HXW4BAux.alt_mul_w0 _ _ (χ.order / 2 + 1) _ _ hx hy hAW.2 hAW.1 (by omega)
    · exact HXW4BAux.alt_mul_w0 _ _ (χ.order / 2 + 1) _ _ hx hy hAW.1 hAW.2 (by omega)
  have hmm : χ.order - (χ.order / 2 + 1) = χ.order / 2 - 1 := by omega
  rw [hmm, ← hxm1] at hU
  have hdef : F9.altProd (χ.prod e) (χ.prod (!e)) (χ.order / 2 + 1) = χ.prod e * xm χ e := rfl
  rw [hdef] at hU
  have hcd : χ.prod (K0c χ e) * χ.prod (K0c χ e) = 1 := F26.Glue.prod_mul_self cs χ _
  have hcdinv : (χ.prod (K0c χ e))⁻¹ = χ.prod (K0c χ e) := inv_eq_of_mul_eq_one_right hcd
  have hcJinv : (χ.prod e)⁻¹ = χ.prod e := inv_eq_of_mul_eq_one_right hx
  -- xm⁻¹ c_J = w₀ xm1⁻¹ = w₀ c_d xm⁻¹
  have h2 : χ.prod e * xm χ e = xm1 * longest cs Set.univ := by
    calc χ.prod e * xm χ e = χ.prod e * xm χ e * (longest cs Set.univ * longest cs Set.univ) := by rw [hw0, mul_one]
      _ = (χ.prod e * xm χ e * longest cs Set.univ) * longest cs Set.univ := by group
      _ = xm1 * longest cs Set.univ := by rw [hU]
  have heq : (xm χ e)⁻¹ * χ.prod e = longest cs Set.univ * χ.prod (K0c χ e) * (xm χ e)⁻¹ := by
    have hx1 : xm1⁻¹ = χ.prod (K0c χ e) * (xm χ e)⁻¹ := by
      rw [hsplit, mul_inv_rev, hcdinv, ← mul_assoc, hcd, one_mul]
    calc (xm χ e)⁻¹ * χ.prod e = (xm χ e)⁻¹ * (χ.prod e)⁻¹ := by rw [hcJinv]
      _ = (χ.prod e * xm χ e)⁻¹ := (mul_inv_rev _ _).symm
      _ = (xm1 * longest cs Set.univ)⁻¹ := by rw [h2]
      _ = (longest cs Set.univ)⁻¹ * xm1⁻¹ := mul_inv_rev _ _
      _ = longest cs Set.univ * (χ.prod (K0c χ e) * (xm χ e)⁻¹) := by rw [hw0inv, hx1]
      _ = longest cs Set.univ * χ.prod (K0c χ e) * (xm χ e)⁻¹ := by group
  -- w₀ c_d = c_d w₀: (xm⁻¹ c_J xm)² = 1
  have hconj : (xm χ e)⁻¹ * χ.prod e * xm χ e = longest cs Set.univ * χ.prod (K0c χ e) := by
    rw [heq]; group
  have hsq : (longest cs Set.univ * χ.prod (K0c χ e)) * (longest cs Set.univ * χ.prod (K0c χ e)) = 1 := by
    rw [← hconj]
    calc (xm χ e)⁻¹ * χ.prod e * xm χ e * ((xm χ e)⁻¹ * χ.prod e * xm χ e) =
        (xm χ e)⁻¹ * (χ.prod e * χ.prod e) * xm χ e := by group
      _ = 1 := by rw [hx]; group
  have hcomm : longest cs Set.univ * χ.prod (K0c χ e) = χ.prod (K0c χ e) * longest cs Set.univ := by
    have h3 : longest cs Set.univ * χ.prod (K0c χ e) = (longest cs Set.univ * χ.prod (K0c χ e))⁻¹ :=
      (inv_eq_of_mul_eq_one_right hsq).symm
    rw [h3, mul_inv_rev, hcdinv, hw0inv]
  refine ⟨hsplit.trans (by rw [hxm1]), ?_⟩
  rw [heq, hcomm]

open Classical in

theorem signS1_proof : SignS1 := by
  intro B W hF M hG hFin cs χ e q u Δ ev wq D g T C S g' y v bY b hc
  obtain ⟨hirr, hn, hq, hu, hSimp, hev, hdual, hwq, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hb, heven, -⟩ := hc
  obtain ⟨-, h1e, h2v, -, hstarD0, -, -⟩ := D3.unitProof_D3 B W M cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq
  obtain ⟨hsplit, heq⟩ := s1_group hirr χ e heven
  have hD0 : D0 χ e Δ = Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2)) := by
    unfold D0; rw [if_neg (by omega)]
  have horth0 : ∀ a ∈ D0 χ e Δ, ∀ b ∈ D0 χ e Δ, a ≠ b → E1.formP M a b = 0 := (h1e heven).1
  have hΔroot : ∀ i ∈ Δ, i ∈ roots cs := by
    intro i hi
    have h : (i ∈ roots cs ∧ _) ∧ _ := hSimp.1 hi
    exact h.1.1
  have hD0Δ : ∀ i ∈ D0 χ e Δ, i ∈ Δ := by
    intro i hi; rw [hD0] at hi; exact (Finset.mem_filter.mp hi).1
  -- the colour class of `K₀` is pairwise orthogonal
  have horthK0 : ∀ i ∈ K0set χ e, ∀ j ∈ K0set χ e, i ≠ j → E1.formP M (simpleRoot i) (simpleRoot j) = 0 := by
    intro i hi j hj hij
    exact s1_orth χ hij (((mem_K0set χ e i).mp hi).trans ((mem_K0set χ e j).mp hj).symm)
  have hcK0 : ∀ k : B, χ.colour k = K0c χ e → cK M (K0set χ e) (simpleRoot k) = -simpleRoot k := by
    intro k hk
    have hkK : k ∈ K0set χ e := (mem_K0set χ e k).mpr hk
    unfold cK
    rw [Finset.sum_eq_single k]
    · rw [s1_self]; simp only [two_smul]; abel
    · intro j hj hjk
      rw [horthK0 j hj k hkK hjk, zero_smul]
    · intro h; exact absurd hkK h
  -- (a)
  have ha : ∀ i ∈ D0 χ e Δ, ∃ k : B, χ.colour k = K0c χ e ∧ xinv cs χ e i = simpleRoot k := by
    intro i hi
    rw [hD0] at hi
    have hlay := (Finset.mem_filter.mp hi).2
    obtain ⟨hl1, -⟩ := W4E.unitProof_W4E B W M cs hirr χ e
    obtain ⟨k, hkc, hk⟩ := hl1 (-i) (χ.order / 2) hlay
    have hkc' : χ.colour k = K0c χ e := by
      rw [hkc]; unfold K0c
      by_cases hm : χ.order / 2 % 2 = 1
      · rw [if_pos hm, if_pos (Nat.odd_iff.mpr hm)]
      · rw [if_neg hm, if_neg (fun h => hm (Nat.odd_iff.mp h))]
    refine ⟨k, hkc', ?_⟩
    have hi' : i = -(CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2 - 1)) (simpleRoot k)) := by
      rw [← hk, neg_neg]
    rw [hi']
    unfold xinv
    rw [map_neg, ← Module.End.mul_apply, ← map_mul, hsplit, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
      inv_eq_of_mul_eq_one_right (F26.Glue.prod_mul_self cs χ (K0c χ e)), s1_prod_cK0, hcK0 k hkc', neg_neg]
  -- `A' = image`
  have hAimg : (D0 χ e Δ).image (xinv cs χ e) = (Aset χ e Δ).image simpleRoot := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨k, -, hk⟩ := ha i hi
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hi, hk⟩, hk.symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, hi, hik⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨i, hi, hik⟩
  have hAK : Aset χ e Δ ⊆ K0set χ e := by
    intro k hk
    obtain ⟨i, hi, hik⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨k', hk'c, hk'⟩ := ha i hi
    have : k' = k := HXD11T.simpleRoot_inj (hk'.symm.trans hik)
    exact (mem_K0set χ e k).mpr (this ▸ hk'c)
  have hKc : Kc χ e Δ = K0set χ e \ Aset χ e Δ := by
    ext k; simp [Kc, K0set, Finset.mem_sdiff]
  have horthA : ∀ i ∈ Aset χ e Δ, ∀ j ∈ Aset χ e Δ, i ≠ j → E1.formP M (simpleRoot i) (simpleRoot j) = 0 :=
    fun i hi j hj hij => horthK0 i (hAK hi) j (hAK hj) hij
  -- `x⁻¹ (t_{Δ₀} u) = c_{A'} (x⁻¹ u)`
  have ht : ∀ u : B →₀ ℝ, xinv cs χ e (D3.tProd M (D0 χ e Δ) u) = cK M (Aset χ e Δ) (xinv cs χ e u) := by
    intro u
    have hroot0 : ∀ γ ∈ D0 χ e Δ, γ ∈ roots cs := fun γ hγ => hΔroot γ (hD0Δ γ hγ)
    have htp : D3.tProd M (D0 χ e Δ) u = u - ∑ γ ∈ D0 χ e Δ, E1.formP M γ u • γ :=
      HXD3Lib.tProd_apply (cs := cs) (D0 χ e Δ) hroot0 horth0 u
    rw [htp]
    unfold cK
    have hlin : xinv cs χ e (u - ∑ γ ∈ D0 χ e Δ, E1.formP M γ u • γ) =
        xinv cs χ e u - ∑ γ ∈ D0 χ e Δ, E1.formP M (xinv cs χ e γ) (xinv cs χ e u) • xinv cs χ e γ := by
      unfold xinv
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [map_smul]
      congr 1
      exact (s1_form χ e γ u).symm
    rw [hlin]
    congr 1
    have hinj : Set.InjOn (xinv cs χ e) ↑(D0 χ e Δ) := fun a _ b _ h => s1_xinv_inj χ e h
    have hinj2 : Set.InjOn (simpleRoot : B → B →₀ ℝ) ↑(Aset χ e Δ) := fun a _ b _ h => HXD11T.simpleRoot_inj h
    have e1 := Finset.sum_image (f := fun w => E1.formP M w (xinv cs χ e u) • w) hinj
    have e2 := Finset.sum_image (f := fun w => E1.formP M w (xinv cs χ e u) • w) hinj2
    rw [hAimg] at e1
    exact e1.symm.trans e2
  -- (c)
  have hc : ∀ z : B →₀ ℝ, xinv cs χ e (starF cs wq z) = cK M (Kc χ e Δ) (D10.theta cs (xinv cs χ e z)) := by
    intro z
    have hroot0 : ∀ γ ∈ D0 χ e Δ, γ ∈ roots cs := fun γ hγ => hΔroot γ (hD0Δ γ hγ)
    have h2 := h2v z
    -- `-c_J z = t (z^*)`, so `z^* = t (-c_J z)`
    have hstar : starF cs wq z = D3.tProd M (D0 χ e Δ) (-(CoxeterSystem.geometricRepresentation cs (χ.prod e) z)) := by
      have h2' : -(CoxeterSystem.geometricRepresentation cs (χ.prod e) z) = D3.tProd M (D0 χ e Δ) (starF cs wq z) := h2
      rw [h2']
      exact (HXD3Lib.tProd_invol (cs := cs) (D0 χ e Δ) hroot0 horth0 (starF cs wq z)).symm
    rw [hstar, ht]
    have hcJ : xinv cs χ e (-(CoxeterSystem.geometricRepresentation cs (χ.prod e) z)) =
        cK M (K0set χ e) (D10.theta cs (xinv cs χ e z)) := by
      unfold xinv
      rw [map_neg, ← Module.End.mul_apply, ← map_mul, heq, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, s1_w0_theta, map_neg, neg_neg, s1_prod_cK0]
    rw [hcJ, s1_cK_comp (K0set χ e) (Aset χ e Δ) hAK horthK0, hKc]
  -- (d)
  have hd : ∀ k ∈ Aset χ e Δ, F16.opp cs Set.univ k ∈ Aset χ e Δ := by
    intro k hk
    obtain ⟨i, hi, hik⟩ := (Finset.mem_filter.mp hk).2
    have hsi : starF cs wq i ∈ D0 χ e Δ := hstarD0 i hi
    obtain ⟨k', -, hk'⟩ := ha _ hsi
    have hk'A : k' ∈ Aset χ e Δ := Finset.mem_filter.mpr ⟨Finset.mem_univ k', _, hsi, hk'⟩
    have h1 := hc i
    rw [hik, s1_theta_simple, hk'] at h1
    -- coefficient at `k'`: `k' ∉ K₀ \ A'`
    have hk'n : k' ∉ Kc χ e Δ := by
      rw [hKc]; intro h; exact (Finset.mem_sdiff.mp h).2 hk'A
    have h2 := DFunLike.congr_fun h1 k'
    rw [s1_cK_apply_out _ _ hk'n] at h2
    have h3 : (simpleRoot (F16.opp cs Set.univ k) : B →₀ ℝ) k' = 1 := by
      rw [← h2]; simp [simpleRoot]
    have h4 : F16.opp cs Set.univ k = k' := by
      by_contra hne
      simp [simpleRoot, Finsupp.single_apply, hne] at h3
    rw [h4]; exact hk'A
  refine ⟨ha, ?_, hc, hd, fun z z' => s1_form χ e z z', D11.transportD_proof B W M cs hirr hn χ e q hq Δ hSimp⟩
  -- (b)
  intro i hi
  have h : i ∈ R0.PhiQ cs q ∧ _ := hSimp.1 hi
  exact h.2

end S1Proof

end D11S

namespace D11S

open F26

section S2Proof

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

/-- `σ(xx_m) (xx_m⁻¹ z) = z`. -/
theorem xm_xinv (χ : Bicolouring cs) (e : Bool) (z : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (xm χ e) (xinv cs χ e z) = z := by
  unfold xinv
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

/-- `E` along an alternating product of `c_J` and `c_{J'}`: -/
theorem E_altProd (χ : Bicolouring cs) (e : Bool)
    (hd : ∀ (c : Bool) (x y : B →₀ ℝ),
      E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod c) x)
        (CoxeterSystem.geometricRepresentation cs (χ.prod c) y) = E1.Eform (Glue.toF16 χ) e y x) :
    ∀ (k : ℕ) (c : Bool),
      (∀ x y : B →₀ ℝ,
        E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod c) (χ.prod (!c)) k) x)
          (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod c) (χ.prod (!c)) k) y) =
          E1.Eform (Glue.toF16 χ) e x y) ∨
      (∀ x y : B →₀ ℝ,
        E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod c) (χ.prod (!c)) k) x)
          (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod c) (χ.prod (!c)) k) y) =
          E1.Eform (Glue.toF16 χ) e y x) := by
  intro k
  induction k with
  | zero =>
    intro c
    left
    intro x y
    simp [F9.altProd]
  | succ k ih =>
    intro c
    have hk := ih (!c)
    simp only [Bool.not_not] at hk
    have hsplit : ∀ z : B →₀ ℝ,
        CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod c) (χ.prod (!c)) (k + 1)) z =
          CoxeterSystem.geometricRepresentation cs (χ.prod c)
            (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!c)) (χ.prod c) k) z) := by
      intro z
      show CoxeterSystem.geometricRepresentation cs (χ.prod c * F9.altProd (χ.prod (!c)) (χ.prod c) k) z = _
      rw [map_mul]; rfl
    rcases hk with hk | hk
    · right
      intro x y
      rw [hsplit, hsplit, hd, hk]
    · left
      intro x y
      rw [hsplit, hsplit, hd, hk]

open Classical in
/-- for `k ∈ A'` and `δ_i ∈ Δ_Ψ` with `xx_m⁻¹ δ_i ≠ α_k`, `(xx_m⁻¹ δ_i)_k = 0`. -/
theorem signS2_proof : SignS2 := by
  intro B W hF M hG hFin cs χ e q u Δ ev wq D g T C S g' y v bY b hc hfr
  obtain ⟨hirr, hn, hq, hu, hSimp, hev, hdual, hwq, hD, hg, hT, hgT, hC, hCD, hfree, hnew, hg', hreal, hface, hy, hv,
    -, -, -, -, -, -, -, -⟩ := hc
  obtain ⟨-, hfb, -, -, -, -⟩ := hfr
  obtain ⟨hor, hsink, -⟩ := D7.unitProof_D7 B W M cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq D hD g hg T hT hgT
    C hC hCD S g' hfree hnew hg' hreal hface y hy v hv
  obtain ⟨-, -, -, -, -, hb1, -, hb3, -, -, -, hd1, hd2, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hd : ∀ (c : Bool) (x y : B →₀ ℝ),
      E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod c) x)
        (CoxeterSystem.geometricRepresentation cs (χ.prod c) y) = E1.Eform (Glue.toF16 χ) e y x := by
    intro c x y
    by_cases hce : c = e
    · subst hce; exact hd1 x y
    · have : c = !e := by revert hce; cases c <;> cases e <;> decide
      subst this; exact hd2 x y
  unfold Zero
  intro k hk i hi hne
  obtain ⟨a, ha, hak⟩ := (Finset.mem_filter.mp hk).2
  have haΨ : a ∈ DPsi M Δ v := (hsink a ha).1
  have hai : a ≠ i := by
    rintro rfl; exact hne hak
  obtain ⟨hE1, hE2, -⟩ := hor a haΨ i hi hai
  have hiΔ : i ∈ Δ := (Finset.mem_filter.mp hi).1
  have hpos := hfb i hiΔ
  have hnn : 0 ≤ xinv cs χ e i k := ((Glue.mem_positiveRoots_iff cs _).mp hpos).2 k
  -- `a = σ(xx_m) α_k` and `i = σ(xx_m) Y`, `Y = xx_m⁻¹ δ_i`
  have ha' : a = CoxeterSystem.geometricRepresentation cs (xm χ e) (simpleRoot k) := by
    rw [← hak, xm_xinv]
  have hi' : i = CoxeterSystem.geometricRepresentation cs (xm χ e) (xinv cs χ e i) := (xm_xinv χ e i).symm
  have hdec := E_altProd χ e hd (χ.order / 2) (!e)
  simp only [Bool.not_not] at hdec
  have hxm : xm χ e = F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2) := rfl
  set Y := xinv cs χ e i with hY
  -- both `E(α_k, Y) ≤ 0` and `E(Y, α_k) ≤ 0`
  have hboth : E1.Eform (Glue.toF16 χ) e (simpleRoot k) Y ≤ 0 ∧ E1.Eform (Glue.toF16 χ) e Y (simpleRoot k) ≤ 0 := by
    rw [ha', hi', hxm] at hE1 hE2
    rcases hdec with h | h
    · rw [h] at hE1 hE2; exact ⟨hE1, hE2⟩
    · rw [h] at hE1 hE2; exact ⟨hE2, hE1⟩
  by_cases hck : χ.colour k = e
  · have := hb3 k Y hck
    have h2 : Y k ≤ 0 := by rw [← this]; exact hboth.2
    exact le_antisymm h2 hnn
  · have hck' : χ.colour k = !e := by
      revert hck; generalize χ.colour k = ck; cases ck <;> cases e <;> decide
    have := hb1 k Y hck'
    have h2 : Y k ≤ 0 := by rw [← this]; exact hboth.1
    exact le_antisymm h2 hnn

end S2Proof

end D11S

namespace D11S

open F26

section S56Proof

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem s56_xinv_inj (χ : Bicolouring cs) (e : Bool) {z z' : B →₀ ℝ} (h : xinv cs χ e z = xinv cs χ e z') :
    z = z' := by
  have h1 : ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (xm χ e) (xinv cs χ e x) = x := by
    intro x
    unfold xinv
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [← h1 z, h, h1]

theorem s56_form (χ : Bicolouring cs) (e : Bool) (z z' : B →₀ ℝ) :
    E1.formP M (xinv cs χ e z) (xinv cs χ e z') = E1.formP M z z' := by
  unfold xinv
  rw [HXD11T.fP_def, HXD11T.fP_def, Glue.geometricForm_geometricRepresentation]

/-- `(α_a, α_c) ≤ 0` for two different simple roots. -/
theorem s56_simple_nonpos {a c : B} (hac : a ≠ c) : E1.formP M (simpleRoot a) (simpleRoot c) ≤ 0 := by
  have h := F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) a c
  have hf : E1.formP M (simpleRoot a) (simpleRoot c) = 2 * (-Real.cos (Real.pi / (M a c : ℝ))) := by
    rw [HXD11T.fP_def]; exact congrArg (2 * ·) h
  rw [hf]
  have hm1 : M a c ≠ 1 := M.off_diagonal a c hac
  have hcos : 0 ≤ Real.cos (Real.pi / (M a c : ℝ)) := by
    rcases Nat.eq_zero_or_pos (M a c) with h0 | hpos
    · rw [h0]; simp
    · have h2 : (2 : ℝ) ≤ (M a c : ℝ) := by
        have : 2 ≤ M a c := by omega
        exact_mod_cast this
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : 0 ≤ Real.pi / (M a c : ℝ) := by positivity
        linarith [Real.pi_pos]
      · rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.pi_pos]
  linarith

/-- A forest has no triangle. -/
theorem s56_no_triangle {V : Type} {G : SimpleGraph V} (hG : G.IsAcyclic) {u v w : V} (huv : G.Adj u v)
    (hvw : G.Adj v w) (hwu : G.Adj w u) : False := by
  have h1 : u ≠ v := huv.ne
  have h2 : v ≠ w := hvw.ne
  have h3 : w ≠ u := hwu.ne
  apply hG (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw (SimpleGraph.Walk.cons hwu SimpleGraph.Walk.nil)))
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp [h3]
    · simp [h2, h1.symm]
  · simp [Sym2.eq_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- `c_K` as a finite sum over the image of a set of nodes. -/
theorem s56_finsum (K : Finset B) (S : Set B) (hS : S = ↑K) (u : B →₀ ℝ) :
    u - ∑ᶠ a ∈ simpleRoot '' S, (2 * F16.CoxeterMatrix.geometricForm M a u) • a = cK M K u := by
  have hinj : Set.InjOn (simpleRoot : B → B →₀ ℝ) S := fun a _ c _ h => HXD11T.simpleRoot_inj h
  rw [finsum_mem_image hinj, hS, finsum_mem_coe_finset]
  rfl

end S56Proof

/-- Steps 3 to 6 in one piece: from the frame and the zero lemma, the sign. -/
def SignS56 : Prop := ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq : W)
    (D : Set (B →₀ ℝ)) (g : W) (T : Finset (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (y v bY : B →₀ ℝ) (b : B),
    Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b →
    Frame cs χ e Δ wq → Zero cs χ e Δ v →
  (bY ∈ D0 χ e Δ ↔ χ.colour b ≠ e)

set_option maxHeartbeats 1000000 in
open Classical in
theorem signS56_proof : SignS56 := by
  intro B W hF M hG hFin cs χ e q u Δ ev wq D g T C S g' y v bY b hc hfr hZ
  obtain ⟨hirr, hn, hq, -, hSimp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hbY, hstar, hbYΨ, hcard, hl, hb, heven, halt⟩ := hc
  obtain ⟨hfa, hfb, hfc, -, -, hff⟩ := hfr
  -- the bundled factor of the library
  let χ' : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ', irr := hirr }
  have hsys := DSYS.unitProof_DSYS
  have hkit := DKIT.unitProof_DKIT hsys.1
  have hga := (DGRM.unitProof_DGRM hsys hkit.1).1
  have hsgn := DSGN.unitProof_DSGN hga
  have hT := hkit.1 Q
  have hbf : ∀ j : B, HXRF.bf Q (F16.simpleRoot b) (F16.simpleRoot j) = -Real.cos (Real.pi / M b j) :=
    fun j => F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) b j
  have hset : {j : B | j ≠ b ∧ HXRF.bf Q (F16.simpleRoot b) (F16.simpleRoot j) ≠ 0} =
      (F26.coxeterGraph M).neighborSet b := by
    ext j
    simp only [Set.mem_setOf_eq, SimpleGraph.mem_neighborSet, F26.coxeterGraph, SimpleGraph.fromRel_adj, hbf,
      neg_ne_zero, ne_eq, D10.cos_pi_div_eq_zero_iff, M.symmetric j b, or_self]
    exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩
  have hBr : DIMC.Br Q b := by
    have hle := hT.2.1 b
    have hge : 3 ≤ ((F26.coxeterGraph M).neighborSet b).ncard := hb
    unfold DIMC.Br
    rw [hset] at hle ⊢
    omega
  have hD := DMCL.unitProof_DMCL hkit.1 hkit.2.1 Q b hBr
  have hopp : DIMC.OppTriv Q ↔ χ.order / 2 % 2 = 1 := hD.2
  obtain ⟨F, hF⟩ : ∃ F : F16.Refl, ∀ k : B, HXRF.InJ Q F k ↔ χ.colour k = e := by
    cases e
    · exact ⟨F16.Refl.S, fun k => Iff.rfl⟩
    · exact ⟨F16.Refl.SR, fun k => Iff.rfl⟩
  have hK0 : ∀ k : B, DSGN.K0 Q F k ↔ χ.colour k = K0c χ e := by
    intro k
    unfold DSGN.K0 K0c
    rw [hopp, hF k]
    by_cases hm : χ.order / 2 % 2 = 1
    · rw [if_pos hm]
      cases h : χ.colour k <;> cases e <;> simp_all
    · rw [if_neg hm]
      cases h : χ.colour k <;> cases e <;> simp_all
  -- `A'`
  let A : Set B := ↑(Aset χ e Δ)
  have hAK : ∀ k ∈ Aset χ e Δ, χ.colour k = K0c χ e := by
    intro k hk
    obtain ⟨i, hi, hik⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨k', hk'c, hk'⟩ := hfa i hi
    have : k' = k := HXD11T.simpleRoot_inj (hk'.symm.trans hik)
    exact this ▸ hk'c
  have hA : ∀ k ∈ A, DSGN.K0 Q F k := fun k hk => (hK0 k).mpr (hAK k hk)
  have hD0Δ : ∀ i ∈ D0 χ e Δ, i ∈ Δ := by
    intro i hi
    unfold D0 at hi
    rw [if_neg (by omega)] at hi
    exact (Finset.mem_filter.mp hi).1
  have hD0iff : ∀ i, (i ∈ D0 χ e Δ ↔ ∃ k ∈ A, xinv cs χ e i = simpleRoot k) := by
    intro i
    constructor
    · intro hi
      obtain ⟨k, -, hk⟩ := hfa i hi
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hi, hk⟩, hk⟩
    · rintro ⟨k, hk, hik⟩
      obtain ⟨i', hi', hi'k⟩ := (Finset.mem_filter.mp hk).2
      have : i' = i := s56_xinv_inj χ e (hi'k.trans hik.symm)
      exact this ▸ hi'
  -- `τ = c_{K₀ \ A'} θ`
  have hS : {k : B | DSGN.K0 Q F k ∧ k ∉ A} = (↑(Kc χ e Δ) : Set B) := by
    ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Kc, Finset.mem_filter, Finset.mem_univ, true_and, hK0]
    rfl
  have htau : ∀ x : B →₀ ℝ, DSGN.tau Q F A x = cK M (Kc χ e Δ) (D10.theta cs x) := by
    intro x
    have h1 : DSGN.tau Q F A x = Finsupp.mapDomain (F16.opp cs Set.univ) x -
        ∑ᶠ a ∈ simpleRoot '' {k : B | DSGN.K0 Q F k ∧ k ∉ A},
          (2 * F16.CoxeterMatrix.geometricForm M a (Finsupp.mapDomain (F16.opp cs Set.univ) x)) • a := rfl
    rw [h1, s56_finsum (Kc χ e Δ) _ hS]
    rfl
  -- the three neighbours
  obtain ⟨l0, l1, l2, h01, h02, h12, hN⟩ := Finset.card_eq_three.mp hcard
  have hNmem : ∀ l ∈ Nb M Δ v bY, l ∈ DPsi M Δ v ∧ l ≠ bY ∧ E1.formP M bY l ≠ 0 := by
    intro l hl
    unfold Nb at hl
    exact ⟨(Finset.mem_filter.mp hl).1, ((Finset.mem_filter.mp hl).2).1, ((Finset.mem_filter.mp hl).2).2⟩
  have hl0 : l0 ∈ Nb M Δ v bY := by rw [hN]; simp
  have hl1 : l1 ∈ Nb M Δ v bY := by rw [hN]; simp
  have hl2 : l2 ∈ Nb M Δ v bY := by rw [hN]; simp
  have hΨΔ : ∀ i ∈ DPsi M Δ v, i ∈ Δ := fun i hi => (Finset.mem_filter.mp hi).1
  let z : Fin 3 → (B →₀ ℝ) := ![xinv cs χ e l0, xinv cs χ e l1, xinv cs χ e l2]
  let ls : Fin 3 → (B →₀ ℝ) := ![l0, l1, l2]
  have hz_ls : ∀ t, z t = xinv cs χ e (ls t) := by intro t; fin_cases t <;> rfl
  have hls : ∀ t, ls t ∈ Nb M Δ v bY := by intro t; fin_cases t <;> assumption
  have hls_inj : ∀ s t, s ≠ t → ls s ≠ ls t := by
    intro s t hst
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
  -- the form of the library is half of `formP`
  have hbfP : ∀ a c : B →₀ ℝ, HXRF.bf Q a c = E1.formP M a c / 2 := by
    intro a c
    show F16.CoxeterMatrix.geometricForm M a c = 2 * F16.CoxeterMatrix.geometricForm M a c / 2
    ring
  -- positivity
  have hpos : ∀ i ∈ Δ, HXRF.IsPosRoot Q (xinv cs χ e i) := by
    intro i hi
    have h := (Glue.mem_positiveRoots_iff cs _).mp (hfb i hi)
    exact ⟨h.1, h.2⟩
  -- the diagram embedding with the values of the form
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ι, hinj, hform⟩ : ∃ ι : (B →₀ ℝ) → B, Set.InjOn ι (↑Δ : Set (B →₀ ℝ)) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i l = E1.formP M (simpleRoot (ι i)) (simpleRoot (ι l)) := by
    set x : W := F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2) with hx
    set g0 : (B →₀ ℝ) →ₗ[ℝ] ℝ := HXD7C1.hL ∘ₗ (CoxeterSystem.geometricRepresentation cs x⁻¹) with hg0def
    have hroot : ∀ γ ∈ R0.PhiQ cs q, CoxeterSystem.geometricRepresentation cs x⁻¹ γ ∈ roots cs :=
      fun γ hγ => F26.Glue.geometricRepresentation_mem_roots cs x⁻¹ hγ.1
    have hPos : R2.PosSys χ e q = HXD7C1.Pg (R0.PhiQ cs q) g0 := by
      ext γ
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        show 0 < HXD7C1.hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ)
        exact (HXD7C1.pos_iff (hroot γ h1)).mp h2
      · intro h
        have h1 : γ ∈ R0.PhiQ cs q := h.1
        have h2 : 0 < HXD7C1.hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) := h.2
        exact ⟨h1, (HXD7C1.pos_iff (hroot γ h1)).mpr h2⟩
    have hg0 : ∀ γ ∈ R0.PhiQ cs q, g0 γ ≠ 0 := by
      intro γ hγ
      show HXD7C1.hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) ≠ 0
      rcases HXD7C1.root_cases (hroot γ hγ) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h.ne'
      · exact h.ne
    have hCS : HXD11T.CS (HXD7C1.Pg (R0.PhiQ cs q) g0) Δ := by
      rw [← hPos]; exact hSimp
    exact HXD11T.transport_core (cs := cs) q g0 hg0 Δ hCS
  have hnonpos : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i l ≤ 0 := by
    intro i hi l hl hil
    rw [hform i hi l hl]
    exact s56_simple_nonpos (fun h => hil (hinj hi hl h))
  -- the four facts on `y` and the `z t`
  have hy : HXRF.IsPosRoot Q (xinv cs χ e bY) := hpos bY hbY
  have hz : ∀ t, HXRF.IsPosRoot Q (z t) := by
    intro t; rw [hz_ls]; exact hpos _ (hΨΔ _ (hNmem _ (hls t)).1)
  have hneg : ∀ t, HXRF.bf Q (xinv cs χ e bY) (z t) < 0 := by
    intro t
    rw [hz_ls, hbfP, s56_form]
    obtain ⟨hlΨ, hlne, hlf⟩ := hNmem _ (hls t)
    have := hnonpos bY hbY (ls t) (hΨΔ _ hlΨ) (Ne.symm hlne)
    have : E1.formP M bY (ls t) < 0 := lt_of_le_of_ne this hlf
    linarith
  have htree := (D1.unitProof_D1 B W M cs hirr).1.1
  have horth : ∀ s t, s ≠ t → HXRF.bf Q (z s) (z t) = 0 := by
    intro s t hst
    rw [hz_ls, hz_ls, hbfP, s56_form]
    obtain ⟨hsΨ, hsne, hsf⟩ := hNmem _ (hls s)
    obtain ⟨htΨ, htne, htf⟩ := hNmem _ (hls t)
    have hsΔ := hΨΔ _ hsΨ
    have htΔ := hΨΔ _ htΨ
    by_contra hne
    have hne' : E1.formP M (ls s) (ls t) ≠ 0 := fun h => hne (by rw [h]; ring)
    obtain ⟨ι', hinj', hadj'⟩ := hff
    have a1 := (hadj' bY hbY (ls s) hsΔ (Ne.symm hsne)).mp hsf
    have a2 := (hadj' (ls s) hsΔ (ls t) htΔ (hls_inj s t hst)).mp hne'
    have a3 := (hadj' bY hbY (ls t) htΔ (Ne.symm htne)).mp htf
    exact s56_no_triangle htree.isAcyclic a1 a2 a3.symm
  have hfix : ∀ i ∈ Δ, starF cs wq i = i → DSGN.tau Q F A (xinv cs χ e i) = xinv cs χ e i := by
    intro i _ hi
    rw [htau, ← hfc i, hi]
  have fy : DSGN.tau Q F A (xinv cs χ e bY) = xinv cs χ e bY := hfix bY hbY hstar
  have fz : ∀ t, DSGN.tau Q F A (z t) = z t := by
    intro t
    obtain ⟨hlΨ, hlne, hlf⟩ := hNmem _ (hls t)
    rw [hz_ls]
    exact hfix _ (hΨΔ _ hlΨ) (hl _ hlΨ hlne hlf)
  have cy : ∀ k ∈ A, xinv cs χ e bY ≠ simpleRoot k → xinv cs χ e bY k = 0 :=
    fun k hk hne => hZ k hk bY hbYΨ hne
  have cz : ∀ t, ∀ k ∈ A, z t ≠ simpleRoot k → (z t) k = 0 := by
    intro t k hk hne
    rw [hz_ls] at hne ⊢
    exact hZ k hk _ (hNmem _ (hls t)).1 hne
  have xor : ∀ t, (∃ k ∈ A, xinv cs χ e bY = simpleRoot k) ↔ ¬ ∃ k ∈ A, z t = simpleRoot k := by
    intro t
    obtain ⟨hlΨ, hlne, hlf⟩ := hNmem _ (hls t)
    rw [hz_ls, ← hD0iff, ← hD0iff]
    exact halt _ hlΨ hlne hlf
  have key := hsgn Q F b hBr A hA (xinv cs χ e bY) z hy hz hneg horth fy fz cy cz xor
  exact (hD0iff bY).trans (key.trans (not_congr (hF b)))

theorem signS5_proof : SignS5 := by
  intro B W hF M hG hFin cs χ e q u Δ ev wq D g T C S g' y v bY b hc hfr hZ _ _ _
  exact signS56_proof B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc hfr hZ

theorem signS6_proof : SignS6 := by
  intro B W hF M hG hFin cs χ e q u Δ ev wq D g T C S g' y v bY b hc hfr hZ _ _ _
  exact signS56_proof B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc hfr hZ

theorem assembly_route (h1 : SignS1) (h2 : SignS2) (h56 : SignS56) : D11.SignD11 := by
  intro B W hF M hG hFin cs hirr hn χ e q hq u hu Δ ev hSimp hev hdual wq hwq star Δ₀ D hD g hg T hT hgT C hC hCD S g' hfree hnew hg' hreal hface y hy v hv ΔΨ bY hbY hstar hbYΨ hcard hl b hb hev2 hdich
  have hc : Ctx B W M cs χ e q u Δ ev wq D g T C S g' y v bY b :=
    ⟨hirr, hn, hq, hu, hSimp, hev, hdual, hwq, hD, hg, hT, hgT, hC, hCD, hfree, hnew, hg', hreal, hface, hy, hv, hbY,
      hstar, hbYΨ, hcard, hl, hb, hev2, hdich⟩
  have f1 := h1 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc
  have f2 := h2 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1
  exact h56 B W M cs χ e q u Δ ev wq D g T C S g' y v bY b hc f1 f2

end D11S

theorem D11.unitProof_D11 : D11.UNIT_D11 := by
  exact D11.assembled (D11S.assembly_route D11S.signS1_proof D11S.signS2_proof D11S.signS56_proof)
