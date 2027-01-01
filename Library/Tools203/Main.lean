/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT203

/-! ## The definitions -/
section Defs

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/-- along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

/-- Frobenius-König, Brualdi-Ryser. no `p × q` zero submatrix with
`p + q = k`, `p, q ≥ 1` (rows `S`, columns `T`, `|S| + |T| = k`, `A i j = 0` on `S × T` forces `S = ∅` or `T = ∅`). -/
def FullyIndec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ S T : Finset (Fin k), S.card + T.card = k → (∀ i ∈ S, ∀ j ∈ T, A i j = 0) → S = ∅ ∨ T = ∅

/-- rows `f`, columns `g` (injective `Fin k → Fin n`) whose square block
`G.submatrix f g` is fully indecomposable and sits on the diagonal of a block upper triangular form of `G`, with a
witness `(U, V)` (the rows and columns of the earlier classes): `|U| = |V|`, `U` disjoint from the rows, `V` from the
columns, `G i j = 0` for `i ∉ U`, `j ∈ V`, and for `i ∉ U ∪ rows`, `j ∈ V ∪ columns`. -/
def IsClass {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (f g : Fin k → Fin n) : Prop :=
  Function.Injective f ∧ Function.Injective g ∧ FullyIndec (G.submatrix f g) ∧
    ∃ U V : Finset (Fin n), U.card = V.card ∧ (∀ a, f a ∉ U) ∧ (∀ b, g b ∉ V) ∧
      (∀ i j, i ∉ U → j ∈ V → G i j = 0) ∧
      (∀ i j, i ∉ U → (∀ a, f a ≠ i) → (j ∈ V ∨ ∃ b, g b = j) → G i j = 0)

end Defs

section CarbonHelpers

private lemma card_compl_add_card {m : ℕ} (S : Finset (Fin m)) :
    Sᶜ.card + S.card = m := by
  rw [Finset.compl_eq_univ_sdiff]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simpa using h

private noncomputable def enumFinset {m k : ℕ} (S : Finset (Fin m)) (hk : S.card = k) :
    Fin k → Fin m :=
  fun a => (S.orderIsoOfFin hk a).val

private lemma enumFinset_mem {m k : ℕ} (S : Finset (Fin m)) (hk : S.card = k) (a : Fin k) :
    enumFinset S hk a ∈ S :=
  (S.orderIsoOfFin hk a).2

private lemma enumFinset_injective {m k : ℕ} (S : Finset (Fin m)) (hk : S.card = k) :
    Function.Injective (enumFinset S hk) := by
  intro a b h
  exact (S.orderIsoOfFin hk).injective (Subtype.ext h)

private lemma enumFinset_surj {m k : ℕ} (S : Finset (Fin m)) (hk : S.card = k)
    {x : Fin m} (hx : x ∈ S) :
    ∃ a : Fin k, enumFinset S hk a = x :=
  ⟨(S.orderIsoOfFin hk).symm ⟨x, hx⟩,
    congrArg Subtype.val ((S.orderIsoOfFin hk).apply_symm_apply ⟨x, hx⟩)⟩

private lemma sum_elim_bijective_of_compl {m p q : ℕ} {S : Finset (Fin m)}
    {f1 : Fin p → Fin m} {f2 : Fin q → Fin m}
    (hf1_inj : Function.Injective f1) (hf2_inj : Function.Injective f2)
    (hf1_mem : ∀ a, f1 a ∈ S) (hf2_nmem : ∀ b, f2 b ∉ S)
    (hf1_surj : ∀ x ∈ S, ∃ a, f1 a = x) (hf2_surj : ∀ x, x ∉ S → ∃ b, f2 b = x) :
    Function.Bijective (Sum.elim f1 f2) := by
  refine ⟨?_, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hf1_inj h)
    · exfalso
      change f1 a = f2 b at h
      have hmem : f2 b ∈ S := h ▸ hf1_mem a
      exact hf2_nmem b hmem
    · exfalso
      change f2 a = f1 b at h
      have hmem : f2 a ∈ S := h.symm ▸ hf1_mem b
      exact hf2_nmem a hmem
    · exact congrArg Sum.inr (hf2_inj h)
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, ha⟩ := hf1_surj x hx
      exact ⟨Sum.inl a, ha⟩
    · obtain ⟨b, hb⟩ := hf2_surj x hx
      exact ⟨Sum.inr b, hb⟩

private lemma bijective_enum_compl_pair {m p q : ℕ} (S : Finset (Fin m))
    (hp : S.card = p) (hq : Sᶜ.card = q) :
    Function.Bijective (Sum.elim (enumFinset S hp) (enumFinset Sᶜ hq)) := by
  refine sum_elim_bijective_of_compl
    (enumFinset_injective S hp) (enumFinset_injective Sᶜ hq)
    (enumFinset_mem S hp) (fun b => Finset.mem_compl.mp (enumFinset_mem Sᶜ hq b))
    (fun _ hx => enumFinset_surj S hp hx)
    (fun _ hx => enumFinset_surj Sᶜ hq (Finset.mem_compl.mpr hx))

private lemma bijective_inj_with_compl {m k r : ℕ} (f : Fin k → Fin m)
    (hf : Function.Injective f) (hr : (Finset.univ.image f)ᶜ.card = r) :
    Function.Bijective (Sum.elim f (enumFinset (Finset.univ.image f)ᶜ hr)) := by
  let S : Finset (Fin m) := Finset.univ.image f
  refine sum_elim_bijective_of_compl hf (enumFinset_injective Sᶜ hr)
    (fun a => Finset.mem_image_of_mem f (Finset.mem_univ a))
    (fun b => Finset.mem_compl.mp (enumFinset_mem Sᶜ hr b))
    (fun x hx => ?_)
    (fun x hx => enumFinset_surj Sᶜ hr (Finset.mem_compl.mpr hx))
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  exact ⟨a, ha⟩

private lemma isClass_id {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hFI : FullyIndec G) :
    IsClass G (id : Fin n → Fin n) (id : Fin n → Fin n) := by
  refine ⟨Function.injective_id, Function.injective_id, hFI, ∅, ∅, rfl, ?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro b
    simp
  · intro _ _ _ hj
    simp at hj
  · intro i _ _ hno _
    exact absurd rfl (hno i)

private lemma isClass_lift_left {n p k : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {S T : Finset (Fin n)} (hST_zero : ∀ i ∈ S, ∀ j ∈ T, G i j = 0)
    {fU gV : Fin p → Fin n}
    (hfU_inj : Function.Injective fU) (hgV_inj : Function.Injective gV)
    (hfU_surj : ∀ i, i ∉ S → ∃ x, fU x = i)
    (hgV_mem : ∀ y, gV y ∈ T)
    {f0 g0 : Fin k → Fin p} (hc0 : IsClass (G.submatrix fU gV) f0 g0) :
    IsClass G (fU ∘ f0) (gV ∘ g0) := by
  obtain ⟨hf0, hg0, hFI0, U0, V0, hcard0, hdisj_f0, hdisj_g0, hz1_0, hz2_0⟩ := hc0
  refine ⟨hfU_inj.comp hf0, hgV_inj.comp hg0, hFI0, U0.image fU, V0.image gV, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective U0 hfU_inj, Finset.card_image_of_injective V0 hgV_inj, hcard0]
  · intro a hmem
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
    have hx_eq_a : x = f0 a := hfU_inj hxeq
    rw [hx_eq_a] at hx
    exact hdisj_f0 a hx
  · intro b hmem
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
    have hy_eq_b : y = g0 b := hgV_inj hyeq
    rw [hy_eq_b] at hy
    exact hdisj_g0 b hy
  · intro i j hi_nU hj_V
    obtain ⟨y, hy_V0, rfl⟩ := Finset.mem_image.mp hj_V
    by_cases hiS : i ∈ S
    · exact hST_zero i hiS (gV y) (hgV_mem y)
    · obtain ⟨x, rfl⟩ := hfU_surj i hiS
      have hx_nU0 : x ∉ U0 := fun hx => hi_nU (Finset.mem_image_of_mem fU hx)
      exact hz1_0 x y hx_nU0 hy_V0
  · intro i j hi_nU hno_f hj_cond
    have hj_in_gV : ∃ y : Fin p, gV y = j ∧ (y ∈ V0 ∨ ∃ b, g0 b = y) := by
      rcases hj_cond with hj_V | ⟨b, hb⟩
      · obtain ⟨y, hy_V0, hy_eq⟩ := Finset.mem_image.mp hj_V
        exact ⟨y, hy_eq, Or.inl hy_V0⟩
      · exact ⟨g0 b, hb, Or.inr ⟨b, rfl⟩⟩
    obtain ⟨y, rfl, hy_cond⟩ := hj_in_gV
    by_cases hiS : i ∈ S
    · exact hST_zero i hiS (gV y) (hgV_mem y)
    · obtain ⟨x, rfl⟩ := hfU_surj i hiS
      have hx_nU0 : x ∉ U0 := fun hx => hi_nU (Finset.mem_image_of_mem fU hx)
      have hno_f0 : ∀ a, f0 a ≠ x := fun a h => hno_f a (congrArg fU h)
      exact hz2_0 x y hx_nU0 hno_f0 hy_cond

private lemma isClass_lift_right {n q k : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {S T : Finset (Fin n)} (hSc_eq_T : Sᶜ.card = T.card)
    (hST_zero : ∀ i ∈ S, ∀ j ∈ T, G i j = 0)
    {fR gR : Fin q → Fin n}
    (hfR_inj : Function.Injective fR) (hgR_inj : Function.Injective gR)
    (hfR_mem : ∀ x, fR x ∈ S) (hfR_surj : ∀ i ∈ S, ∃ x, fR x = i)
    (hgR_nmem : ∀ y, gR y ∉ T)
    {f1 g1 : Fin k → Fin q} (hc1 : IsClass (G.submatrix fR gR) f1 g1) :
    IsClass G (fR ∘ f1) (gR ∘ g1) := by
  obtain ⟨hf1, hg1, hFI1, U1, V1, hcard1, hdisj_f1, hdisj_g1, hz1_1, hz2_1⟩ := hc1
  let U : Finset (Fin n) := Sᶜ ∪ U1.image fR
  let V : Finset (Fin n) := T ∪ V1.image gR
  have hdisj_U : Disjoint Sᶜ (U1.image fR) := by
    rw [Finset.disjoint_left]
    intro i hi_Sc hi_im
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi_im
    exact (Finset.mem_compl.mp hi_Sc) (hfR_mem x)
  have hdisj_V : Disjoint T (V1.image gR) := by
    rw [Finset.disjoint_left]
    intro j hj_T hj_im
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj_im
    exact hgR_nmem y hj_T
  refine ⟨hfR_inj.comp hf1, hgR_inj.comp hg1, hFI1, U, V, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [U, V]
    rw [Finset.card_union_of_disjoint hdisj_U, Finset.card_union_of_disjoint hdisj_V,
      Finset.card_image_of_injective U1 hfR_inj, Finset.card_image_of_injective V1 hgR_inj,
      hSc_eq_T, hcard1]
  · intro a hmem
    rcases Finset.mem_union.mp hmem with hSc | him
    · exact (Finset.mem_compl.mp hSc) (hfR_mem (f1 a))
    · obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp him
      have hx_eq_a : x = f1 a := hfR_inj hxeq
      rw [hx_eq_a] at hx
      exact hdisj_f1 a hx
  · intro b hmem
    rcases Finset.mem_union.mp hmem with hT | him
    · exact hgR_nmem (g1 b) hT
    · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp him
      have hy_eq_b : y = g1 b := hgR_inj hyeq
      rw [hy_eq_b] at hy
      exact hdisj_g1 b hy
  · intro i j hi_nU hj_V
    have hi_S : i ∈ S := by
      by_contra hi_nS
      exact hi_nU (Finset.mem_union_left _ (Finset.mem_compl.mpr hi_nS))
    obtain ⟨x, rfl⟩ := hfR_surj i hi_S
    have hx_nU1 : x ∉ U1 := fun hx =>
      hi_nU (Finset.mem_union_right _ (Finset.mem_image_of_mem fR hx))
    rcases Finset.mem_union.mp hj_V with hj_T | hj_im
    · exact hST_zero (fR x) hi_S j hj_T
    · obtain ⟨y, hy_V1, rfl⟩ := Finset.mem_image.mp hj_im
      exact hz1_1 x y hx_nU1 hy_V1
  · intro i j hi_nU hno_f hj_cond
    have hi_S : i ∈ S := by
      by_contra hi_nS
      exact hi_nU (Finset.mem_union_left _ (Finset.mem_compl.mpr hi_nS))
    obtain ⟨x, rfl⟩ := hfR_surj i hi_S
    have hx_nU1 : x ∉ U1 := fun hx =>
      hi_nU (Finset.mem_union_right _ (Finset.mem_image_of_mem fR hx))
    have hno_f1 : ∀ a, f1 a ≠ x := fun a h => hno_f a (congrArg fR h)
    rcases hj_cond with hj_V | ⟨b, rfl⟩
    · rcases Finset.mem_union.mp hj_V with hj_T | hj_im
      · exact hST_zero (fR x) hi_S j hj_T
      · obtain ⟨y, hy_V1, rfl⟩ := Finset.mem_image.mp hj_im
        exact hz2_1 x y hx_nU1 hno_f1 (Or.inl hy_V1)
    · exact hz2_1 x (g1 b) hx_nU1 hno_f1 (Or.inr ⟨b, rfl⟩)

end CarbonHelpers

section Split

theorem det_wt_split {n p q : ℕ} (φ : ℤ → ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (fU gV : Fin p → Fin n) (fR gR : Fin q → Fin n)
    (hf : Function.Bijective (Sum.elim fU fR)) (hg : Function.Bijective (Sum.elim gV gR))
    (hz : ∀ a b, G (fR a) (gV b) = 0) :
    |(wt φ E G).det| =
      |(wt φ (fun a b => E (fU a) (gV b)) (G.submatrix fU gV)).det| *
        |(wt φ (fun a b => E (fR a) (gR b)) (G.submatrix fR gR)).det| := by
  let e1 : Fin p ⊕ Fin q ≃ Fin n := Equiv.ofBijective (Sum.elim fU fR) hf
  let e2 : Fin p ⊕ Fin q ≃ Fin n := Equiv.ofBijective (Sum.elim gV gR) hg
  let A : Matrix (Fin p) (Fin p) ℝ := wt φ (fun a b => E (fU a) (gV b)) (G.submatrix fU gV)
  let B : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun a b => (wt φ E G) (fU a) (gR b)
  let D : Matrix (Fin q) (Fin q) ℝ := wt φ (fun a b => E (fR a) (gR b)) (G.submatrix fR gR)
  have hsub : (wt φ E G).submatrix e1 e2 = Matrix.fromBlocks A B 0 D := by
    ext i j
    cases i with
    | inl a =>
      cases j with
      | inl b => rfl
      | inr b => rfl
    | inr a =>
      cases j with
      | inl b =>
        change φ (E (fR a) (gV b)) * G (fR a) (gV b) = 0
        rw [hz a b, mul_zero]
      | inr b => rfl
  rw [← Matrix.abs_det_submatrix_equiv_equiv e1 e2 (wt φ E G), hsub,
    Matrix.det_fromBlocks_zero₂₁, abs_mul]

/-- a nonzero `det(φ(E) ∘ G)` gives a nonzero determinant on every class. -/
theorem det_wt_class_ne_zero {n k : ℕ} (φ : ℤ → ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hM : (wt φ E G).det ≠ 0) (f g : Fin k → Fin n) (hc : IsClass G f g) :
    (wt φ (fun a b => E (f a) (g b)) (G.submatrix f g)).det ≠ 0 := by
  obtain ⟨hf_inj, hg_inj, _, U, V, hUV_card, hf_nU, hg_nV, hz1, hz2⟩ := hc
  let p : ℕ := U.card
  let q : ℕ := Uᶜ.card
  have hqV : Vᶜ.card = q := by
    have h1 := card_compl_add_card U
    have h2 := card_compl_add_card V
    dsimp only [q]
    omega
  let fU : Fin p → Fin n := enumFinset U rfl
  let fUc : Fin q → Fin n := enumFinset Uᶜ rfl
  let gV : Fin p → Fin n := enumFinset V hUV_card.symm
  let gVc : Fin q → Fin n := enumFinset Vᶜ hqV
  have hbij_f1 : Function.Bijective (Sum.elim fU fUc) :=
    bijective_enum_compl_pair U rfl rfl
  have hbij_g1 : Function.Bijective (Sum.elim gV gVc) :=
    bijective_enum_compl_pair V hUV_card.symm hqV
  have hz_step1 : ∀ a b, G (fUc a) (gV b) = 0 := fun a b =>
    hz1 (fUc a) (gV b) (Finset.mem_compl.mp (enumFinset_mem Uᶜ rfl a))
      (enumFinset_mem V hUV_card.symm b)
  have hsplit1 := det_wt_split φ E G fU gV fUc gVc hbij_f1 hbij_g1 hz_step1
  let E' : Fin q → Fin q → ℤ := fun a b => E (fUc a) (gVc b)
  let G' : Matrix (Fin q) (Fin q) ℝ := G.submatrix fUc gVc
  have hdet_Uc_ne : (wt φ E' G').det ≠ 0 := by
    intro h0
    have habs : |(wt φ E G).det| = 0 := by
      rw [hsplit1]
      change |(wt φ (fun a b => E (fU a) (gV b)) (G.submatrix fU gV)).det| * |(wt φ E' G').det| = 0
      rw [h0, abs_zero, mul_zero]
    exact hM (abs_eq_zero.mp habs)
  let f' : Fin k → Fin q := fun a =>
    (Uᶜ.orderIsoOfFin rfl).symm ⟨f a, Finset.mem_compl.mpr (hf_nU a)⟩
  let g' : Fin k → Fin q := fun b =>
    (Vᶜ.orderIsoOfFin hqV).symm ⟨g b, Finset.mem_compl.mpr (hg_nV b)⟩
  have hf'_comp : ∀ a, fUc (f' a) = f a := fun a =>
    congrArg Subtype.val ((Uᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨f a, Finset.mem_compl.mpr (hf_nU a)⟩)
  have hg'_comp : ∀ b, gVc (g' b) = g b := fun b =>
    congrArg Subtype.val ((Vᶜ.orderIsoOfFin hqV).apply_symm_apply ⟨g b, Finset.mem_compl.mpr (hg_nV b)⟩)
  have hf'_inj : Function.Injective f' := by
    intro a1 a2 h
    apply hf_inj
    rw [← hf'_comp a1, ← hf'_comp a2, h]
  have hg'_inj : Function.Injective g' := by
    intro b1 b2 h
    apply hg_inj
    rw [← hg'_comp b1, ← hg'_comp b2, h]
  let Sf : Finset (Fin q) := Finset.univ.image f'
  let Sg : Finset (Fin q) := Finset.univ.image g'
  let r : ℕ := Sfᶜ.card
  have hr_g : Sgᶜ.card = r := by
    have hSf : Sf.card = k := by
      dsimp only [Sf]
      rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_fin]
    have hSg : Sg.card = k := by
      dsimp only [Sg]
      rw [Finset.card_image_of_injective _ hg'_inj, Finset.card_fin]
    have h1 := card_compl_add_card Sf
    have h2 := card_compl_add_card Sg
    dsimp only [r]
    omega
  let fRest : Fin r → Fin q := enumFinset Sfᶜ rfl
  let gRest : Fin r → Fin q := enumFinset Sgᶜ hr_g
  have hbij_f2 : Function.Bijective (Sum.elim f' fRest) :=
    bijective_inj_with_compl f' hf'_inj rfl
  have hbij_g2 : Function.Bijective (Sum.elim g' gRest) :=
    bijective_inj_with_compl g' hg'_inj hr_g
  have hz_step2 : ∀ x y, G' (fRest x) (g' y) = 0 := by
    intro x y
    change G (fUc (fRest x)) (gVc (g' y)) = 0
    rw [hg'_comp y]
    refine hz2 (fUc (fRest x)) (g y)
      (Finset.mem_compl.mp (enumFinset_mem Uᶜ rfl (fRest x))) ?_ (Or.inr ⟨y, rfl⟩)
    intro a h_eq
    rw [← hf'_comp a] at h_eq
    have hf'_eq : f' a = fRest x := enumFinset_injective Uᶜ rfl h_eq
    have hmem_Sf : fRest x ∈ Sf := by
      rw [← hf'_eq]
      exact Finset.mem_image_of_mem f' (Finset.mem_univ a)
    exact (Finset.mem_compl.mp (enumFinset_mem Sfᶜ rfl x)) hmem_Sf
  have hsplit2 := det_wt_split φ E' G' f' g' fRest gRest hbij_f2 hbij_g2 hz_step2
  have hwt_eq :
      wt φ (fun a b => E' (f' a) (g' b)) (G'.submatrix f' g') =
      wt φ (fun a b => E (f a) (g b)) (G.submatrix f g) := by
    ext a b
    change φ (E (fUc (f' a)) (gVc (g' b))) * G (fUc (f' a)) (gVc (g' b)) =
      φ (E (f a) (g b)) * G (f a) (g b)
    rw [hf'_comp a, hg'_comp b]
  rw [hwt_eq] at hsplit2
  intro h0
  have habs : |(wt φ E' G').det| = 0 := by
    rw [hsplit2, h0, abs_zero, zero_mul]
  exact hdet_Uc_ne (abs_eq_zero.mp habs)

/-- if `det(φ(E) ∘ G)` is nonzero on every class, it is nonzero. -/
theorem det_wt_ne_zero_of_classes {n : ℕ} (φ : ℤ → ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hcl : ∀ (k : ℕ) (f g : Fin k → Fin n), IsClass G f g →
      (wt φ (fun a b => E (f a) (g b)) (G.submatrix f g)).det ≠ 0) :
    (wt φ E G).det ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hFI : FullyIndec G
    · exact hcl n id id (isClass_id hFI)
    · unfold FullyIndec at hFI
      push Not at hFI
      obtain ⟨S, T, hST_card, hST_zero, hS_ne, hT_ne⟩ := hFI
      have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
      have hT_pos : 0 < T.card := Finset.card_pos.mpr hT_ne
      let p : ℕ := T.card
      let q : ℕ := S.card
      have hp_lt : p < n := by
        dsimp only [p]
        omega
      have hq_lt : q < n := by
        dsimp only [q]
        omega
      have hSc_card : Sᶜ.card = p := by
        have h1 := card_compl_add_card S
        dsimp only [p]
        omega
      have hTc_card : Tᶜ.card = q := by
        have h1 := card_compl_add_card T
        dsimp only [q]
        omega
      let fU : Fin p → Fin n := enumFinset Sᶜ hSc_card
      let fR : Fin q → Fin n := enumFinset S rfl
      let gV : Fin p → Fin n := enumFinset T rfl
      let gR : Fin q → Fin n := enumFinset Tᶜ hTc_card
      have hbij_f : Function.Bijective (Sum.elim fU fR) := by
        refine sum_elim_bijective_of_compl
          (enumFinset_injective Sᶜ hSc_card) (enumFinset_injective S rfl)
          (enumFinset_mem Sᶜ hSc_card)
          (fun b hSc => (Finset.mem_compl.mp hSc) (enumFinset_mem S rfl b))
          (fun _ hx => enumFinset_surj Sᶜ hSc_card hx)
          (fun x hx => ?_)
        have hxS : x ∈ S := by
          by_contra hnot
          exact hx (Finset.mem_compl.mpr hnot)
        exact enumFinset_surj S rfl hxS
      have hbij_g : Function.Bijective (Sum.elim gV gR) :=
        bijective_enum_compl_pair T rfl hTc_card
      have hz_split : ∀ a b, G (fR a) (gV b) = 0 := fun a b =>
        hST_zero (fR a) (enumFinset_mem S rfl a) (gV b) (enumFinset_mem T rfl b)
      have hsplit := det_wt_split φ E G fU gV fR gR hbij_f hbij_g hz_split
      have hdet1 : (wt φ (fun a b => E (fU a) (gV b)) (G.submatrix fU gV)).det ≠ 0 := by
        refine ih p hp_lt (fun a b => E (fU a) (gV b)) (G.submatrix fU gV) (fun k f0 g0 hc0 => ?_)
        have hlift := isClass_lift_left hST_zero
          (enumFinset_injective Sᶜ hSc_card) (enumFinset_injective T rfl)
          (fun i hi => enumFinset_surj Sᶜ hSc_card (Finset.mem_compl.mpr hi))
          (enumFinset_mem T rfl) hc0
        exact hcl k (fU ∘ f0) (gV ∘ g0) hlift
      have hdet2 : (wt φ (fun a b => E (fR a) (gR b)) (G.submatrix fR gR)).det ≠ 0 := by
        refine ih q hq_lt (fun a b => E (fR a) (gR b)) (G.submatrix fR gR) (fun k f1 g1 hc1 => ?_)
        have hlift := isClass_lift_right hSc_card hST_zero
          (enumFinset_injective S rfl) (enumFinset_injective Tᶜ hTc_card)
          (enumFinset_mem S rfl) (fun _ hi => enumFinset_surj S rfl hi)
          (fun y => Finset.mem_compl.mp (enumFinset_mem Tᶜ hTc_card y)) hc1
        exact hcl k (fR ∘ f1) (gR ∘ g1) hlift
      have habs_ne : |(wt φ E G).det| ≠ 0 := by
        rw [hsplit]
        exact mul_ne_zero (abs_ne_zero.mpr hdet1) (abs_ne_zero.mpr hdet2)
      exact abs_ne_zero.mp habs_ne

/-- `det G ≠ 0` gives `det G_S ≠ 0` on every class. -/
theorem det_ne_zero_of_isClass {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0) (f g : Fin k → Fin n)
    (hc : IsClass G f g) : (G.submatrix f g).det ≠ 0 := by
  have hwt_one : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ),
      wt (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℤ)) A = A := by
    intro m A
    ext i j
    simp [wt]
  have hM : (wt (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℤ)) G).det ≠ 0 := by
    rw [hwt_one G]
    exact hG
  have hcls := det_wt_class_ne_zero (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℤ)) G hM f g hc
  rw [hwt_one (G.submatrix f g)] at hcls
  exact hcls

end Split

section Classes

theorem nondegCos_of_classes (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hcl : ∀ (k : ℕ) (f g : Fin k → Fin n), IsClass G f g →
      NondegCos h (fun a b => E (f a) (g b)) (G.submatrix f g)) :
    NondegCos h E G := by
  intro t ht
  exact det_wt_ne_zero_of_classes (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G
    (fun k f g hc => hcl k f g hc t ht)

theorem nondegCos_class_of_nondegCos (h : ℕ) {n k : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hND : NondegCos h E G) (f g : Fin k → Fin n) (hc : IsClass G f g) :
    NondegCos h (fun a b => E (f a) (g b)) (G.submatrix f g) := by
  intro t ht
  exact det_wt_class_ne_zero (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G
    (hND t ht) f g hc

theorem nondegCos_iff_classes (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) :
    NondegCos h E G ↔ ∀ (k : ℕ) (f g : Fin k → Fin n), IsClass G f g →
      NondegCos h (fun a b => E (f a) (g b)) (G.submatrix f g) := by
  exact ⟨fun hND k f g hc => nondegCos_class_of_nondegCos h E G hND f g hc,
    nondegCos_of_classes h E G⟩

end Classes

end HXT203
