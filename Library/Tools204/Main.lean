/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Fintype.Sum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT204

open Matrix

/-! ## The definitions (copied word for word) -/
section Defs

/-- entry `(i, j)` is
`exp(i s (E i j - 1)) * G i j`. -/
noncomputable def phased {n : ℕ} (s : ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Complex.exp (((s * ((E i j : ℝ) - 1) : ℝ) : ℂ) * Complex.I) * (G i j : ℂ)

/--  (`ψ_j` complex here; `ArcAngles` asks for real ones.) -/
def EigenAngles {n : ℕ} (T0 : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : Prop :=
  ((T0.map star)⁻¹ * T0).charpoly =
    ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * ψ j * Complex.I)))

def ArcAngles (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
    (phased s E G).det ≠ 0 ∧ ∃ ψ : Fin n → ℝ, EigenAngles (phased s E G) (fun j => (ψ j : ℂ)) ∧
      ∀ j, 0 ≤ ψ j ∧ ψ j ≤ s * (h : ℝ)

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

section BlockArc

/-- The phased matrix of a block is the block of the phased matrix. -/
theorem phased_submatrix {m k : ℕ} (s : ℝ) (E : Fin m → Fin m → ℤ) (G : Matrix (Fin m) (Fin m) ℝ)
    (f g : Fin k → Fin m) :
    phased s (fun a b => E (f a) (g b)) (G.submatrix f g) = (phased s E G).submatrix f g := by
  rfl

lemma det_map_star_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) : (A.map star).det ≠ 0 := by
  have he : (A.map star).det = star A.det := ((starRingEnd ℂ).map_det A).symm
  rw [he]
  exact star_ne_zero.mpr hA

lemma block_pencil_charpoly {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) :
    (((Matrix.fromBlocks A B 0 D).map star)⁻¹ * Matrix.fromBlocks A B 0 D).charpoly =
      ((A.map star)⁻¹ * A).charpoly * ((D.map star)⁻¹ * D).charpoly := by
  have ha : IsUnit (A.map star) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_map_star_ne_zero A hA))
  have hd : IsUnit (D.map star) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_map_star_ne_zero D hD))
  rw [Matrix.fromBlocks_map]
  simp only [Matrix.map_zero, star_zero]
  rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true ha hd),
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _

lemma pencil_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (T : Matrix ι ι ℂ) (eR eC : κ ≃ ι) :
    (((T.submatrix eR eC).map star)⁻¹ * T.submatrix eR eC).charpoly =
      ((T.map star)⁻¹ * T).charpoly := by
  change (((T.map star).submatrix eR eC)⁻¹ * T.submatrix eR eC).charpoly = _
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]
  exact Matrix.charpoly_reindex eC.symm ((T.map star)⁻¹ * T)

theorem pencil_split {m p q : ℕ} (T0 : Matrix (Fin m) (Fin m) ℂ) (hT : T0.det ≠ 0)
    (fU gV : Fin p → Fin m) (fR gR : Fin q → Fin m)
    (hf : Function.Bijective (Sum.elim fU fR)) (hg : Function.Bijective (Sum.elim gV gR))
    (hz : ∀ a b, T0 (fR a) (gV b) = 0) :
    (T0.submatrix fU gV).det ≠ 0 ∧ (T0.submatrix fR gR).det ≠ 0 ∧
      ((T0.map star)⁻¹ * T0).charpoly =
        (((T0.submatrix fU gV).map star)⁻¹ * T0.submatrix fU gV).charpoly *
          (((T0.submatrix fR gR).map star)⁻¹ * T0.submatrix fR gR).charpoly := by
  classical
  let eR : Fin p ⊕ Fin q ≃ Fin m := Equiv.ofBijective (Sum.elim fU fR) hf
  let eC : Fin p ⊕ Fin q ≃ Fin m := Equiv.ofBijective (Sum.elim gV gR) hg
  let A := T0.submatrix fU gV
  let B := T0.submatrix fU gR
  let D := T0.submatrix fR gR
  have he : T0.submatrix eR eC = Matrix.fromBlocks A B 0 D := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inl j => exact hz i j
      | inr j => rfl
  have hu : IsUnit (T0.submatrix eR eC) := (Matrix.isUnit_submatrix_equiv eR eC).mpr
    ((Matrix.isUnit_iff_isUnit_det T0).mpr (isUnit_iff_ne_zero.mpr hT))
  rw [he, Matrix.isUnit_fromBlocks_zero₂₁] at hu
  have hA : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hu.1).ne_zero
  have hD : D.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det D).mp hu.2).ne_zero
  refine ⟨hA, hD, ?_⟩
  rw [← pencil_reindex T0 eR eC, he]
  exact block_pencil_charpoly A B D hA hD

lemma angles_of_charpoly_dvd {m k : ℕ} (T : Matrix (Fin k) (Fin k) ℂ)
    (ψ : Fin m → ℝ) (c : ℝ)
    (hdiv : ((T.map star)⁻¹ * T).charpoly ∣
      ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * (ψ j : ℂ) * Complex.I))))
    (hc : ∀ j, 0 ≤ ψ j ∧ ψ j ≤ c) :
    ∃ ψ' : Fin k → ℝ, EigenAngles T (fun j => (ψ' j : ℂ)) ∧ ∀ j, 0 ≤ ψ' j ∧ ψ' j ≤ c := by
  classical
  let P := ((T.map star)⁻¹ * T).charpoly
  let z := fun j => Complex.exp (2 * (ψ j : ℂ) * Complex.I)
  let Q := ∏ j, (Polynomial.X - Polynomial.C (z j))
  have hQ : Q.Monic := Polynomial.monic_prod_X_sub_C z Finset.univ
  have hsQ : Q.Splits := Polynomial.Splits.prod (fun j _ => Polynomial.Splits.X_sub_C (z j))
  have hsP : P.Splits := hsQ.of_dvd hQ.ne_zero hdiv
  have hcard : Fintype.card P.roots = k := by
    rw [Multiset.card_coe, ← hsP.natDegree_eq_card_roots]
    simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim ((T.map star)⁻¹ * T)
  let e : Fin k ≃ P.roots := (Fintype.equivFinOfCardEq hcard).symm
  have hrootsQ : Q.roots = Finset.univ.val.map z := by
    simpa only [Q, Multiset.map_map, Function.comp_def, Finset.prod] using
      Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map z)
  have hroot : ∀ i : Fin k, ∃ j : Fin m, z j = (e i : ℂ) := by
    intro i
    have hi : (e i : ℂ) ∈ Q.roots := Multiset.mem_of_le (Polynomial.roots.le_of_dvd hQ.ne_zero hdiv)
      (Multiset.coe_mem (x := e i))
    rw [hrootsQ] at hi
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
    exact ⟨j, hj⟩
  choose j hj using hroot
  refine ⟨ψ ∘ j, ?_, fun i => hc (j i)⟩
  change P = ∏ i, (Polynomial.X - Polynomial.C (z (j i)))
  have hprod : P = ∏ r : P.roots, (Polynomial.X - Polynomial.C (r : ℂ)) := by
    calc
      P = (P.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
        hsP.eq_prod_roots_of_monic (Matrix.charpoly_monic ((T.map star)⁻¹ * T))
      _ = ∏ r : P.roots, (Polynomial.X - Polynomial.C (r : ℂ)) :=
        congrArg Multiset.prod
          (Multiset.map_univ P.roots (fun z => Polynomial.X - Polynomial.C z)).symm
  rw [hprod, ← e.prod_comp (fun r : P.roots => Polynomial.X - Polynomial.C (r : ℂ))]
  simp only [hj]

theorem eigenAngles_split {m p q : ℕ} (T0 : Matrix (Fin m) (Fin m) ℂ) (hT : T0.det ≠ 0)
    (fU gV : Fin p → Fin m) (fR gR : Fin q → Fin m)
    (hf : Function.Bijective (Sum.elim fU fR)) (hg : Function.Bijective (Sum.elim gV gR))
    (hz : ∀ a b, T0 (fR a) (gV b) = 0) (c : ℝ) (ψ : Fin m → ℝ)
    (hψ : EigenAngles T0 (fun j => (ψ j : ℂ))) (hc : ∀ j, 0 ≤ ψ j ∧ ψ j ≤ c) :
    (∃ ψ' : Fin p → ℝ, EigenAngles (T0.submatrix fU gV) (fun j => (ψ' j : ℂ)) ∧ ∀ j, 0 ≤ ψ' j ∧ ψ' j ≤ c) ∧
      ∃ ψ'' : Fin q → ℝ, EigenAngles (T0.submatrix fR gR) (fun j => (ψ'' j : ℂ)) ∧ ∀ j, 0 ≤ ψ'' j ∧ ψ'' j ≤ c := by
  obtain ⟨_, _, hsplit⟩ := pencil_split T0 hT fU gV fR gR hf hg hz
  have hfactor :
      (((T0.submatrix fU gV).map star)⁻¹ * T0.submatrix fU gV).charpoly *
      (((T0.submatrix fR gR).map star)⁻¹ * T0.submatrix fR gR).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * (ψ j : ℂ) * Complex.I))) :=
    hsplit.symm.trans hψ
  constructor
  · apply angles_of_charpoly_dvd (T0.submatrix fU gV) ψ c _ hc
    exact ⟨_, hfactor.symm⟩
  · apply angles_of_charpoly_dvd (T0.submatrix fR gR) ψ c _ hc
    exact ⟨(((T0.submatrix fU gV).map star)⁻¹ * T0.submatrix fU gV).charpoly,
      hfactor.symm.trans (mul_comm _ _)⟩

lemma injection_complement {m p : ℕ} (f : Fin p → Fin m) (hf : Function.Injective f) :
    ∃ r : Fin (m - p) → Fin m, Function.Bijective (Sum.elim f r) := by
  classical
  have hcard : Fintype.card (Set.range f) = p := by
    simpa using (Fintype.card_congr (Equiv.ofInjective f hf)).symm
  have hcomp : Fintype.card ((Set.range f)ᶜ : Set (Fin m)) = m - p := by
    rw [Fintype.card_compl_set, hcard, Fintype.card_fin]
  let e : Fin (m - p) ≃ ((Set.range f)ᶜ : Set (Fin m)) := (Fintype.equivFinOfCardEq hcomp).symm
  let r := fun j => (e j).val
  refine ⟨r, ?_, ?_⟩
  · intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (hf hxy)
      | inr j => exact False.elim ((e j).property ⟨i, hxy⟩)
    | inr i =>
      cases y with
      | inl j => exact False.elim ((e i).property ⟨j, hxy.symm⟩)
      | inr j => exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  · intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨i, hi⟩ := hx
      exact ⟨Sum.inl i, hi⟩
    · refine ⟨Sum.inr (e.symm ⟨x, hx⟩), ?_⟩
      simp [r]

lemma sum_left_injective {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : Function.Bijective (Sum.elim f g)) : Function.Injective f := by
  intro i j hij
  exact Sum.inl.inj (h.1 (show Sum.elim f g (Sum.inl i) = Sum.elim f g (Sum.inl j) from hij))

lemma sum_right_injective {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : Function.Bijective (Sum.elim f g)) : Function.Injective g := by
  intro i j hij
  exact Sum.inr.inj (h.1 (show Sum.elim f g (Sum.inr i) = Sum.elim f g (Sum.inr j) from hij))

lemma sum_images_ne {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : Function.Bijective (Sum.elim f g)) (i : α) (j : β) : f i ≠ g j := by
  intro hij
  have he := h.1 (show Sum.elim f g (Sum.inl i) = Sum.elim f g (Sum.inr j) from hij)
  cases he

lemma phased_zero {m : ℕ} (s : ℝ) (E : Fin m → Fin m → ℤ) (G : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (h : G i j = 0) : phased s E G i j = 0 := by
  simp [phased, h]

/-- a fully indecomposable diagonal block of a block upper triangular form. -/
theorem arcAngles_of_class (h : ℕ) {m k : ℕ} (E : Fin m → Fin m → ℤ) (G : Matrix (Fin m) (Fin m) ℝ)
    (hA : ArcAngles h E G) (f g : Fin k → Fin m) (hc : IsClass G f g) :
    ArcAngles h (fun a b => E (f a) (g b)) (G.submatrix f g) := by
  classical
  rcases hc with ⟨hf, hg, _, U, V, hUV, hfdis, hgdis, hz1, hz2⟩
  let u : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
  let v : Fin U.card ≃ V := (Fintype.equivFinOfCardEq (by simpa using hUV.symm)).symm
  let fU := fun i : Fin U.card => (u i).val
  let gV := fun i : Fin U.card => (v i).val
  have hfU : Function.Injective fU := Subtype.val_injective.comp u.injective
  have hgV : Function.Injective gV := Subtype.val_injective.comp v.injective
  obtain ⟨fR, hfr⟩ := injection_complement fU hfU
  obtain ⟨gR, hgr⟩ := injection_complement gV hgV
  have hrnot : ∀ i, fR i ∉ U := by
    intro i hi
    exact sum_images_ne hfr (u.symm ⟨fR i, hi⟩) i (by simp [fU])
  have hcnot : ∀ j, gR j ∉ V := by
    intro j hj
    exact sum_images_ne hgr (v.symm ⟨gR j, hj⟩) j (by simp [gV])
  have hfl : ∀ a, ∃ b, fR b = f a := by
    intro a
    obtain ⟨x, hx⟩ := hfr.2 (f a)
    cases x with
    | inl i =>
      apply False.elim
      apply hfdis a
      rw [← hx]
      exact (u i).property
    | inr i => exact ⟨i, hx⟩
  have hgl : ∀ a, ∃ b, gR b = g a := by
    intro a
    obtain ⟨x, hx⟩ := hgr.2 (g a)
    cases x with
    | inl i =>
      apply False.elim
      apply hgdis a
      rw [← hx]
      exact (v i).property
    | inr i => exact ⟨i, hx⟩
  choose f' hfl using hfl
  choose g' hgl using hgl
  have hf' : Function.Injective f' := by
    intro a b hab
    apply hf
    rw [← hfl a, ← hfl b, hab]
  have hg' : Function.Injective g' := by
    intro a b hab
    apply hg
    rw [← hgl a, ← hgl b, hab]
  obtain ⟨fB, hfb⟩ := injection_complement f' hf'
  obtain ⟨gB, hgb⟩ := injection_complement g' hg'
  intro s hs hsh
  obtain ⟨hT, ψ, hψ, hb⟩ := hA s hs hsh
  let T := phased s E G
  have hzero1 : ∀ a b, T (fR a) (gV b) = 0 := by
    intro a b
    exact phased_zero s E G _ _ (hz1 _ _ (hrnot a) (v b).property)
  obtain ⟨_, hTR, _⟩ := pencil_split T hT fU gV fR gR hfr hgr hzero1
  obtain ⟨_, ψR, hψR, hbR⟩ := eigenAngles_split T hT fU gV fR gR hfr hgr hzero1
    (s * (h : ℝ)) ψ hψ hb
  have hzero2 : ∀ a b, (T.submatrix fR gR) (fB a) (g' b) = 0 := by
    intro a b
    have hnotf : ∀ c, f c ≠ fR (fB a) := by
      intro c he
      have hh : f' c = fB a := sum_right_injective hfr (by rw [hfl]; exact he)
      exact sum_images_ne hfb c a hh
    change T (fR (fB a)) (gR (g' b)) = 0
    rw [hgl]
    exact phased_zero s E G _ _ (hz2 _ _ (hrnot (fB a)) hnotf (Or.inr ⟨b, rfl⟩))
  obtain ⟨hTC, _, _⟩ := pencil_split (T.submatrix fR gR) hTR f' g' fB gB hfb hgb hzero2
  obtain ⟨⟨ψC, hψC, hbC⟩, _⟩ := eigenAngles_split (T.submatrix fR gR) hTR f' g' fB gB hfb hgb hzero2
    (s * (h : ℝ)) ψR hψR hbR
  have he : (T.submatrix fR gR).submatrix f' g' =
      phased s (fun a b => E (f a) (g b)) (G.submatrix f g) := by
    rw [phased_submatrix]
    ext a b
    change T (fR (f' a)) (gR (g' b)) = T (f a) (g b)
    rw [hfl, hgl]
  rw [he] at hTC hψC
  exact ⟨hTC, ψC, hψC, hbC⟩

end BlockArc

end HXT204
