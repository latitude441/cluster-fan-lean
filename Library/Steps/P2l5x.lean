/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2l5s
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L5X

open F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- The flats of `W`, the index type of the matrices of Section 3. -/
abbrev Flat (cs : CoxeterSystem M W) : Type := ↥{X : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs X}

/-- There are finitely many flats. -/
noncomputable instance flatFintype (cs : CoxeterSystem M W) : Fintype (Flat cs) :=
  (HXP2L1FAux.finite_flats cs).fintype

open Classical in
/-- `E(Y, X) = 1` for `Y ⊆ X`, else `0`. -/
noncomputable def Emat (cs : CoxeterSystem M W) : Matrix (Flat cs) (Flat cs) ℝ :=
  fun Y X => if Y.1 ≤ X.1 then 1 else 0

open Classical in
/-- `M(Y, X) = μ(X, Y)` for `Y ⊆ X`, else `0`. -/
noncomputable def Mmat (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) :
    Matrix (Flat cs) (Flat cs) ℝ :=
  fun Y X => if Y.1 ≤ X.1 then (μ X.1 Y.1 : ℝ) else 0

/-- `D`: the diagonal matrix of the signs `(-1)^(dim Y)`. -/
noncomputable def Dmat (cs : CoxeterSystem M W) : Matrix (Flat cs) (Flat cs) ℝ :=
  Matrix.diagonal (fun Y => (-1 : ℝ) ^ Module.finrank ℝ Y.1)

open Classical in
/-- `Ξ(Z, X) = h'` if `Z ⊆ X` and `dim X = dim Z + 1`, `h'` the Coxeter number of the component `C` of `W_Z` in whose space
the line `X ∩ Z^⊥` lies (the `C` with `dim X_C = 1`); `0` otherwise. -/
noncomputable def Xi (cs : CoxeterSystem M W) : Matrix (Flat cs) (Flat cs) ℝ :=
  fun Z X => if Z.1 ≤ X.1 ∧ Module.finrank ℝ X.1 = Module.finrank ℝ Z.1 + 1 then
    ∑ᶠ (C : Set W) (_ : P2L1F.IsComp cs Z.1 C ∧ P2L1F.dimXC cs C X.1 = 1), (P2L1F.coxNumC cs C : ℝ) else 0

/-- `T(m)`, the matrix of the `T(Y, X; m)` at a real `m`. -/
noncomputable def Tmat (cs : CoxeterSystem M W) (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (m : ℝ) :
    Matrix (Flat cs) (Flat cs) ℝ :=
  fun Y X => P2L5S.TmR cs ν Y.1 X.1 m

end Defs

/-- **Lemma 5 of the earlier paper on refined enumeration, the exponential form and the conjugation identity.** For every finite irreducible Coxeter group,
`μ` the Möbius function of its lattice of flats and `ν C` that of the flats of each component `C` of each `W_Y`, and every real
`m`: `T(m) = exp(m E Ξ M)` and `(E D M) T(m) (E D M) = T(-m)`. -/
def LEM5X : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      (∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
    ∀ m : ℝ,
      Tmat cs ν m = NormedSpace.exp (m • (Emat cs * Xi cs * Mmat cs μ)) ∧
      (Emat cs * Dmat cs * Mmat cs μ) * Tmat cs ν m * (Emat cs * Dmat cs * Mmat cs μ) = Tmat cs ν (-m)

/-- the two clauses, every real `m`, no hypothesis. -/
def UNIT_P2L5X : Prop := LEM5X

end P2L5X

namespace HXP2L5XAux

open F1 P2L5X P2L1F Classical
open scoped BigOperators
open private CompIndex componentIndexFintype dimensions_after_cut comp_of_refl finrank_cut
  cflat_cut sum_subtype_filter from Library.StepsTwo.P2l1f

attribute [local instance] componentIndexFintype

/-- Multiplication by the exponential with opposite generator makes the derivative vanish. -/
private theorem exp_of_addition {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
    [CompleteSpace A]
    (F : ℝ → A) (L : A) (h₀ : F 0 = 1) (hd : HasDerivAt F L 0)
    (ha : ∀ a b, F (a + b) = F b * F a) (m : ℝ) :
    F m = NormedSpace.exp (m • L) := by
  have derivF (x : ℝ) : HasDerivAt F (F x * L) x := by
    have hz : HasDerivAt F L (x - x) := by simpa using hd
    have h := (hz.comp_sub_const x x).const_mul (F x)
    simpa only [← ha, sub_add_cancel] using h
  let G := fun x : ℝ => F x * NormedSpace.exp (x • (-L))
  have derivG (x : ℝ) : HasDerivAt G 0 x := by
    have h := (derivF x).mul (hasDerivAt_exp_smul_const' (-L) x)
    simpa only [G, Pi.mul_def, neg_mul, mul_neg, mul_assoc, add_neg_cancel] using h
  have hg := is_const_of_deriv_eq_zero (fun x => (derivG x).differentiableAt)
    (fun x => (derivG x).deriv) m 0
  have hg1 : F m * NormedSpace.exp (-(m • L)) = 1 := by
    simpa [G, h₀, smul_neg] using hg
  have hinv : NormedSpace.exp (-(m • L)) * NormedSpace.exp (m • L) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (m • L)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  calc
    F m = F m * (NormedSpace.exp (-(m • L)) * NormedSpace.exp (m • L)) := by rw [hinv, mul_one]
    _ = NormedSpace.exp (m • L) := by rw [← mul_assoc, hg1, one_mul]

section Flats

variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)
local notation "Mat" => Matrix (Flat cs) (Flat cs) ℝ

private noncomputable abbrev bMatrix (m : ℝ) : Mat :=
  fun Y X => P2L5S.BmR cs Y.1 X.1 m

private noncomputable abbrev incidence (f : S → S → ℝ) : Mat :=
  fun Y X => if Y.1 ≤ X.1 then f Y.1 X.1 else 0

local notation "BM" => bMatrix cs
local notation "Inc" => incidence cs
local notation "interval" => (fun (Y X : S) (f : S → ℝ) =>
  ∑ᶠ (Z : S) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X), f Z)

omit [Fintype B] in
private theorem mul_interval (f g : S → S → ℝ) :
    Inc f * Inc g = Inc (fun Y X => interval Y X (fun Z => f Y Z * g Z X)) := by
  classical
  let : Fintype {X : S // P2T1.IsFlat cs X} := flatFintype cs
  ext Y X
  simp only [Matrix.mul_apply, incidence]
  by_cases hYX : Y.1 ≤ X.1
  · simp only [ite_eq_left hYX]
    rw [sum_subtype_filter (P2T1.IsFlat cs) (fun Z => Y.1 ≤ Z ∧ Z ≤ X.1)]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1 <;> by_cases h₂ : Z.1 ≤ X.1 <;> simp [h₁, h₂]
  · simp only [ite_eq_right hYX]
    apply Finset.sum_eq_zero
    intro Z _
    by_cases h : Y.1 ≤ Z.1
    · simp [show ¬ Z.1 ≤ X.1 from fun h' => hYX (h.trans h')]
    · simp [h]

omit [Fintype B] in
private theorem mobius_inverse (μ : S → S → ℤ) (hμ : P2T1.IsMobius cs μ) :
    Emat cs * Mmat cs μ = 1 := by
  classical
  let : Fintype {X : S // P2T1.IsFlat cs X} := flatFintype cs
  change Inc (fun _ _ => 1) * Inc (fun Z X => (μ X Z : ℝ)) = 1
  rw [mul_interval]
  ext Y X
  simp only [incidence, Matrix.one_apply, one_mul]
  by_cases he : Y = X
  · subst X
    have hs (Z : S) : (P2T1.IsFlat cs Z ∧ Y.1 ≤ Z ∧ Z ≤ Y.1) ↔ Z = Y.1 :=
      ⟨fun h => le_antisymm h.2.2 h.2.1, fun h => by subst Z; exact ⟨Y.2, le_rfl, le_rfl⟩⟩
    simp [hs, hμ.1 _ Y.2]
  · simp only [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · rw [ite_eq_left hYX]
      have hn := hμ.2 X.1 Y.1 X.2 Y.2 hYX (fun h => he (Subtype.ext h))
      rw [sum_subtype_filter (P2T1.IsFlat cs) (fun Z => Y.1 ≤ Z ∧ Z ≤ X.1)] at hn ⊢
      have hc := congrArg (fun v : ℤ => (v : ℝ)) hn
      push_cast at hc
      simpa only [apply_ite (fun v : ℤ => (v : ℝ)), Int.cast_zero] using hc
    · exact ite_eq_right hYX

private theorem matrix_clauses [DecidableEq B] [DecidableEq W]
    (hirr : F26.IsIrreducible M) (μ : S → S → ℤ) (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → S → S → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → IsComp cs Y C → IsMobiusC cs C (ν C)) :
    (∀ m, Tmat cs ν m = Emat cs * BM m * Mmat cs μ) ∧
    (∀ a b, Tmat cs ν (a + b) = Tmat cs ν b * Tmat cs ν a) := by
  classical
  obtain ⟨col, hc⟩ := F16.Glue.exists_bipartition cs
  let χ : F16.Bicolouring cs := ⟨col, F16.Opt.comm_of_colour cs col hc⟩
  obtain ⟨ht, _, ha⟩ := P2L5S.unitProof_P2L5S B W M cs χ hirr μ hμ ν hν
  have hb (m : ℝ) : BM m = Inc (fun Y X => P2L5S.BmR cs Y X m) := by
    ext Y X
    by_cases h : Y.1 ≤ X.1 <;> simp [incidence, bMatrix, P2L5S.BmR, h]
  have hT (m : ℝ) : Tmat cs ν m = Inc (fun Y X => P2L5S.TmR cs ν Y X m) := by
    ext Y X
    by_cases h : Y.1 ≤ X.1 <;> simp [incidence, Tmat, P2L5S.TmR, h]
  constructor
  · intro m
    change Tmat cs ν m = Inc (fun _ _ => 1) * BM m * Inc (fun Z X => (μ X Z : ℝ))
    rw [hT, hb, Matrix.mul_assoc, mul_interval, mul_interval]
    ext Y X
    by_cases h : Y.1 ≤ X.1
    · simpa only [incidence, ite_eq_left h, one_mul] using ht Y.1 X.1 Y.2 X.2 h m
    · simp [incidence, h]
  · intro a b
    rw [hT (a+b), hT b, hT a, mul_interval]
    ext Y X
    by_cases h : Y.1 ≤ X.1
    · simpa only [incidence, ite_eq_left h] using ha Y.1 X.1 Y.2 X.2 h a b
    · simp [incidence, h]

/-- Cutting toward the base flat lowers its relative dimension and one component dimension by one. -/
private theorem dimension_sum {Y X : S} (hY : P2T1.IsFlat cs Y) (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    (∑ C : CompIndex cs Y, dimXC cs C.1 X) + Module.finrank ℝ Y = Module.finrank ℝ X := by
  classical
  suffices allX : ∀ n (U : S), Module.finrank ℝ U = n → P2T1.IsFlat cs U → Y ≤ U →
      (∑ C : CompIndex cs Y, dimXC cs C.1 U) + Module.finrank ℝ Y = n from
    allX _ X rfl hX hYX
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hU hYU
    by_cases he : Y = U
    · subst U
      have hz (C : CompIndex cs Y) := HXP2L1FAux.dimXC_at_base cs C.2
      simpa [hz] using hn
    · obtain ⟨A, hr, hcut⟩ := hY
      have hex : ∃ t ∈ A, ¬ U ≤ PRINTBR.fixSp cs t := by
        by_contra! hh
        exact he (le_antisymm hYU (by rw [hcut]; exact le_iInf₂ hh))
      obtain ⟨t, ht, hnt⟩ := hex
      have hYt : Y ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
      obtain ⟨D, htD⟩ := comp_of_refl cs (show t ∈ reflsOf cs Y from ⟨hr t ht, hYt⟩)
      let P := U ⊓ PRINTBR.fixSp cs t
      have hp : P2T1.IsFlat cs P := (HXP2L1FAux.isCFlat_all_reflections cs _).mp
        (cflat_cut cs ((HXP2L1FAux.isCFlat_all_reflections cs U).mpr hU) ⟨hr t ht, bot_le⟩)
      have hd : Module.finrank ℝ P + 1 = Module.finrank ℝ U := finrank_cut cs (hr t ht) hnt
      have hi := ih _ (show Module.finrank ℝ P < n by omega) P rfl hp (le_inf hYU hYt)
      obtain ⟨hD, hOther⟩ := dimensions_after_cut cs hU hYU D htD hnt
      have hsum : (∑ C : CompIndex cs Y, dimXC cs C.1 U) =
          (∑ C : CompIndex cs Y, dimXC cs C.1 P) + 1 := by
        calc
          _ = ∑ C : CompIndex cs Y, (dimXC cs C.1 P + if C = D then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro C _
            by_cases e : C = D
            · subst C; simpa [P] using hD.symm
            · simpa [P, e] using (hOther C e).symm
          _ = _ := by simp [Finset.sum_add_distrib]
      omega

private theorem component_product (Y X : Flat cs) (h : Y.1 ≤ X.1) (m : ℝ) :
    BM m Y X = ∏ C : CompIndex cs Y.1, (m * (coxNumC cs C.1 : ℝ)) ^ dimXC cs C.1 X.1 := by
  change P2L5S.BmR cs Y.1 X.1 m = _
  rw [P2L5S.BmR, ite_eq_left h, ← finprod_subtype_eq_finprod_cond]
  exact finprod_eq_prod_of_fintype _

private theorem monomial (Y X : Flat cs) (h : Y.1 ≤ X.1) (m : ℝ) :
    BM m Y X = m ^ (Module.finrank ℝ X.1 - Module.finrank ℝ Y.1) * BM 1 Y X := by
  classical
  have hs := dimension_sum cs Y.2 X.2 h
  have hd : (∑ C : CompIndex cs Y.1, dimXC cs C.1 X.1) =
      Module.finrank ℝ X.1 - Module.finrank ℝ Y.1 := by omega
  simp only [component_product cs Y X h, one_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]

private theorem at_zero : BM 0 = 1 := by
  classical
  ext Y X
  rw [Matrix.one_apply]
  by_cases e : Y = X
  · subst X
    have hz (C : CompIndex cs Y.1) := HXP2L1FAux.dimXC_at_base cs C.2
    simp [component_product cs Y Y le_rfl, hz]
  · rw [ite_eq_right e]
    by_cases h : Y.1 ≤ X.1
    · have lt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne h (fun v => e (Subtype.ext v)))
      rw [monomial cs Y X h 0, zero_pow (by omega), zero_mul]
    · simp [bMatrix, P2L5S.BmR, h]

private theorem cover_coefficient (Y X : Flat cs) (h : Y.1 ≤ X.1)
    (hgap : Module.finrank ℝ X.1 = Module.finrank ℝ Y.1 + 1) :
    BM 1 Y X = Xi cs Y X := by
  classical
  have hs := dimension_sum cs Y.2 X.2 h
  have hs1 : (∑ C : CompIndex cs Y.1, dimXC cs C.1 X.1) = 1 := by omega
  obtain ⟨D, hD⟩ : ∃ C : CompIndex cs Y.1, dimXC cs C.1 X.1 ≠ 0 := by
    by_contra! hn
    simp [hn] at hs1
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (CompIndex cs Y.1))
    (fun C => dimXC cs C.1 X.1) (Finset.mem_univ D)
  have hD1 : dimXC cs D.1 X.1 = 1 := by omega
  have hrest : (∑ C ∈ Finset.univ.erase D, dimXC cs C.1 X.1) = 0 := by omega
  have hother (C : CompIndex cs Y.1) (hne : C ≠ D) : dimXC cs C.1 X.1 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest C
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  have hsingle (C : Set W) : (IsComp cs Y.1 C ∧ dimXC cs C X.1 = 1) ↔ C = D.1 := by
    constructor
    · rintro ⟨hc, hc1⟩
      by_contra hn
      have hc0 := hother ⟨C, hc⟩ (fun he => hn (congrArg Subtype.val he))
      exact Nat.zero_ne_one (hc0.symm.trans hc1)
    · rintro rfl
      exact ⟨D.2, hD1⟩
  rw [component_product cs Y X h]
  simp only [Xi, ite_eq_left (And.intro h hgap), hsingle, finsum_cond_eq_left, one_mul]
  rw [Finset.prod_eq_single D]
  · simp [hD1]
  · intro C _ hne
    simp [hother C hne]
  · simp

open scoped Matrix.Norms.Operator in
private theorem generator : HasDerivAt BM (Xi cs) 0 := by
  classical
  apply hasDerivAt_pi.mpr
  intro Y
  apply hasDerivAt_pi.mpr
  intro X
  by_cases h : Y.1 ≤ X.1
  · let d := Module.finrank ℝ X.1 - Module.finrank ℝ Y.1
    have hf : (fun t => BM t Y X) = (fun t : ℝ => t ^ d * BM 1 Y X) :=
      funext (monomial cs Y X h)
    rw [hf]
    have hd := (hasDerivAt_pow d (0 : ℝ)).mul_const (BM 1 Y X)
    by_cases hg : Module.finrank ℝ X.1 = Module.finrank ℝ Y.1 + 1
    · have de : d = 1 := by dsimp [d]; omega
      simpa only [de, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, cover_coefficient cs Y X h hg]
        using hd
    · have hle := Submodule.finrank_mono h
      have hn : d ≠ 1 := by dsimp [d]; omega
      have hz : (d : ℝ) * 0 ^ (d - 1) = 0 := by
        by_cases e : d = 0
        · simp [e]
        · rw [zero_pow (by omega : d - 1 ≠ 0), mul_zero]
      simpa [hz, Xi, hg] using hd
  · simpa [bMatrix, P2L5S.BmR, Xi, h] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private theorem signed_monomial (y k : ℕ) (m v : ℝ) :
    (-1 : ℝ)^y * (m^k * v) * (-1 : ℝ)^(y+k) = (-m)^k * v := by
  have hy : (-1 : ℝ)^y * (-1)^y = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℝ)^y * (-1)^y) * (((-1 : ℝ) * m)^k * v) := by rw [pow_add, mul_pow]; ring
    _ = _ := by simp [hy]

private theorem sign_conjugation (m : ℝ) : Dmat cs * BM m * Dmat cs = BM (-m) := by
  classical
  ext Y X
  simp only [Dmat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Y.1 ≤ X.1
  · rw [monomial cs Y X h m, monomial cs Y X h (-m)]
    have he := Submodule.finrank_mono h
    simpa only [Nat.add_sub_of_le he] using
      signed_monomial (Module.finrank ℝ Y.1) (Module.finrank ℝ X.1 - Module.finrank ℝ Y.1) m (BM 1 Y X)
  · simp [bMatrix, P2L5S.BmR, h]

open scoped Matrix.Norms.Operator in
theorem flat_identities [DecidableEq B] [DecidableEq W]
    (hirr : F26.IsIrreducible M) (μ : S → S → ℤ) (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → S → S → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → IsComp cs Y C → IsMobiusC cs C (ν C)) (m : ℝ) :
    Tmat cs ν m = NormedSpace.exp (m • (Emat cs * Xi cs * Mmat cs μ)) ∧
    (Emat cs * Dmat cs * Mmat cs μ) * Tmat cs ν m * (Emat cs * Dmat cs * Mmat cs μ) =
      Tmat cs ν (-m) := by
  classical
  obtain ⟨ht, ha⟩ := matrix_clauses cs hirr μ hμ ν hν
  have hEM := mobius_inverse cs μ hμ
  have hME := mul_eq_one_comm.mp hEM
  constructor
  · apply exp_of_addition (Tmat cs ν) _ _ _ ha m
    · rw [ht, at_zero, Matrix.mul_one, hEM]
    · rw [show Tmat cs ν = (fun t => Emat cs * BM t * Mmat cs μ) from funext ht]
      exact ((generator cs).const_mul (Emat cs)).mul_const (Mmat cs μ)
  · rw [ht m, ht (-m)]
    calc
      _ = Emat cs * Dmat cs * (Mmat cs μ * Emat cs) * BM m *
          (Mmat cs μ * Emat cs) * Dmat cs * Mmat cs μ := by simp only [Matrix.mul_assoc]
      _ = Emat cs * (Dmat cs * BM m * Dmat cs) * Mmat cs μ := by
        rw [hME]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [sign_conjugation]

end Flats

end HXP2L5XAux

theorem P2L5X.unitProof_P2L5X : P2L5X.UNIT_P2L5X := by
  intro B W _ _ _ _ _ M cs hirr μ hμ ν hν m
  exact HXP2L5XAux.flat_identities cs hirr μ hμ ν hν m
