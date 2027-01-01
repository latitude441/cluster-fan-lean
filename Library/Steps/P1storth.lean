/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1hom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1STORTH

open F1 F16 FUSS P1OF

/-- `⟨β_B, β_B'⟩ = 0` for `B` a block of the cluster `C` and `B'` a block of an earlier cluster `C'`, for one family `(κ, ρ, Fam)`. -/
def STORTH {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ c : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C → P1HOM.IsMinCorr cs κ m ρ Fam C u (c C u)) →
    ∀ (C C' : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), Fam C → Fam C' → lexLt ρ C' C →
      ∑ S ∈ cpfL cs κ m, (P1HOM.aB cs κ m ρ C u S + c C u S) * (P1HOM.aB cs κ m ρ C' u' S + c C' u' S) = 0

/-- Stage orthogonality of the rational block cycles, both complexes. -/
def UNIT_P1STORTH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      STORTH cs χ m ρ (IsCl χ m) ∧ STORTH cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P1STORTH

namespace HXP1STORTHAux

open F1 F16 FUSS P1OF P1HOM

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ

private theorem boundary_add_scaled (κ : Bicolouring cs) (m : ℕ) (ρ : Label → ℕ)
    (c z : Chain) (t : ℚ) :
    bdCh cs κ m ρ (fun S => c S + t * z S) =
      fun T => bdCh cs κ m ρ c T + t * bdCh cs κ m ρ z T := by
  classical
  funext T
  unfold bdCh
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : S.erase x = T
  · simp [h]
    ring
  · simp [h]

private theorem linear_term_zero {d q : ℚ} (hq : 0 ≤ q)
    (h : ∀ t : ℚ, 0 ≤ 2 * t * d + t ^ 2 * q) : d = 0 := by
  let t : ℚ := -d / (q + 1)
  have hq_pos : 0 < q + 1 := by linarith
  have ht : t * (q + 1) = -d := div_mul_cancel₀ _ (ne_of_gt hq_pos)
  have hd : d = -(t * (q + 1)) := by linarith only [ht]
  have hvalue : 2 * t * d + t ^ 2 * q = -(q + 2) * t ^ 2 := by
    rw [hd]
    ring
  have hnonneg := h t
  rw [hvalue] at hnonneg
  by_contra hd_ne
  have ht_ne : t ≠ 0 := by
    intro ht_zero
    exact hd_ne (by simpa [ht_zero] using hd)
  have hq_neg : -(q + 2) < 0 := by linarith
  exact (not_lt_of_ge hnonneg) (mul_neg_of_neg_of_pos hq_neg (sq_pos_of_ne_zero ht_ne))

private theorem min_corr_orthogonal {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ}
    {family : Finset Label → Prop} {C : Finset Label} {u : W} {c z : Chain}
    (hc : IsMinCorr cs κ m ρ family C u c)
    (hz : ∀ S, z S ≠ 0 → S ∈ facBefore κ ρ family C) (hbd : bdCh cs κ m ρ z = 0) :
    (∑ S ∈ cpfL cs κ m, c S * z S) = 0 := by
  let d : ℚ := ∑ S ∈ cpfL cs κ m, c S * z S
  have hq : 0 ≤ nrm cs κ m z := Finset.sum_nonneg fun S _ => sq_nonneg (z S)
  change d = 0
  refine linear_term_zero hq fun t => ?_
  have hcorr : IsCorr cs κ m ρ family C u (fun S => c S + t * z S) := by
    refine ⟨?_, ?_⟩
    · intro S hS
      by_contra hbefore
      have hc_zero : c S = 0 := by
        by_contra hne
        exact hbefore (hc.1.1 S hne)
      have hz_zero : z S = 0 := by
        by_contra hne
        exact hbefore (hz S hne)
      exact hS (by simp [hc_zero, hz_zero])
    · rw [boundary_add_scaled, hbd]
      simpa using hc.1.2
  have hnorm : nrm cs κ m (fun S => c S + t * z S) =
      nrm cs κ m c + 2 * t * d + t ^ 2 * nrm cs κ m z := by
    dsimp only [nrm, d]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hmin := hc.2 _ hcorr
  rw [hnorm] at hmin
  linarith only [hmin]

private theorem block_zero_before {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ}
    {family : Finset Label → Prop} {C : Finset Label} {S : Face} (u : W)
    (hS : S ∈ facBefore κ ρ family C) : aB cs κ m ρ C u S = 0 := by
  classical
  obtain ⟨A, w, _, hlt, rfl⟩ := hS
  unfold aB
  refine Finset.sum_eq_zero fun v _ => ?_
  have hne : pf κ A w ≠ pf κ C v := by
    intro h
    have hlabels : A = C := Finset.Subset.antisymm
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 κ A C w v).mp (le_of_eq h)).1
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 κ C A v w).mp (le_of_eq h.symm)).1
    have hself : lexLt ρ C C := hlabels ▸ hlt
    exact HXP1T51BAux.P1MIN3.lexLt_asymm ρ C C hself hself
  simp [hne]

private theorem orthogonal_to_earlier_cycle {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ}
    {family : Finset Label → Prop} {C : Finset Label} {u : W} {c z : Chain}
    (hc : IsMinCorr cs κ m ρ family C u c)
    (hz : ∀ S, z S ≠ 0 → S ∈ facBefore κ ρ family C) (hbd : bdCh cs κ m ρ z = 0) :
    (∑ S ∈ cpfL cs κ m, (aB cs κ m ρ C u S + c S) * z S) = 0 := by
  have hblock : (∑ S ∈ cpfL cs κ m, aB cs κ m ρ C u S * z S) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hzero : z S = 0
    · simp [hzero]
    · simp [block_zero_before u (hz S hzero)]
  have hcorr := min_corr_orthogonal hc hz hbd
  simp only [add_mul, Finset.sum_add_distrib, hblock, hcorr, add_zero]

private theorem earlier_cycle_support {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ}
    {family : Finset Label → Prop} {C C' : Finset Label} {u' : W} {c' : Chain}
    (hC' : family C') (hlt : lexLt ρ C' C) (hc' : IsMinCorr cs κ m ρ family C' u' c') :
    ∀ S, aB cs κ m ρ C' u' S + c' S ≠ 0 → S ∈ facBefore κ ρ family C := by
  classical
  intro S hS
  by_cases ha : aB cs κ m ρ C' u' S = 0
  · have hc_ne : c' S ≠ 0 := by simpa only [ha, zero_add] using hS
    obtain ⟨A, w, hA, hAC', hfacet⟩ := hc'.1.1 S hc_ne
    have hAC : lexLt ρ A C := by
      unfold lexLt at hAC' hlt ⊢
      exact List.lex_lt.mpr ((List.lex_lt.mp hAC').trans (List.lex_lt.mp hlt))
    exact ⟨A, w, hA, hAC, hfacet⟩
  · by_contra hbefore
    apply ha
    unfold aB
    refine Finset.sum_eq_zero fun w _ => ?_
    have hne : S ≠ pf κ C' w := fun he => hbefore ⟨C', w, hC', hlt, he⟩
    simp [hne]

private theorem storth_of_bas73 {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ}
    {family : Finset Label → Prop} (hbas : BAS73 cs κ m ρ family) :
    P1STORTH.STORTH cs κ m ρ family := by
  intro c hc C C' u u' hC hC' hlt
  let z : Chain := aB cs κ m ρ C' u' + c C' u'
  have hz : ∀ S, z S ≠ 0 → S ∈ facBefore κ ρ family C :=
    earlier_cycle_support hC' hlt (hc C' u' hC')
  have hbd : bdCh cs κ m ρ z = 0 := (hbas.2.2 c hc).1 C' u' hC'
  exact orthogonal_to_earlier_cycle (hc C u hC) hz hbd

end HXP1STORTHAux

theorem P1STORTH.unitProof_P1STORTH : P1STORTH.UNIT_P1STORTH := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨hfull, hpositive⟩ := P1HOM.unitProof_P1HOM.1 B W M cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨HXP1STORTHAux.storth_of_bas73 hfull, HXP1STORTHAux.storth_of_bas73 hpositive⟩
