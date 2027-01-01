/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4l37f
public import Library.Steps.P4c53

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4C66

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Corollary 6.6, relative to the character formula. -/
def COR66 : Prop :=
  ODDSPH.DJCHAR → ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∃ m : ℤ, SG3N.NF Q F w = 2 * m + 1) ∧
      ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
        ∀ φ, LTJ.Induced Q g φ →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) ≠ 0 ∧
          0 < LTJ.sg (((nonreal Q w / 2 : ℕ) : ℤ) + (bw Q w : ℤ)) *
            (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F))) ∧
    (¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) →
      SG3N.NF Q F w = 1 ∧
      ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
        ∀ φ, LTJ.Induced Q g φ →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg ((Fintype.card Q.B / 2 : ℕ) : ℤ)) ∧
    (¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∃ (μ : ℝ) (x : Q.B →₀ ℝ), x ≠ 0 ∧ grp Q w x = μ • x) →
      ∃ m : ℤ, SG3N.NF Q F w = 2 * m)

def UNIT_P4C66 : Prop := COR66

end P4C66

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HXP4C66Aux

/-- A nonzero real eigenvector is fixed by the square, by invariance of the positive form. -/
theorem fixedSquare_finrank_pos (Q : CoxFactor) (w : Q.G) (μ : ℝ) (x : Q.B →₀ ℝ)
    (hx : x ≠ 0) (heig : grp Q w x = μ • x) :
    0 < Module.finrank ℝ
      (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) := by
  have hnorm := F16.Glue.geometricForm_pos Q.cs x hx
  have hpres :
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w x) (grp Q w x) =
        F16.CoxeterMatrix.geometricForm Q.M x x :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs w x x
  rw [heig] at hpres
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hpres
  have hsq : μ * μ = 1 := by
    have h : (μ * μ - 1) * F16.CoxeterMatrix.geometricForm Q.M x x = 0 := by
      linear_combination hpres
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hnorm.ne')
  have hker : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1) := by
    change grp Q (w * w) x - x = 0
    rw [COR152Aux.g_mul, heig, map_smul, heig, smul_smul, hsq, one_smul, sub_self]
  apply Nat.pos_of_ne_zero
  intro h
  rw [Submodule.finrank_eq_zero.mp h, Submodule.mem_bot] at hker
  exact hx hker

end HXP4C66Aux

theorem P4C66.unitProof_P4C66 : P4C66.UNIT_P4C66 := by
  classical
  intro dj Q F w
  let h := orderOf (Q.chi.prod true * Q.chi.prod false)
  let d := Module.finrank ℝ
    (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, SG3N.NF Q F w - (((h + 1) ^ d : ℕ) : ℚ) = 2 * m :=
    P4L37F.unitProof_P4L37F dj Q F w
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    have hbase : Odd (h + 1) := Even.add_one hh
    obtain ⟨k, hk⟩ := hbase.pow (n := d)
    have hcount : SG3N.NF Q F w = 2 * ((m + (k : ℤ) : ℤ) : ℚ) + 1 := by
      rw [hk] at hm
      push_cast at hm ⊢
      linarith
    have hnonneg : (0 : ℚ) ≤ ((m + (k : ℤ) : ℤ) : ℚ) := by
      have hm' : 0 ≤ m + (k : ℤ) := by
        by_contra hneg
        have hle : m + (k : ℤ) ≤ -1 := by omega
        have hleQ : ((m + (k : ℤ) : ℤ) : ℚ) ≤ -1 := by exact_mod_cast hle
        linarith only [hcount, hleQ, SG3N.unitProof_SG3N.2 Q F w]
      exact_mod_cast hm'
    have hpos : 0 < SG3N.NF Q F w := by linarith only [hcount, hnonneg]
    refine ⟨⟨m + (k : ℤ), hcount⟩, ?_⟩
    intro g hg φ hφ
    have htrace := (((SG3N.unitProof_SG3N.1 Q F w).2 g hg).2 φ hφ).1.1
    refine ⟨?_, ?_⟩
    · rw [htrace]
      exact mul_ne_zero (fun hz => by
        have hs := HXLTJAux.sg_sq (((nonreal Q w / 2 : ℕ) : ℤ) + (bw Q w : ℤ))
        rw [hz, zero_mul] at hs
        exact zero_ne_one hs) hpos.ne'
    · rw [htrace, ← mul_assoc, HXLTJAux.sg_sq, one_mul]
      exact hpos
  · intro hh hnoreal
    have hbranch : ∀ i : Q.B, ¬ DIMC.Br Q i := fun i hi =>
      hh (Nat.even_iff.mpr (HXDMCLAux.order_even_of_branch Q hi))
    have hb := (SG1.unitProof_SG1 Q F w).2.2.2 hbranch
    obtain ⟨_, _, _, hs, hsr, htrace, _⟩ := P4C53.unitProof_P4C53 Q w hnoreal
    refine ⟨?_, ?_⟩
    · cases F
      · exact hs
      · exact hsr
    · intro g hg φ hφ
      simpa only [hb, Nat.cast_zero, add_zero] using htrace F g hg φ hφ
  · intro hh hreal
    obtain ⟨μ, x, hx, heig⟩ := hreal
    have hd : 0 < d := HXP4C66Aux.fixedSquare_finrank_pos Q w μ x hx heig
    have hbase : Even (h + 1) := by
      change ¬ Even h at hh
      rw [Nat.even_iff] at hh ⊢
      omega
    have hpow : Even ((h + 1) ^ d) := by
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      obtain ⟨k, hk⟩ := hbase
      refine ⟨(h + 1) ^ e * k, ?_⟩
      rw [he, pow_succ, hk, Nat.mul_add]
    obtain ⟨k, hk⟩ := hpow
    refine ⟨m + (k : ℤ), ?_⟩
    rw [hk] at hm
    push_cast at hm ⊢
    linarith
