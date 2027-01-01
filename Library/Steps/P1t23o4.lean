/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1t23o1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T23O4

/-- cones meet in the cone of the intersection. -/
def UNIT_P1T23O4 : Prop := P1T23S.OBL4

end P1T23O4

namespace HXP1T23O4Aux

open F16 P1T23S

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

omit [Fintype B] [Finite W] in
theorem cone_mono {s t : Finset (B →₀ ℝ)} (hst : s ⊆ t) : coneF χ s ⊆ coneF χ t := by
  classical
  rintro y ⟨c, hc, hy⟩
  let d (a : B →₀ ℝ) := if a ∈ s then c a else 0
  refine ⟨d, ?_, hy.trans ?_⟩
  · intro a _
    by_cases ha : a ∈ s <;> simp [d, ha, hc]
  · calc
      ∑ a ∈ s, c a • TWU.lamV χ a = ∑ a ∈ s, d a • TWU.lamV χ a :=
        Finset.sum_congr rfl fun a ha => by simp [d, ha]
      _ = ∑ a ∈ t, d a • TWU.lamV χ a :=
        Finset.sum_subset hst fun a _ ha => by simp [d, ha]

theorem positive_support {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ)
    {y : B →₀ ℝ} (hy : y ∈ coneF χ f) :
    ∃ s ∈ gammaC χ, s ⊆ f ∧ ∃ c : (B →₀ ℝ) → ℝ,
      (∀ a ∈ s, 0 < c a) ∧ y = ∑ a ∈ s, c a • TWU.lamV χ a := by
  classical
  obtain ⟨c, hc, hsum⟩ := hy
  let s := f.filter (fun a => 0 < c a)
  have hs : s ⊆ f := Finset.filter_subset _ _
  refine ⟨s, (gammaC_isComplex cs χ).2 f hf s hs, hs, c,
    fun a ha => (Finset.mem_filter.mp ha).2, hsum.trans ?_⟩
  symm
  apply Finset.sum_subset hs
  intro a ha hout
  have hn : ¬ 0 < c a := fun hp => hout (Finset.mem_filter.mpr ⟨ha, hp⟩)
  rw [le_antisymm (le_of_not_gt hn) (hc a ha), zero_smul]

theorem sum_pair_simple (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (i : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (∑ a ∈ s, c a • TWU.lamV χ a) =
      (∑ a ∈ s, c a • a) i * TWU.epsCol χ i := by
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm (2 : ℝ) (c a), LD1Aux.lam_pair cs χ, mul_assoc]

end HXP1T23O4Aux

theorem P1T23O4.unitProof_P1T23O4 : P1T23O4.UNIT_P1T23O4 := by
  classical
  intro B W _ _ M _ _ cs χ f hf g hg
  ext y
  constructor
  · rintro ⟨hyf, hyg⟩
    obtain ⟨s, hs, hsf, c, hc, hys⟩ := HXP1T23O4Aux.positive_support χ hf hyf
    obtain ⟨t, ht, htg, d, hd, hyt⟩ := HXP1T23O4Aux.positive_support χ hg hyg
    have hroots : ∑ a ∈ s, c a • a = ∑ a ∈ t, d a • a := by
      apply Finsupp.ext
      intro i
      have h := congrArg (fun z => 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z)
        (hys.symm.trans hyt)
      change 2 * _ = 2 * _ at h
      rw [HXP1T23O4Aux.sum_pair_simple χ, HXP1T23O4Aux.sum_pair_simple χ] at h
      cases hi : χ.colour i <;> simpa [TWU.epsCol, hi] using h
    have hst := HXRF.U22tAux.basis3Unique cs χ hs ht c d hc hd hroots rfl
    have hsg : s ⊆ g := hst ▸ htg
    exact HXP1T23O4Aux.cone_mono χ (Finset.subset_inter hsf hsg)
      ⟨c, fun a ha => (hc a ha).le, hys⟩
  · intro hy
    exact ⟨HXP1T23O4Aux.cone_mono χ Finset.inter_subset_left hy,
      HXP1T23O4Aux.cone_mono χ Finset.inter_subset_right hy⟩
