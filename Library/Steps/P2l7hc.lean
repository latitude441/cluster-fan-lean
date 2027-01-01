/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2hds

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L7HC

open Finset F1 F16

/-- **Lemma 7 of the second paper (splitting the multichains)**, `a, b ≥ 1`, with `K(W_Y, X; -/
def LEM7HC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (R : Finset (Submodule ℝ (B →₀ ℝ))),
    (∀ Y ∈ R, P2T1.IsFlat cs Y) → (∀ Z, P2T1.IsFlat cs Z → ∃! Y, Y ∈ R ∧ P2L2.SameType cs Y Z) →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → P2HDS.HCONJ cs χ →
      P2T1.Kpos cs χ X (a + b) = ∑ Y ∈ R, P2HDS.kappaNC cs χ X a Y * P2T1.Kpos cs χ Y b

def UNIT_P2L7HC : Prop := LEM7HC

end P2L7HC

namespace HXP2L7HCAux

open Finset

theorem split_entry {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℤ) (a b : ℕ)
    (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] (u w : ι) :
    (if P u ∧ Q w then (Z ^ (a + b)) u w else 0) =
      ∑ v : ι, (if P u then (Z ^ a) u v else 0) * (if Q w then (Z ^ b) v w else 0) := by
  rw [pow_add, Matrix.mul_apply]
  by_cases hp : P u <;> by_cases hq : Q w <;> simp [hp, hq]

theorem sum_over_middle {ι : Type} [Fintype ι] (F G : ι → ι → ℤ) :
    ∑ u : ι, ∑ w : ι, ∑ v : ι, F u v * G v w =
      ∑ v : ι, (∑ u : ι, F u v) * (∑ w : ι, G v w) := by
  calc
    ∑ u : ι, ∑ w : ι, ∑ v : ι, F u v * G v w = ∑ u : ι, ∑ v : ι, ∑ w : ι, F u v * G v w :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ v : ι, ∑ u : ι, ∑ w : ι, F u v * G v w := Finset.sum_comm
    _ = ∑ v : ι, (∑ u : ι, F u v) * (∑ w : ι, G v w) := by simp only [Finset.sum_mul_sum]

end HXP2L7HCAux

open Classical in
theorem P2L7HC.unitProof_P2L7HC : P2L7HC.UNIT_P2L7HC := by
  intro B W _ _ _ _ _ M cs χ X R _hR hRu a b _ha _hb hC
  classical
  have hκ : P2L10G.HHEADS cs χ X a (P2HDS.kappaNC cs χ X a) :=
    P2HDS.unitProof_P2HDS B W M cs χ X a hC
  let g : W := PRINTBR.coxC χ
  let head : P2L2.NCt χ → ℤ := fun v =>
    ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (PRINTBR.fixSp cs u.1) then ((P2L2.zeta1 χ) ^ a) u v else 0
  let tail : P2L2.NCt χ → ℤ := fun v =>
    ∑ w : P2L2.NCt χ, if w.1 = g then ((P2L2.zeta1 χ) ^ b) v w else 0
  have hL : P2T1.Kpos cs χ X (a + b) = ∑ v : P2L2.NCt χ, head v * tail v := by
    unfold P2T1.Kpos
    simp_rw [HXP2L7HCAux.split_entry (P2L2.zeta1 χ) a b
      (fun u : P2L2.NCt χ => P2L2.SameType cs X (PRINTBR.fixSp cs u.1))
      (fun w : P2L2.NCt χ => w.1 = PRINTBR.coxC χ)]
    exact HXP2L7HCAux.sum_over_middle _ _
  have hK : ∀ Y, P2T1.Kpos cs χ Y b =
      ∑ v : P2L2.NCt χ, if P2L2.SameType cs Y (PRINTBR.fixSp cs v.1) then tail v else 0 := by
    intro Y
    unfold P2T1.Kpos
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : P2L2.SameType cs Y (PRINTBR.fixSp cs v.1)
    · simp only [hv, true_and, ite_true, tail, g]
    · simp [hv]
  rw [hL]
  simp_rw [hK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  obtain ⟨Y₀, ⟨hY₀R, hY₀⟩, huniq⟩ :=
    hRu (PRINTBR.fixSp cs v.1) (HXP2T1AAux.HXP2CSAux.isFlat_fixSp (cs := cs) v.1)
  rw [Finset.sum_eq_single_of_mem Y₀ hY₀R]
  · simp only [hY₀, ite_true, hκ v Y₀ hY₀, head]
  · intro Y hYR hne
    have hY : ¬ P2L2.SameType cs Y (PRINTBR.fixSp cs v.1) := fun h => hne (huniq Y ⟨hYR, h⟩)
    simp [hY]
