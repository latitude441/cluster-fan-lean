/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1c63r
public import Library.Steps.P1c75np

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C63RF

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- **Corollary 6.3 (3) of the earlier paper on shellings, the full parking complex of every finite Coxeter group**, relative to Hochster's formula. -/
def C63RF : Prop :=
  P1C63R.HOCHK → ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      P1C63R.LASTMOD K (cpfL cs χ m) (Fintype.card B)

def UNIT_P1C63RF : Prop := C63RF

end P1C63RF

namespace HXP1C63RFAux

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

private theorem full_parking_dim {B W : Type} [Fintype B] [DecidableEq B]
    {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (hX : IsComplex (cpfL cs χ m)) :
    dim (cpfL cs χ m) = (Fintype.card B : ℤ) - 1 := by
  classical
  by_cases hB : Nonempty B
  · obtain ⟨N, Fc, τ, hIv, _⟩ := HXP1T73Aux.prescribed_of_rank P1MIN6.thm52_proved
      P1MIN4.lem43b_proved P1MIN2.l44_proved P1SIGN.unitProof_P1SIGN P1LISTX.unitProof_P1LISTX
      JSHR.unitProof_JSHR FSPL.unitProof_FSPL (Fintype.card B) B W M cs le_rfl hB χ m hm ∅ hX.1
    have hrank := (HXSHCMAux.interval_shellable _ _ _ hX ⟨N, Fc, τ, hIv⟩).2
    omega
  · have hcard : Fintype.card B = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hB)
    have hsup : (cpfL cs χ m).sup Finset.card ≤ 0 := by
      refine Finset.sup_le_iff.mpr ?_
      intro s hs
      by_contra h
      exact hB (HXP1T73Aux.nodes_of_nonempty_face cs χ m hs (Finset.card_pos.mp (by omega)))
    rw [dim, Nat.eq_zero_of_le_zero hsup, hcard]

end HXP1C63RFAux

open private HXP1C63RAux.last_module from Library.Steps.P1c63r in
theorem P1C63RF.unitProof_P1C63RF : P1C63RF.UNIT_P1C63RF := by
  intro hoch K _ B W _ _ M _ _ cs χ m hm
  let _ := FUSS.FussVtx.linearOrder B
  have hfull := (P1C75NP.unitProof_P1C75NP.2.1 K B W M cs χ m hm).1
  exact HXP1C63RAux.last_module hoch K _ _ hfull
    (HXP1C63RFAux.full_parking_dim cs χ m hm hfull.1.1)
