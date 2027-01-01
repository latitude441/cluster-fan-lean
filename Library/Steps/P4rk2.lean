/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4thiv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4RK2

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def RK2 : Prop :=
  ODDSPH.DJCHAR → ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), w * w = 1 →
    ∀ gH : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) →ₗ[ℤ]
        LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
      (∀ z, ((gH z : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))) :
          Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) =
          P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z) →
      SG3N.NF Q F w =
        ((orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B : ℚ) -
          2 * (Module.finrank (ZMod 2) (LinearMap.range ((gH - LinearMap.id).baseChange (ZMod 2))) : ℚ)

def UNIT_P4RK2 : Prop := RK2

end P4RK2

namespace HXP4RK2Aux

open scoped TensorProduct

/-- A signed block that reduces to the identity and a family of swapped pairs
give one dimension of the range of `g - 1` per pair after reduction modulo two. -/
theorem finrank_baseChange_sub_id_of_swap_pairs {H : Type*} [AddCommGroup H] [Module ℤ H]
    (g : H →ₗ[ℤ] H) {N c : ℕ} (e : H ≃ₗ[ℤ] (Fin N → ℤ) × (Fin c → ℤ × ℤ))
    {sign : ℤ}
    (hAction : ∀ x, e (g x) =
      ((fun i => sign * (e x).1 i), fun j => ((e x).2 j).swap))
    (hSign : sign = 1 ∨ sign = -1) :
    Module.finrank (ZMod 2) (LinearMap.range ((g - LinearMap.id).baseChange (ZMod 2))) = c := by
  let pair (j : Fin c) : H →ₗ[ℤ] ℤ × ℤ :=
    (LinearMap.proj j).comp ((LinearMap.snd ℤ _ _).comp e.toLinearMap)
  let difference : H →ₗ[ℤ] (Fin c → ℤ) :=
    LinearMap.pi fun j => (LinearMap.snd ℤ ℤ ℤ - LinearMap.fst ℤ ℤ ℤ).comp (pair j)
  let first : H →ₗ[ℤ] (Fin c → ℤ) :=
    LinearMap.pi fun j => (LinearMap.fst ℤ ℤ ℤ).comp (pair j)
  let diagonal : (Fin c → ℤ) →ₗ[ℤ] H :=
    e.symm.toLinearMap.comp
      ((0 : (Fin c → ℤ) →ₗ[ℤ] (Fin N → ℤ)).prod
        (LinearMap.pi fun j => (LinearMap.proj j).prod (-LinearMap.proj j)))
  let secondSection : (Fin c → ℤ) →ₗ[ℤ] H :=
    e.symm.toLinearMap.comp
      ((0 : (Fin c → ℤ) →ₗ[ℤ] (Fin N → ℤ)).prod
        (LinearMap.pi fun j => (0 : (Fin c → ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.proj j)))
  have difference_apply (x : H) (j : Fin c) :
      difference x j = ((e x).2 j).2 - ((e x).2 j).1 := rfl
  have diagonal_apply (v : Fin c → ℤ) :
      diagonal v = e.symm (0, fun j => (v j, -v j)) := rfl
  have secondSection_apply (v : Fin c → ℤ) :
      secondSection v = e.symm (0, fun j => (0, v j)) := rfl
  have hLeft : first.comp diagonal = LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext j
    change ((e (diagonal v)).2 j).1 = v j
    rw [diagonal_apply, e.apply_symm_apply]
  have hRight : difference.comp secondSection = LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext j
    change difference (secondSection v) j = v j
    simp only [difference_apply, secondSection_apply, LinearEquiv.apply_symm_apply, sub_zero]
  have hCoordinates (x : H) :
      g x - x - diagonal (difference x) =
        e.symm ((fun i => sign * (e x).1 i), 0) - e.symm ((e x).1, 0) := by
    apply e.injective
    simp only [map_sub, hAction, diagonal_apply, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext i
      exact sub_zero _
    · funext j
      refine Prod.ext ?_ ?_
      · change (((e x).2 j).2 - ((e x).2 j).1) - difference x j = 0 - 0
        simp only [difference_apply, sub_self]
      · change (((e x).2 j).1 - ((e x).2 j).2) - (-difference x j) = 0 - 0
        rw [difference_apply]
        ring
  have hFactor :
      (g - LinearMap.id).baseChange (ZMod 2) =
        (diagonal.comp difference).baseChange (ZMod 2) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    apply sub_eq_zero.mp
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hCoordinates]
    rcases hSign with hs | hs
    · simp [hs]
    · have hNeg :
          ((fun i : Fin N => (-1 : ℤ) * (e x).1 i), (0 : Fin c → ℤ × ℤ)) =
            -((e x).1, (0 : Fin c → ℤ × ℤ)) := by
        refine Prod.ext ?_ ?_
        · funext i
          exact neg_one_mul _
        · change (0 : Fin c → ℤ × ℤ) = -0
          simp
      rw [hs, hNeg, map_neg, TensorProduct.tmul_sub, TensorProduct.tmul_neg,
        ← TensorProduct.neg_tmul, ZMod.neg_eq_self_mod_two, sub_self]
  have hLeft₂ : Function.LeftInverse (first.baseChange (ZMod 2)) (diagonal.baseChange (ZMod 2)) := by
    intro v
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hLeft, LinearMap.baseChange_id,
      LinearMap.id_apply]
  have hRight₂ :
      Function.RightInverse (secondSection.baseChange (ZMod 2)) (difference.baseChange (ZMod 2)) := by
    intro v
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hRight, LinearMap.baseChange_id,
      LinearMap.id_apply]
  rw [hFactor, LinearMap.baseChange_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hRight₂.surjective)]
  calc
    _ = Module.finrank (ZMod 2) (ZMod 2 ⊗[ℤ] (Fin c → ℤ)) :=
      (LinearEquiv.ofInjective _ hLeft₂.injective).finrank_eq.symm
    _ = c := by
      rw [Module.finrank_eq_card_basis ((Pi.basisFun ℤ (Fin c)).baseChange (ZMod 2)),
        Fintype.card_fin]

end HXP4RK2Aux

theorem P4RK2.unitProof_P4RK2 : P4RK2.UNIT_P4RK2 := by
  intro hDJ Q F w hw gH hChain
  obtain ⟨hStable, N, c, hN, hDim, e, he⟩ := P4THIVLat.unit_of_DJCHAR hDJ Q F w hw
  have hgz : ∀ z, gH z = ⟨_, hStable z.1 z.2⟩ := fun z => Subtype.ext (hChain z)
  have hAction := fun z => (congrArg e (hgz z)).trans (he z (hStable z.1 z.2))
  have hRank :
      Module.finrank (ZMod 2) (LinearMap.range ((gH - LinearMap.id).baseChange (ZMod 2))) = c := by
    refine HXP4RK2Aux.finrank_baseChange_sub_id_of_swap_pairs gH e hAction ?_
    split <;> simp
  rw [← hN, hRank]
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast hDim
