/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg3n
public import Library.StepsTwo.L80oddhf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6P23

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Proposition 2.3 (odd Coxeter number), whole: -/
def UNIT_P6P23 : Prop :=
  L80ODDH.ODDH_ISO ∧ L80ODDH.ODDH_MAP ∧
  ∀ (Q : CoxFactor), Odd Q.chi.order → ∀ u : Q.G,
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) ∧
    SG3N.NF Q Refl.S u = SG3N.NF Q Refl.SR u

end P6P23

namespace HXP6P23Aux

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- A simplicial isomorphism preserves the Euler sum over all faces. -/
private theorem rchi_eq_of_simpIso {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : F16.SimpIso X Y) :
    LCTRE.rchi X = LCTRE.rchi Y := by
  change F11.SimpIso X Y at h
  obtain ⟨e, he⟩ := h
  obtain ⟨hface, honto⟩ := F11.isSimpIsoMap_faces X Y e he
  unfold LCTRE.rchi
  refine Finset.sum_bij (fun A _ => F11.imageFace X Y e A)
    (fun A hA => (hface A hA).1) ?_ ?_ ?_
  · intro A hA B hB hab
    simp only [F11.imageFace, Finset.map_inj] at hab
    simpa only [F11.Iso.map_subtype_of_subset (he.1 A hA),
      F11.Iso.map_subtype_of_subset (he.1 B hB)] using
      congrArg (Finset.map (Function.Embedding.subtype (· ∈ F11.verts X))) hab
  · intro B hB
    obtain ⟨A, hA, hab⟩ := honto B hB
    exact ⟨A, hA, hab⟩
  · intro A hA
    rw [(hface A hA).2]

private theorem odd_reflection_counts (Q : CoxFactor) (hodd : Odd Q.chi.order) (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) ∧
    SG3N.NF Q Refl.S u = SG3N.NF Q Refl.SR u := by
  have hiso := L80ODDHF.unitProof_L80ODDHF.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi hodd u
  have hchi := rchi_eq_of_simpIso _ _ hiso
  refine ⟨hchi, ?_⟩
  have hsquare (F : Refl) :
      SG3N.NF Q F u ^ 2 = ((LCTRE.rchi (Kfw Q.cs Q.chi F u) : ℤ) : ℚ) ^ 2 := by
    unfold SG3N.NF
    rw [mul_pow, pow_two (LTJ.sg _), HXLTJAux.sg_sq, one_mul]
  apply (pow_left_inj₀ (SG3N.unitProof_SG3N.2 Q Refl.S u)
    (SG3N.unitProof_SG3N.2 Q Refl.SR u) two_ne_zero).1
  rw [hsquare Refl.S, hsquare Refl.SR, hchi]

end HXP6P23Aux

theorem P6P23.unitProof_P6P23 : P6P23.UNIT_P6P23 := by
  unfold P6P23.UNIT_P6P23
  exact ⟨L80ODDHF.unitProof_L80ODDHF.1, L80ODDHF.unitProof_L80ODDHF.2,
    HXP6P23Aux.odd_reflection_counts⟩
