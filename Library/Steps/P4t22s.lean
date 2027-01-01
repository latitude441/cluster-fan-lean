/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Koz
public import Library.Steps.P1b
public import Library.Steps.P4djz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperIV

open F16 F18
open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private HXODDSPHAux.vertexAction HXODDSPHAux.action_face from Library.Steps.Oddsph
open private HXTROAux.hMap HXTROAux.zMap from Library.Steps.Ltj

/-- The action of `u` on reduced rational simplicial homology in degree `d`. -/
noncomputable def homologyAction (Q : CoxFactor) (u : Q.G) (d : ℕ) :
    Module.End ℚ (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (d + 1)) :=
  HXTROAux.hMap (HXODDSPHAux.vertexAction Q u) (HXLTJAux.xc_isCx Q)
    (fun _ hs => HXODDSPHAux.action_face Q u hs) (d + 1)

/-- The wedge and character clauses for the same finite irreducible system. -/
def Theorem22 : Prop :=
  ∀ (Q : CoxFactor), 2 ≤ Fintype.card Q.B →
    let n := Fintype.card Q.B
    let h := Q.chi.order
    let X := F16.cpf Q.cs Q.chi
    (∃ K : AbstractSimplicialComplex (P1LVB2.Vtx X),
      P1LVB2.FacesAgree X K ∧
        Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet ((h + 1) ^ n) (n - 1))) ∧
    ∀ u : Q.G,
      let U := F16.CoxeterSystem.geometricRepresentation Q.cs u
      ((LinearMap.trace ℚ _ (homologyAction Q u (n - 1)) : ℚ) : ℝ) =
        LinearMap.det U * ((h : ℝ) + 1) ^ Module.finrank ℝ (LinearMap.ker (U - LinearMap.id))

set_option maxHeartbeats 2500000 in
theorem theorem22 : Theorem22 := by
  intro Q hn
  dsimp only
  constructor
  · have wedge := KOZ.unitProof_KOZ.2.1 Q
    obtain ⟨K, hK⟩ := wedge.1
    exact ⟨K, hK, wedge.2 K hK⟩
  · intro u
    let g := HXODDSPHAux.vertexAction Q u
    have preserves : ∀ s ∈ LTJ.Xc Q, s.map g.toEmbedding ∈ LTJ.Xc Q :=
      fun _ hs => HXODDSPHAux.action_face Q u hs
    let φ := HXTROAux.hMap g (HXLTJAux.xc_isCx Q) preserves
    have induced : LTJ.Induced Q g φ := by
      intro k z z' hz
      have hz' : z' = HXTROAux.zMap g (HXLTJAux.xc_isCx Q) preserves k z :=
        Subtype.ext hz
      subst z'
      rfl
    have traceFormula := P4DJZ.unitProof_P4DJZ.1 Q u g (fun _ => rfl) φ induced
    have hdegree : Fintype.card Q.B - 1 + 1 = Fintype.card Q.B :=
      Nat.sub_add_cancel (le_trans (Nat.le_succ 1) hn)
    change ((LinearMap.trace ℚ _ (φ (Fintype.card Q.B - 1 + 1)) : ℚ) : ℝ) = _
    rw [hdegree]
    simp only [RHOP.fixP, HXRF.grp, zpow_natCast] at traceFormula
    exact traceFormula

end PaperIV
