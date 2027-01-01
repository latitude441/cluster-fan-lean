/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Main
public import Library.Base018.OptApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- Named hypotheses: Then `MainTheorem`. -/
theorem mainTheorem_of_PJ (hJ : PJ) (hV : VLess AV AX Ar) (hT : JVTGT) : MainTheorem := by
  refine mainTheorem_of_family AV AX Ar AX_isComplex (jLess_of_PJ hJ) hV ?_
  intro B W _ _ M _ _ cs hirr χ F w
  exact ⟨⟨{ B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr },
      ⟨∅, (cpf_isComplex cs χ).1, targetPres cs χ hirr, targetT χ hirr F w,
        OptApi.isV0Adm_target hT cs χ hirr F w⟩⟩,
    Glue.simpIso_trans _ _ _ (simpIso_Kfw_target cs χ hirr F w) (memberKf_spec _ _).2.2⟩

theorem joinIrreducible_member (i : AIdx) (π : Equiv.Perm (Fin i.idx.pres.r))
    (g2 : ∀ j, (i.idx.pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP i.idx.pres), (ofLex (i.idx.T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP i.idx.pres), i.idx.T (i.idx.T v) = pact i.idx.pres g2 v)
    (hJI : JoinIrreducible (AX i)) :
    AX i = {∅} ∨ ∃ j, SimpIso (AX i) (orbPart i.idx.pres i.idx.T π j) ∧
      JoinIrreducible (orbPart i.idx.pres i.idx.T π j) := by
  exact OptApi.joinIrreducible_member i π g2 hA0 hA2 hJI

/-- x P_r": for a presentation, `pelt` is injective on tuples and
its range is `Stab_W(σ)` (`P` is the internal direct product of the `iota j (P_j)`). -/
theorem pelt_injective_range {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (h : IsParaPres cs χ σ pres) :
    Function.Injective (pelt pres) ∧ Set.range (pelt pres) = (stabF cs σ : Set W) := by
  exact OptApi.pelt_injective_range cs χ σ pres h

end F18
