/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4THIVZ

def UNIT_P4THIVZ : Prop := P4THIVOpen.OPEN_RANK → P4THIV.UNIT_P4THIV

end P4THIVZ

open Finset F1 F16 F18 P4THIV P4THIVLat in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite in
theorem P4THIVZ.unitProof_P4THIVZ : P4THIVZ.UNIT_P4THIVZ := by
  intro hRank Q F w hw
  constructor
  · intro z hz
    apply LinearMap.mem_ker.mpr
    rw [HXP4THIVAux.boundary_pushC, LinearMap.mem_ker.mp hz, map_zero]
  · obtain ⟨hK, N, hN, hE⟩ := kfwHomology Q F w
    have hL0 : LLLATL.STMT_LATL.{0, 0} := LULATFU.unitProof_LATFU
    obtain ⟨e1, he1⟩ := hL0 (cpf Q.cs Q.chi) (invol Q F w hw) (Kfw Q.cs Q.chi F w) (dim (cpf Q.cs Q.chi))
      (dim (Kfw Q.cs Q.chi F w)) N (F16.cpf_isComplex Q.cs Q.chi) rfl (presents Q F w hw)
      (dim_ge Q _) (kfw_dim_le Q F w hw) (cpfHomologyTop Q) hK hE
    have hr := hRank Q
    have h1 := e1.finrank_eq
    have h2 := (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    refine ⟨N, (Module.finrank ℤ (homology (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) - N) / 2, hN, ?_,
      (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).symm.trans (e1.trans (tailEquiv _ _)), ?_⟩
    · omega
    · intro z hz
      have key : (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).symm ⟨_, hz⟩ =
          (LLLATL.homologyAction (invol Q F w hw) (dim (cpf Q.cs Q.chi))).act
            ((HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).symm z) := by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1
        apply Subtype.ext
        exact (chainAction_eq_pushC Q F w hw _ z.1).symm
      have he1' : ∀ x, e1 ((LLLATL.homologyAction (invol Q F w hw) (dim (cpf Q.cs Q.chi))).act x) =
          ((fun i => (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) *
            (e1 x).1 i), ((e1 x).2.2, (e1 x).2.1)) :=
        fun x => (he1 x).trans (act_coords Q F w N _ (e1 x))
      generalize (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) = s at he1' ⊢
      simp only [LinearEquiv.trans_apply]
      refine (congrArg (fun x => tailEquiv _ _ (e1 x)) key).trans ?_
      refine (congrArg (tailEquiv _ _) (he1' _)).trans ?_
      exact final_coords _ _ _ _
