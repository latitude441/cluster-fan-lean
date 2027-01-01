/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg3n
public import Library.Steps.Sg2
public import Library.Steps.Sphk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7C55H

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Corollary 5.5 of the earlier paper on parabolic geometry and homology, homology form of the sphere-number clause.** For every finite irreducible Coxeter system with a bicolouring (`Q`),
`F ∈ {S, SR}` and `w ∈ W`: in every degree `i` the reduced integral homology of `K(F, w)` is free of finite rank `k`, with `k = N_F(w)` in degree `i = r_{J_F}(w) - 1` and `k = 0` in every other degree. -/
def UNIT_P7C55H : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G) (i : ℤ),
    ∃ k : ℕ, Nonempty (homology (Kfw Q.cs Q.chi F w) i ≃ₗ[ℤ] (Fin k → ℤ)) ∧
      (i = SG2.rJ Q F w - 1 → (k : ℚ) = SG2.NF Q F w) ∧ (i ≠ SG2.rJ Q F w - 1 → k = 0)

end P7C55H

namespace HXP7C55HAux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem top_degree (Q : CoxFactor) (F : Refl) (w : Q.G) :
    dim (Kfw Q.cs Q.chi F w) = SG2.rJ Q F w - 1 := by
  have h := HXSG3NAux.two_dim CC.unitProof_CC Q F w
  unfold SG2.rJ
  omega

theorem top_rank (Q : CoxFactor) (F : Refl) (w : Q.G) :
    (Module.finrank ℤ (homology (Kfw Q.cs Q.chi F w) (dim (Kfw Q.cs Q.chi F w))) : ℚ) =
      SG2.NF Q F w := by
  let K := Kfw Q.cs Q.chi F w
  obtain ⟨N, Fc, hsh⟩ := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  have hrank := HXSPHKAux.rank_of_shelling K N Fc hsh
  obtain ⟨hinj, hcard, hgen, hshel⟩ := HXLTJAux.tre_hyps K N Fc hsh
  have heuler := LCTRE.unitProof_TRE (AtomOf (CPFVtx Q.B)) N (fun k : Fin N => Fc k) K
    (dim K) hsh.1 hinj hcard hgen hshel
  have hdim : SG2.rJ Q F w - 1 = dim K := (top_degree Q F w).symm
  change (Module.finrank ℤ (homology K (dim K)) : ℚ) =
    LTJ.sg (SG2.rJ Q F w - 1) * (LCTRE.rchi K : ℚ)
  rw [hdim, hrank, heuler, Int.cast_mul, Int.cast_natCast]
  change _ = LTJ.sg (dim K) * (LTJ.sg (dim K) * _)
  rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]

end HXP7C55HAux

open F1 F16 F18 in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem P7C55H.unitProof_P7C55H : P7C55H.UNIT_P7C55H := by
  intro Q F w i
  let K := Kfw Q.cs Q.chi F w
  have hdim : dim K = SG2.rJ Q F w - 1 := HXP7C55HAux.top_degree Q F w
  change ∃ k : ℕ, Nonempty (homology K i ≃ₗ[ℤ] (Fin k → ℤ)) ∧
    (i = SG2.rJ Q F w - 1 → (k : ℚ) = SG2.NF Q F w) ∧
    (i ≠ SG2.rJ Q F w - 1 → k = 0)
  rw [← hdim]
  have hcm : IsCM K := SHFIN.unitProof_SHFIN.2 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  obtain ⟨hzero, hfree, hfinite⟩ := HXSPHHAux.homology_of_isCM K hcm
  by_cases hi : i = dim K
  · subst i
    have := hfree
    have := hfinite
    refine ⟨Module.finrank ℤ (homology K (dim K)), ⟨(Module.finBasis ℤ _).equivFun⟩, ?_, ?_⟩
    · intro _
      exact HXP7C55HAux.top_rank Q F w
    · intro h
      exact (h rfl).elim
  · have := hzero i hi
    exact ⟨0, ⟨LinearEquiv.ofSubsingleton (homology K i) (Fin 0 → ℤ)⟩,
      fun h => (hi h).elim, fun _ => rfl⟩
