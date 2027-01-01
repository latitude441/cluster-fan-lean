/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.Basic
public import Library.Base044.MainOpt
public import Library.Base048.MainOpt
public import Library.Base049.MainOpt
public import Library.Base060.StabFacAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace StabFac

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

end Internal

section Exports

open Classical in
/-- the pointwise stabiliser of `{x_a : route: -/
theorem cluster_stab_fac (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) :
    (∀ u : Q.G, (∀ a ∈ f, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a) = xv Q.chi a) → u = 1) ∧
      ∀ a ∈ f, ∃ t : Q.G, Q.cs.IsReflection t ∧ ∀ u : Q.G,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi b) = xv Q.chi b) ↔
          (u = 1 ∨ u = t)) := by
  obtain ⟨hroot, hpair, hnd, hmem, -⟩ := StabFacAux.facet_list Q f hf
  exact StabFacAux.cluster_stab_of_list Q.cs Q.chi f _ hroot hpair hnd hmem hcard

open Classical in
/-- `t_{f,a} = P⁻¹ t_a P` with `P` a product of the `t_b` before `a` in the x-order. -/
theorem ridge_gen_fac (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) :
    Subgroup.closure {t : Q.G | ∃ a ∈ f, Q.cs.IsReflection t ∧ ∀ u : Q.G,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi b) = xv Q.chi b) ↔
          (u = 1 ∨ u = t))} =
      Subgroup.closure (rootRefl Q.cs '' (f : Set (Q.B →₀ ℝ))) := by
  obtain ⟨hroot, hpair, hnd, hmem, -⟩ := StabFacAux.facet_list Q f hf
  exact StabFacAux.ridge_gen_of_list Q.cs Q.chi f _ hroot hpair hnd hmem hcard

end Exports

end StabFac

end F60
