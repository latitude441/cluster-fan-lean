/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Dih

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `R S R = S` on vertices (from `SR ∘ SR = id` and `S ∘ S = id`, `Base.fx_fx`). -/
theorem rx_sx_rx (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi (Sx Q.chi (Rx Q.chi v)) = Sx Q.chi v := by
  -- `SR = S ∘ R`: `SR (SR v) = v` is `S (R (S (R v))) = v`
  have h1 : Sx Q.chi (Rx Q.chi (Sx Q.chi (Rx Q.chi v))) = v := Base.fx_fx Q Refl.SR hv
  have h2 : Rx Q.chi (Sx Q.chi (Rx Q.chi v)) ∈ verts (cpf Q.cs Q.chi) :=
    Base.rx_mem_verts Q (Base.fx_mem_verts Q Refl.S (Base.rx_mem_verts Q hv))
  have h3 : Sx Q.chi (Sx Q.chi (Rx Q.chi (Sx Q.chi (Rx Q.chi v)))) = Rx Q.chi (Sx Q.chi (Rx Q.chi v)) :=
    Base.fx_fx Q Refl.S h2
  rw [h1] at h3
  exact h3.symm

/-- `R^j S R^j = S` on vertices (induction on `j`). -/
theorem iterate_rx_sx (Q : CoxFactor) (j : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[j] (Sx Q.chi ((Rx Q.chi)^[j] v)) = Sx Q.chi v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e1 : (Rx Q.chi)^[j + 1] v = Rx Q.chi ((Rx Q.chi)^[j] v) := Function.iterate_succ_apply' _ _ _
    have e2 : (Rx Q.chi)^[j + 1] (Sx Q.chi (Rx Q.chi ((Rx Q.chi)^[j] v))) =
        (Rx Q.chi)^[j] (Rx Q.chi (Sx Q.chi (Rx Q.chi ((Rx Q.chi)^[j] v)))) := Function.iterate_succ_apply _ _ _
    rw [e1, e2, rx_sx_rx Q (Base.iterate_rx_mem_verts Q j hv)]
    exact ih

/-- `F = S R^f` on every point (`f = fIdx F`: `0` for `S`, `1` for `SR = S ∘ R`). -/
theorem fx_eq_sx_iter (Q : CoxFactor) (F : Refl) (w : CPFVtx Q.B) :
    Fx Q.chi F w = Sx Q.chi ((Rx Q.chi)^[Base.fIdx F] w) := by
  cases F <;> rfl

/-- `Base.f_k_eq`. The first clause of
`mirror_conj`. -/
theorem dihedral (Q : CoxFactor) (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[mIdx Q F] (Fx Q.chi F (Dx Q v)) = Fx Q.chi (Fpp Q F) ((Rx Q.chi)^[mIdx Q F] v) := by
  have hk := Base.f_k_eq Q F
  have e1 : Fx Q.chi F (Dx Q v) = Sx Q.chi ((Rx Q.chi)^[Base.fIdx F + kH Q] v) := by
    show Fx Q.chi F ((Rx Q.chi)^[kH Q] v) = _
    rw [fx_eq_sx_iter Q F, Function.iterate_add_apply (Rx Q.chi) (Base.fIdx F) (kH Q) v]
  have e2 : (Rx Q.chi)^[Base.fIdx F + kH Q] v =
      (Rx Q.chi)^[mIdx Q F] ((Rx Q.chi)^[Base.fIdx (Fpp Q F) + mIdx Q F] v) := by
    have hexp : Base.fIdx F + kH Q = mIdx Q F + (Base.fIdx (Fpp Q F) + mIdx Q F) := by omega
    rw [hexp]
    exact Function.iterate_add_apply (Rx Q.chi) (mIdx Q F) (Base.fIdx (Fpp Q F) + mIdx Q F) v
  rw [e1, e2, iterate_rx_sx Q _ (Base.iterate_rx_mem_verts Q _ hv), fx_eq_sx_iter Q (Fpp Q F),
    Function.iterate_add_apply (Rx Q.chi) (Base.fIdx (Fpp Q F)) (mIdx Q F) v]

end Dih

end F56
