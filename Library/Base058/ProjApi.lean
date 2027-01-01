/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base058.XjApi
public import Library.Base016.Main
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

namespace ProjApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Internal lemmas -/

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem cpfvtx_eq {B0 : Type} {u v : CPFVtx B0} (h1 : u.root = v.root) (h2 : u.pt = v.pt) : u = v := by
  cases u
  cases v
  simp only at h1 h2
  rw [h1, h2]

/-- `σ(z)` fixes `x_{e v'}`: black `z = 1`, white `XjApi.xv_white_perp`. -/
theorem z_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' : Type} (e : B' → B) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (v' : B' →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
      (xv χ (Finsupp.mapDomain e v')) = xv χ (Finsupp.mapDomain e v') := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact (XjApi.xv_white_perp cs χ J0 hJ0 e hrange v').2
  · simp only [ite_true]
    exact F16.Glue.geometricRepresentation_one_apply cs _

/-- `z z = 1` (black `z = 1`, white `BaseApi.zJ0_mul_self`). -/
theorem z_mul_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (if b then (1 : W) else (J0.toList.map cs.simple).prod) *
      (if b then (1 : W) else (J0.toList.map cs.simple).prod) = 1 := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact BaseApi.zJ0_mul_self cs χ J0 false hJ0
  · simp

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- if `e(r) = v.root`
then `(psiJ0 v).root = r` (`Classical.epsilon_spec` with the witness `r`, then `Finsupp.mapDomain_injective he`). -/
theorem psi_root {B' : Type} (cs : CoxeterSystem M W) (e : B' → B) (he : Function.Injective e) (J0 : Finset B)
    (b : Bool) (v : CPFVtx B) (r : B' →₀ ℝ) (hr : Finsupp.mapDomain e r = v.root) :
    (psiJ0 cs e J0 b v).root = r := by
  have h := Classical.epsilon_spec (p := fun r : B' →₀ ℝ => Finsupp.mapDomain e r = v.root) ⟨r, hr⟩
  exact Finsupp.mapDomain_injective he (h.trans hr.symm)

/-- if `z v.pt - e(y)` is orthogonal to every `α_{e k}` then `(psiJ0 v).pt = y` (`Classical.epsilon_spec` with the
witness `y`, then `BaseApi.vJ_unique`). -/
theorem psi_pt [Finite W] {B' : Type} (cs : CoxeterSystem M W) (e : B' → B) (he : Function.Injective e)
    (J0 : Finset B) (b : Bool) (v : CPFVtx B) (y : B' →₀ ℝ)
    (hy : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod) v.pt - Finsupp.mapDomain e y) = 0) :
    (psiJ0 cs e J0 b v).pt = y := by
  have h := Classical.epsilon_spec (p := fun y : B' →₀ ℝ => ∀ k : B', F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod) v.pt - Finsupp.mapDomain e y) = 0) ⟨y, hy⟩
  exact BaseApi.vJ_unique cs e he _ _ _ h hy

/-- used by `f58-psi`: With `ω = x_{e v'} - e(x'_{v'})`
orthogonal to every `α_{e k}` (`XjApi.xv_decomp`): `z ι(q') z⁻¹ x_{e v'} = z (e(q' x'_{v'}) + ω)` for every `v'`
(`z⁻¹ = z` fixes `x_{e v'}`: black `z = 1`, white `XjApi.xv_white_perp`, `BaseApi.z_inv`). -/
theorem act_formula [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) (q' : W') (v' : B' →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' * (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e v')) =
      F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
        (Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' q' (xv χ' v')) +
          (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v'))) := by
  have hω : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v')) = 0 :=
    fun k => XjApi.xv_decomp cs χ cs' χ' e he hM hc v' k
  have hsplit : xv χ (Finsupp.mapDomain e v') = Finsupp.mapDomain e (xv χ' v') +
      (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v')) := by abel
  have hmid : F16.CoxeterSystem.geometricRepresentation cs (ι q') (xv χ (Finsupp.mapDomain e v')) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' q' (xv χ' v')) +
        (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v')) := by
    calc F16.CoxeterSystem.geometricRepresentation cs (ι q') (xv χ (Finsupp.mapDomain e v'))
        = F16.CoxeterSystem.geometricRepresentation cs (ι q') (Finsupp.mapDomain e (xv χ' v') +
            (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v'))) := by rw [← hsplit]
      _ = _ := by
        rw [map_add, F49.BaseApi.transport_apply cs cs' e hM ι hι q' (xv χ' v'),
          F49.BaseApi.transport_fix cs cs' e ι hι _ hω q']
  rw [BaseApi.z_inv cs χ J0 b hJ0, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_mul_apply, z_fix cs χ J0 b hJ0 e hrange v', hmid]

/-- used by `f58-psi`, `f58-eqv`; `psi_pt` with `act_formula`, `BaseApi.zJ0_mul_self` /
`BaseApi.z_inv` and `XjApi.xv_decomp`. -/
theorem psi_record [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) (q' : W') (v' : B' →₀ ℝ) :
    psiJ0 cs e J0 b ⟨Finsupp.mapDomain e v',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' * (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e v'))⟩ =
      ⟨v', F16.CoxeterSystem.geometricRepresentation cs' q' (xv χ' v')⟩ := by
  have hω : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v')) = 0 :=
    fun k => XjApi.xv_decomp cs χ cs' χ' e he hM hc v' k
  have hzz := z_mul_self cs χ J0 b hJ0
  have hpt : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
        (F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e v'))) -
        Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' q' (xv χ' v'))) = 0 := by
    intro k
    rw [act_formula cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q' v',
      ← F16.Glue.geometricRepresentation_mul_apply, hzz, F16.Glue.geometricRepresentation_one_apply,
      add_sub_cancel_left]
    exact hω k
  exact cpfvtx_eq (psi_root cs e he J0 b _ v' rfl) (psi_pt cs e he J0 b _ _ hpt)

end Exports

end ProjApi

end F58
