/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.Common
public import Library.Base050.BetaRefl
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace SqInherit

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

/-- a spanning root of factor `k` is orthogonal to the span `V_j` of the spanning roots of factor `j ≠ k`. -/
theorem form_cross_span {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    {j k : Fin pres.r} (hkj : k ≠ j) (i' : (pres.Q k).B) {γ : B →₀ ℝ}
    (hγ : γ ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i'))) γ = 0 := by
  induction hγ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact F50.BetaRefl.form_beta_cross cs χ σ pres hP k j hkj i' i
  | zero => exact map_zero _
  | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-- for `k ≠ j`, every element of the `k`-th factor fixes `V_j` pointwise. -/
theorem iota_fix_of_ne {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    {j k : Fin pres.r} (hkj : k ≠ j) (q : (pres.Q k).G) {γ : B →₀ ℝ}
    (hγ : γ ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota k q) γ = γ := by
  refine CoxeterSystem.simple_induction_left (p := fun q : (pres.Q k).G =>
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota k q) γ = γ) (pres.Q k).cs q ?_ ?_
  · rw [map_one]
    exact F16.Glue.geometricRepresentation_one_apply cs γ
  · intro w i ih
    rw [map_mul, F16.Glue.geometricRepresentation_mul_apply, ih,
      F50.BetaRefl.rep_iota_simple cs χ σ pres hP k i γ, form_cross_span cs χ σ pres hP hkj i hγ,
      mul_zero, zero_smul, sub_zero]

/-- on `V_j`, `σ_W(pelt g)` acts as `σ_W(ι_j(g j))`. -/
theorem pelt_apply_span {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (g : ∀ j, (pres.Q j).G) (j : Fin pres.r) {γ : B →₀ ℝ}
    (hγ : γ ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    F16.CoxeterSystem.geometricRepresentation cs (pelt pres g) γ =
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g j)) γ := by
  classical
  have hg : g = Pi.mulSingle j (g j) * Function.update g j 1 := by
    funext k
    rw [Pi.mul_apply]
    by_cases hk : k = j
    · subst hk
      rw [Pi.mulSingle_eq_same, Function.update_self, mul_one]
    · rw [Pi.mulSingle_eq_of_ne hk, Function.update_of_ne hk, one_mul]
  have hcomm : Pairwise fun a b => ∀ x x', Commute (pres.iota a x) (pres.iota b x') :=
    fun a b hab x x' => F18.OptApi.iota_commute cs χ σ pres hP hab x x'
  have hfix : F16.CoxeterSystem.geometricRepresentation cs (pelt pres (Function.update g j 1)) γ = γ := by
    rw [F18.OptApi.pelt_eq_noncommPiCoprod pres hcomm, MonoidHom.noncommPiCoprod_apply]
    refine Finset.noncommProd_induction _ _ _
      (fun x => F16.CoxeterSystem.geometricRepresentation cs x γ = γ) ?_ ?_ ?_
    · intro a b ha hb
      rw [F16.Glue.geometricRepresentation_mul_apply, hb, ha]
    · exact F16.Glue.geometricRepresentation_one_apply cs γ
    · intro k _
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self, map_one]
        exact F16.Glue.geometricRepresentation_one_apply cs γ
      · rw [Function.update_of_ne hk]
        exact iota_fix_of_ne cs χ σ pres hP hk _ hγ
  conv_lhs => rw [hg]
  rw [F50.Common.pelt_mul cs χ σ pres hP, F50.Common.pelt_mulSingle cs χ σ pres hP,
    F16.Glue.geometricRepresentation_mul_apply, hfix]

/-- an equality of two elements on the spanning roots of factor `j` extends to `V_j`. -/
theorem eq_on_span {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (pres : ParaPres B W) (j : Fin pres.r) (a b : W)
    (hab : ∀ i, F16.CoxeterSystem.geometricRepresentation cs a
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs b
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    {γ : B →₀ ℝ}
    (hγ : γ ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    F16.CoxeterSystem.geometricRepresentation cs a γ = F16.CoxeterSystem.geometricRepresentation cs b γ := by
  induction hγ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hab i
  | zero => rw [map_zero, map_zero]
  | add x z _ _ hx hz => rw [map_add, map_add, hx, hz]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

end Internal

section Exports

/-- if `(pres, π, n, g2)` satisfies (SQ), `g2'` is the tuple of `y⁻¹ p2 y` in `P'`, and every
`π'`-fixed factor `k` of `P'` lies (after `σ(y)`) in the span of a `π`-fixed factor `ρ k` of `P` ("A T-fixed factor
Q_k of the link lies in a T-fixed P_j ... -/
theorem sq_inherit {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (hP' : IsParaPres cs χ σ' pres')
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hSQ : ∀ j, π j = j → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (π' : Equiv.Perm (Fin pres'.r)) (y : W) (g2' : ∀ k, (pres'.Q k).G)
    (hg2' : pelt pres' g2' = y⁻¹ * pelt pres g2 * y)
    (ρ : Fin pres'.r → Fin pres.r) (hρ : ∀ k, π' k = k → π (ρ k) = ρ k)
    (hV : ∀ k, π' k = k → ∀ i, F16.CoxeterSystem.geometricRepresentation cs y
        (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) ∈
      Submodule.span ℝ (Set.range fun i' : (pres.Q (ρ k)).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e (ρ k) i')))) :
    ∀ k, π' k = k → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres'.iota k (g2' k))
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) =
        F16.CoxeterSystem.geometricRepresentation cs ((y⁻¹ * n * y) * (y⁻¹ * n * y))
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) := by
  intro k hk i
  have hj : π (ρ k) = ρ k := hρ k hk
  have hγ := hV k hk i
  have hβ' : F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i)) ∈
      Submodule.span ℝ (Set.range fun i' : (pres'.Q k).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i'))) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hsq : (y⁻¹ * n * y) * (y⁻¹ * n * y) = y⁻¹ * (n * n) * y := by group
  rw [← pelt_apply_span cs χ σ' pres' hP' g2' k hβ', hg2', hsq,
    F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    pelt_apply_span cs χ σ pres hP g2 (ρ k) hγ,
    eq_on_span cs pres (ρ k) _ _ (hSQ (ρ k) hj) hγ]

end Exports

end SqInherit

end F50
