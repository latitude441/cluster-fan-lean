/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace SubApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- The simple reflections `s_{e k}` satisfy the relations of `M'` (inherited matrix). -/
theorem isLiftable_sub {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {B' : Type}
    (M' : CoxeterMatrix B') (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) :
    M'.IsLiftable (fun k => cs.simple (e k)) := by
  intro k l
  rw [hM k l]
  exact cs.simple_mul_simple_pow (e k) (e l)

/-- The lifted homomorphism intertwines the geometric representations through `mapDomain e`. -/
theorem lift_intertwine {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {B' : Type}
    (M' : CoxeterMatrix B') (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) (u : M'.Group)
    (v : B' →₀ ℝ) :
    Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation M'.toCoxeterSystem u v) =
      F16.CoxeterSystem.geometricRepresentation cs
        (M'.toCoxeterSystem.lift ⟨fun k => cs.simple (e k), isLiftable_sub cs M' e hM⟩ u)
        (Finsupp.mapDomain e v) := by
  revert v
  refine M'.toCoxeterSystem.simple_induction (p := fun u => ∀ v : B' →₀ ℝ,
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation M'.toCoxeterSystem u v) =
      F16.CoxeterSystem.geometricRepresentation cs
        (M'.toCoxeterSystem.lift ⟨fun k => cs.simple (e k), isLiftable_sub cs M' e hM⟩ u)
        (Finsupp.mapDomain e v)) u ?_ ?_ ?_
  · intro i v
    rw [CoxeterSystem.lift_apply_simple]
    exact F47.ResApi.simple_transfer M'.toCoxeterSystem cs e hM i v
  · intro v
    rw [F16.Glue.geometricRepresentation_one_apply, MonoidHom.map_one, F16.Glue.geometricRepresentation_one_apply]
  · intro u1 u2 h1 h2 v
    rw [F16.Glue.geometricRepresentation_mul_apply, MonoidHom.map_mul,
      F16.Glue.geometricRepresentation_mul_apply, h1, h2]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- **A Coxeter matrix restricted to a set of indices.** -/
theorem exists_sub_matrix (J : Set B) : ∃ M' : CoxeterMatrix J, ∀ k l : J, M' k l = M k l := by
  refine ⟨{ M := Matrix.of fun k l : J => M k l, isSymm := ?_, diagonal := ?_, off_diagonal := ?_ },
    fun _ _ => rfl⟩
  · exact Matrix.IsSymm.ext fun k l => M.symmetric l k
  · intro k; exact M.diagonal k
  · intro k l h; exact M.off_diagonal k l (fun e => h (Subtype.ext e))

/-- **A sub-diagram of a finite Coxeter system presents a finite group**: Mathlib's presented Coxeter group
`M'.Group` is finite when `M'` is `M` on the image of an injective index map (it embeds in `W` as the standard
parabolic subgroup). -/
theorem finite_sub_group [Fintype B] [Finite W] (cs : CoxeterSystem M W) {B' : Type} (M' : CoxeterMatrix B')
    (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l)) : Finite M'.Group := by
  refine Finite.of_injective (M'.toCoxeterSystem.lift ⟨fun k => cs.simple (e k), isLiftable_sub cs M' e hM⟩)
    ?_
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro u hu
  rw [MonoidHom.mem_ker] at hu
  rw [Subgroup.mem_bot]
  apply F16.Glue.geometricRepresentation_injective M'.toCoxeterSystem
  rw [map_one]
  apply LinearMap.ext
  intro v
  apply Finsupp.mapDomain_injective he
  rw [lift_intertwine cs M' e hM u v, hu, F16.Glue.geometricRepresentation_one_apply]
  rfl

/-- **The restricted colouring** is a bicolouring of Mathlib's presented system `M'.toCoxeterSystem`. -/
theorem exists_sub_bicolouring [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {B' : Type}
    (M' : CoxeterMatrix B') (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∃ χ' : Bicolouring M'.toCoxeterSystem, ∀ k, χ'.colour k = χ.colour (e k) := by
  refine ⟨⟨fun k => χ.colour (e k), fun k l hkl => ?_⟩, fun _ => rfl⟩
  by_cases h : k = l
  · subst h; exact Commute.refl _
  · have h2 : M (e k) (e l) = 2 := F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ (fun x => h (he x)) hkl
    exact F16.Opt.commute_simple_of_eq_two M'.toCoxeterSystem ((hM k l).trans h2)

end Exports

end SubApi

end F51
