/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E4A2

open F16

/--  `W_M` is
given by ANY presentation: a finite Coxeter system `cs'` on `B'` with a bicolouring `χ'`, and an injective `e : B' → B`
(its range is the set of nodes `M`) with the inherited matrix and the restricted colouring; `V_M` is the image of
`e_* = Finsupp.mapDomain e`.
(0) the inner product of `W_M` is the restriction of that of `W` to `V_M`;
(1) the form `E` of `W_M` is the restriction of the form `E` of `W` to `V_M`;
(2) for `x ∈ V_M` the vector of `x` in `W_M` (carried to `V_M` by `e_*`) is the orthogonal projection of `λ_x` to
`V_M`: it lies in `V_M` (it is an image under `e_*`) and `λ_x` minus it is orthogonal to every `y ∈ V_M`;
(3) so it has the same products as `λ_x` with all `y ∈ V_M`. -/
def UNIT_E4A2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs)
    (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    ∀ o : Bool,
    (∀ u' v' : B' →₀ ℝ,
        E1.formP M' u' v' = E1.formP M (Finsupp.mapDomain e u') (Finsupp.mapDomain e v')) ∧
    (∀ x' y' : B' →₀ ℝ,
        E1.Eform χ' o x' y' = E1.Eform χ o (Finsupp.mapDomain e x') (Finsupp.mapDomain e y')) ∧
    (∀ x' y' : B' →₀ ℝ,
        E1.formP M (E1.lamP χ o (Finsupp.mapDomain e x') - Finsupp.mapDomain e (E1.lamP χ' o x'))
          (Finsupp.mapDomain e y') = 0) ∧
    (∀ x' y' : B' →₀ ℝ,
        E1.formP M (Finsupp.mapDomain e (E1.lamP χ' o x')) (Finsupp.mapDomain e y') =
          E1.formP M (E1.lamP χ o (Finsupp.mapDomain e x')) (Finsupp.mapDomain e y'))

end E4A2

namespace HXE4A2Aux

open F16

theorem fmap {B B' : Type} {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} (e : B' → B)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (u v : B' →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.mapDomain e u) (Finsupp.mapDomain e v) =
      F16.CoxeterMatrix.geometricForm M' u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hf, hg, map_add, LinearMap.add_apply]
  | single j a =>
    have hs : Finsupp.single (e j) a = a • (simpleRoot (e j) : B →₀ ℝ) := by
      unfold F16.simpleRoot
      rw [Finsupp.smul_single_one]
    have hs' : Finsupp.single j a = a • (simpleRoot j : B' →₀ ℝ) := by
      unfold F16.simpleRoot
      rw [Finsupp.smul_single_one]
    rw [Finsupp.mapDomain_single, hs, hs', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left,
      F49.BaseApi.form_mapDomain e hM j v]

theorem formP_map {B B' : Type} {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} (e : B' → B)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (u v : B' →₀ ℝ) :
    E1.formP M' u v = E1.formP M (Finsupp.mapDomain e u) (Finsupp.mapDomain e v) := by
  unfold E1.formP
  rw [fmap e hM]

theorem formP_simple {B B' : Type} {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} (e : B' → B)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (j i : B') :
    E1.formP M' (simpleRoot j) (simpleRoot i) = E1.formP M (simpleRoot (e j)) (simpleRoot (e i)) := by
  rw [formP_map e hM]
  unfold F16.simpleRoot
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]

theorem formP_sub_left {B : Type} {M : CoxeterMatrix B} (a b c : B →₀ ℝ) :
    E1.formP M (a - b) c = E1.formP M a c - E1.formP M b c := by
  unfold E1.formP
  rw [map_sub, LinearMap.sub_apply, mul_sub]

theorem off_range {B B' : Type} (e : B' → B) (x : B' →₀ ℝ) (k : B) (hk : ∀ k' : B', e k' ≠ k) :
    Finsupp.mapDomain e x k = 0 :=
  Finsupp.mapDomain_of_notMem_range x k (by rintro ⟨k', rfl⟩; exact hk k' rfl)

theorem sum_inj {B B' : Type} [Fintype B] [Fintype B'] (e : B' → B) (he : Function.Injective e)
    (f : B → ℝ) (h0 : ∀ k : B, (∀ k' : B', e k' ≠ k) → f k = 0) :
    ∑ k : B, f k = ∑ k' : B', f (e k') := by
  symm
  exact Fintype.sum_of_injective e he (fun k' => f (e k')) f (fun k hk => h0 k (fun k' h => hk ⟨k', h⟩)) (fun _ => rfl)

end HXE4A2Aux

theorem E4A2.unitProof_E4A2 : E4A2.UNIT_E4A2 := by
  classical
  intro B W _ M _ _ cs χ B' W' _ M' _ _ cs' χ' e he hM hc o
  have hmap : ∀ u v : B' →₀ ℝ, E1.formP M' u v =
      E1.formP M (Finsupp.mapDomain e u) (Finsupp.mapDomain e v) := HXE4A2Aux.formP_map e hM
  have happ : ∀ (x : B' →₀ ℝ) (k' : B'), Finsupp.mapDomain e x (e k') = x k' :=
    fun x k' => Finsupp.mapDomain_apply_of_injective he x k'
  have hoff := HXE4A2Aux.off_range (B := B) e
  have hE : ∀ x' y' : B' →₀ ℝ,
      E1.Eform χ' o x' y' = E1.Eform χ o (Finsupp.mapDomain e x') (Finsupp.mapDomain e y') := by
    intro x' y'
    unfold E1.Eform
    congr 1
    · rw [HXE4A2Aux.sum_inj e he]
      · simp only [happ]
      · intro k hk
        rw [hoff x' k hk, zero_mul]
    · simp only [Finset.sum_filter]
      rw [HXE4A2Aux.sum_inj e he]
      · apply Finset.sum_congr rfl
        intro j' _
        rw [hc j']
        by_cases hj : χ.colour (e j') = o
        · simp only [hj, ite_true]
          rw [HXE4A2Aux.sum_inj e he]
          · apply Finset.sum_congr rfl
            intro i' _
            rw [hc i', HXE4A2Aux.formP_simple e hM, happ, happ]
          · intro i hi
            simp [hoff y' i hi]
        · simp [hj]
      · intro j hj
        simp [hoff x' j hj]
  have hL : ∀ x' y' : B' →₀ ℝ,
      E1.formP M (E1.lamP χ o (Finsupp.mapDomain e x')) (Finsupp.mapDomain e y') =
        E1.formP M (Finsupp.mapDomain e (E1.lamP χ' o x')) (Finsupp.mapDomain e y') := by
    intro x' y'
    rw [← hmap, HXE1Aux.lamPair χ, HXE1Aux.lamPair χ']
    rw [HXE4A2Aux.sum_inj e he]
    · apply Finset.sum_congr rfl
      intro k' _
      rw [hc k', happ, happ]
    · intro k hk
      rw [hoff x' k hk]
      simp
  refine ⟨hmap, hE, ?_, fun x' y' => (hL x' y').symm⟩
  intro x' y'
  rw [HXE4A2Aux.formP_sub_left, hL, sub_self]
