/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue
public import Library.Base022.Defs
public import Library.Base022.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

namespace Line

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B(α_k, c_X) = 0` for a node `k ∈ orthNodes M x`: `c_X` is a sum of `α_{x l}`, each orthogonal to `α_k`
(`M k (x l) = 2`). -/
theorem form_simpleRoot_cX_of_mem {n : ℕ} (x : Fin n → B) {k : B} (hk : k ∈ orthNodes M x) :
    CoxeterMatrix.geometricForm M (simpleRoot k) (cX x) = 0 := by
  rw [Glue.cX_eq_sum, map_sum]
  apply Finset.sum_eq_zero
  intro l _
  exact Glue.geometricForm_simpleRoot_of_eq_two (((Glue.mem_orthNodes_iff x k).1 hk).2 l)

/-- Each `s_k`, `k ∈ orthNodes M x`, fixes `c_X` (`σ(s_k) v = v - 2 B(α_k, v) α_k`). -/
theorem simple_apply_cX_of_mem (cs : CoxeterSystem M W) {n : ℕ} (x : Fin n → B) {k : B}
    (hk : k ∈ orthNodes M x) :
    CoxeterSystem.geometricRepresentation cs (cs.simple k) (cX x) = cX x := by
  rw [Glue.geometricRepresentation_simple_apply, form_simpleRoot_cX_of_mem x hk, mul_zero, zero_smul,
    sub_zero]

/-- Every `g ∈ W_J`, `J = orthNodes M x`, fixes `c_X` (closure induction over the generators `s_k`, `k ∈ J`;
no finiteness). -/
theorem apply_cX_of_mem_parabolic (cs : CoxeterSystem M W) {n : ℕ} (x : Fin n → B) {g : W}
    (hg : g ∈ parabolic cs (orthNodes M x)) :
    CoxeterSystem.geometricRepresentation cs g (cX x) = cX x := by
  rw [Glue.parabolic_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    exact simple_apply_cX_of_mem cs x hk
  | one => exact Glue.geometricRepresentation_one_apply cs _
  | mul a b _ _ ha hb => rw [Glue.geometricRepresentation_mul_apply, hb, ha]
  | inv a _ ha =>
    calc CoxeterSystem.geometricRepresentation cs a⁻¹ (cX x)
        = CoxeterSystem.geometricRepresentation cs a⁻¹
            (CoxeterSystem.geometricRepresentation cs a (cX x)) := by rw [ha]
      _ = cX x := Glue.geometricRepresentation_inv_apply_apply cs a (cX x)

/-- The four elements `u g`, `g u`, `u' g`, `g u'` map `c_X` to `-c_X` when `u` and `u'` do and `g` fixes `c_X`. -/
theorem four_apply_cX (cs : CoxeterSystem M W) {n : ℕ} (x : Fin n → B) {u u' g : W}
    (hu : CoxeterSystem.geometricRepresentation cs u (cX x) = -cX x)
    (hu' : CoxeterSystem.geometricRepresentation cs u' (cX x) = -cX x)
    (hg : CoxeterSystem.geometricRepresentation cs g (cX x) = cX x) :
    ∀ w' ∈ ({u * g, g * u, u' * g, g * u'} : Set W),
      CoxeterSystem.geometricRepresentation cs w' (cX x) = -cX x := by
  intro w' hw'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
  rcases hw' with rfl | rfl | rfl | rfl
  · rw [Glue.geometricRepresentation_mul_apply, hg, hu]
  · rw [Glue.geometricRepresentation_mul_apply, hu, map_neg, hg]
  · rw [Glue.geometricRepresentation_mul_apply, hg, hu']
  · rw [Glue.geometricRepresentation_mul_apply, hu', map_neg, hg]

/-- `line_contain`'s first conjunct for a chain of any length `n = 2 * (q + 1) - 1` (variable length, so that
`subst` turns `Fin n` into `Fin (2 * (q + 1) - 1)` without rewriting inside a `Fin` type). -/
theorem lineOdd_aux (cs : CoxeterSystem M W) (q n : ℕ) (hn : n = 2 * (q + 1) - 1) (x : Fin n → B)
    (hx : IsLabel3Path M x) {g : W} (hg : g ∈ parabolic cs (orthNodes M x)) :
    ∀ w' ∈ ({cs.wordProd (List.ofFn x) * g, g * cs.wordProd (List.ofFn x),
        cs.wordProd (List.ofFn x).reverse * g, g * cs.wordProd (List.ofFn x).reverse} : Set W),
      CoxeterSystem.geometricRepresentation cs w' (cX x) = -cX x := by
  subst hn
  obtain ⟨hu, hu'⟩ := Glue.resU_line_linear cs (j := q + 1) (by omega) x hx
  exact four_apply_cX cs x hu hu' (apply_cX_of_mem_parabolic cs x hg)

end Internal

section LINE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness),
every `j ≥ 1`, every simple-bond path `x 0, …, x (2 j - 2)` (`IsLabel3Path`; the odd chain) and every `g` in the
standard parabolic subgroup `W_J`, `J = orthNodes M x` (the nodes off the chain orthogonal to all of it): Not stated: -/
theorem line_contain (cs : CoxeterSystem M W) {j : ℕ} (hj : 1 ≤ j) (x : Fin (2 * j - 1) → B)
    (hx : IsLabel3Path M x) {g : W} (hg : g ∈ parabolic cs (orthNodes M x)) :
    ∀ w' ∈ ({cs.wordProd (List.ofFn x) * g, g * cs.wordProd (List.ofFn x),
        cs.wordProd (List.ofFn x).reverse * g, g * cs.wordProd (List.ofFn x).reverse} : Set W),
      CoxeterSystem.geometricRepresentation cs w' (cX x) = -cX x ∧
        ∀ t : ℝ, CoxeterSystem.geometricRepresentation cs w' (t • cX x) = -(t • cX x) := by
  intro w' hw'
  have key : CoxeterSystem.geometricRepresentation cs w' (cX x) = -cX x := by
    obtain ⟨hu, hu'⟩ := Glue.resU_line_linear cs hj x hx
    exact four_apply_cX cs x hu hu' (apply_cX_of_mem_parabolic cs x hg) w' hw'
  refine ⟨key, fun t => ?_⟩
  rw [map_smul, key, smul_neg]

/-- transport `x : Fin (2 * q + 1) → B` to `Fin (2 * (q + 1) - 1)`, e.g. by a lemma quantified over
`n` with `n = 2 * (q + 1) - 1` and `subst`, or `Fin.cast` with `List.ofFn` / `cX` / `orthNodes` invariance. -/
theorem lineOdd (cs : CoxeterSystem M W) : Defs.LineOdd cs := by
  intro q x hx g hg
  exact lineOdd_aux cs q (2 * q + 1) (by omega) x hx hg

end LINE

end Line

end F22
