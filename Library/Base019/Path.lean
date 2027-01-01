/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue
public import Library.Base019.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

namespace Path

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The first `n` nodes of a label-3 path with `n + 1` nodes form a label-3 path. -/
theorem isLabel3Path_castSucc {n : ℕ} {p : Fin (n + 1) → B} (hp : IsLabel3Path M p) :
    IsLabel3Path M (fun i : Fin n => p (Fin.castSucc i)) := by
  obtain ⟨hinj, h3, h2⟩ := hp
  refine ⟨fun a b h => Fin.castSucc_injective n (hinj h), fun k l h => h3 _ _ h,
    fun k l hkl h1 h1' => h2 _ _ (fun h => hkl (Fin.castSucc_injective n h)) h1 h1'⟩

/-- Along a label-3 path `p : Fin (n + 2) → B`: `B(α_{p (n+1)}, α_{p 0} + ⋯ + α_{p n}) = -1/2` (only the
neighbour `p n` contributes, `gram_of_isLabel3Path`). -/
theorem geometricForm_last_sum {n : ℕ} {p : Fin (n + 1 + 1) → B} (hp : IsLabel3Path M p) :
    CoxeterMatrix.geometricForm M (simpleRoot (p (Fin.last (n + 1))))
        (∑ s : Fin (n + 1), simpleRoot (p (Fin.castSucc s))) = -(1 / 2) := by
  rw [map_sum, Fintype.sum_eq_single (Fin.last n)]
  · rw [Glue.gram_of_isLabel3Path hp, Fin.val_last, Fin.val_castSucc, Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_left (Or.inr rfl)]
  · intro s hs
    rw [Glue.gram_of_isLabel3Path hp, Fin.val_last, Fin.val_castSucc]
    have hs' : (s : ℕ) < n := by
      have h1 := s.isLt
      have h2 : (s : ℕ) ≠ n := fun h => hs (Fin.ext (by rw [h, Fin.val_last]))
      omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `σ(s_{p n} ⋯ s_{p 1}) α_{p 0} = α_{p 0} + ⋯ + α_{p n}` for every label-3 path `p : Fin (n + 1) → B`
(induction on `n`; every Coxeter system). -/
theorem wordProd_apply_aux (cs : CoxeterSystem M W) (n : ℕ) :
    ∀ (p : Fin (n + 1) → B), IsLabel3Path M p →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (List.ofFn p).tail.reverse)
          (simpleRoot (p 0)) = ∑ s, simpleRoot (p s) := by
  induction n with
  | zero =>
    intro p _
    rw [List.ofFn_succ, List.ofFn_zero, List.tail_cons, List.reverse_nil, CoxeterSystem.wordProd_nil,
      Glue.geometricRepresentation_one_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  | succ n ih =>
    intro p hp
    have key := ih (fun i => p (Fin.castSucc i)) (isLabel3Path_castSucc hp)
    simp only [Fin.castSucc_zero] at key
    have hne : List.ofFn (fun i : Fin (n + 1) => p (Fin.castSucc i)) ≠ [] := by
      rw [List.ofFn_succ]
      exact List.cons_ne_nil _ _
    rw [List.ofFn_succ_last, List.tail_append_of_ne_nil hne, List.reverse_concat',
      CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply, key,
      Glue.geometricRepresentation_simple_apply, geometricForm_last_sum hp,
      Fin.sum_univ_castSucc (fun s => simpleRoot (p s))]
    rw [show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul, sub_neg_eq_add]

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(s_{p (m - 1)} ⋯ s_{p 1}) α_{p 0}` is
`α_{p 0} + ⋯ + α_{p (m - 1)}` (induction on `m`). -/
theorem wP_apply (cs : CoxeterSystem M W) {q : ℕ} (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) :
    Defs.WPFacts cs p := by
  exact wordProd_apply_aux cs (2 * q + 1) p hp

end Exports

end Path

end F19
