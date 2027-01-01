/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.Base016.Basic
public import Library.Base044.Vert
public import Library.Base044.SLift
public import Library.Base044.RLift
public import Library.Base044.OptApi
public import Library.StepsL1l.M073

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM9VEC

open DNM9

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- `dM n i j = 3` for two distinct nodes on a path edge or on the fork edge. -/
theorem dM_three {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (hc : (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)) : dM n i j = 3 := by
  rw [dM, ite_eq_right hij, ite_eq_left hc]

theorem adj_three {n : ℕ} {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) {i j : Fin n} (hij : i ≠ j)
    (h3 : dM n i j = 3) : (F16.coxeterGraph M).Adj i j := by
  rw [F16.coxeterGraph, SimpleGraph.fromRel_adj]
  refine ⟨hij, Or.inl ?_⟩
  show M.M i j ≠ 2
  rw [hM i j, h3]
  decide

theorem reach_zero {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) (j : Fin n) :
    (F16.coxeterGraph M).Reachable ⟨0, by omega⟩ j := by
  have path : ∀ k : ℕ, ∀ hk : k + 2 ≤ n,
      (F16.coxeterGraph M).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ :=
        fun h => absurd (congrArg Fin.val h) (by show k ≠ k + 1; omega)
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (adj_three hM hne (dM_three _ _ hne (Or.inl ⟨rfl, hk⟩))))
  by_cases hj : j.val + 2 ≤ n
  · exact path j.val hj
  · have hj' : j.val + 1 = n := by omega
    have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ j :=
      fun h => absurd (congrArg Fin.val h) (by show n - 3 ≠ j.val; omega)
    exact (path (n - 3) (by omega)).trans (SimpleGraph.Adj.reachable
      (adj_three hM hne (dM_three _ _ hne (Or.inr (Or.inr (Or.inl ⟨by show n - 3 + 3 = n; omega, hj'⟩))))))

theorem irr_D {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) : F16.IsIrreducible M := by
  unfold F16.IsIrreducible
  exact ⟨⟨⟨0, by omega⟩⟩,
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, reach_zero hn hM⟩⟩

/-- **VEC, proved.** -/
theorem vec : VEC := by
  intro n hn W _ _ M cs hM χ F s hs v hv
  have hvv : v ∈ F16.verts (F16.cpf cs χ) := F44.Vert.mem_verts_of_mem_face cs χ hs hv
  have hra : v.root ∈ F16.aPos cs := ((F44.Vert.mem_verts_cpf cs χ v).1 hvv).1
  cases F with
  | S =>
    show F16.Sx χ v = (⟨F16.Sphi χ v.root, sgS χ v.root • v.pt⟩ : F16.CPFVtx (Fin n))
    rw [F44.SLift.slift cs χ v hvv]
    congr 1
    unfold sgS
    split_ifs <;> simp
  | SR =>
    show F16.SRx χ v = (⟨F16.Sphi χ (F16.Rphi χ v.root),
      (sgR χ v.root * sgS χ (F16.Rphi χ v.root)) • v.pt⟩ : F16.CPFVtx (Fin n))
    rw [(F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs (irr_D hn hM) χ) v hvv).2]
    congr 1
    have hw := F44.RLift.rphi_eq_neg_white_iff cs χ hra
    have hd := F44.RLift.not_white_and_negBlack χ (a := v.root)
    unfold sgR sgS
    by_cases hb : ∃ i, χ.colour i = true ∧ v.root = -F16.simpleRoot i
    · have hnw : ¬ ∃ i, χ.colour i = false ∧ v.root = F16.simpleRoot i := fun h => hd ⟨h, hb⟩
      have hnq : ¬ ∃ i, χ.colour i = false ∧ F16.Rphi χ v.root = -F16.simpleRoot i :=
        fun h => hnw (hw.1 h)
      rw [ite_eq_left hb, ite_eq_left (show (∃ i, χ.colour i = false ∧ v.root = F16.simpleRoot i) ∨
        (∃ i, χ.colour i = true ∧ v.root = -F16.simpleRoot i) from Or.inr hb), ite_eq_right hnq]
      simp
    · by_cases hwh : ∃ i, χ.colour i = false ∧ v.root = F16.simpleRoot i
      · rw [ite_eq_right hb, ite_eq_left (show (∃ i, χ.colour i = false ∧ v.root = F16.simpleRoot i) ∨
          (∃ i, χ.colour i = true ∧ v.root = -F16.simpleRoot i) from Or.inl hwh), ite_eq_left (hw.2 hwh)]
        simp
      · rw [ite_eq_right hb, ite_eq_right (show ¬((∃ i, χ.colour i = false ∧ v.root = F16.simpleRoot i) ∨
          (∃ i, χ.colour i = true ∧ v.root = -F16.simpleRoot i)) from fun h => h.elim hwh hb),
          ite_eq_right (fun h => hwh (hw.1 h))]
        simp

end DNM9VEC

theorem unitProof_VEC : DNM9.VEC := DNM9VEC.vec
