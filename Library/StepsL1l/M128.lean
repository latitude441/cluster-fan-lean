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
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Library.Base010.Main
public import Library.Base010.Links
public import Library.StepsL1l.M048
public import Library.StepsL1l.M127

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ZVV0Aux

open L40MS L40VVQ

private abbrev Plus (l : List ℕ) := VVx l.length 0 0 (rk l [] [] + 1)
private abbrev Minus (l : List ℕ) := VVx 0 l.length 0 (rk [] l [] + 1)
abbrev Label (l : List ℕ) := Fin l.length → Option Bool
abbrev Total {l : List ℕ} (A : Label l) := ∀ i, (A i).isSome = true

def swap {a b c m n : ℕ} (h : m = n) : VVx a b c m → VVx b a c n
  | .N (.F A U) => .N (.T A U)
  | .N (.T A U) => .N (.F A U)
  | .N (.D A U B V) => .N (.D B V A U)
  | .C i I => .C (Fin.cast h i) I

theorem swap_twice {a b c m n : ℕ} (h : m = n) (x : VVx a b c m) :
    swap h.symm (swap h x) = x := by
  subst n
  cases x with
  | N v => cases v <;> rfl
  | C i I => rfl

private theorem rankEq (l : List ℕ) : rk l [] [] + 1 = rk [] l [] + 1 := by
  simp [rk]

theorem evenRank {l : List ℕ} (h : L40ZV0.IsZV0Row l) : l.sum % 2 = 0 := by
  simpa [h.2.1] using BASEMSAux.sum_parity l 1 h.1

private theorem size0 (U : Fin 0 → Option Bool) : lsize [] U = 0 := by
  simp [lsize]

private theorem cap_invalid (p n : List ℕ) (i : Fin (rk p n [] + 1))
    (I : Fin 0 → Option (Bool × Bool)) : VVx.C i I ∉ qverts p n [] := by
  simp [qverts, L40VVQ.isVx, beta, capU]

theorem valid {l : List ℕ} (h : L40ZV0.IsZV0Row l) (x : Plus l) :
    swap (rankEq l) x ∈ qverts [] l [] ↔ x ∈ qverts l [] [] := by
  have he := evenRank h
  cases x with
  | C i I => exact iff_of_false (cap_invalid [] l _ I) (cap_invalid l [] i I)
  | N v =>
    simp only [qverts, Finset.mem_filter, Finset.mem_univ, true_and]
    cases v with
    | F A U =>
      simp only [swap, L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq,
        levF, levT, size0, rk, List.sum_nil, Nat.zero_add, Nat.add_zero]
      omega
    | T A U =>
      simp [swap, L40VVQ.isVx, levF, levT, size0]
    | D A U B V =>
      by_cases ht : ∀ i, (A i).isSome = true
      · have hs := BASEMSAux.total_size l A ht
        simp only [swap, L40VVQ.isVx, Bool.and_eq_true, decide_eq_true_eq]
        simp [L40VVQ.qv, tau, rk, size0, ht, hs, he]
      · simp [swap, L40VVQ.isVx, ht]

private def emptyLabel : Fin 0 → Option Bool := Fin.elim0
abbrev cut (l : List ℕ) (A : Label l) : Plus l := .N (.F A emptyLabel)
private abbrev topV (l : List ℕ) (A : Label l) : Plus l :=
  .N (.D A emptyLabel emptyLabel emptyLabel)

theorem shapes {l : List ℕ} (x : Plus l) (hx : x ∈ qverts l [] []) :
    (∃ A, x = cut l A ∧ lsize l A + 1 ≤ l.sum) ∨
    (∃ A, x = topV l A ∧ Total (l := l) A) := by
  cases x with
  | C i I => exact (cap_invalid l [] i I hx).elim
  | N v =>
    cases v with
    | F A U =>
      refine Or.inl ⟨A, ?_, ?_⟩
      · rw [Subsingleton.elim U emptyLabel]
      · unfold qverts at hx
        have hv : L40VVQ.isVx l [] [] (.N (.F A U)) = true :=
          (Finset.mem_filter.mp hx).2
        simp only [L40VVQ.isVx, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hb := hv.2
        simp [levF, rk, size0] at hb
        omega
    | T A U => simp [qverts, L40VVQ.isVx, levT, size0] at hx
    | D A U B V =>
      refine Or.inr ⟨A, ?_, ?_⟩
      · rw [Subsingleton.elim U emptyLabel, Subsingleton.elim B emptyLabel,
            Subsingleton.elim V emptyLabel]
      · simp [qverts, L40VVQ.isVx] at hx
        exact hx.1

theorem edges {l : List ℕ} (x : Plus l) (hx : x ∈ qverts l [] [])
    (y : Plus l) (hy : y ∈ qverts l [] []) :
    qadj [] l [] (swap (rankEq l) x) (swap (rankEq l) y) = true ↔
      qadj l [] [] x y = true := by
  rcases shapes x hx with ⟨A, rfl, ha⟩ | ⟨A, rfl, ha⟩ <;>
    rcases shapes y hy with ⟨B, rfl, hb⟩ | ⟨B, rfl, hb⟩
  · rfl
  · simp [swap, qadj, L40VVQ.rule, levT, levF, tau, rk, size0,
      BASEMSAux.total_size l B hb, ha]
  · simp [swap, qadj, L40VVQ.rule, levT, levF, tau, rk, size0,
      BASEMSAux.total_size l A ha, hb]
  · simp [swap, qadj, L40VVQ.rule, tau, rk, size0,
      BASEMSAux.total_size l A ha, BASEMSAux.total_size l B hb]

theorem mirror {l : List ℕ} (h : L40ZV0.IsZV0Row l) :
    CMADMAux.CMdim (QVV [] l []) ((l.length / 2 : ℕ) : ℤ) := by
  have hr : L40VV0.IsVV0Row l [] := ⟨h.1, by simp, h.2.1, h.2.2.1⟩
  have hp : CMADMAux.CMdim (QVV l [] []) ((l.length / 2 : ℕ) : ℤ) := by
    simpa [CMADMAux.CMdim] using unitProof_VVQ0 l [] hr
  rw [VVQAux.Q_eq_flag] at hp ⊢
  let : Nonempty (Plus l) := ⟨cut l (fun _ => none)⟩
  apply VVQAux.flag_chart (swap (rankEq l)) _ _ _ hp
  · intro x
    constructor
    · intro hx
      let y : Plus l := swap (rankEq l).symm x
      have hxy : swap (rankEq l) y = x := swap_twice (rankEq l).symm x
      exact ⟨y, (valid h y).mp (hxy ▸ hx), hxy⟩
    · rintro ⟨y, hy, rfl⟩
      exact (valid h y).mpr hy
  · intro y _ z _ eq
    simpa only [swap_twice] using congrArg (swap (rankEq l).symm) eq
  · intro x hx y hy _
    exact edges x hx y hy

end ZVV0Aux

theorem unitProof_ZVV0 : L40ZV0.ZVV0 := by
  intro l h
  exact ZVV0Aux.mirror h
