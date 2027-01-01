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

namespace FZ

/-! ### Max algebra -/

section MaxAlg

theorem max_max_zero_of_le {a b : ℝ} (h : a ≤ max b 0) : max (max a b) 0 = max b 0 := by
  apply le_antisymm
  · exact max_le (max_le h (le_max_left _ _)) (le_max_right _ _)
  · exact max_le_max (le_max_right _ _) le_rfl

theorem max_max_zero_of_le' {a b : ℝ} (h : a ≤ max b 0) : max (max b a) 0 = max b 0 := by
  rw [max_comm b a]
  exact max_max_zero_of_le h

end MaxAlg

/-! ### The form `⟨⟨u, v⟩⟩ = ∑ ε(i) u_i v_i` -/

section Eps

variable {B : Type*} [Fintype B]

theorem epsForm_comm (c : B → Bool) (u v : B →₀ ℝ) : epsForm c u v = epsForm c v u := by
  unfold epsForm
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem epsForm_neg_left (c : B → Bool) (u v : B →₀ ℝ) : epsForm c (-u) v = -epsForm c u v := by
  unfold epsForm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.neg_apply]
  ring

theorem epsForm_simpleRoot_left (c : B → Bool) (i : B) (v : B →₀ ℝ) :
    epsForm c (simpleRoot i) v = (if c i then (1 : ℝ) else -1) * v i := by
  unfold epsForm
  rw [Fintype.sum_eq_single i]
  · rw [Glue.simpleRoot_apply_self, mul_one]
  · intro j hj
    rw [Glue.simpleRoot_apply_of_ne hj, mul_zero, zero_mul]

theorem epsForm_neg_simpleRoot_left (c : B → Bool) (i : B) (v : B →₀ ℝ) :
    epsForm c (-simpleRoot i) v = -((if c i then (1 : ℝ) else -1) * v i) := by
  rw [epsForm_neg_left, epsForm_simpleRoot_left]

end Eps

/-! ### `Φ≥-1 = Φ⁺ ∪ (-Π)` -/

section Apr

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem mem_aprRoots_iff {β : B →₀ ℝ} :
    β ∈ aprRoots cs ↔ β ∈ positiveRoots cs ∨ ∃ k, β = -simpleRoot k := by
  unfold aprRoots
  rw [Set.mem_union, Set.mem_range]
  constructor
  · rintro (h | ⟨k, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, rfl⟩
  · rintro (h | ⟨k, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, rfl⟩

theorem neg_simpleRoot_mem_aprRoots (k : B) : -simpleRoot k ∈ aprRoots cs :=
  (mem_aprRoots_iff cs).2 (Or.inr ⟨k, rfl⟩)

theorem mem_aprRoots_of_mem_positiveRoots {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) : β ∈ aprRoots cs :=
  (mem_aprRoots_iff cs).2 (Or.inl hβ)

end Apr

/-! ### `τ_e` on `-Π`, coordinates of `τ_e`, the key inequality -/

section Tau

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} [Fintype B]
  (cs : CoxeterSystem M W) (c : B → Bool)

/-- `σ(t_e) α_k = -α_k` for `c k = e` (the formula (C) and the independence of the colour class `e`). -/
theorem tElt_apply_simpleRoot (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) {e : Bool} {k : B} (hk : c k = e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) (simpleRoot k) = -simpleRoot k := by
  ext j
  rw [hT.1 e (simpleRoot k) j, Finsupp.neg_apply]
  by_cases hj : j = k
  · subst hj
    rw [ite_eq_left hk, Glue.simpleRoot_apply_self, Glue.geometricForm_simpleRoot_self]
    norm_num
  · rw [Glue.simpleRoot_apply_of_ne hj, neg_zero]
    by_cases hje : c j = e
    · rw [ite_eq_left hje, Glue.geometricForm_simpleRoot_of_colour_eq hc hj (hje.trans hk.symm)]
      ring
    · rw [ite_eq_right hje]

/-- `τ_e(-α_k) = α_k` for `c k = e`. -/
theorem tau_neg_simpleRoot_of_eq (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) {e : Bool} {k : B} (hk : c k = e) :
    tau cs c e (-simpleRoot k) = simpleRoot k := by
  rw [(hA e).2.2 (-simpleRoot k) (Or.inr ⟨k, hk, rfl⟩), map_neg, tElt_apply_simpleRoot cs c hc hT hk,
    neg_neg]

/-- `τ_e(-α_k) = -α_k` for `c k ≠ e`. -/
theorem tau_neg_simpleRoot_of_ne {e : Bool} {k : B} (hk : c k ≠ e) :
    tau cs c e (-simpleRoot k) = -simpleRoot k := by
  rw [tau, ite_eq_left ⟨k, hk, rfl⟩]

/-- `τ_e` does not change the coordinates of colour `≠ e` (both branches of `tau`). -/
theorem tau_apply_of_ne (hT : Defs.TProdFacts cs c) {e : Bool} (α : B →₀ ℝ) {j : B} (hj : c j ≠ e) :
    tau cs c e α j = α j := by
  rw [tau]
  split_ifs with h
  · rfl
  · rw [hT.1 e α j, ite_eq_right hj]

/-- The key inequality: for `c i = e` and `β ∈ Φ≥-1`, `-(τ_e β)_i ≤ max (β_i, 0)` ((SP) for `β ∈ Φ⁺ \ {α_i}`). -/
theorem neg_tau_apply_le (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) {e : Bool} {i : B} (hi : c i = e)
    {β : B →₀ ℝ} (hβ : β ∈ aprRoots cs) : -(tau cs c e β i) ≤ max (β i) 0 := by
  rcases (mem_aprRoots_iff cs).1 hβ with hβ | ⟨k, rfl⟩
  · rw [(hA e).2.2 β (Or.inl hβ), hT.1 e β i, ite_eq_left hi]
    by_cases hβi : β = simpleRoot i
    · subst hβi
      rw [Glue.simpleRoot_apply_self, Glue.geometricForm_simpleRoot_self]
      have h0 : (1 : ℝ) ≤ max 1 0 := le_max_left _ _
      linarith
    · have h := (Glue.simple_apply_mem_positiveRoots cs i hβ hβi).1.2 i
      rw [Glue.simple_apply_apply_self] at h
      have h0 : (0 : ℝ) ≤ max (β i) 0 := le_max_right _ _
      linarith
  · have h0 : (0 : ℝ) ≤ max ((-simpleRoot k) i) 0 := le_max_right _ _
    by_cases hk : c k = e
    · rw [tau_neg_simpleRoot_of_eq cs c hc hT hA hk]
      have h1 : 0 ≤ simpleRoot k i := Glue.isNonneg_simpleRoot k i
      linarith
    · rw [tau_neg_simpleRoot_of_ne cs c hk]
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finsupp.neg_apply, Glue.simpleRoot_apply_of_ne hik]
      norm_num

end Tau

section D

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} [Fintype B]
  (cs : CoxeterSystem M W) (c : B → Bool)

/-- `D` is symmetric. -/
theorem fzD_comm (α β : B →₀ ℝ) : fzD cs c α β = fzD cs c β α := by
  unfold fzD
  rw [epsForm_comm c α (tau cs c true β), epsForm_comm c (tau cs c true α) β,
    max_comm (epsForm c (tau cs c true β) α)]

theorem fzDm_comm (α β : B →₀ ℝ) :
    max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 =
      max (max (-epsForm c (tau cs c false β) α) (-epsForm c β (tau cs c false α))) 0 := by
  rw [epsForm_comm c (tau cs c false α) β, epsForm_comm c α (tau cs c false β),
    max_comm (-epsForm c β (tau cs c false α))]

/-- `D(-α_i, β) = max (β_i, 0)` on `Φ≥-1`. -/
theorem fzD_neg_simpleRoot (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ aprRoots cs) : fzD cs c (-simpleRoot i) β = max (β i) 0 := by
  unfold fzD
  by_cases hci : c i = true
  · rw [tau_neg_simpleRoot_of_eq cs c hc hT hA hci, epsForm_neg_simpleRoot_left, epsForm_simpleRoot_left,
      ite_eq_left hci, one_mul, one_mul]
    exact max_max_zero_of_le (neg_tau_apply_le cs c hc hT hA hci hβ)
  · rw [tau_neg_simpleRoot_of_ne cs c hci, epsForm_neg_simpleRoot_left, epsForm_neg_simpleRoot_left,
      tau_apply_of_ne cs c hT β hci, ite_eq_right hci, max_self]
    rw [show -((-1 : ℝ) * β i) = β i by ring]

theorem fzDm_neg_simpleRoot (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ aprRoots cs) :
    max (max (-epsForm c (tau cs c false (-simpleRoot i)) β)
        (-epsForm c (-simpleRoot i) (tau cs c false β))) 0 = max (β i) 0 := by
  by_cases hci : c i = true
  · have hne : c i ≠ false := by simp [hci]
    rw [tau_neg_simpleRoot_of_ne cs c hne, epsForm_neg_simpleRoot_left, epsForm_neg_simpleRoot_left,
      tau_apply_of_ne cs c hT β hne, ite_eq_left hci, one_mul, neg_neg, max_self]
  · have hf : c i = false := by simpa using hci
    rw [tau_neg_simpleRoot_of_eq cs c hc hT hA hf, epsForm_simpleRoot_left, epsForm_neg_simpleRoot_left,
      ite_eq_right hci, neg_neg]
    rw [show -((-1 : ℝ) * β i) = β i by ring,
      show (-1 : ℝ) * tau cs c false β i = -(tau cs c false β i) by ring]
    exact max_max_zero_of_le' (neg_tau_apply_le cs c hc hT hA hf hβ)

theorem fzD_pos_pos (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) {α β : B →₀ ℝ}
    (hα : α ∈ positiveRoots cs) (hβ : β ∈ positiveRoots cs) :
    fzD cs c α β =
      max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 := by
  unfold fzD
  rw [(hA true).2.2 α (Or.inl hα), (hA true).2.2 β (Or.inl hβ), (hA false).2.2 α (Or.inl hα),
    (hA false).2.2 β (Or.inl hβ)]
  have h1 := hB true α β
  have h2 := hB true β α
  rw [Bool.not_true] at h1 h2
  rw [h1, epsForm_comm c (CoxeterSystem.geometricRepresentation cs (tElt cs c true) α) β, h2,
    epsForm_comm c (CoxeterSystem.geometricRepresentation cs (tElt cs c false) β) α]

theorem fzD_eq (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) {α β : B →₀ ℝ}
    (hα : α ∈ aprRoots cs) (hβ : β ∈ aprRoots cs) :
    fzD cs c α β =
      max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 := by
  rcases (mem_aprRoots_iff cs).1 hα with hα' | ⟨i, rfl⟩
  · rcases (mem_aprRoots_iff cs).1 hβ with hβ' | ⟨j, rfl⟩
    · exact fzD_pos_pos cs c hA hB hα' hβ'
    · rw [fzD_comm, fzD_neg_simpleRoot cs c hc hT hA j hα, fzDm_comm,
        fzDm_neg_simpleRoot cs c hc hT hA j hα]
  · rw [fzD_neg_simpleRoot cs c hc hT hA i hβ, fzDm_neg_simpleRoot cs c hc hT hA i hβ]

/-- `D(τ_e α, τ_e β) = D(α, β)` on `Φ≥-1` (`e = true` from the involution `τ₊`). -/
theorem fzD_tau (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) (e : Bool)
    {α β : B →₀ ℝ} (hα : α ∈ aprRoots cs) (hβ : β ∈ aprRoots cs) :
    fzD cs c (tau cs c e α) (tau cs c e β) = fzD cs c α β := by
  cases e
  · have hα' := (hA false).1.mapsTo hα
    have hβ' := (hA false).1.mapsTo hβ
    rw [fzD_eq cs c hc hT hA hB hα' hβ', (hA false).2.1 α hα, (hA false).2.1 β hβ,
      fzD_eq cs c hc hT hA hB hα hβ, max_comm (-epsForm c α (tau cs c false β))]
  · unfold fzD
    rw [(hA true).2.1 α hα, (hA true).2.1 β hβ, max_comm (epsForm c (tau cs c true α) β)]

end D

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem fz_d [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (i : B)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) :
    ∀ β ∈ aprRoots cs, fzD cs c (-simpleRoot i) β = max (β i) 0 := by
  intro β hβ
  exact fzD_neg_simpleRoot cs c hc hT hA i hβ

theorem fz_c [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β =
        max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 := by
  intro α hα β hβ
  exact fzD_eq cs c hc hT hA hB hα hβ

theorem fz_e [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β = fzD cs c β α ∧ ∀ e, fzD cs c (tau cs c e α) (tau cs c e β) = fzD cs c α β := by
  intro α hα β hβ
  exact ⟨fzD_comm cs c α β, fun e => fzD_tau cs c hc hT hA hB e hα hβ⟩

theorem fz_cor [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) :
    (∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs, fzD cs c α β = 0 → fzD cs c β α = 0) ∧
      (∀ e, ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
        (fzD cs c (tau cs c e α) (tau cs c e β) = 0 ↔ fzD cs c α β = 0)) ∧
      (∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
        (fzD cs c (tau cs c false (tau cs c true α)) (tau cs c false (tau cs c true β)) = 0 ↔
          fzD cs c α β = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, (fzD cs c (-simpleRoot i) β = 0 ↔ β i = 0)) ∧
      ∀ i j, fzD cs c (-simpleRoot i) (-simpleRoot j) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α _ β _ h
    rw [fzD_comm]
    exact h
  · intro e α hα β hβ
    rw [fzD_tau cs c hc hT hA hB e hα hβ]
  · intro α hα β hβ
    rw [fzD_tau cs c hc hT hA hB false ((hA true).1.mapsTo hα) ((hA true).1.mapsTo hβ),
      fzD_tau cs c hc hT hA hB true hα hβ]
  · intro i β hβ
    rw [fzD_neg_simpleRoot cs c hc hT hA i (mem_aprRoots_of_mem_positiveRoots cs hβ),
      max_eq_left (hβ.2 i)]
  · intro i j
    rw [fzD_neg_simpleRoot cs c hc hT hA i (neg_simpleRoot_mem_aprRoots cs j), Finsupp.neg_apply]
    apply max_eq_right
    have h := Glue.isNonneg_simpleRoot j i
    linarith

end Exports

end FZ

end F19
