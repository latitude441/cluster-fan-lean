/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.W4b
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LYR

open F26

/-- `Inv(xx_s) ⊆ Inv(xx_{s+1})` for `s < h` and `Inv(xx_h) = Φ⁺`; every positive root has exactly one
layer; and `ly(γ) ≤ s` if and only if `xx_s⁻¹ γ < 0`, for `0 ≤ s ≤ h`. -/
def UNIT_LYR : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool),
      -- `Inv(xx_0) ⊆ Inv(xx_1) ⊆ ⋯ ⊆ Inv(xx_h)`
      (∀ s : ℕ, s < χ.order → W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) ⊆
        W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s + 1))) ∧
      -- `Inv(xx_h) = Φ⁺`
      W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) χ.order) = positiveRoots cs ∧
      -- every positive root has exactly one layer
      (∀ γ ∈ positiveRoots cs, ∃! s : ℕ, W4B.IsLayer χ e γ s) ∧
      -- `ly(γ) ≤ s` if and only if `xx_s⁻¹ γ < 0` (every coefficient `≤ 0`), for `0 ≤ s ≤ h`
      (∀ (γ : B →₀ ℝ) (t : ℕ), W4B.IsLayer χ e γ t → ∀ s : ℕ, s ≤ χ.order →
        (t ≤ s ↔ IsNonneg (-(CoxeterSystem.geometricRepresentation cs
          (F9.altProd (χ.prod (!e)) (χ.prod e) s)⁻¹ γ))))

end LYR
namespace HXLYRAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `s_k` is an involution on `V`. -/
theorem simple_invol (cs : CoxeterSystem M W) (k : B) (v : B →₀ ℝ) :
    F26.CoxeterSystem.geometricRepresentation cs (cs.simple k)
      (F26.CoxeterSystem.geometricRepresentation cs (cs.simple k) v) = v := by
  rw [← F26.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    F26.Glue.geometricRepresentation_one_apply]

theorem list_pos [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (c : Bool) :
    ∀ (L : List B), (∀ k ∈ L, χ.colour k = c) → ∀ β ∈ F26.positiveRoots cs,
      (∀ k, χ.colour k = c → β ≠ F26.simpleRoot k) →
      F26.CoxeterSystem.geometricRepresentation cs (cs.wordProd L) β ∈ F26.positiveRoots cs ∧
      ∀ k, χ.colour k = c → F26.CoxeterSystem.geometricRepresentation cs (cs.wordProd L) β ≠ F26.simpleRoot k := by
  intro L
  induction L with
  | nil =>
    intro _ β hβ hne
    rw [cs.wordProd_nil, F26.Glue.geometricRepresentation_one_apply]
    exact ⟨hβ, hne⟩
  | cons k L ih =>
    intro hL β hβ hne
    obtain ⟨h1, h2⟩ := ih (fun l hl => hL l (List.mem_cons_of_mem k hl)) β hβ hne
    have hk : χ.colour k = c := hL k (by simp)
    rw [cs.wordProd_cons, F26.Glue.geometricRepresentation_mul_apply]
    obtain ⟨h3, h4⟩ := F26.Glue.simple_apply_mem_positiveRoots cs k h1 (h2 k hk)
    refine ⟨h3, fun m hm heq => ?_⟩
    by_cases hmk : m = k
    · subst hmk
      exact h4 heq
    · apply h2 m hm
      have h5 := congrArg (F26.CoxeterSystem.geometricRepresentation cs (cs.simple k)) heq
      rw [simple_invol] at h5
      rw [h5]
      exact F26.Glue.simple_apply_simpleRoot_of_colour_eq χ (Ne.symm hmk) (hk.trans hm.symm)

theorem class_pos [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (c : Bool) {β : B →₀ ℝ}
    (hβ : β ∈ F26.positiveRoots cs) (hne : ∀ k, χ.colour k = c → β ≠ F26.simpleRoot k) :
    F26.CoxeterSystem.geometricRepresentation cs (χ.prod c) β ∈ F26.positiveRoots cs := by
  rw [F26.Glue.prod_eq_wordProd_classList χ c]
  exact (list_pos cs χ c _ (fun k hk => (F26.Glue.mem_classList χ c k).1 hk) β hβ hne).1

theorem prod_inv [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (c : Bool) :
    (χ.prod c)⁻¹ = χ.prod c :=
  inv_eq_of_mul_eq_one_right (F26.Glue.prod_mul_self cs χ c)

/-- Prefixes of the alternating class word. -/
theorem awList_prefix [Fintype B] {cs : CoxeterSystem M W} (χ : F26.Bicolouring cs) :
    ∀ (n d : ℕ) (e' : Bool), ∃ S, F26.awList χ e' (n + d) = F26.awList χ e' n ++ S := by
  intro n
  induction n with
  | zero => intro d e'; exact ⟨F26.awList χ e' d, by simp [F26.Glue.awList_zero]⟩
  | succ n ih =>
    intro d e'
    obtain ⟨S, hS⟩ := ih d (!e')
    refine ⟨S, ?_⟩
    rw [show n + 1 + d = (n + d) + 1 by omega, F26.Glue.awList_succ, F26.Glue.awList_succ, hS, List.append_assoc]

/-- The last block of the alternating class word of `n + 1` factors. -/
theorem awList_last [Fintype B] {cs : CoxeterSystem M W} (χ : F26.Bicolouring cs) :
    ∀ (n : ℕ) (e' : Bool), F26.awList χ e' (n + 1) =
      F26.awList χ e' n ++ F26.classList χ (if Even n then e' else !e') := by
  intro n
  induction n with
  | zero =>
    intro e'
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    rw [F26.Glue.awList_succ, F26.Glue.awList_zero, F26.Glue.awList_zero, if_pos h0, List.append_nil, List.nil_append]
  | succ n ih =>
    intro e'
    have hc : (if Even n then !e' else !!e') = (if Even (n + 1) then e' else !e') := by
      by_cases h : Even n
      · rw [if_pos h, if_neg (fun h2 => (Nat.even_add_one.1 h2) h)]
      · rw [if_neg h, if_pos (Nat.even_add_one.2 h), Bool.not_not]
    rw [F26.Glue.awList_succ, ih (!e'), F26.Glue.awList_succ, hc, List.append_assoc]

/-- The letters of a block of one colour inside a word all of whose inversion roots are positive. -/
theorem block_pos (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (c : Bool) (R : List B) :
    ∀ (L A : List B), (∀ l ∈ L, χ.colour l = c) →
      (∀ j (hj : j < (A ++ L ++ R).length), F26.CoxeterSystem.geometricRepresentation cs
        (cs.wordProd ((A ++ L ++ R).take j)) (F26.simpleRoot (A ++ L ++ R)[j]) ∈ F26.positiveRoots cs) →
      ∀ m ∈ L, F26.CoxeterSystem.geometricRepresentation cs (cs.wordProd A) (F26.simpleRoot m) ∈
        F26.positiveRoots cs := by
  intro L
  induction L with
  | nil => intro A _ _ m hm; simp at hm
  | cons l L ih =>
    intro A hL hP m hm
    by_cases hml : m = l
    · subst hml
      have hj : A.length < (A ++ m :: L ++ R).length := by simp
      have h1 := hP A.length hj
      have e1 : (A ++ m :: L ++ R).take A.length = A := by simp
      have e2 : (A ++ m :: L ++ R)[A.length] = m := by simp
      first
        | (rw [e1, e2] at h1; exact h1)
        | simpa using h1
    · have hm' : m ∈ L := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h hml
        · exact h
      have hl : χ.colour l = c := hL l (by simp)
      have hA : A ++ l :: L ++ R = (A ++ [l]) ++ L ++ R := by simp
      have h2 := ih (A ++ [l]) (fun x hx => hL x (List.mem_cons_of_mem l hx)) (by rw [← hA]; exact hP) m hm'
      rw [cs.wordProd_append, cs.wordProd_singleton, F26.Glue.geometricRepresentation_mul_apply,
        F26.Glue.simple_apply_simpleRoot_of_colour_eq χ (Ne.symm hml) (hl.trans (hL m hm).symm)] at h2
      exact h2

/-- `xx_h` is reduced. -/
theorem xx_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M) (χ : F26.Bicolouring cs)
    (e : Bool) (k : ℕ) (hk : k < χ.order) (m : B) (hm : χ.colour m = (if Even k then !e else e)) :
    F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) k) (F26.simpleRoot m) ∈
      F26.positiveRoots cs := by
  obtain ⟨S, hS⟩ := awList_prefix χ (k + 1) (χ.order - (k + 1)) (!e)
  rw [show k + 1 + (χ.order - (k + 1)) = χ.order by omega, awList_last] at hS
  have hpos := F26.awList_inv_pos cs hirr χ (!e)
  rw [hS] at hpos
  have hm' : χ.colour m = (if Even k then !e else !!e) := by rw [Bool.not_not]; exact hm
  have h1 := block_pos cs χ (if Even k then !e else !!e) S (F26.classList χ (if Even k then !e else !!e))
    (F26.awList χ (!e) k) (fun l hl => (F26.Glue.mem_classList χ _ l).1 hl) hpos m
    ((F26.Glue.mem_classList χ _ m).2 hm')
  rw [F26.Glue.wordProd_awList, Bool.not_not] at h1
  exact h1

/-- The chain step `Inv(xx_k) ⊆ Inv(xx_{k+1})` for `k < h`. -/
theorem inv_mono [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M)
    (χ : F26.Bicolouring cs) (e : Bool) (k : ℕ) (hk : k < χ.order) (γ : B →₀ ℝ)
    (h : γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) k)) :
    γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) (k + 1)) := by
  obtain ⟨hγ, hin⟩ := h
  refine ⟨hγ, ?_⟩
  set x := F9.altProd (χ.prod (!e)) (χ.prod e) k with hx
  let c : Bool := if Even k then !e else e
  have hf : (if Even k then χ.prod (!e) else χ.prod e) = χ.prod c := by
    show _ = χ.prod (if Even k then !e else e)
    split_ifs <;> rfl
  have hxs : F9.altProd (χ.prod (!e)) (χ.prod e) (k + 1) = x * χ.prod c := by
    rw [HXW4BAux.alt_succ_right, hf]
  set β := F26.CoxeterSystem.geometricRepresentation cs x⁻¹ γ with hβdef
  rw [hxs, mul_inv_rev, prod_inv, F26.Glue.geometricRepresentation_mul_apply, ← hβdef]
  have hnegroot : -β ∈ F26.roots cs :=
    (F26.Glue.neg_mem_roots_iff cs β).2 (F26.Glue.geometricRepresentation_mem_roots cs _ hγ.1)
  have hnegpos : -β ∈ F26.positiveRoots cs := ⟨hnegroot, hin⟩
  by_cases hcase : ∀ k', χ.colour k' = c → -β ≠ F26.simpleRoot k'
  · have hp := class_pos cs χ c hnegpos hcase
    rw [map_neg] at hp
    exact hp.2
  · exfalso
    push_neg at hcase
    obtain ⟨m, hm, hβm⟩ := hcase
    have hb : β = -F26.simpleRoot m := by rw [← hβm, neg_neg]
    have hγeq : γ = F26.CoxeterSystem.geometricRepresentation cs x β := by
      rw [hβdef, F26.Glue.geometricRepresentation_apply_inv_apply]
    rw [hb, map_neg] at hγeq
    have hP := xx_pos cs hirr χ e k hk m hm
    apply (F26.Glue.root_nonneg_or_nonpos cs γ hγ.1).2
    refine ⟨hγ.2, fun i => ?_⟩
    rw [hγeq]
    simp only [Finsupp.coe_neg, Pi.neg_apply]
    linarith [hP.2 i]

theorem inv_mono' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M)
    (χ : F26.Bicolouring cs) (e : Bool) (s s' : ℕ) (hss : s ≤ s') (hs' : s' ≤ χ.order) (γ : B →₀ ℝ)
    (h : γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s)) :
    γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s') := by
  induction s', hss using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact inv_mono cs hirr χ e n (by omega) γ (ih (by omega))

theorem inv_zero (cs : CoxeterSystem M W) [Fintype B] (χ : F26.Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) :
    γ ∉ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) 0) := by
  rintro ⟨hγ, hin⟩
  apply (F26.Glue.root_nonneg_or_nonpos cs γ hγ.1).2
  refine ⟨hγ.2, fun i => ?_⟩
  have h1 := hin i
  have h2 : F9.altProd (χ.prod (!e)) (χ.prod e) 0 = 1 := rfl
  rw [h2, inv_one, F26.Glue.geometricRepresentation_one_apply] at h1
  simp only [Finsupp.coe_neg, Pi.neg_apply] at h1
  linarith

theorem inv_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M)
    (χ : F26.Bicolouring cs) (e : Bool) :
    W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) χ.order) = F26.positiveRoots cs := by
  have hAW := F26.Glue.altProd_order_eq_longest cs hirr χ
  have hw0 : F9.altProd (χ.prod (!e)) (χ.prod e) χ.order = F26.longest cs Set.univ := by
    cases e
    · exact hAW.1
    · exact hAW.2
  ext γ
  constructor
  · exact fun h => h.1
  · intro hγ
    refine ⟨hγ, ?_⟩
    rw [hw0, F26.Glue.longest_inv]
    have h1 : F26.CoxeterSystem.geometricRepresentation cs (F26.longest cs Set.univ) γ ∈
        {β | β ∈ F26.roots cs ∧ ∀ i, β i ≤ 0} := by
      rw [← (F26.Glue.longest_roots_univ cs).1]
      exact ⟨γ, hγ, rfl⟩
    intro i
    simp only [Finsupp.coe_neg, Pi.neg_apply]
    linarith [h1.2 i]

end HXLYRAux

theorem LYR.unitProof_LYR : LYR.UNIT_LYR := by
  intro B W _ M _ _ cs hirr χ e
  have hmono : ∀ s s', s ≤ s' → s' ≤ χ.order → ∀ γ,
      γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) →
      γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s') :=
    fun s s' hss hs' γ h => HXLYRAux.inv_mono' cs hirr χ e s s' hss hs' γ h
  have hrem : ∀ (γ : B →₀ ℝ) (t : ℕ), W4B.IsLayer χ e γ t → ∀ s : ℕ, s ≤ χ.order →
      (t ≤ s ↔ F26.IsNonneg (-(F26.CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) s)⁻¹ γ))) := by
    intro γ t ht s hs
    unfold W4B.IsLayer at ht
    obtain ⟨ht1, hth, hin, hout⟩ := ht
    constructor
    · intro hts
      exact (hmono t s hts hs γ hin).2
    · intro hneg
      by_contra hlt
      push_neg at hlt
      exact hout (hmono s (t - 1) (by omega) (by omega) γ ⟨hin.1, hneg⟩)
  refine ⟨fun s hs γ h => HXLYRAux.inv_mono cs hirr χ e s hs γ h, HXLYRAux.inv_top cs hirr χ e, ?_, hrem⟩
  intro γ hγ
  classical
  have hex : ∃ s, γ ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) :=
    ⟨χ.order, by rw [HXLYRAux.inv_top cs hirr χ e]; exact hγ⟩
  have hfind_le : Nat.find hex ≤ χ.order :=
    Nat.find_min' hex (by rw [HXLYRAux.inv_top cs hirr χ e]; exact hγ)
  have hfind_pos : 1 ≤ Nat.find hex := by
    by_contra h0
    push_neg at h0
    have h00 : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h00] at this
    exact HXLYRAux.inv_zero cs χ e γ this
  have hlay : W4B.IsLayer χ e γ (Nat.find hex) :=
    ⟨hfind_pos, hfind_le, Nat.find_spec hex, Nat.find_min hex (by omega)⟩
  refine ⟨Nat.find hex, hlay, fun t ht => ?_⟩
  have h1 := (hrem γ t ht (Nat.find hex) hfind_le).2 (Nat.find_spec hex).2
  have hth : t ≤ χ.order := by unfold W4B.IsLayer at ht; exact ht.2.1
  have h2 := (hrem γ (Nat.find hex) hlay t hth).2 (by unfold W4B.IsLayer at ht; exact ht.2.2.1.2)
  omega
