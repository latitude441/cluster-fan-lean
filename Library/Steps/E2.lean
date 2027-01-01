/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.W4b
public import Library.Steps.E1
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E2

open F26

/-- if `β ≠ γ` are positive roots with `ly(β) ≤ ly(γ)`,
then `E(β, γ) ≥ 0` and `E(γ, β) ≤ 0`. -/
def UNIT_E2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool),
      ∀ β ∈ positiveRoots cs, ∀ γ ∈ positiveRoots cs, β ≠ γ → ∀ s t : ℕ,
        W4B.IsLayer χ e β s → W4B.IsLayer χ e γ t → s ≤ t →
          0 ≤ E1.Eform (Glue.toF16 χ) e β γ ∧ E1.Eform (Glue.toF16 χ) e γ β ≤ 0

end E2
namespace HXE2Aux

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

/-- a root of the layer `s` is `xx_{s-1} α_i`, `i ∈ J'` for odd `s`, `i ∈ J` for even `s`. -/
theorem layer_form [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (s : ℕ)
    (h : W4B.IsLayer χ e γ s) : ∃ i : B, χ.colour i = (if Odd s then !e else e) ∧
      γ = F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1))
        (F26.simpleRoot i) := by
  unfold W4B.IsLayer at h
  obtain ⟨hs1, -, ⟨hγ, hin⟩, hout⟩ := h
  set x := F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1) with hx
  set β := F26.CoxeterSystem.geometricRepresentation cs x⁻¹ γ with hβdef
  have hβroot : β ∈ F26.roots cs := F26.Glue.geometricRepresentation_mem_roots cs _ hγ.1
  have hβnn : F26.IsNonneg β := by
    rcases (F26.Glue.root_nonneg_or_nonpos cs β hβroot).1 with h1 | h1
    · exact h1
    · exfalso
      apply hout
      refine ⟨hγ, fun i => ?_⟩
      simp only [Finsupp.coe_neg, Pi.neg_apply]
      linarith [h1 i]
  have hβpos : β ∈ F26.positiveRoots cs := ⟨hβroot, hβnn⟩
  let c : Bool := if Even (s - 1) then !e else e
  have hf : (if Even (s - 1) then χ.prod (!e) else χ.prod e) = χ.prod c := by
    show _ = χ.prod (if Even (s - 1) then !e else e)
    split_ifs <;> rfl
  have hxs : F9.altProd (χ.prod (!e)) (χ.prod e) s = x * χ.prod c := by
    have := HXW4BAux.alt_succ_right (χ.prod (!e)) (χ.prod e) (s - 1)
    rw [show s - 1 + 1 = s by omega, hf] at this
    exact this
  rw [hxs, mul_inv_rev, prod_inv, F26.Glue.geometricRepresentation_mul_apply, ← hβdef] at hin
  -- hin : IsNonneg (-(σ(c_c) β))
  by_contra hcon
  have hne : ∀ k, χ.colour k = c → β ≠ F26.simpleRoot k := by
    intro k hk hbk
    apply hcon
    refine ⟨k, ?_, ?_⟩
    · rw [hk]
      show (if Even (s - 1) then !e else e) = (if Odd s then !e else e)
      have : Even (s - 1) ↔ Odd s := by
        constructor
        · intro h2; rcases h2 with ⟨r, hr⟩; exact ⟨r, by omega⟩
        · intro h2; rcases h2 with ⟨r, hr⟩; exact ⟨r, by omega⟩
      by_cases h3 : Odd s
      · rw [if_pos (this.2 h3), if_pos h3]
      · rw [if_neg (fun h4 => h3 (this.1 h4)), if_neg h3]
    · rw [← hbk, hβdef, F26.Glue.geometricRepresentation_apply_inv_apply]
  have hp := class_pos cs χ c hβpos hne
  have hroot := (F26.Glue.root_nonneg_or_nonpos cs _ hp.1).2
  apply hroot
  refine ⟨hp.2, fun i => ?_⟩
  have := hin i
  simp only [Finsupp.coe_neg, Pi.neg_apply] at this
  linarith

theorem swap_alt [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (Ef : (B →₀ ℝ) → (B →₀ ℝ) → ℝ)
    (hsw : ∀ (a : Bool) (x y : B →₀ ℝ), Ef (F26.CoxeterSystem.geometricRepresentation cs (χ.prod a) x)
      (F26.CoxeterSystem.geometricRepresentation cs (χ.prod a) y) = Ef y x) :
    ∀ (k : ℕ) (a b : Bool) (x y : B →₀ ℝ),
      Ef (F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod a) (χ.prod b) k) x)
        (F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod a) (χ.prod b) k) y) =
      if Even k then Ef x y else Ef y x := by
  intro k
  induction k with
  | zero =>
    intro a b x y
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    rw [if_pos h0]
    show Ef (F26.CoxeterSystem.geometricRepresentation cs 1 x) (F26.CoxeterSystem.geometricRepresentation cs 1 y) = _
    rw [F26.Glue.geometricRepresentation_one_apply, F26.Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    intro a b x y
    show Ef (F26.CoxeterSystem.geometricRepresentation cs (χ.prod a * F9.altProd (χ.prod b) (χ.prod a) k) x)
      (F26.CoxeterSystem.geometricRepresentation cs (χ.prod a * F9.altProd (χ.prod b) (χ.prod a) k) y) = _
    rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply, hsw, ih b a y x]
    by_cases h : Even k
    · rw [if_pos h, if_neg (fun h2 => (Nat.even_add_one.1 h2) h)]
    · rw [if_neg h, if_pos (Nat.even_add_one.2 h)]

end HXE2Aux

theorem E2.unitProof_E2 : E2.UNIT_E2 := by
  intro B W _ M _ _ cs hirr χ e β hβ γ hγ hne s t hs ht hst
  obtain ⟨-, -, -, -, -, hb1, hb2, hb3, hb4, -, -, hd1, hd2, -⟩ := E1.unitProof_E1 B W M cs (F26.Glue.toF16 χ) e
  set Ef := E1.Eform (F26.Glue.toF16 χ) e with hEf
  have hsw : ∀ (a : Bool) (x y : B →₀ ℝ), Ef (F26.CoxeterSystem.geometricRepresentation cs (χ.prod a) x)
      (F26.CoxeterSystem.geometricRepresentation cs (χ.prod a) y) = Ef y x := by
    intro a x y
    by_cases ha : a = e
    · subst ha; exact hd1 x y
    · have ha' : a = !e := by cases a <;> cases e <;> simp_all
      subst ha'; exact hd2 x y
  have hs1 : 1 ≤ s := by unfold W4B.IsLayer at hs; exact hs.1
  have ht' := ht
  unfold W4B.IsLayer at ht'
  obtain ⟨ht1, hth, -, -⟩ := ht'
  obtain ⟨i, hi, hβi⟩ := HXE2Aux.layer_form cs χ e β s hs
  set x := F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1) with hx
  -- `γ` is not in `Inv(xx_{s-1})`, as its layer is `t ≥ s`
  have hγout : ¬ F26.IsNonneg (-(F26.CoxeterSystem.geometricRepresentation cs x⁻¹ γ)) := by
    intro hneg
    have hin : γ ∈ W4B.invSet cs x := ⟨hγ, hneg⟩
    have := HXE2Aux.inv_mono' cs hirr χ e (s - 1) (t - 1) (by omega) (by omega) γ hin
    unfold W4B.IsLayer at ht
    exact ht.2.2.2 this
  set γ' := F26.CoxeterSystem.geometricRepresentation cs x⁻¹ γ with hγ'def
  have hγ'root : γ' ∈ F26.roots cs := F26.Glue.geometricRepresentation_mem_roots cs _ hγ.1
  have hγ'pos : γ' ∈ F26.positiveRoots cs := by
    refine ⟨hγ'root, ?_⟩
    rcases (F26.Glue.root_nonneg_or_nonpos cs γ' hγ'root).1 with h1 | h1
    · exact h1
    · exfalso; apply hγout; intro l; simp only [Finsupp.coe_neg, Pi.neg_apply]; linarith [h1 l]
  have hγeq : γ = F26.CoxeterSystem.geometricRepresentation cs x γ' := by
    rw [hγ'def, F26.Glue.geometricRepresentation_apply_inv_apply]
  have hγ'ne : γ' ≠ F26.simpleRoot i := by
    intro h; apply hne; rw [hβi, hγeq, h]
  have hsa := HXE2Aux.swap_alt cs χ Ef hsw (s - 1) (!e) e
  -- the coefficient of `c_c γ'` at a node `i` of the class `c` is `≥ 0`
  have hcoef : ∀ c : Bool, χ.colour i = c → 0 ≤ (F26.CoxeterSystem.geometricRepresentation cs (χ.prod c) γ') i := by
    intro c hc
    by_cases hcase : ∀ k, χ.colour k = c → γ' ≠ F26.simpleRoot k
    · exact (HXE2Aux.class_pos cs χ c hγ'pos hcase).2 i
    · push_neg at hcase
      obtain ⟨l, hl, hγ'l⟩ := hcase
      have hli : l ≠ i := by rintro rfl; exact hγ'ne hγ'l
      rw [hγ'l, F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ hl]
      simp only [Finsupp.coe_neg, Pi.neg_apply]
      rw [F26.Glue.simpleRoot_apply_of_ne (Ne.symm hli)]
      simp
  have hEβγ : Ef β γ = if Even (s - 1) then Ef (F26.simpleRoot i) γ' else Ef γ' (F26.simpleRoot i) := by
    rw [hβi, hγeq]; exact hsa _ _
  have hEγβ : Ef γ β = if Even (s - 1) then Ef γ' (F26.simpleRoot i) else Ef (F26.simpleRoot i) γ' := by
    rw [hβi, hγeq]; exact hsa _ _
  by_cases hpar : Even (s - 1)
  · have hodd : Odd s := by rcases hpar with ⟨r, hr⟩; exact ⟨r, by omega⟩
    rw [if_pos hodd] at hi
    rw [if_pos hpar] at hEβγ hEγβ
    rw [hEβγ, hEγβ]
    refine ⟨?_, ?_⟩
    · rw [show Ef (F26.simpleRoot i) γ' = γ' i from hb1 i γ' hi]; exact hγ'pos.2 i
    · rw [show Ef γ' (F26.simpleRoot i) = -(F26.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ') i from hb2 i γ' hi]
      linarith [hcoef (!e) hi]
  · have hev : ¬ Odd s := by
      rintro ⟨r, hr⟩; exact hpar ⟨r, by omega⟩
    rw [if_neg hev] at hi
    rw [if_neg hpar] at hEβγ hEγβ
    rw [hEβγ, hEγβ]
    refine ⟨?_, ?_⟩
    · rw [show Ef γ' (F26.simpleRoot i) = γ' i from hb3 i γ' hi]; exact hγ'pos.2 i
    · rw [show Ef (F26.simpleRoot i) γ' = -(F26.CoxeterSystem.geometricRepresentation cs (χ.prod e) γ') i from hb4 i γ' hi]
      linarith [hcoef e hi]
