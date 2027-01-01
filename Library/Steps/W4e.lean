/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.W4b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4E

open F26

/-- a root of the layer `s` is `xx_{s-1} α_i` with `i ∈ J'` for odd `s` and `i ∈ J` for even `s`; two different roots of
one layer are orthogonal; if `γ > 0` is not in `α_J`, then `c_J γ > 0` and `ly(c_J γ) = h - ly(γ)`; if `γ > 0` is not in
`α_{J'}`, then `c_{J'} γ > 0` and `ly(c_{J'} γ) = h + 2 - ly(γ)`. -/
def UNIT_W4E : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool),
      -- `γ = xx_{s-1} α_i` with `i ∈ J'` for odd `s` and `i ∈ J` for even `s`
      (∀ (γ : B →₀ ℝ) (s : ℕ), W4B.IsLayer χ e γ s → ∃ i : B, χ.colour i = (if Odd s then !e else e) ∧
        γ = CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1)) (simpleRoot i)) ∧
      -- roots of one layer are pairwise orthogonal
      (∀ (γ δ : B →₀ ℝ) (s : ℕ), W4B.IsLayer χ e γ s → W4B.IsLayer χ e δ s → γ ≠ δ →
        CoxeterMatrix.geometricForm M γ δ = 0) ∧
      -- (e), first sentence: `γ > 0` not in `α_J` gives `c_J γ > 0` and `ly(c_J γ) = h - ly(γ)`
      (∀ γ ∈ positiveRoots cs, (∀ j : B, χ.colour j = e → γ ≠ simpleRoot j) →
        CoxeterSystem.geometricRepresentation cs (χ.prod e) γ ∈ positiveRoots cs ∧
        ∀ t : ℕ, W4B.IsLayer χ e γ t →
          W4B.IsLayer χ e (CoxeterSystem.geometricRepresentation cs (χ.prod e) γ) (χ.order - t)) ∧
      -- (e), second sentence: `γ > 0` not in `α_{J'}` gives `c_{J'} γ > 0` and `ly(c_{J'} γ) = h + 2 - ly(γ)`
      (∀ γ ∈ positiveRoots cs, (∀ i : B, χ.colour i = !e → γ ≠ simpleRoot i) →
        CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ ∈ positiveRoots cs ∧
        ∀ t : ℕ, W4B.IsLayer χ e γ t →
          W4B.IsLayer χ e (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ) (χ.order + 2 - t))

end W4E
namespace HXW4EAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `s_k` is an involution on `V`. -/
theorem simple_invol (cs : CoxeterSystem M W) (k : B) (v : B →₀ ℝ) :
    F26.CoxeterSystem.geometricRepresentation cs (cs.simple k)
      (F26.CoxeterSystem.geometricRepresentation cs (cs.simple k) v) = v := by
  rw [← F26.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    F26.Glue.geometricRepresentation_one_apply]

/-- a positive root outside `α_c` stays positive and outside `α_c`. -/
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

/-- `γ > 0` not in `α_c` gives `c_c γ > 0`. -/
theorem class_pos [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (c : Bool) {β : B →₀ ℝ}
    (hβ : β ∈ F26.positiveRoots cs) (hne : ∀ k, χ.colour k = c → β ≠ F26.simpleRoot k) :
    F26.CoxeterSystem.geometricRepresentation cs (χ.prod c) β ∈ F26.positiveRoots cs := by
  rw [F26.Glue.prod_eq_wordProd_classList χ c]
  exact (list_pos cs χ c _ (fun k hk => (F26.Glue.mem_classList χ c k).1 hk) β hβ hne).1

theorem prod_inv [Fintype B] (cs : CoxeterSystem M W) (χ : F26.Bicolouring cs) (c : Bool) :
    (χ.prod c)⁻¹ = χ.prod c :=
  inv_eq_of_mul_eq_one_right (F26.Glue.prod_mul_self cs χ c)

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

end HXW4EAux

theorem W4E.unitProof_W4E : W4E.UNIT_W4E := by
  intro B W _ M _ _ cs hirr χ e
  have hW4B := W4B.unitProof_W4B B W M cs hirr χ e
  have hAW := F26.Glue.altProd_order_eq_longest cs hirr χ
  refine ⟨fun γ s h => HXW4EAux.layer_form cs χ e γ s h, ?_, ?_, ?_⟩
  · -- orthogonality
    intro γ δ s hγ hδ hne
    obtain ⟨i, hi, rfl⟩ := HXW4EAux.layer_form cs χ e γ s hγ
    obtain ⟨k, hk, rfl⟩ := HXW4EAux.layer_form cs χ e δ s hδ
    rw [F26.Glue.geometricForm_geometricRepresentation]
    have hik : i ≠ k := by
      rintro rfl; exact hne rfl
    exact F26.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hik (hi.trans hk.symm)
  · -- (e), c_J
    intro γ hγ hne
    have hpos := HXW4EAux.class_pos cs χ e hγ hne
    refine ⟨hpos, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := by unfold W4B.IsLayer at ht; exact ht.1
    have hth : t ≤ χ.order := by unfold W4B.IsLayer at ht; exact ht.2.1
    obtain ⟨i, hi, hγi⟩ := HXW4EAux.layer_form cs χ e γ t ht
    have hw : χ.prod e * F9.altProd (χ.prod (!e)) (χ.prod e) (t - 1) = F9.altProd (χ.prod e) (χ.prod (!e)) t := by
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      rw [show r + 1 - 1 = r by omega]
      rfl
    have huu : F26.CoxeterSystem.geometricRepresentation cs (χ.prod e) γ =
        F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) t) (F26.simpleRoot i) := by
      rw [hγi, ← F26.Glue.geometricRepresentation_mul_apply, hw]
    rcases Nat.lt_or_ge t χ.order with htl | htg
    · have hsl : W4B.InSlice χ e (F26.CoxeterSystem.geometricRepresentation cs (χ.prod e) γ) (t + 1) := by
        refine Or.inr (Or.inl ⟨by omega, by omega, i, ?_, ?_⟩)
        · rw [hi]
          by_cases h3 : Odd t
          · rw [if_pos h3, if_neg (fun h5 => (Nat.odd_add_one.1 h5) h3)]
          · rw [if_neg h3, if_pos (Nat.odd_add_one.2 h3)]
        · rw [huu, show t + 1 - 1 = t by omega]
      have := hW4B.1 _ hpos (t + 1) hsl
      rwa [show χ.order + 1 - (t + 1) = χ.order - t by omega] at this
    · exfalso
      have ht' : t = χ.order := le_antisymm hth htg
      have hw0 : F9.altProd (χ.prod e) (χ.prod (!e)) t = F26.longest cs Set.univ := by
        rw [ht']; cases e
        · exact hAW.2
        · exact hAW.1
      have hl : F26.CoxeterSystem.geometricRepresentation cs (F26.longest cs Set.univ) (F26.simpleRoot i) =
          -F26.simpleRoot (F26.opp cs Set.univ i) := F9.longest_simpleRoot cs i
      rw [huu, hw0, hl] at hpos
      exact HXW4BAux.not_nonneg_neg_simple _ hpos.2
  · -- (e), c_J'
    intro γ hγ hne
    have hpos := HXW4EAux.class_pos cs χ (!e) hγ hne
    refine ⟨hpos, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := by unfold W4B.IsLayer at ht; exact ht.1
    have hth : t ≤ χ.order := by unfold W4B.IsLayer at ht; exact ht.2.1
    obtain ⟨i, hi, hγi⟩ := HXW4EAux.layer_form cs χ e γ t ht
    rcases Nat.lt_or_ge 1 t with ht2 | ht2
    · obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
      have huu : F26.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ =
          F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) r) (F26.simpleRoot i) := by
        have hw : χ.prod (!e) * F9.altProd (χ.prod (!e)) (χ.prod e) (r + 2 - 1) =
            F9.altProd (χ.prod e) (χ.prod (!e)) r := by
          rw [show r + 2 - 1 = r + 1 by omega]
          show χ.prod (!e) * (χ.prod (!e) * F9.altProd (χ.prod e) (χ.prod (!e)) r) = _
          rw [← mul_assoc, F26.Glue.prod_mul_self cs χ (!e), one_mul]
        rw [hγi, ← F26.Glue.geometricRepresentation_mul_apply, hw]
      have hsl : W4B.InSlice χ e (F26.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ) (r + 1) := by
        refine Or.inr (Or.inl ⟨by omega, by omega, i, ?_, ?_⟩)
        · rw [hi]
          have h6 : Odd (r + 2) ↔ ¬ Odd (r + 1) := Nat.odd_add_one
          by_cases h3 : Odd (r + 2)
          · rw [if_pos h3, if_neg (h6.1 h3)]
          · rw [if_neg h3, if_pos (by by_contra h7; exact h3 (h6.2 h7))]
        · rw [huu, show r + 1 - 1 = r by omega]
      have := hW4B.1 _ hpos (r + 1) hsl
      rwa [show χ.order + 1 - (r + 1) = χ.order + 2 - (r + 2) by omega] at this
    · exfalso
      have ht' : t = 1 := le_antisymm ht2 ht1
      subst ht'
      rw [if_pos odd_one] at hi
      apply hne i hi
      rw [hγi]
      exact F26.Glue.geometricRepresentation_one_apply cs _
