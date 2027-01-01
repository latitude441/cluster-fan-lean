/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6p34d
public import Library.Steps.P6herdfull
public import Library.Steps.P6e31
public import Library.Steps.P6i3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6DICTC

open F1 F16 P6V P6HLAY P6P34

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

/-- The label of the last two columns with `l_a = -ω_k`: `α_k` for white `k`, `-α_k` for black `k`. -/
noncomputable def lastOf (χ : Bicolouring cs) (k : B) : B →₀ ℝ :=
  if χ.colour k = true then -simpleRoot k else simpleRoot k

/-- `F_C = Sub M_C`: the finitely generated modules that embed in a finite power of `M_C`. -/
def FC (h : HerdModel χ) (C : Finset (B →₀ ℝ)) (N : ModuleCat.{0} h.H) : Prop := SubU h (modC χ C) N

/-- The last labels are the labels `lastOf χ k`, with `l = -ω_k` (`(l, α_j) = 0` for `j ≠ k`, `(l, α_k) < 0`), and the object of
such a label is `I_k[-1]`: the node that the model gives to it is `k`. -/
def LASTS (h : HerdModel χ) : Prop :=
  (∀ a, LastLab χ a ↔ ∃ k, a = lastOf χ k) ∧
    ∀ k, h.node (lastOf χ k) = k ∧
      ∀ j, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (lpt χ (lastOf χ k)) = if j = k then -1 else 0

/-- The torsion-free dictionary on a model of the hereditary algebra. -/
def DICT (h : HerdModel χ) : Prop :=
  -- `(M_C, I_C)` is a basic support `τ⁻`-tilting pair
  (∀ C ∈ clusters χ, IsPair h (modC χ C) (nodeC h C)) ∧
  -- `Sub M_C = {N : Hom(N, M̃_b[1]) = 0 for b ∈ C}`
  (∀ C ∈ clusters χ, ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (FC h C N ↔ InF h C N)) ∧
  -- it is a torsion-free class, with torsion class `T_C`
  (∀ C ∈ clusters χ, IsTF h (FC h C) ∧ ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
    (TCl h C N ↔ ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → FC h C X → HomZero N X)) ∧
  -- `C ↦ F_C` is a bijection from the clusters onto the torsion-free classes
  (∀ F : ModuleCat.{0} h.H → Prop, IsTF h F →
    ∃! C : Finset (B →₀ ℝ), C ∈ clusters χ ∧ ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (F N ↔ FC h C N))

end Defs

/-- The dictionary, composed: for every finite irreducible crystallographic Coxeter system and both colourings a model of the
hereditary algebra exists, and on every model the last labels are as printed and the four clauses hold. -/
def UNIT_P6DICTC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs),
      Nonempty (HerdModel χ) ∧ ∀ h : HerdModel χ, LASTS h ∧ DICT h

end P6DICTC

namespace P6DICTCAux

open F1 F16 P6V P6HLAY P6P34 P6DICTC

attribute [local instance] F16.CPFVtx.linearOrder

open private homDim_pos from Library.Steps.P6e31

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

omit [DecidableEq B] in
theorem lpt_eq (a : B →₀ ℝ) : lpt χ a = E1.lamP χ true a := by
  rw [lpt, HXP6I3Aux.xv_eq_white_lamP, ← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
    F16.Glue.geometricRepresentation_one_apply]

omit [DecidableEq B] in
theorem lam_neg (a : B →₀ ℝ) : E1.lamP χ true (-a) = -E1.lamP χ true a := by
  rw [HXP6I3Aux.lamP_eq_linearCombination, HXP6I3Aux.lamP_eq_linearCombination, map_neg]

omit [DecidableEq B] in
theorem lpt_last (k : B) : lpt χ (lastOf χ k) = -TWM.fundW M k := by
  rw [lpt_eq, lastOf]
  by_cases h : χ.colour k = true
  · rw [ite_eq_left h, lam_neg, HXP6I3Aux.lamP_simpleRoot, ite_eq_left h]
  · rw [ite_eq_right h, HXP6I3Aux.lamP_simpleRoot, ite_eq_right h]

theorem pair_last (k j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (lpt χ (lastOf χ k)) = if j = k then -1 else 0 := by
  have h := LD1Aux.weight_spec cs k j
  rw [lpt_last, map_neg, mul_neg]
  by_cases hj : j = k
  · rw [ite_eq_left hj] at h ⊢; rw [h]
  · rw [ite_eq_right hj] at h ⊢; rw [h, neg_zero]

omit [DecidableEq B] in
theorem lastOf_inj : Function.Injective (lastOf χ) := by
  intro i j h
  by_contra hne
  have h1 := congrArg (fun v : B →₀ ℝ => v i) h
  have hs : (simpleRoot j : B →₀ ℝ) i = 0 := by simp [simpleRoot, Finsupp.single_apply, Ne.symm hne]
  have hi : (simpleRoot i : B →₀ ℝ) i = 1 := by simp [simpleRoot]
  unfold lastOf at h1
  split_ifs at h1 <;> simp only [Finsupp.neg_apply, hs, hi] at h1 <;> norm_num at h1

omit [DecidableEq B] in
theorem last_mem (k : B) : LastLab χ (lastOf χ k) := by
  constructor
  · rw [F16.mem_aPos]
    unfold lastOf
    by_cases h : χ.colour k = true
    · rw [ite_eq_left h]; exact Or.inr ⟨k, rfl⟩
    · rw [ite_eq_right h]; exact Or.inl (F26.Glue.simpleRoot_mem_positiveRoots cs k)
  · intro h
    have h1 := h k
    unfold dv at h1
    rw [LD1Aux.colour_action_coord] at h1
    have hs : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 1 := F16.Glue.geometricForm_simpleRoot_self k
    have hi : (simpleRoot k : B →₀ ℝ) k = 1 := by simp [simpleRoot]
    unfold lastOf at h1
    by_cases hc : χ.colour k = true
    · simp [hc, hi] at h1; linarith
    · have hc' : χ.colour k = false := by simpa using hc
      simp [hc', hi, hs] at h1

theorem lasts (h : HerdModel χ) : LASTS h := by
  have hnode : ∀ k, h.node (lastOf χ k) = k := by
    intro k
    by_contra hne
    obtain ⟨μ, hμ, hd⟩ := h.dimv_Inj _ (last_mem (χ := χ) k)
    set j := h.node (lastOf χ k) with hj
    have := h.simple_S j
    have hfin : Module.Finite h.H (h.S j) := inferInstance
    have h31 := (HXP6E31Aux.fact31 h (lastOf χ k) (last_mem k).1 (h.S j) hfin).2 (last_mem k) μ hμ hd
    rw [HXP6E31Aux.eulerPair_of_injective h hfin (h.fin_Inj _) (h.injective_Inj _)] at h31
    obtain ⟨f, hf⟩ := h.soc_Inj j
    have hnt : Nontrivial (h.S j) := IsSimpleModule.nontrivial h.H (h.S j)
    have hf0 : f ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := exists_ne (0 : h.S j)
      exact hx (hf (by simp))
    have hpos := homDim_pos h hfin (h.fin_Inj j) f hf0
    have hD : P6E31.Dh h (h.S j) = h.t j • simpleRoot j := by
      unfold P6E31.Dh
      rw [Finset.sum_eq_single j]
      · rw [h.dimv_S]; simp
      · intro i _ hi; rw [h.dimv_S]; simp [hi]
      · simp
    have hp := pair_last (cs := cs) (χ := χ) k j
    rw [ite_eq_right hne] at hp
    rw [hD, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm] at h31
    have h0 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (lpt χ (lastOf χ k)) = 0 := by linarith
    rw [h0] at h31
    have : (0 : ℝ) < (P6E31.homDim h (h.S j) (h.Inj j) : ℝ) := by exact_mod_cast hpos
    linarith
  refine ⟨fun a => ⟨fun ha => ⟨h.node a, ?_⟩, ?_⟩, fun k => ⟨hnode k, pair_last k⟩⟩
  · exact h.node_bij.injOn ha (last_mem _) (hnode _).symm
  · rintro ⟨k, rfl⟩; exact last_mem k

theorem dict (h : HerdModel χ) : DICT h := by
  obtain ⟨h1, h2, h3, h4⟩ := P6P34.on_every_model h
  refine ⟨h1, h2, fun C hC => ⟨((P6P34.Dictionary.air h).1 _ _ (h1 C hC)).1, fun N hN => ?_⟩, fun F hF => ?_⟩
  · rw [(h3 C hC).2 N hN]
    exact ⟨fun hh X hX hF => hh X hX ((h2 C hC X hX).1 hF), fun hh X hX hF => hh X hX ((h2 C hC X hX).2 hF)⟩
  · obtain ⟨C, ⟨hC, hCF⟩, hu⟩ := h4 F hF
    refine ⟨C, ⟨hC, fun N hN => (hCF N hN).trans (h2 C hC N hN).symm⟩, ?_⟩
    rintro C' ⟨hC', hCF'⟩
    exact hu C' ⟨hC', fun N hN => (hCF' N hN).trans (h2 C' hC' N hN)⟩

end P6DICTCAux

theorem P6DICTC.unitProof_P6DICTC : P6DICTC.UNIT_P6DICTC := by
  intro B W _ _ M _ _ cs hirr hcryst χ
  exact ⟨P6HERDFULL.herdFull B W M cs hirr hcryst χ, fun h => ⟨P6DICTCAux.lasts h, P6DICTCAux.dict h⟩⟩
