/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace Coweight

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem eq_zero_of_form_simpleRoot [Finite W] (cs : CoxeterSystem M W) (u : B →₀ ℝ)
    (hu : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) u = 0) : u = 0 := by
  have hall : ∀ x : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M x u = 0 := by
    intro x
    refine Finsupp.induction_linear x ?_ ?_ ?_
    · simp
    · intro f g hf hg
      rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    · intro j c
      have hs : Finsupp.single j c = c • simpleRoot j := by
        rw [show simpleRoot j = Finsupp.single j (1 : ℝ) from rfl, Finsupp.smul_single_one]
      rw [hs, map_smul, LinearMap.smul_apply, hu j, smul_zero]
  by_contra hne
  have hpos := F16.Glue.geometricForm_pos cs u hne
  rw [hall u] at hpos
  exact lt_irrefl 0 hpos

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in

theorem exists_coweights [Finite W] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := by
  classical
  obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights cs
  exact ⟨ω, hω⟩

open Classical in

theorem stab_coweight [Finite W] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0) (i : B) :
    (∀ w : W, F16.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i ↔ w ∈ F16.parabolic cs {i}ᶜ) ∧
      ∀ v : B →₀ ℝ, (∀ w ∈ F16.parabolic cs {i}ᶜ, F16.CoxeterSystem.geometricRepresentation cs w v = v) ↔
        ∃ t : ℝ, v = t • ω i := by
  classical
  refine ⟨fun w => ?_, ?_⟩
  · have h : (∀ t ∈ ({i} : Set B), F16.CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔
        w ∈ F16.parabolic cs {i}ᶜ := F20.Glue.fixer_fundamentalWeights cs (ω := ω) hω {i} w
    simpa using h
  · intro v
    have hfix : ∀ w : W, w ∈ F16.parabolic cs {i}ᶜ →
        F16.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i := by
      intro w hw
      have h : (∀ t ∈ ({i} : Set B), F16.CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔
          w ∈ F16.parabolic cs {i}ᶜ := F20.Glue.fixer_fundamentalWeights cs (ω := ω) hω {i} w
      exact h.2 hw i (Set.mem_singleton i)
    constructor
    · intro hv
      have hj : ∀ j, j ≠ i → F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
        intro j hji
        have hs : cs.simple j ∈ F16.parabolic cs {i}ᶜ :=
          F16.Glue.simple_mem_parabolic cs (Set.mem_compl_singleton_iff.mpr hji)
        have h := hv _ hs
        rw [F16.Glue.geometricRepresentation_simple_apply] at h
        have h2 : (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v) • simpleRoot j = 0 :=
          sub_eq_self.mp h
        have hne : simpleRoot j ≠ (0 : B →₀ ℝ) := Finsupp.single_ne_zero.mpr one_ne_zero
        rcases smul_eq_zero.mp h2 with h3 | h3
        · linarith
        · exact absurd h3 hne
      refine ⟨F16.CoxeterMatrix.geometricForm M (simpleRoot i) v, ?_⟩
      have hu : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j)
          (v - F16.CoxeterMatrix.geometricForm M (simpleRoot i) v • ω i) = 0 := by
        intro j
        rw [map_sub, map_smul, hω i j]
        by_cases hji : j = i
        · subst hji
          simp
        · rw [ite_eq_right hji, hj j hji]
          simp
      exact sub_eq_zero.mp (eq_zero_of_form_simpleRoot cs _ hu)
    · rintro ⟨t, rfl⟩ w hw
      rw [map_smul, hfix w hw]

open Classical in
/-- **`w₀ ω_i = -ω_{ι i}`** (`σ(w₀) α_j = -α_{ι j}` and `B` is `W`-invariant). -/
theorem longest_coweight [Finite W] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0) (i : B) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i) = -ω (F16.opp cs Set.univ i) := by
  classical
  have hw0 : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 := F20.Glue.longest_mul_self cs
  have hinvol : Function.Involutive (F16.opp cs Set.univ) := (F20.Glue.opp_univ_involutive cs).1
  have hsr : ∀ k, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot k) =
      -simpleRoot (F16.opp cs Set.univ k) := fun k => F20.Glue.longest_simpleRoot cs k
  rw [← sub_eq_zero]
  apply eq_zero_of_form_simpleRoot cs
  intro j
  have hB : F16.CoxeterMatrix.geometricForm M (simpleRoot j)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i)) =
      F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot j)) (ω i) := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (F16.longest cs Set.univ)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot j)) (ω i),
      ← F16.Glue.geometricRepresentation_mul_apply, hw0, F16.Glue.geometricRepresentation_one_apply]
  rw [map_sub, hB, hsr j]
  simp only [map_neg, LinearMap.neg_apply]
  rw [hω i (F16.opp cs Set.univ j), hω (F16.opp cs Set.univ i) j]
  by_cases h : j = F16.opp cs Set.univ i
  · have h' : F16.opp cs Set.univ j = i := by rw [h, hinvol i]
    rw [ite_eq_left h', ite_eq_left h]
    ring
  · have h' : ¬ F16.opp cs Set.univ j = i := fun h'' => h (by rw [← h'', hinvol j])
    rw [ite_eq_right h', ite_eq_right h]
    ring

end Exports

end Coweight

end F51
