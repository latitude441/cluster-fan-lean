/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P5rsr
public import Library.Steps.Crl6
public import Library.Steps.P5cong
public import Library.Base051.DihApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5L59B

open F16 Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The opposition involution `ι = -w_0` on the nodes: `w_0 s_i w_0 = s_{ι i}`. -/
noncomputable def iot (cs : CoxeterSystem M W) (i : B) : B := F16.opp cs Set.univ i

/-- The nodes `i` such that `-α_i` lies in the orbit of the label `a` under the rotation. -/
def negs [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : Set B :=
  {i | ∃ k : ℕ, (Rphi χ)^[k] a = -simpleRoot i}

/-- (b1): the two kinds of orbit. -/
def L59B1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ a ∈ aPos cs,
      (∃ i, iot cs i ≠ i ∧ Function.minimalPeriod (Rphi χ) a = χ.order + 2 ∧ negs χ a = {i, iot cs i}) ∨
      (∃ i, iot cs i = i ∧ 2 * Function.minimalPeriod (Rphi χ) a = χ.order + 2 ∧ negs χ a = {i})

/-- (b2): `h` even. -/
def L59B2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Even χ.order →
      (∀ a ∈ aPos cs, Function.minimalPeriod (Rphi χ) a = χ.order + 2 → ∀ i ∈ negs χ a,
          (Rphi χ)^[(χ.order + 2) / 2] (-simpleRoot i) = -simpleRoot (iot cs i) ∧ χ.colour (iot cs i) = χ.colour i) ∧
        ∀ i, χ.colour (iot cs i) = χ.colour i

/-- (b3): `h` odd, the orbits. -/
def L59B3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Odd χ.order → ∀ a ∈ aPos cs,
      Function.minimalPeriod (Rphi χ) a = χ.order + 2 ∧ ∀ c : Bool, ∃! j, χ.colour j = c ∧ j ∈ negs χ a

/-- (b4): `h` odd, neither of the two involutions fixes a positive root. -/
def L59B4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Odd χ.order → ∀ a ∈ aPos cs, (∀ i, a ≠ -simpleRoot i) →
      Sphi χ a ≠ a ∧ Sphi χ (Rphi χ a) ≠ a

def UNIT_P5L59B : Prop := L59B1 ∧ L59B2 ∧ L59B3 ∧ L59B4

end P5L59B

namespace HXP5L59BAux

open F16 Function P5L59B

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a : B →₀ ℝ}

private theorem period_alternatives (hirr : IsIrreducible M) (ha : a ∈ aPos cs) :
    minimalPeriod (Rphi χ) a = χ.order + 2 ∨ 2 * minimalPeriod (Rphi χ) a = χ.order + 2 := by
  let d := minimalPeriod (Rphi χ) a
  change d = χ.order + 2 ∨ 2 * d = χ.order + 2
  have order := F51.Base.rot_order cs hirr χ
  have period : IsPeriodicPt (Rphi χ) (χ.order + 2) a := order.1 a ha
  have hpos : 0 < d := IsPeriodicPt.minimalPeriod_pos (by omega) period
  have hle : d ≤ χ.order + 2 := IsPeriodicPt.minimalPeriod_le (by omega) period
  by_cases hfull : d = χ.order + 2
  · exact Or.inl hfull
  · right
    have hmod : (2 * d) % (χ.order + 2) = 0 :=
      Nat.mod_eq_zero_of_dvd (order.2 d a ha iterate_minimalPeriod)
    rw [F47.HalfApi.mod_of_lt_two_mul (show 2 * d < 2 * (χ.order + 2) by omega)] at hmod
    split_ifs at hmod <;> omega

omit [Finite W] in
private theorem negs_eq_after_hit (hp : IsPeriodicPt (Rphi χ) (χ.order + 2) a)
    {i : B} {k : ℕ} (hit : (Rphi χ)^[k] a = -simpleRoot i) :
    negs χ a = negs χ (-simpleRoot i) := by
  have hk := (hp.iterate_mod_apply k).trans hit
  have hklt : k % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
  have hback : (Rphi χ)^[(χ.order + 2) - k % (χ.order + 2)] (-simpleRoot i) = a := by
    rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel hklt.le]
    exact hp
  ext j
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + ((χ.order + 2) - k % (χ.order + 2)), by rwa [iterate_add_apply, hback]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + k, by rwa [iterate_add_apply, hit]⟩

private theorem same_or_opposite (hirr : IsIrreducible M) {i j : B}
    (hj : j ∈ negs χ (-simpleRoot i)) : j = i ∨ j = iot cs i := by
  obtain ⟨k, hk⟩ := hj
  rcases F51.DihApi.rot_stab cs hirr χ k i j hk with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact Or.inr h.symm
  · exact Or.inr h.symm

private theorem negs_pair (hirr : IsIrreducible M) {i : B}
    (hiot : iot cs i ∈ negs χ (-simpleRoot i)) : negs χ (-simpleRoot i) = {i, iot cs i} := by
  ext j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact same_or_opposite hirr
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact hiot

private theorem even_half_on_negative (hirr : IsIrreducible M) (heven : Even χ.order) (i : B) :
    (Rphi χ)^[(χ.order + 2) / 2] (-simpleRoot i) = -simpleRoot (iot cs i) :=
  ((F51.HalfApi.half_gamma cs hirr χ).1 heven _ (F44.Vert.neg_simpleRoot_mem_aPos cs i)).trans
    (F51.DihApi.iota_neg cs i)

private theorem even_orbit (hirr : IsIrreducible M) (heven : Even χ.order) (ha : a ∈ aPos cs) :
    (∃ i, iot cs i ≠ i ∧ minimalPeriod (Rphi χ) a = χ.order + 2 ∧ negs χ a = {i, iot cs i}) ∨
    (∃ i, iot cs i = i ∧ 2 * minimalPeriod (Rphi χ) a = χ.order + 2 ∧ negs χ a = {i}) := by
  obtain ⟨k, i, hit⟩ := (F51.Base.exists_rphi_negSimple cs hirr χ).2 a ha
  have period : IsPeriodicPt (Rphi χ) (χ.order + 2) a := (F51.Base.rot_order cs hirr χ).1 a ha
  have hperiod := minimalPeriod_apply_iterate (mk_mem_periodicPts (by omega) period) k
  rw [hit] at hperiod
  have half := even_half_on_negative hirr heven i
  have hnegs := (negs_eq_after_hit period hit).trans (negs_pair hirr ⟨_, half⟩)
  rcases period_alternatives (χ := χ) hirr ha with hfull | hshort
  · left
    refine ⟨i, ?_, hfull, hnegs⟩
    intro hfix
    have hreturn : IsPeriodicPt (Rphi χ) ((χ.order + 2) / 2) (-simpleRoot i) :=
      half.trans (congrArg (fun j => -simpleRoot j) hfix)
    have hle := IsPeriodicPt.minimalPeriod_le (by omega) hreturn
    rw [hperiod] at hle
    omega
  · right
    have hindex : (χ.order + 2) / 2 = minimalPeriod (Rphi χ) (-simpleRoot i) := by
      rw [hperiod]
      omega
    have hfix : iot cs i = i := by
      rw [hindex, iterate_minimalPeriod] at half
      exact F51.DihApi.neg_simpleRoot_inj' half.symm
    rw [hfix, Set.pair_eq_singleton] at hnegs
    exact ⟨i, hfix, hshort, hnegs⟩

private theorem odd_orbits [DecidableEq B] (hirr : IsIrreducible M) (hodd : Odd χ.order)
    (ha : a ∈ aPos cs) : minimalPeriod (Rphi χ) a = χ.order + 2 ∧
      ∀ c : Bool, ∃! j, χ.colour j = c ∧ j ∈ negs χ a := by
  have crl6 : CRL6.L6 := CRL6.unitProof_CRL6
  obtain ⟨_, white, black, _⟩ := crl6 B W M cs hirr χ hodd a ha
  refine ⟨?_, ?_⟩
  · rcases period_alternatives (χ := χ) hirr ha with hfull | hshort
    · exact hfull
    · obtain ⟨m, hm⟩ := hodd
      omega
  · intro c
    cases c
    · exact white
    · exact black

private theorem odd_orbit_pair [DecidableEq B] (hirr : IsIrreducible M) (hodd : Odd χ.order)
    (ha : a ∈ aPos cs) :
    ∃ i, iot cs i ≠ i ∧ minimalPeriod (Rphi χ) a = χ.order + 2 ∧ negs χ a = {i, iot cs i} := by
  obtain ⟨hlength, colours⟩ := odd_orbits hirr hodd ha
  obtain ⟨i, hi, _⟩ := colours false
  obtain ⟨j, hj, _⟩ := colours true
  have hji : j ≠ i := fun e => Bool.false_ne_true (hi.1.symm.trans (e ▸ hj.1))
  obtain ⟨k, hit⟩ := hi.2
  have period : IsPeriodicPt (Rphi χ) (χ.order + 2) a := (F51.Base.rot_order cs hirr χ).1 a ha
  have hnegs := negs_eq_after_hit period hit
  have hj' : j ∈ negs χ (-simpleRoot i) := by
    rw [← hnegs]
    exact hj.2
  have hopp := (same_or_opposite hirr hj').resolve_left hji
  have hiot : iot cs i ∈ negs χ (-simpleRoot i) := hopp ▸ hj'
  exact ⟨i, fun hfix => hji (hopp.trans hfix), hlength, hnegs.trans (negs_pair hirr hiot)⟩

private theorem orbit_classification : L59B1 := by
  intro B W _ _ M _ _ cs hirr χ a ha
  rcases Nat.even_or_odd χ.order with heven | hodd
  · exact even_orbit hirr heven ha
  · exact Or.inl (odd_orbit_pair hirr hodd ha)

private theorem even_steps_and_colours : L59B2 := by
  intro B W _ _ M _ _ cs hirr χ heven
  have colours : ∀ i, χ.colour (iot cs i) = χ.colour i := (F51.Iota.opp_colour cs hirr χ).1.mp heven
  exact ⟨fun _ _ _ i _ => ⟨even_half_on_negative hirr heven i, colours i⟩, colours⟩

private theorem odd_no_positive_fixed : L59B4 := by
  intro B W _ _ M _ _ cs hirr χ hodd a ha hneg
  have hpos : a ∈ positiveRoots cs := (F16.mem_aPos cs a).1 ha |>.resolve_right
    (fun ⟨i, hi⟩ => hneg i hi)
  have crl6 : CRL6.L6 := CRL6.unitProof_CRL6
  exact (crl6 B W M cs hirr χ hodd a ha).2.2.2 hpos.2

end HXP5L59BAux

theorem P5L59B.unitProof_P5L59B : P5L59B.UNIT_P5L59B := by
  refine ⟨HXP5L59BAux.orbit_classification, HXP5L59BAux.even_steps_and_colours, ?_,
    HXP5L59BAux.odd_no_positive_fixed⟩
  intro B W _ _ M _ _ cs hirr χ hodd a ha
  exact HXP5L59BAux.odd_orbits hirr hodd ha
