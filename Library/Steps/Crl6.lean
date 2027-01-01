/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base051.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CRL6

open F16

/-- Lemma 6 for odd `h`. -/
def L6 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, Odd χ.order → ∀ a ∈ aPos cs,
      Odd (Function.minimalPeriod (Rphi χ) a) ∧
      (∃! j, χ.colour j = false ∧ ∃ k : ℕ, (Rphi χ)^[k] a = -simpleRoot j) ∧
      (∃! j, χ.colour j = true ∧ ∃ k : ℕ, (Rphi χ)^[k] a = -simpleRoot j) ∧
      (IsNonneg a → Sphi χ a ≠ a ∧ Sphi χ (Rphi χ a) ≠ a)

def UNIT_CRL6 : Prop := L6

end CRL6

namespace HXCRL6Aux

open F16

/-- On an odd cycle, stepping by two reaches each level at a unique time modulo its size. -/
theorem unique_level_time {N : ℕ} (hN : Odd N) (i : ℕ) (t : Fin N) :
    ∃! k : Fin N, (i + 2 * k.val) % N = t.val := by
  let step (k : Fin N) : Fin N :=
    ⟨(i + 2 * k.val) % N, Nat.mod_lt _ ((Nat.zero_le t.val).trans_lt t.isLt)⟩
  have hinj : Function.Injective step := by
    intro x y heq
    have h : i + 2 * x.val ≡ i + 2 * y.val [MOD N] := congrArg Fin.val heq
    have hxy := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hN)
      (Nat.ModEq.add_left_cancel' i h)
    exact Fin.ext (hxy.eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj t
  refine ⟨k, congrArg Fin.val hk, ?_⟩
  intro l hl
  exact hinj ((Fin.ext hl : step l = t).trans hk.symm)

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a : B →₀ ℝ}

/-- If a level consists of the negative simples of one colour, an orbit hits exactly one of them. -/
theorem unique_negative_at_level (levels : F47.LevelsL1 χ)
    (period : Function.IsPeriodicPt (Rphi χ) (χ.order + 2) a) (hN : Odd (χ.order + 2))
    {i t : ℕ} (hi : i ≤ χ.order + 1) (hai : a ∈ lev χ i) (ht : t ≤ χ.order + 1)
    (colour : Bool) (endLevel : lev χ t = {v | ∃ j, χ.colour j = colour ∧ v = -simpleRoot j}) :
    ∃! j, χ.colour j = colour ∧ ∃ k : ℕ, (Rphi χ)^[k] a = -simpleRoot j := by
  obtain ⟨k, hk, uniqueTime⟩ := unique_level_time hN i ⟨t, by omega⟩
  change (i + 2 * k.val) % (χ.order + 2) = t at hk
  have hit := F47.Shared.lev_iterate cs χ levels hi hai k.val
  rw [hk, endLevel] at hit
  obtain ⟨j, hj, hroot⟩ := hit
  refine ⟨j, ⟨hj, k.val, hroot⟩, ?_⟩
  rintro j' ⟨hj', n, hn⟩
  let q : Fin (χ.order + 2) := ⟨n % (χ.order + 2), Nat.mod_lt _ (by omega)⟩
  have hq : (Rphi χ)^[q.val] a = -simpleRoot j' := (period.iterate_mod_apply n).trans hn
  have hmem := F47.Shared.lev_iterate cs χ levels hi hai q.val
  rw [hq] at hmem
  have hend : -simpleRoot j' ∈ lev χ t := by
    rw [endLevel]
    exact ⟨j', hj', rfl⟩
  have hlt : (i + 2 * q.val) % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
  have hqk : q = k := uniqueTime q
    (F47.Shared.lev_unique cs χ levels (Nat.le_of_lt_succ hlt) ht hmem hend)
  rw [hqk] at hq
  exact F20.TauApi.TauInt.neg_simpleRoot_inj (hq.symm.trans hroot)

/-- On the interior levels, the two reflections would require respectively 2i = h+2 or 2i = h. -/
theorem positive_not_fixed (levels : F47.LevelsL1 χ) (hodd : Odd χ.order)
    (ha : a ∈ aPos cs) {i : ℕ} (hi : i ≤ χ.order + 1) (hai : a ∈ lev χ i)
    (hpos : IsNonneg a) : Sphi χ a ≠ a ∧ Sphi χ (Rphi χ a) ≠ a := by
  have hneg : ∀ j, a ≠ -simpleRoot j := F20.TauApi.TauInt.ne_neg_simpleRoot_of_nonneg hpos
  have hzero : a ∉ lev χ 0 := by
    rw [F47.Shared.lev_zero]
    exact fun ⟨j, _, hj⟩ => hneg j hj
  have hblack : ¬ ∃ j, χ.colour j = true ∧ a = -simpleRoot j :=
    fun ⟨j, _, hj⟩ => hneg j hj
  have htop : a ∉ lev χ (χ.order + 1) := by
    rwa [(F47.Shared.top_levels cs χ levels).2]
  have hi0 : i ≠ 0 := fun e => hzero (e ▸ hai)
  have hitop : i ≠ χ.order + 1 := fun e => htop (e ▸ hai)
  have hlo : 1 ≤ i := by omega
  have hhi : i ≤ χ.order := by omega
  obtain ⟨black, white, _⟩ := F47.blocks_lev cs χ levels
  have hs : Sphi χ a ∈ lev χ (χ.order + 2 - i) := by
    rw [F47.Shared.sphi_of_not_mem_lev_zero χ hzero, ← black i hlo hi]
    exact Set.mem_image_of_mem _ hai
  have hsr : Sphi χ (Rphi χ a) ∈ lev χ (χ.order - i) := by
    rw [F47.Shared.sr_of_not_negBlack cs χ ha hblack, ← white i hhi]
    exact Set.mem_image_of_mem _ hai
  obtain ⟨p, hp⟩ := hodd
  constructor
  · intro e
    rw [e] at hs
    have := F47.Shared.lev_unique cs χ levels hi (by omega : χ.order + 2 - i ≤ χ.order + 1) hai hs
    omega
  · intro e
    rw [e] at hsr
    have := F47.Shared.lev_unique cs χ levels hi (by omega : χ.order - i ≤ χ.order + 1) hai hsr
    omega

end HXCRL6Aux

theorem CRL6.unitProof_CRL6 : CRL6.UNIT_CRL6 := by
  intro B W _ _ _ _ M cs hirr χ hodd a ha
  have levels := F51.Base.levelsL1_F47 cs hirr χ
  obtain ⟨i, ⟨hi, hai⟩, _⟩ := levels.2.1 a ha
  have period : Function.IsPeriodicPt (F16.Rphi χ) (χ.order + 2) a :=
    (F51.Base.rot_order cs hirr χ).1 a ha
  have hN : Odd (χ.order + 2) := by
    obtain ⟨p, hp⟩ := hodd
    exact ⟨p + 1, by omega⟩
  refine ⟨hN.of_dvd_nat period.minimalPeriod_dvd, ?_, ?_, ?_⟩
  · exact HXCRL6Aux.unique_negative_at_level levels period hN hi hai (Nat.zero_le _)
      false (F47.Shared.lev_zero χ)
  · exact HXCRL6Aux.unique_negative_at_level levels period hN hi hai le_rfl
      true (F47.Shared.top_levels cs χ levels).2
  · exact HXCRL6Aux.positive_not_fixed levels hodd ha hi hai
