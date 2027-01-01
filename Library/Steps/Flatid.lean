/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Hxflatb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem FUSS.unitProof_FUSS : FUSS.UNIT_FUSS := by
  refine ⟨?_, ?_, ?_⟩
  · intro B W _ _ M _ _ cs hM χ m hm
    obtain ⟨h1, h2⟩ := HXFUSS.whole ⟨B, M, W, cs, χ, hM⟩ m hm
    exact ⟨h1, h2.symm⟩
  · intro B W _ _ M _ _ cs hM χ m hm
    obtain ⟨h1, h2⟩ := HXFUSS.positive ⟨B, M, W, cs, χ, hM⟩ m hm
    exact ⟨h1, h2.symm⟩
  · intro B W _ _ M _ _ cs χ
    exact ⟨HXFUSS.gamma_one χ, HXFUSS.cpf_one cs χ⟩

theorem FLAT.unitProof_FLAT : FLAT.UNIT_FLAT := by
  intro B W _ _ M _ _ cs hM χ m hm L
  obtain ⟨h1, h2⟩ := HXFLAT.flat ⟨B, M, W, cs, χ, hM⟩ m hm L
  refine ⟨h1, ?_⟩
  rw [← h2]
  exact Nat.cast_sub (Finset.card_le_univ L)

theorem FLAT.unitProof_FLATID : FLAT.UNIT_FLATID := by
  intro B W _ _ M _ _ cs hM χ m hm w
  exact HXFLAT.rows ⟨B, M, W, cs, χ, hM⟩ m hm w
