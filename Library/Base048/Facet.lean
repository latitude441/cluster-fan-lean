/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base048.Ncc
public import Library.Base048.Gamma

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48.Facet

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## Exports -/

theorem facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaJV χ) :
    f.card ≤ Fintype.card B ∧ (f.card = Fintype.card B ↔ jvProd χ f = χ.prod true * χ.prod false) := by
  obtain ⟨-, hle, hlen⟩ := (Gamma.mem_gammaJV χ f).1 hf
  have hn := RlApi.reflLength_le_card cs (jvProd χ f)
  have hc := Ncc.reflLength_cox cs χ
  refine ⟨by omega, ?_, ?_⟩
  · intro hcard
    rw [RlApi.absLe_iff] at hle
    have h0 : reflLength cs ((jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) = 0 := by omega
    rw [RlApi.reflLength_eq_zero_iff, inv_mul_eq_one] at h0
    exact h0
  · intro h
    rw [← hlen, h, hc]

end F48.Facet
