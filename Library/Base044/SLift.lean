/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base044.Orth
public import Library.Base044.Vert

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F44

namespace SLift

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in

theorem slift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ v ∈ verts (cpf cs χ),
      Sx χ v = ⟨Sphi χ v.root, if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  intro v hv
  have hu := Vert.chooseU_vert cs χ hv
  obtain ⟨a, y⟩ := v
  dsimp only at hu ⊢
  rw [Bridge.Sx_mk]
  congr 1
  rw [F16.Glue.geometricRepresentation_mul_apply]
  split_ifs with h
  · -- (i) `a = -α_i`, `i` white: level 0, `λ = s_i c_w`, `S a = a`
    obtain ⟨i, hi, rfl⟩ := h
    have hlev : -simpleRoot i ∈ lev χ 0 := (Bridge.mem_lev_zero χ _).2 ⟨i, hi, rfl⟩
    have hlam : lam χ (-simpleRoot i) = cs.simple i * χ.prod false := by
      unfold lam
      rw [Bridge.lvlFactor_of_mem χ _ 0 hlev, Vert.rootRefl_neg_simpleRoot]
    rw [hlam, Vert.sphi_white χ hi, Orth.simple_cw_xv_white cs χ hi, hu]
  · -- off level 0: `λ = c_w`
    have hnlev : a ∉ lev χ 0 := fun h' => h ((Bridge.mem_lev_zero χ a).1 h')
    have hlam : lam χ a = χ.prod false := by
      unfold lam
      rw [Bridge.lvlFactor_of_not_mem χ a 0 hnlev, one_mul]
    rw [hlam]
    by_cases hb : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · -- (ii) `a = ±α_i`, `i` black: `S a = -a`, `c_w` fixes `x_a`
      obtain ⟨i, hi, hai⟩ := hb
      have hS : Sphi χ a = -a := by
        rcases hai with rfl | rfl
        · exact Vert.sphi_black_pos χ hi
        · rw [Vert.sphi_black_neg χ hi, neg_neg]
      have hfix : ∀ j, χ.colour j = false → a j = 0 := by
        classical
        intro j hj
        have hji : j ≠ i := fun hji' => by
          rw [hji', hi] at hj
          exact Bool.noConfusion hj
        rcases hai with rfl | rfl
        · simp [simpleRoot, Ne.symm hji]
        · simp [simpleRoot, Ne.symm hji]
      rw [hS, Orth.xv_neg, map_neg, Orth.cw_fix cs χ a hfix, map_neg, hu]
    · -- (iii) otherwise: `S a = c_b a`, `x_{c_b a} = -c_w x_a`, `c_w c_w = 1`
      rw [Vert.sphi_other χ h hb, (Bridge.x_comm cs χ a).1, map_neg,
        ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod false),
        Bridge.prod_mul_self cs χ false, F16.Glue.geometricRepresentation_one_apply, map_neg, hu]

end SLift

end F44
