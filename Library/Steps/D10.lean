/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D1
public import Library.StepsL3s.Tdim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D10

open F26

/-- `θ`: the index
with `w₀ s_i w₀ = s_{ī}`, `w₀` the longest element of `W`. -/
noncomputable def theta {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) :
    (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (F16.opp cs Set.univ)

/-- `h` is even, and `h/2` is odd if and only if `θ = 1`. -/
def UNIT_D10 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    IsIrreducible M → ∀ b : B, D1.IsBranch M b →
    χ.order % 2 = 0 ∧ (theta cs = LinearMap.id ↔ χ.order / 2 % 2 = 1)

end D10

namespace D10

/-- `cos (π / m) = 0` exactly for `m = 2` (`m = 0`, the label `∞`, gives `cos 0 = 1`). -/
theorem cos_pi_div_eq_zero_iff (m : ℕ) : Real.cos (Real.pi / m) = 0 ↔ m = 2 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge m 3 with hm | hm
    · interval_cases m
      · simp at h
      · simp at h
      · rfl
    · exfalso
      have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : 0 < Real.pi / m := by positivity
      have h2 : Real.pi / m < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [Real.pi_pos]
      have := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
      linarith
  · rintro rfl
    push_cast
    exact Real.cos_pi_div_two

end D10

theorem D10.unitProof_D10 : D10.UNIT_D10 := by
  intro B W _ M _ _ cs χ hirr b hb
  classical
  let χ' : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ', irr := hirr }
  have hsys := DSYS.unitProof_DSYS
  have hkit := DKIT.unitProof_DKIT hsys.1
  have hT := hkit.1 Q
  have hbf : ∀ j : B, HXRF.bf Q (F16.simpleRoot b) (F16.simpleRoot j) = -Real.cos (Real.pi / M b j) :=
    fun j => F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) b j
  have hset : {j : B | j ≠ b ∧ HXRF.bf Q (F16.simpleRoot b) (F16.simpleRoot j) ≠ 0} =
      (F26.coxeterGraph M).neighborSet b := by
    ext j
    simp only [Set.mem_setOf_eq, SimpleGraph.mem_neighborSet, F26.coxeterGraph, SimpleGraph.fromRel_adj, hbf,
      neg_ne_zero, ne_eq, D10.cos_pi_div_eq_zero_iff, M.symmetric j b, or_self]
    exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩
  have hBr : DIMC.Br Q b := by
    have hle := hT.2.1 b
    have hge : 3 ≤ ((F26.coxeterGraph M).neighborSet b).ncard := hb
    unfold DIMC.Br
    rw [hset] at hle ⊢
    omega
  have hD := DMCL.unitProof_DMCL hkit.1 hkit.2.1 Q b hBr
  have ho : Q.chi.order = χ.order := rfl
  have hth : D10.theta cs = LinearMap.id ↔ DIMC.OppTriv Q := by
    constructor
    · intro h i
      have := LinearMap.congr_fun h (Finsupp.single i 1)
      simp only [D10.theta, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearMap.id_apply] at this
      exact (Finsupp.single_left_inj one_ne_zero).mp this
    · intro h
      have hf : F16.opp cs Set.univ = id := funext h
      show Finsupp.lmapDomain ℝ ℝ (F16.opp cs Set.univ) = LinearMap.id
      rw [hf]
      exact Finsupp.lmapDomain_id ℝ ℝ
  rw [← ho]
  exact ⟨hD.1, hth.trans hD.2⟩
