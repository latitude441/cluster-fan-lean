/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2l6a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2BSIGN

/-- **B_(-m)(Z, X) = (-1)^(dim X - dim Z) B_m(Z, X).** -/
def BSIGNI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (Z X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Z → P2T1.IsFlat cs X → Z ≤ X → ∀ m : ℤ,
      P2L1F.Bm cs Z X (-m) = (-1 : ℚ) ^ (Module.finrank ℝ X - Module.finrank ℝ Z) * P2L1F.Bm cs Z X m

def UNIT_P2BSIGN : Prop := BSIGNI

end P2BSIGN

namespace HXP2BSIGNAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

/-- `D(Z, X)`: the sum of the `dim X_C` over the components `C` of `W_Z`. -/
noncomputable def Dsum (Z X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  ∑ C ∈ (Set.toFinite {C : Set W | P2L1F.IsComp cs Z C}).toFinset, P2L1F.dimXC cs C X

/-- The flats inside `X` form a finite set. -/
theorem finIv (X : Submodule ℝ (B →₀ ℝ)) :
    {Z : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs Z ∧ ⊥ ≤ Z ∧ Z ≤ X}.Finite :=
  (HXP2L1FAux.finite_flats cs).subset (fun _ h => h.1)

/-- `B_m(Z, X)` as a product over the finite set of components of `W_Z`. -/
theorem Bm_fin {Z X : Submodule ℝ (B →₀ ℝ)} (hZX : Z ≤ X) (m : ℤ) :
    P2L1F.Bm cs Z X m = ∏ C ∈ (Set.toFinite {C : Set W | P2L1F.IsComp cs Z C}).toFinset,
      ((m : ℚ) * P2L1F.coxNumC cs C) ^ P2L1F.dimXC cs C X := by
  unfold P2L1F.Bm
  rw [if_pos hZX]
  exact finprod_mem_eq_finite_toFinset_prod (fun C : Set W => ((m : ℚ) * P2L1F.coxNumC cs C) ^ P2L1F.dimXC cs C X)
    (Set.toFinite {C : Set W | P2L1F.IsComp cs Z C})

/-- `B_m(Z, X) = m^D B_1(Z, X)`. -/
theorem Bm_scale {Z X : Submodule ℝ (B →₀ ℝ)} (hZX : Z ≤ X) (m : ℤ) :
    P2L1F.Bm cs Z X m = (m : ℚ) ^ Dsum cs Z X * P2L1F.Bm cs Z X 1 := by
  rw [Bm_fin cs hZX m, Bm_fin cs hZX 1, Dsum,
    ← Finset.prod_pow_eq_pow_sum _ (fun C => P2L1F.dimXC cs C X) (m : ℚ), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [mul_pow, Int.cast_one, one_mul]

theorem Bm_one_nonneg {Z X : Submodule ℝ (B →₀ ℝ)} (hZX : Z ≤ X) : 0 ≤ P2L1F.Bm cs Z X 1 := by
  rw [Bm_fin cs hZX 1]
  refine Finset.prod_nonneg fun C _ => pow_nonneg ?_ _
  rw [Int.cast_one, one_mul]
  unfold P2L1F.coxNumC
  positivity

/-- The identity of the projected normals at `Y = 0` for irreducible `W`, at `t = q`. -/
theorem pn_bot (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) {X : Submodule ℝ (B →₀ ℝ)}
    (hX : P2T1.IsFlat cs X) (q : ℚ) (m : ℤ) :
    (q + (m : ℚ) * P2L1F.coxNumC cs (P2L1F.reflsOf cs ⊥)) ^ Module.finrank ℝ X =
      ∑ Z ∈ (finIv cs X).toFinset, q ^ P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z * P2L1F.Bm cs Z X m := by
  have h := HXP2L1FAux.projected_normals cs ⊥ X (HXP2L1FAux.bot_isFlat cs χ) hX bot_le (fun _ => q) m
  simp only [HXP2L1FAux.isComp_bot_iff cs hirr, finprod_cond_eq_left,
    HXP2L1FAux.dimXC_all_reflections cs χ hX] at h
  rw [h]
  exact finsum_mem_eq_finite_toFinset_sum
    (fun Z : Submodule ℝ (B →₀ ℝ) => q ^ P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z * P2L1F.Bm cs Z X m) (finIv cs X)

/-- For every flat `Z ⊆ X`: `B_1(Z, X) = 0` or `(-1)^(dim X + e(Z) + D(Z, X)) = 1`. -/
theorem parity (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) {X : Submodule ℝ (B →₀ ℝ)}
    (hX : P2T1.IsFlat cs X) :
    ∀ Z ∈ (finIv cs X).toFinset, P2L1F.Bm cs Z X 1 *
      (1 - (-1 : ℚ) ^ (Module.finrank ℝ X + P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z + Dsum cs Z X)) = 0 := by
  have mem : ∀ Z ∈ (finIv cs X).toFinset, P2T1.IsFlat cs Z ∧ ⊥ ≤ Z ∧ Z ≤ X := fun Z hZ =>
    (Set.Finite.mem_toFinset _).mp hZ
  have e1 := pn_bot cs χ hirr hX 1 1
  have e2 := pn_bot cs χ hirr hX (-1) (-1)
  simp only [one_pow, one_mul, Int.cast_one] at e1
  have e2' : ((-1 : ℚ) + ((-1 : ℤ) : ℚ) * P2L1F.coxNumC cs (P2L1F.reflsOf cs ⊥)) ^ Module.finrank ℝ X =
      ∑ Z ∈ (finIv cs X).toFinset, (-1 : ℚ) ^ P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z *
        ((-1 : ℚ) ^ Dsum cs Z X * P2L1F.Bm cs Z X 1) := by
    rw [e2]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    rw [Bm_scale cs (mem Z hZ).2.2 (-1)]
    push_cast
    rfl
  have hneg : ((-1 : ℚ) + ((-1 : ℤ) : ℚ) * P2L1F.coxNumC cs (P2L1F.reflsOf cs ⊥)) ^ Module.finrank ℝ X =
      (-1 : ℚ) ^ Module.finrank ℝ X * (1 + P2L1F.coxNumC cs (P2L1F.reflsOf cs ⊥)) ^ Module.finrank ℝ X := by
    rw [← mul_pow]; congr 1; push_cast; ring
  rw [hneg, e1] at e2'
  have hsq : (-1 : ℚ) ^ Module.finrank ℝ X * (-1 : ℚ) ^ Module.finrank ℝ X = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsum : ∑ Z ∈ (finIv cs X).toFinset, P2L1F.Bm cs Z X 1 *
      (1 - (-1 : ℚ) ^ (Module.finrank ℝ X + P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z + Dsum cs Z X)) = 0 := by
    have e3 := congrArg (fun r => (-1 : ℚ) ^ Module.finrank ℝ X * r) e2'
    simp only [Finset.mul_sum, ← mul_assoc, hsq, one_mul] at e3
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, e3, pow_add]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun Z _ => ?_
    ring
  have hnn : ∀ Z ∈ (finIv cs X).toFinset, 0 ≤ P2L1F.Bm cs Z X 1 *
      (1 - (-1 : ℚ) ^ (Module.finrank ℝ X + P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z + Dsum cs Z X)) := by
    intro Z hZ
    refine mul_nonneg (Bm_one_nonneg cs (mem Z hZ).2.2) ?_
    rcases neg_one_pow_eq_or ℚ (Module.finrank ℝ X + P2L1F.dimXC cs (P2L1F.reflsOf cs ⊥) Z + Dsum cs Z X)
      with hk | hk <;> rw [hk] <;> norm_num
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum

end HXP2BSIGNAux

open HXP2BSIGNAux in
theorem P2BSIGN.unitProof_P2BSIGN : P2BSIGN.UNIT_P2BSIGN := by
  intro B W _ _ _ _ _ M cs χ hirr Z X hZ hX hZX m
  have hZs : Z ∈ (finIv cs X).toFinset := (Set.Finite.mem_toFinset _).mpr ⟨hZ, bot_le, hZX⟩
  have hterm := parity cs χ hirr hX Z hZs
  rw [HXP2L1FAux.dimXC_all_reflections cs χ hZ] at hterm
  rw [Bm_scale cs hZX (-m), Bm_scale cs hZX m]
  rcases mul_eq_zero.mp hterm with h0 | h1
  · rw [h0]; ring
  · have key : (-1 : ℚ) ^ (Module.finrank ℝ X + Module.finrank ℝ Z + Dsum cs Z X) = 1 := by linarith
    have hle : Module.finrank ℝ Z ≤ Module.finrank ℝ X := Submodule.finrank_mono hZX
    obtain ⟨a, ha⟩ : ∃ a, Module.finrank ℝ X = a + Module.finrank ℝ Z := ⟨_, (Nat.sub_add_cancel hle).symm⟩
    rw [ha, Nat.add_sub_cancel]
    rw [ha] at key
    have hpow : (((-m : ℤ)) : ℚ) ^ Dsum cs Z X = (-1 : ℚ) ^ Dsum cs Z X * (m : ℚ) ^ Dsum cs Z X := by
      push_cast; rw [← mul_pow]; ring
    rw [hpow]
    rcases neg_one_pow_eq_or ℚ (Dsum cs Z X) with hD | hD <;> rcases neg_one_pow_eq_or ℚ a with ha' | ha' <;>
      rcases neg_one_pow_eq_or ℚ (Module.finrank ℝ Z) with hz | hz <;>
      simp only [pow_add, hD, ha', hz] at key ⊢ <;> (try norm_num at key) <;> (try ring)
