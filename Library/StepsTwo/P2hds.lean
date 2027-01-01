/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2t1a
public import Library.StepsTwo.P2t1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L10G

open Finset F1 F16

open Classical in
/-- `κ Y` is the number of chains of `a` elements below `v` in
`N C` whose first member is of type `X`, for every `v ∈ N C` with `Fix(v)` of the type of `Y`. -/
def HHEADS {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ)
    (κ : Submodule ℝ (B →₀ ℝ) → ℤ) : Prop :=
  ∀ (v : P2L2.NCt χ) (Y : Submodule ℝ (B →₀ ℝ)), P2L2.SameType cs Y (PRINTBR.fixSp cs v.1) →
    κ Y = ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (PRINTBR.fixSp cs u.1) then ((P2L2.zeta1 χ) ^ a) u v else 0

end P2L10G

namespace P2HDS

open Classical in
/-- 3.1, with the conjugacy of the
Coxeter elements of conjugate parabolic subgroups: two elements of `NC` whose fixed spaces lie in one `W`-orbit are `W`-conjugate. -/
def HCONJ {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) : Prop :=
  ∀ v w : W, v ∈ PRINTBR.NC cs χ → w ∈ PRINTBR.NC cs χ →
    P2L2.SameType cs (PRINTBR.fixSp cs v) (PRINTBR.fixSp cs w) → ∃ h : W, w = h * v * h⁻¹

open Classical in
/-- `κ(Y)`: the number of chains of `a` elements below one chosen `v ∈ NC` with `Fix(v)` of the type of `Y`, whose first member
is of type `X` (the paper's heads count); `0` when no element of `NC` has a fixed space of the type of `Y`. -/
noncomputable def kappaNC {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) : ℤ :=
  if h : ∃ v : P2L2.NCt χ, P2L2.SameType cs Y (PRINTBR.fixSp cs v.1) then
    ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (PRINTBR.fixSp cs u.1) then ((P2L2.zeta1 χ) ^ a) u h.choose else 0
  else 0

def UNIT_P2HDS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ),
    HCONJ cs χ → P2L10G.HHEADS cs χ X a (kappaNC cs χ X a)

end P2HDS

namespace HXP2HDSAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem length_mul_le (a b : W) :
    PRINTBR.reflLen cs (a * b) ≤ PRINTBR.reflLen cs a + PRINTBR.reflLen cs b := by
  obtain ⟨s, hs, hrs, hps⟩ := F9.Carter.exists_list_reflLength cs a
  obtain ⟨t, ht, hrt, hpt⟩ := F9.Carter.exists_list_reflLength cs b
  have h := F9.Carter.reflLength_le_length cs (w := a * b) (s ++ t)
    (fun v hv => (List.mem_append.mp hv).elim (hrs v) (hrt v)) (by simp [hps, hpt])
  change F9.reflLength cs (a * b) ≤ F9.reflLength cs a + F9.reflLength cs b
  simpa [List.length_append, hs, ht] using h

theorem absOrd_trans {a b c : W} (hab : PRINTBR.absOrd cs a b) (hbc : PRINTBR.absOrd cs b c) :
    PRINTBR.absOrd cs a c := by
  have h₁ := length_mul_le (cs := cs) (a⁻¹ * b) (b⁻¹ * c)
  have h₂ := length_mul_le (cs := cs) a (a⁻¹ * c)
  rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h₁
  rw [show a * (a⁻¹ * c) = c by group] at h₂
  unfold PRINTBR.absOrd at *
  omega

theorem absOrd_conj (h u w : W) :
    PRINTBR.absOrd cs (h * u * h⁻¹) (h * w * h⁻¹) ↔ PRINTBR.absOrd cs u w := by
  unfold PRINTBR.absOrd
  rw [show (h * u * h⁻¹)⁻¹ * (h * w * h⁻¹) = h * (u⁻¹ * w) * h⁻¹ by group, HXPRINTBR.reflLen_conj,
    HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj]

theorem sameType_fix_conj {X : Submodule ℝ (B →₀ ℝ)} (w u : W)
    (h : P2L2.SameType cs X (PRINTBR.fixSp cs w)) :
    P2L2.SameType cs X (PRINTBR.fixSp cs (u * w * u⁻¹)) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨u * v, ?_⟩
  have hm : (X.map (HXPRINTBR.sg cs v)).map (HXPRINTBR.sg cs u) = X.map (HXPRINTBR.sg cs (u * v)) := by
    rw [← Submodule.map_comp]
    exact congrArg (fun T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) => X.map T)
      (LinearMap.ext fun x => (HXPRINTBR.sg_mul cs u v x).symm)
  rw [← hm, ← hv]
  ext x
  constructor
  · intro hx
    refine ⟨HXPRINTBR.sg cs u⁻¹ x, HXPRINTBR.mem_fix.mpr ?_, HXPRINTBR.sg_sg_inv cs u x⟩
    have he := HXPRINTBR.mem_fix.mp hx
    simp only [HXPRINTBR.sg_mul] at he
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (HXPRINTBR.sg cs u⁻¹) he
  · rintro ⟨y, hy, rfl⟩
    apply HXPRINTBR.mem_fix.mpr
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix.mp hy]

theorem sameType_conj_iff (X : Submodule ℝ (B →₀ ℝ)) (h t : W) :
    P2L2.SameType cs X (PRINTBR.fixSp cs (h * t * h⁻¹)) ↔ P2L2.SameType cs X (PRINTBR.fixSp cs t) := by
  refine ⟨fun hx => ?_, sameType_fix_conj t h⟩
  simpa only [show h⁻¹ * (h * t * h⁻¹) * h⁻¹⁻¹ = t by group] using sameType_fix_conj _ h⁻¹ hx

theorem sameType_of_common {Y Z₁ Z₂ : Submodule ℝ (B →₀ ℝ)} (h₁ : P2L2.SameType cs Y Z₁)
    (h₂ : P2L2.SameType cs Y Z₂) : P2L2.SameType cs Z₁ Z₂ := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  refine ⟨u₂ * u₁⁻¹, ?_⟩
  rw [hu₁, hu₂, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

open Classical in
/-- The zeta matrix of the absolute order on all of `W`. -/
noncomputable def zW (cs : CoxeterSystem M W) : Matrix W W ℤ := fun u w => if PRINTBR.absOrd cs u w then 1 else 0

variable [Fintype W] [DecidableEq W]

theorem zW_pow_conj (h : W) : ∀ (a : ℕ) (u w : W), (zW cs ^ a) (h * u * h⁻¹) (h * w * h⁻¹) = (zW cs ^ a) u w
  | 0, u, w => by simp [Matrix.one_apply]
  | a + 1, u, w => by
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (MulAut.conj h).toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
    rw [zW_pow_conj h a u x]
    simp only [zW]
    by_cases hxw : PRINTBR.absOrd cs x w
    · rw [if_pos ((absOrd_conj h x w).2 hxw), if_pos hxw]
    · rw [if_neg (fun hc => hxw ((absOrd_conj h x w).1 hc)), if_neg hxw]

theorem zW_pow_out (c : W) : ∀ (a : ℕ) (u y : W), ¬ PRINTBR.absOrd cs u c → PRINTBR.absOrd cs y c →
    (zW cs ^ a) u y = 0
  | 0, u, y, hu, hy => by
    rw [pow_zero, Matrix.one_apply, if_neg]
    rintro rfl
    exact hu hy
  | a + 1, u, y, hu, hy => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : PRINTBR.absOrd cs x c
    · have : ¬ PRINTBR.absOrd cs u x := fun hux => hu (absOrd_trans hux hx)
      simp [zW, this]
    · rw [zW_pow_out c a x y hx hy, mul_zero]

variable [Fintype B]

open Classical in
theorem zeta_pow_eq (χ : F16.Bicolouring cs) : ∀ (a : ℕ) (u y : P2L2.NCt χ),
    ((P2L2.zeta1 χ) ^ a) u y = (zW cs ^ a) u.1 y.1
  | 0, u, y => by
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases huy : u = y
    · subst huy; simp
    · rw [if_neg huy, if_neg (fun h => huy (Subtype.ext h))]
  | a + 1, u, y => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype (fun x : W => PRINTBR.absOrd cs x (PRINTBR.coxC χ))]
    have h0 : ∀ x : {x : W // ¬ PRINTBR.absOrd cs x (PRINTBR.coxC χ)},
        (zW cs ^ a) u.1 x.1 * zW cs x.1 y.1 = 0 := by
      intro x
      have : ¬ PRINTBR.absOrd cs x.1 y.1 := fun hxy => x.2 (absOrd_trans hxy y.2)
      simp [zW, this]
    rw [Finset.sum_eq_zero (fun x _ => h0 x), add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zeta_pow_eq χ a u x]
    rfl

open Classical in
theorem heads_eq (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ) (v : P2L2.NCt χ) :
    (∑ u : P2L2.NCt χ, if P2L2.SameType cs X (PRINTBR.fixSp cs u.1) then ((P2L2.zeta1 χ) ^ a) u v else 0) =
      ∑ u : W, if P2L2.SameType cs X (PRINTBR.fixSp cs u) then (zW cs ^ a) u v.1 else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : W => PRINTBR.absOrd cs x (PRINTBR.coxC χ))]
  have h0 : ∀ x : {x : W // ¬ PRINTBR.absOrd cs x (PRINTBR.coxC χ)},
      (if P2L2.SameType cs X (PRINTBR.fixSp cs x.1) then (zW cs ^ a) x.1 v.1 else 0) = 0 := by
    intro x
    rw [zW_pow_out _ a x.1 v.1 x.2 v.2]
    simp
  rw [Finset.sum_eq_zero (fun x _ => h0 x), add_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [zeta_pow_eq χ a u v]

open Classical in
theorem headsW_conj (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ) (h v : W) :
    (∑ u : W, if P2L2.SameType cs X (PRINTBR.fixSp cs u) then (zW cs ^ a) u (h * v * h⁻¹) else 0) =
      ∑ u : W, if P2L2.SameType cs X (PRINTBR.fixSp cs u) then (zW cs ^ a) u v else 0 := by
  rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  rw [zW_pow_conj h a u v]
  simp only [sameType_conj_iff]

end HXP2HDSAux

theorem P2HDS.unitProof_P2HDS : P2HDS.UNIT_P2HDS := by
  classical
  intro B W _ _ _ _ _ M cs χ X a hC v Y hY
  unfold P2HDS.kappaNC
  have hex : ∃ v0 : P2L2.NCt χ, P2L2.SameType cs Y (PRINTBR.fixSp cs v0.1) := ⟨v, hY⟩
  rw [dif_pos hex]
  have hst := HXP2HDSAux.sameType_of_common hex.choose_spec hY
  obtain ⟨h, hh⟩ := hC hex.choose.1 v.1 hex.choose.2 v.2 hst
  rw [HXP2HDSAux.heads_eq, HXP2HDSAux.heads_eq, hh, HXP2HDSAux.headsW_conj]
