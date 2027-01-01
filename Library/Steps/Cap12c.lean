/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP12C

open RSV2
open scoped InnerProductSpace

/-- Theorem 1.2 (c), second sentence: `t_a t_b ≤ γ` iff `E(a, b) = 0`, for independent `a, b`. -/
def UNIT_CAP12C : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V) (a b : V),
    (∀ v : V, γ v = v → v = 0) → LinearIndependent ℝ ![a, b] →
      (Module.finrank ℝ (movSp (tR a * tR b)) + Module.finrank ℝ (movSp ((tR a * tR b)⁻¹ * γ)) =
          Module.finrank ℝ (movSp γ) ↔ eulerForm γ a b = 0)

end CAP12C

namespace HXCAP12CAux

open RSV2
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem finrank_mov_add_fix (w : V ≃ₗᵢ[ℝ] V) :
    Module.finrank ℝ (movSp w) + Module.finrank ℝ (fixSp w) = Module.finrank ℝ V :=
  LinearMap.finrank_range_add_finrank_ker (w.toLinearEquiv.toLinearMap - 1)

private theorem prodR_pair (a b : V) : prodR ![a, b] = tR a * tR b := by
  simp [prodR]

private theorem right_reflection_fixes {a b x : V} (hab : LinearIndependent ℝ ![a, b])
    (hx : (tR a * tR b) x - x ∈ ℝ ∙ a) : tR b x = x := by
  have ha : a ∉ ℝ ∙ b := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    exact (linearIndependent_fin2.mp hab).2 c hc
  have hstep : tR b x - x ∈ ℝ ∙ a := by
    have heq : tR b x - x = ((tR a * tR b) x - x) - (tR a (tR b x) - tR b x) := by
      change _ = (tR a (tR b x) - x) - _
      abel
    rw [heq]
    exact Submodule.sub_mem _ hx (tR_sub_mem a (tR b x))
  have hm : tR b x - x ∈ (ℝ ∙ b) ⊓ (ℝ ∙ a) := ⟨tR_sub_mem b x, hstep⟩
  rw [(Submodule.disjoint_span_singleton_of_notMem ha).eq_bot, Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

private theorem mov_reflection_pair {a b : V} (hab : LinearIndependent ℝ ![a, b]) :
    movSp (tR a * tR b) = Submodule.span ℝ (Set.range ![a, b]) := by
  let S := Submodule.span ℝ (Set.range ![a, b])
  have hfix : fixSp (tR a * tR b) = Sᗮ := by
    dsimp only [S]
    rw [Matrix.range_cons_cons_empty, Submodule.span_insert, ← Submodule.inf_orthogonal]
    ext x
    rw [mem_fixSp, Submodule.mem_inf]
    constructor
    · intro hx
      have hb := right_reflection_fixes hab (x := x) (by
        rw [hx, sub_self]
        exact Submodule.zero_mem _)
      have ha : tR a x = x := by
        change tR a (tR b x) = x at hx
        rwa [hb] at hx
      exact ⟨(Submodule.reflection_eq_self_iff (K := (ℝ ∙ a)ᗮ) x).mp ha,
        (Submodule.reflection_eq_self_iff (K := (ℝ ∙ b)ᗮ) x).mp hb⟩
    · rintro ⟨ha, hb⟩
      have ha' : tR a x = x := (Submodule.reflection_eq_self_iff x).mpr ha
      have hb' : tR b x = x := (Submodule.reflection_eq_self_iff x).mpr hb
      change tR a (tR b x) = x
      rw [hb', ha']
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, rfl⟩
    change (tR a * tR b) x - x ∈ S
    simpa only [prodR_pair] using prodR_sub_mem 2 ![a, b] x
  · change Module.finrank ℝ S ≤ Module.finrank ℝ (movSp (tR a * tR b))
    have h := finrank_mov_add_fix (tR a * tR b)
    rw [hfix] at h
    have hS := Submodule.finrank_add_finrank_orthogonal S
    omega

private theorem euler_zero_of_finrank_fix_pair (γ : V ≃ₗᵢ[ℝ] V)
    (hγ : ∀ x : V, γ x = x → x = 0) {a b : V} (hab : LinearIndependent ℝ ![a, b])
    (hd : Module.finrank ℝ (fixSp ((tR a * tR b)⁻¹ * γ)) = 2) :
    eulerForm γ a b = 0 := by
  let u := tR a * tR b
  let S := Submodule.span ℝ (Set.range ![a, b])
  let F := fixSp (u⁻¹ * γ)
  have hmov : movSp u = S := mov_reflection_pair hab
  have hle : F ≤ S.map (resolvent γ) := by
    intro x hx
    have hxu : γ x = u x := inv_apply_eq ((mem_fixSp (u⁻¹ * γ) x).mp hx)
    have hxS : x - γ x ∈ S := by
      have hm : u x - x ∈ movSp u := ⟨x, rfl⟩
      rw [hmov] at hm
      simpa only [hxu, neg_sub] using S.neg_mem hm
    refine ⟨x - γ x, hxS, ?_⟩
    have hi := congrArg (fun f : Module.End ℝ V => f x)
      (Ring.inverse_mul_cancel _ (isUnit_one_sub γ hγ))
    simpa [RSV2.resolvent] using hi
  have hS : Module.finrank ℝ (S.map (resolvent γ)) = 2 :=
    finrank_map_span ![a, b] hab _ (ker_res γ hγ)
  have hF : F = S.map (resolvent γ) :=
    Submodule.eq_of_le_of_finrank_eq hle (hd.trans hS.symm)
  let y := resolvent γ a
  have hy : y ∈ F := by
    rw [hF]
    exact Submodule.mem_map_of_mem
      (Submodule.subset_span (Set.mem_range_self (f := ![a, b]) 0))
  have hγy : γ y = u y := inv_apply_eq ((mem_fixSp (u⁻¹ * γ) y).mp hy)
  have hsub : u y - y ∈ ℝ ∙ a := by
    have hy' : γ y = y - a := res_gamma γ hγ a
    rw [← hγy, hy', show y - a - y = -a by abel]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self a)
  have hby := right_reflection_fixes hab hsub
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    ((Submodule.reflection_eq_self_iff (K := (ℝ ∙ b)ᗮ) y).mp hby)

end HXCAP12CAux

theorem CAP12C.unitProof_CAP12C : CAP12C.UNIT_CAP12C := by
  intro V _ _ _ γ a b hγ hab
  have hγdim : Module.finrank ℝ (RSV2.movSp γ) = Module.finrank ℝ V := by
    have hγfix : RSV2.fixSp γ = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      exact hγ x ((RSV2.mem_fixSp γ x).mp hx)
    have h := HXCAP12CAux.finrank_mov_add_fix γ
    rw [hγfix, finrank_bot, Nat.add_zero] at h
    exact h
  have hpair : Module.finrank ℝ (RSV2.movSp (RSV2.tR a * RSV2.tR b)) = 2 := by
    rw [HXCAP12CAux.mov_reflection_pair hab, finrank_span_eq_card hab, Fintype.card_fin]
  have hd := HXCAP12CAux.finrank_mov_add_fix ((RSV2.tR a * RSV2.tR b)⁻¹ * γ)
  rw [hγdim, hpair]
  constructor
  · intro h
    exact HXCAP12CAux.euler_zero_of_finrank_fix_pair γ hγ hab (by omega)
  · intro h
    have hn (i : Fin 2) : ![a, b] i ≠ 0 := hab.ne_zero i
    have htri (i j : Fin 2) (hij : i < j) : RSV2.eulerForm γ (![a, b] i) (![a, b] j) = 0 := by
      fin_cases i <;> fin_cases j <;> first | (simpa using h) | (simp at hij)
    obtain ⟨-, -, -, hfix, -, -, -⟩ := RSV2.unitProof_RSV2 V γ 2 ![a, b] hγ hn htri
    rw [HXCAP12CAux.prodR_pair] at hfix
    omega
