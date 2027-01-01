/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv2
public import Library.Steps.Cap12a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXCAP12BAux

open RSV2
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem triangular_iff_entries (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {k : ℕ} (b : Fin k → V) :
    (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) ↔
      (∀ i j, eulerForm γ (b j) (b i) = CAP12.triU b i j) := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [CAP12.triU, ite_eq_right hij.ne, ite_eq_left hij, eulerForm,
        real_inner_comm (b i) (resolvent γ (b j))]
      have hz : ⟪resolvent γ (b i), b j⟫_ℝ = 0 := h i j hij
      simpa only [hz, zero_add] using res_key γ hγ (b i) (b j)
    · simp [CAP12.triU, eulerForm, res_self γ hγ]
    · simpa only [CAP12.triU, ite_eq_right hji.ne.symm, ite_eq_right (not_lt_of_ge hji.le)]
        using h j i hji
  · intro h i j hij
    simpa only [CAP12.triU, ite_eq_right hij.ne.symm, ite_eq_right (not_lt_of_ge hij.le)] using h j i

private theorem ranks_of_triangular (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {k : ℕ} (b : Fin k → V) (hb : ∀ i, b i ≠ 0)
    (htri : ∀ i j, i < j → eulerForm γ (b i) (b j) = 0) :
    Module.finrank ℝ (movSp (prodR b)) = k ∧
      Module.finrank ℝ (LinearMap.range ((prodR b).toLinearEquiv.toLinearMap -
        γ.toLinearEquiv.toLinearMap)) + k = Module.finrank ℝ V := by
  obtain ⟨-, hli, -, hfix, hmov, -, -⟩ := unitProof_RSV2 V γ k b hγ hb htri
  constructor
  · rw [hmov, finrank_span_eq_card hli, Fintype.card_fin]
  · let u := prodR b
    let L : Module.End ℝ V := u.toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap
    have hker : LinearMap.ker L = fixSp (u⁻¹ * γ) := by
      ext x
      rw [LinearMap.mem_ker, mem_fixSp]
      change u x - γ x = 0 ↔ (u⁻¹ * γ) x = x
      rw [sub_eq_zero, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_eq]
      exact eq_comm
    have hdim := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, hfix] at hdim
    exact hdim

private theorem inner_zero_of_prodR_sub_eq :
    ∀ (k : ℕ) (b : Fin k → V), LinearIndependent ℝ b →
      ∀ (i j : Fin k), i < j → ∀ x : V, prodR b x - x = -b i → ⟪b j, x⟫_ℝ = 0 := by
  intro k
  induction k with
  | zero =>
    intro b _ i
    exact i.elim0
  | succ k ih =>
    intro b hli i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j hij
      exact (not_lt_of_ge (Fin.le_last j) hij).elim
    · intro j hij x hx
      let c : Fin k → V := Fin.init b
      let a := b (Fin.last k)
      have hs : LinearIndependent ℝ (Fin.snoc c a) := by
        simpa only [c, a, Fin.snoc_init_self] using hli
      obtain ⟨hc, ha⟩ := linearIndependent_finSnoc.mp hs
      have hprod : prodR b x = prodR c (tR a x) := by
        simp only [prodR, List.ofFn_succ', List.concat_eq_append, List.prod_append,
          List.prod_singleton, LinearIsometryEquiv.coe_mul, Function.comp_apply, c, a, Fin.init_def]
      have htotal : prodR b x - x ∈ Submodule.span ℝ (Set.range c) := by
        rw [hx]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self (f := c) i))
      have hstep : tR a x - x ∈ Submodule.span ℝ (Set.range c) := by
        have heq : tR a x - x = (prodR b x - x) - (prodR c (tR a x) - tR a x) := by
          rw [hprod]
          abel
        rw [heq]
        exact Submodule.sub_mem _ htotal (prodR_sub_mem k c (tR a x))
      -- The last reflection moves x along a line disjoint from the span of the prefix.
      have hfixed : tR a x = x := by
        have hd := (Submodule.disjoint_span_singleton_of_notMem ha).eq_bot
        have hz : tR a x - x ∈ Submodule.span ℝ (Set.range c) ⊓ (ℝ ∙ a) :=
          ⟨hstep, tR_sub_mem a x⟩
        rw [hd, Submodule.mem_bot] at hz
        exact sub_eq_zero.mp hz
      revert hij
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          ((Submodule.reflection_eq_self_iff (K := (ℝ ∙ a)ᗮ) x).mp hfixed)
      · intro hij
        exact ih c hc i j (Fin.castSucc_lt_castSucc_iff.mp hij) x (by
          simpa only [hprod, hfixed, c, Fin.init_def] using hx)

private theorem triangular_of_ranks (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {k : ℕ} (b : Fin k → V)
    (hP : Module.finrank ℝ (movSp (prodR b)) = k)
    (hQ : Module.finrank ℝ (LinearMap.range ((prodR b).toLinearEquiv.toLinearMap -
      γ.toLinearEquiv.toLinearMap)) + k = Module.finrank ℝ V) :
    ∀ i j, i < j → eulerForm γ (b i) (b j) = 0 := by
  let u := prodR b
  let L : Module.End ℝ V := u.toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap
  let P := movSp u
  let Q := LinearMap.range L
  let S := Submodule.span ℝ (Set.range b)
  change Module.finrank ℝ P = k at hP
  change Module.finrank ℝ Q + k = Module.finrank ℝ V at hQ
  have hPS : P ≤ S := by
    rintro _ ⟨x, rfl⟩
    exact prodR_sub_mem k b x
  have hS : k ≤ Module.finrank ℝ S := by
    simpa only [hP] using Submodule.finrank_mono hPS
  have hli : LinearIndependent ℝ b := linearIndependent_iff_card_le_finrank_span.mpr (by
    simpa only [Fintype.card_fin, Set.finrank, S] using hS)
  have hspan : P = S := by
    apply Submodule.eq_of_le_of_finrank_le hPS
    change Module.finrank ℝ (Submodule.span ℝ (Set.range b)) ≤ Module.finrank ℝ P
    rw [finrank_span_eq_card hli, Fintype.card_fin, hP]
  -- The resolvent expresses each vector as a sum of vectors in the two ranges.
  have hsup : P ⊔ Q = ⊤ := by
    apply top_unique
    intro x _
    let y := resolvent γ x
    have hyP : u y - y ∈ P := ⟨y, rfl⟩
    have hyQ : u y - γ y ∈ Q := ⟨y, rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨-(u y - y), P.neg_mem hyP, u y - γ y, hyQ, ?_⟩
    calc
      -(u y - y) + (u y - γ y) = y - γ y := by abel
      _ = x := res_left γ hγ x
  have hinf : P ⊓ Q = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hsup, finrank_top, hP] at hdim
    omega
  intro i j hij
  let y := resolvent γ (b i)
  have hy : y - γ y = b i := res_left γ hγ (b i)
  have hbi : b i ∈ P := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hPy : u y - y ∈ P := ⟨y, rfl⟩
  have hQy : u y - γ y ∈ Q := ⟨y, rfl⟩
  have hsum : u y - γ y = (u y - y) + b i := by
    rw [← hy]
    abel
  have hz : u y - γ y = 0 := by
    have hmP : u y - γ y ∈ P := by
      rw [hsum]
      exact P.add_mem hPy hbi
    have hm : u y - γ y ∈ P ⊓ Q := ⟨hmP, hQy⟩
    rwa [hinf, Submodule.mem_bot] at hm
  have hx : prodR b y - y = -b i := by
    change u y - y = -b i
    calc
      u y - y = (u y - γ y) - (y - γ y) := by abel
      _ = -b i := by rw [hz, hy, zero_sub]
  change ⟪y, b j⟫_ℝ = 0
  exact (real_inner_comm (b j) y).trans (inner_zero_of_prodR_sub_eq k b hli i j hij y hx)

end HXCAP12BAux

theorem CAP12.unitProof_CAP12B : CAP12.UNIT_CAP12B := by
  intro V _ _ _ γ k b hγ hb
  exact ⟨HXCAP12BAux.triangular_iff_entries γ hγ b,
    ⟨HXCAP12BAux.ranks_of_triangular γ hγ b hb,
      fun h => HXCAP12BAux.triangular_of_ranks γ hγ b h.1 h.2⟩⟩
