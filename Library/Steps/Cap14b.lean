/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP14B

open RSV5
open scoped InnerProductSpace

/-- Theorem 1.4 (b): for a factorization `t_{b_1} ⋯ t_{b_n} = γ`, the dual roots, the deletion identity, the dual basis and the walls. -/
def UNIT_CAP14B : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (n : ℕ) (b : Fin n → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) → Module.finrank ℝ V = n → prodR b = γ →
      (∀ i j : Fin n, ⟪pref b (i : ℕ) (b i), LinearMap.adjoint (resolvent γ) (b j)⟫_ℝ =
        if i = j then ‖b i‖ ^ 2 / 2 else 0) ∧
      (∀ D : Finset (Fin n),
        γ * (List.ofFn fun i => if i ∈ D then tR (b i) else 1).prod⁻¹ =
          (List.ofFn fun i => if i ∈ D then 1 else tR (pref b (i : ℕ) (b i))).reverse.prod) ∧
      LinearIndependent ℝ (fun j => LinearMap.adjoint (resolvent γ) (b j)) ∧
      (∀ y : V, (∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ y = ∑ j, c j • LinearMap.adjoint (resolvent γ) (b j)) ↔
        ∀ i : Fin n, 0 ≤ ⟪pref b (i : ℕ) (b i), y⟫_ℝ)

end CAP14B

namespace HXCAP14BAux

open RSV5
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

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

private theorem independent_and_triangular_of_prodR_eq (γ : V ≃ₗᵢ[ℝ] V)
    (hγ : ∀ x : V, γ x = x → x = 0) {n : ℕ} (b : Fin n → V)
    (hn : Module.finrank ℝ V = n) (hprod : prodR b = γ) :
    LinearIndependent ℝ b ∧ (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) := by
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply top_unique
    intro x _
    have hx := (Submodule.span ℝ (Set.range b)).neg_mem
      (prodR_sub_mem n b (resolvent γ x))
    rwa [hprod, neg_sub, res_left γ hγ x] at hx
  have hli : LinearIndependent ℝ b := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    simpa only [Set.finrank, Fintype.card_fin, finrank_top, hn] using
      Submodule.finrank_mono hspan.ge
  refine ⟨hli, ?_⟩
  intro i j hij
  have hmove : prodR b (resolvent γ (b i)) - resolvent γ (b i) = -b i := by
    calc
      _ = -(resolvent γ (b i) - γ (resolvent γ (b i))) := by rw [hprod, neg_sub]
      _ = -b i := by rw [res_left γ hγ]
  change ⟪resolvent γ (b i), b j⟫_ℝ = 0
  rw [real_inner_comm]
  exact inner_zero_of_prodR_sub_eq n b hli i j hij _ hmove

private theorem cone_iff_inner_nonneg {n : ℕ} {normals vectors : Fin n → V}
    {diagonal : Fin n → ℝ} (hn : Module.finrank ℝ V = n)
    (hli : LinearIndependent ℝ vectors) (hdiag : ∀ i, 0 < diagonal i)
    (hpair : ∀ i j, ⟪normals i, vectors j⟫_ℝ = if i = j then diagonal i else 0)
    (y : V) :
    (∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ y = ∑ j, c j • vectors j) ↔
      ∀ i, 0 ≤ ⟪normals i, y⟫_ℝ := by
  have pair_sum (c : Fin n → ℝ) (i : Fin n) :
      ⟪normals i, ∑ j, c j • vectors j⟫_ℝ = c i * diagonal i := by
    simp only [inner_sum, real_inner_smul_right, hpair, mul_ite, mul_zero, Fintype.sum_ite_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [pair_sum]
    exact mul_nonneg (hc i) (hdiag i).le
  · intro hy
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])
    have hymem : y ∈ Submodule.span ℝ (Set.range vectors) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hymem
    refine ⟨c, ?_, hc.symm⟩
    intro i
    have hi := hy i
    rw [← hc, pair_sum] at hi
    exact nonneg_of_mul_nonneg_left hi (hdiag i)

end HXCAP14BAux

theorem CAP14B.unitProof_CAP14B : CAP14B.UNIT_CAP14B := by
  intro V _ _ _ γ n b hγ hb hn hprod
  obtain ⟨hbLI, hE⟩ := HXCAP14BAux.independent_and_triangular_of_prodR_eq γ hγ b hn hprod
  obtain ⟨-, -, hpair, hdelete⟩ := RSV5.unitProof_RSV5 V γ n b hγ hb hE hn
  have hxLI : LinearIndependent ℝ (fun j => LinearMap.adjoint (RSV5.resolvent γ) (b j)) :=
    hbLI.map' (LinearMap.adjoint (RSV5.resolvent γ)) (RSV5.ker_adj γ hγ)
  have hdiag (i : Fin n) : 0 < ‖b i‖ ^ 2 / 2 := by
    have hnorm : 0 < ‖b i‖ := norm_pos_iff.mpr (hb i)
    positivity
  exact ⟨hpair, hdelete, hxLI, HXCAP14BAux.cone_iff_inner_nonneg hn hxLI hdiag hpair⟩
