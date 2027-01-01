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

namespace CAP12BO

open RSV2
open scoped InnerProductSpace

/-- The reflection length `ℓ_T(v)` on the orthogonal group of `V`: the least `k` such that `v` is a product of `k` reflections `t_b`, `b ≠ 0`. -/
noncomputable def reflLenO {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : V ≃ₗᵢ[ℝ] V) : ℕ :=
  sInf {k : ℕ | ∃ b : Fin k → V, (∀ i, b i ≠ 0) ∧ prodR b = v}

/-- The absolute order `u ≤ γ` on the orthogonal group: `ℓ_T(u) + ℓ_T(u⁻¹ γ) = ℓ_T(γ)`. -/
def absLeqO {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u γ : V ≃ₗᵢ[ℝ] V) : Prop :=
  reflLenO u + reflLenO (u⁻¹ * γ) = reflLenO γ

/-- Theorem 1.2 (b), the sentence "Then u ∈ [1, γ]_O, Mov(u) = span(a_i), Fix(u⁻¹ γ) = B span(a_i), Fix(γ u⁻¹) = B* span(a_i)", under (i). -/
def UNIT_CAP12BO : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      absLeqO (prodR b) γ ∧
      movSp (prodR b) = Submodule.span ℝ (Set.range b) ∧
      fixSp ((prodR b)⁻¹ * γ) = (Submodule.span ℝ (Set.range b)).map (resolvent γ) ∧
      fixSp (γ * (prodR b)⁻¹) = (Submodule.span ℝ (Set.range b)).map (LinearMap.adjoint (resolvent γ))

end CAP12BO

namespace HXCAP12BOAux

open RSV2
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem codim_fix_le_of_prodR {k : ℕ} (b : Fin k → V) :
    Module.finrank ℝ V - Module.finrank ℝ (fixSp (prodR b)) ≤ k := by
  have hmoved : movSp (prodR b) ≤ Submodule.span ℝ (Set.range b) := by
    rintro _ ⟨x, rfl⟩
    exact prodR_sub_mem k b x
  have hrank : Module.finrank ℝ (movSp (prodR b)) + Module.finrank ℝ (fixSp (prodR b)) =
      Module.finrank ℝ V :=
    LinearMap.finrank_range_add_finrank_ker ((prodR b).toLinearEquiv.toLinearMap - 1)
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) ≤ k := by
    simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ℝ) b)
  have hmovedDim := Submodule.finrank_mono hmoved
  omega

private theorem codim_fix_reflection_mul_lt (v : V ≃ₗᵢ[ℝ] V) {x : V} (hx : v x ≠ x) :
    Module.finrank ℝ V - Module.finrank ℝ (fixSp (tR (v x - x) * v)) <
      Module.finrank ℝ V - Module.finrank ℝ (fixSp v) := by
  have hle : fixSp v ≤ fixSp (tR (v x - x) * v) := by
    intro y hy
    have hy' := (mem_fixSp v y).mp hy
    have hinner : ⟪v x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
      simpa only [hy'] using v.inner_map_map x y
    have hperp : ⟪v x - x, y⟫_ℝ = 0 := by
      rw [inner_sub_left, hinner, sub_self]
    apply (mem_fixSp _ _).mpr
    change tR (v x - x) (v y) = y
    rw [hy', tR_fix hperp]
  have hxFixed : x ∈ fixSp (tR (v x - x) * v) := by
    apply (mem_fixSp _ _).mpr
    change tR (v x - x) (v x) = x
    exact Submodule.reflection_sub (v.norm_map x)
  have hlt : fixSp v < fixSp (tR (v x - x) * v) := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    rw [← heq] at hxFixed
    exact hx ((mem_fixSp v x).mp hxFixed)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hbound := Submodule.finrank_le (fixSp (tR (v x - x) * v))
  omega

private theorem exists_prodR_le_codim_fix (v : V ≃ₗᵢ[ℝ] V) :
    ∃ k : ℕ, k ≤ Module.finrank ℝ V - Module.finrank ℝ (fixSp v) ∧
      ∃ b : Fin k → V, (∀ i, b i ≠ 0) ∧ prodR b = v := by
  classical
  suffices h : ∀ (d : ℕ) (w : V ≃ₗᵢ[ℝ] V),
      Module.finrank ℝ V - Module.finrank ℝ (fixSp w) = d →
      ∃ k : ℕ, k ≤ d ∧ ∃ b : Fin k → V, (∀ i, b i ≠ 0) ∧ prodR b = w by
    exact h _ v rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro w hd
    by_cases hw : ∀ x, w x = x
    · have hw1 : w = 1 := LinearIsometryEquiv.ext hw
      refine ⟨0, Nat.zero_le d, Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
      simp [prodR, hw1]
    · obtain ⟨x, hx⟩ := not_forall.mp hw
      let a := w x - x
      let w' := tR a * w
      have hlt : Module.finrank ℝ V - Module.finrank ℝ (fixSp w') < d := by
        rw [← hd]
        exact codim_fix_reflection_mul_lt w hx
      obtain ⟨k, hk, b, hb, hprod⟩ := ih _ hlt w' rfl
      have ha : a ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨k + 1, by omega, Fin.cons a b, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using ha
        · simpa only [Fin.cons_succ] using hb j
      · calc
          prodR (Fin.cons a b) = tR a * prodR b := by
            simp only [prodR_succ, Fin.cons_zero, Fin.cons_succ]
          _ = tR a * (tR a * w) := by rw [hprod]
          _ = (tR a)⁻¹ * (tR a * w) := by rw [tR_inv]
          _ = w := inv_mul_cancel_left _ _

theorem reflLenO_eq_codim_fix (v : V ≃ₗᵢ[ℝ] V) :
    CAP12BO.reflLenO v = Module.finrank ℝ V - Module.finrank ℝ (fixSp v) := by
  obtain ⟨k, hk, b, hb, hprod⟩ := exists_prodR_le_codim_fix v
  unfold CAP12BO.reflLenO
  have hk_mem : k ∈ {j : ℕ | ∃ c : Fin j → V, (∀ i, c i ≠ 0) ∧ prodR c = v} :=
    ⟨b, hb, hprod⟩
  refine le_antisymm ((Nat.sInf_le hk_mem).trans hk) ?_
  obtain ⟨c, -, hc⟩ := Nat.sInf_mem ⟨k, hk_mem⟩
  have hdim : Module.finrank ℝ (fixSp (prodR c)) = Module.finrank ℝ (fixSp v) :=
    congrArg (fun w : V ≃ₗᵢ[ℝ] V => Module.finrank ℝ (fixSp w)) hc
  rw [← hdim]
  exact codim_fix_le_of_prodR c

end HXCAP12BOAux

theorem CAP12BO.unitProof_CAP12BO : CAP12BO.UNIT_CAP12BO := by
  intro V _ _ _ γ k b hγ hb hE
  obtain ⟨-, -, hdimU, hdimQuotient, hmov, hfixLeft, hfixRight⟩ :=
    RSV2.unitProof_RSV2 V γ k b hγ hb hE
  refine ⟨?_, hmov, hfixLeft, hfixRight⟩
  have hfixGamma : RSV2.fixSp γ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact hγ x ((RSV2.mem_fixSp γ x).mp hx)
  have hdimGamma : Module.finrank ℝ (RSV2.fixSp γ) = 0 :=
    (congrArg (fun p : Submodule ℝ V => Module.finrank ℝ p) hfixGamma).trans (finrank_bot ℝ V)
  unfold CAP12BO.absLeqO
  simp only [HXCAP12BOAux.reflLenO_eq_codim_fix, hdimQuotient, hdimGamma]
  omega
