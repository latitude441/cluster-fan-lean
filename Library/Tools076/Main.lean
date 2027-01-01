/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base048.Bw39
public import Library.Base072.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT76

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the
product of the `t_a = rootRefl cs a`, `a ∈ C ∩ Π^(i)`.  Only the levels `0 .. h+1` occur (`Π^(h+2) = Π^(0)` as
sets). -/
noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

/--  `v_C(θ) = U_C(θ)⁻¹ c`, `c = c_b c_w = χ.prod true * χ.prod false`
(`v_C(θ)` runs down a maximal chain `1 = v_C(h+1) < ⋯ < v_C(-1) = c` of `[1, c]`). -/
noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Slack

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma filter_range_le (N θ : ℕ) :
    (List.range N).filter (fun i => decide (i ≤ θ)) = List.range (min N (θ + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hn : N ≤ θ
    · have h0 : min N (θ + 1) = N := Nat.min_eq_left (by omega)
      have h1 : min (N + 1) (θ + 1) = N + 1 := Nat.min_eq_left (by omega)
      simp [hn, h0, h1, List.range_succ]
    · have h0 : min N (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
      have h1 : min (N + 1) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
      simp [hn, h0, h1]

lemma chainU_range [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) :
    chainU χ C θ = ((List.range (min (χ.order + 2) (θ + 1))).reverse.map (F48.levProd χ C)).prod := by
  unfold chainU
  rw [List.filter_reverse, filter_range_le]

/-- `U_C(θ + 1) = f(θ + 1) U_C(θ)` for `θ + 1 ≤ h + 1` (the product runs by decreasing level). -/
theorem chainU_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (hθ : θ + 1 ≤ χ.order + 1) :
    chainU χ C (θ + 1) = F48.levProd χ C (θ + 1) * chainU χ C θ := by
  rw [chainU_range, chainU_range]
  have h0 : min (χ.order + 2) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
  have h1 : min (χ.order + 2) (θ + 1 + 1) = θ + 1 + 1 := Nat.min_eq_right (by omega)
  simp [h0, h1, List.range_succ, List.reverse_append]

/-- `U_C(θ) = U_C(h + 1)` for `θ ≥ h + 1`. -/
theorem chainU_top [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (hθ : χ.order + 1 ≤ θ) :
    chainU χ C θ = chainU χ C (χ.order + 1) := by
  rw [chainU_range, chainU_range]
  have h0 : min (χ.order + 2) (θ + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
  have h1 : min (χ.order + 2) (χ.order + 1 + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
  rw [h0, h1]

/-- for a root `b` of level `p`, `y(C, b) = σ(v_C(p + 1)) x_b = σ(v_C(p)) x_b`. -/
theorem labelY_slack [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hBELT : ∀ {a b : B →₀ ℝ} {p q : ℕ}, p ≤ χ.order + 1 → q ≤ p → p ≤ q + 1 → a ∈ lev χ p → b ∈ lev χ q →
      a ≠ b → CoxeterMatrix.geometricForm M (xv χ a) b = 0)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ) (p : ℕ) (hp : p ≤ χ.order + 1)
    (hbp : b ∈ lev χ p) :
    labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ b) := by
  classical
  by_cases hp1 : p + 1 ≤ χ.order + 1
  · have hfix : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (p + 1))
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) := by
      apply F48.Bw39.prod_fix_of_perp cs
      · intro a ha
        have haC := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
        exact F48.RootApi.mem_roots_of_mem_aPos cs (((CpfApi.mem_gammaC_iff χ C).mp hC.1).1 haC)
      · intro a ha
        have hai := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
        have hne : a ≠ b := by
          rintro rfl
          have := F72.Lev.lev_unique cs hM χ hai hbp hp1 hp
          omega
        rw [F48.XApi.geometricForm_cox_xv, hBELT hp1 (by omega) le_rfl hai hbp hne, neg_zero]
    have hinv : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (p + 1))⁻¹
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) := by
      calc
        _ = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (p + 1))⁻¹
            (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (p + 1))
              (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) :=
          congrArg _ hfix.symm
        _ = _ := Glue.geometricRepresentation_inv_apply_apply cs _ _
    unfold labelY chainV
    rw [chainU_succ χ C p hp1, mul_inv_rev,
      Glue.geometricRepresentation_mul_apply cs
        ((chainU χ C p)⁻¹ * (F48.levProd χ C (p + 1))⁻¹) (χ.prod true * χ.prod false),
      Glue.geometricRepresentation_mul_apply cs (chainU χ C p)⁻¹ (F48.levProd χ C (p + 1))⁻¹,
      hinv, Glue.geometricRepresentation_mul_apply cs (chainU χ C p)⁻¹ (χ.prod true * χ.prod false)]
  · have htop : p = χ.order + 1 := by omega
    unfold labelY chainV
    rw [chainU_top χ C (p + 1) (by omega), htop]

end Slack

end HXT76
