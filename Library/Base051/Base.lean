/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace Base

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem iter_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ n : ℕ, ∀ b ∈ aPos cs, (Rphi χ)^[n] b ∈ aPos cs := by
  intro n
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact F47.Shared.rphi_mem_aPos cs χ (ih b hb)

theorem rsr_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {c : B →₀ ℝ} (hc : c ∈ aPos cs) : Rphi χ (Sphi χ (Rphi χ c)) = Sphi χ c := by
  have h := F47.Shared.sr_sr cs χ hc
  have hm : Rphi χ (Sphi χ (Rphi χ c)) ∈ aPos cs :=
    F47.Shared.rphi_mem_aPos cs χ (F47.Shared.sphi_mem_aPos cs χ (F47.Shared.rphi_mem_aPos cs χ hc))
  calc Rphi χ (Sphi χ (Rphi χ c)) = Sphi χ (Sphi χ (Rphi χ (Sphi χ (Rphi χ c)))) :=
        (F47.Shared.sphi_sphi cs χ hm).symm
    _ = Sphi χ c := by rw [h]

theorem rs_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN : ∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    Rphi χ (Sphi χ b) = Sphi χ ((Rphi χ)^[χ.order + 1] b) := by
  have hc : (Rphi χ)^[χ.order + 1] b ∈ aPos cs := iter_mem_aPos cs χ _ b hb
  have hRc : Rphi χ ((Rphi χ)^[χ.order + 1] b) = b := by
    rw [← Function.iterate_succ_apply' (Rphi χ)]
    exact hN b hb
  calc Rphi χ (Sphi χ b) = Rphi χ (Sphi χ (Rphi χ ((Rphi χ)^[χ.order + 1] b))) := by rw [hRc]
    _ = Sphi χ ((Rphi χ)^[χ.order + 1] b) := rsr_eq cs χ hc

theorem iter_rs_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN : ∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) :
    ∀ n : ℕ, ∀ b ∈ aPos cs,
      (Rphi χ)^[n] (Sphi χ b) = Sphi χ ((Rphi χ)^[(χ.order + 1) * n] b) := by
  intro n
  induction n with
  | zero => intro b _; simp
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply', ih b hb,
      rs_eq cs χ hN (iter_mem_aPos cs χ ((χ.order + 1) * n) b hb), ← Function.iterate_add_apply,
      show (χ.order + 1) * (n + 1) = (χ.order + 1) + (χ.order + 1) * n by ring]

theorem iter_period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN : ∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) (k : ℕ) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    (Rphi χ)^[(χ.order + 1) * k + k] b = b := by
  rw [show (χ.order + 1) * k + k = (χ.order + 2) * k by ring, Function.iterate_mul]
  exact Function.iterate_fixed (hN b hb) k

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem levelsL1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    F44.LevelsL1 χ := by
  classical
  exact F44.levels_L1 { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }

theorem levelsL1_F47 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    F47.LevelsL1 χ := by
  exact levelsL1 cs hirr χ

/-- `R^{h+2} = id` there, and `R^d a = a` forces `(h + 2) ∣ 2d`. -/
theorem rot_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) ∧
      ∀ d : ℕ, ∀ a ∈ aPos cs, (Rphi χ)^[d] a = a → (χ.order + 2) ∣ 2 * d := by
  exact F47.rot_order_gamma cs χ (levelsL1_F47 cs hirr χ)

/-- `Π^(2k) = R^k(-Π_w)`,
`Π^(2k+1) = R^k(Π_b) = R^{k+1}(-Π_b)`: every almost positive root is some `R^k(-α_i)`, and some `R^k` sends it to a
negative simple root. -/
theorem exists_rphi_negSimple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] (-simpleRoot i) = a) ∧
      ∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  have hL := levelsL1 cs hirr χ
  have hN : ∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a := (rot_order cs hirr χ).1
  have part1 : ∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] (-simpleRoot i) = a := by
    intro a ha
    obtain ⟨i, ⟨-, hai⟩, -⟩ := hL.2.1 a ha
    unfold F16.lev at hai
    split_ifs at hai
    · obtain ⟨b, ⟨j, -, rfl⟩, hb⟩ := hai
      exact ⟨i / 2, j, hb⟩
    · obtain ⟨b, ⟨j, hj, rfl⟩, hb⟩ := hai
      refine ⟨i / 2 + 1, j, ?_⟩
      rw [Function.iterate_succ_apply, F47.Shared.rphi_neg_simpleRoot_black χ hj]
      exact hb
  refine ⟨part1, fun a ha => ?_⟩
  obtain ⟨k, i, hk⟩ := part1 a ha
  refine ⟨(χ.order + 1) * k, i, ?_⟩
  rw [← hk, ← Function.iterate_add_apply]
  exact iter_period cs χ hN k (F47.Shared.neg_simpleRoot_mem_aPos' cs i)

/-- **`S` and `R` on `Φ_{≥-1}`**: -/
theorem sphi_rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, Rphi χ a ∈ aPos cs) ∧ (∀ a ∈ aPos cs, Sphi χ a ∈ aPos cs) ∧
      (∀ a ∈ aPos cs, Sphi χ (Sphi χ a) = a) ∧ ∀ a ∈ aPos cs, Rphi χ (Sphi χ (Rphi χ (Sphi χ a))) = a := by
  refine ⟨fun a ha => F47.Shared.rphi_mem_aPos cs χ ha, fun a ha => F47.Shared.sphi_mem_aPos cs χ ha,
    fun a ha => F47.Shared.sphi_sphi cs χ ha, fun a ha => ?_⟩
  have hS := F47.Shared.sphi_mem_aPos cs χ ha
  have h := F47.Shared.sr_sr cs χ hS
  have hmem : Rphi χ (Sphi χ (Rphi χ (Sphi χ a))) ∈ aPos cs :=
    F47.Shared.rphi_mem_aPos cs χ (F47.Shared.sphi_mem_aPos cs χ (F47.Shared.rphi_mem_aPos cs χ hS))
  calc Rphi χ (Sphi χ (Rphi χ (Sphi χ a)))
      = Sphi χ (Sphi χ (Rphi χ (Sphi χ (Rphi χ (Sphi χ a))))) := (F47.Shared.sphi_sphi cs χ hmem).symm
    _ = Sphi χ (Sphi χ a) := by rw [h]
    _ = a := F47.Shared.sphi_sphi cs χ ha

/-- **Dih = {R^k, S R^k} acts on `Φ_{≥-1}`**: every element maps `Φ_{≥-1}` into itself. -/
theorem dih_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (s : Bool) :
    ∀ a ∈ aPos cs, (if s then Sphi χ else id) ((Rphi χ)^[k] a) ∈ aPos cs := by
  intro a ha
  have hk : ∀ n : ℕ, ∀ b ∈ aPos cs, (Rphi χ)^[n] b ∈ aPos cs := by
    intro n
    induction n with
    | zero => intro b hb; simpa using hb
    | succ n ih =>
      intro b hb
      rw [Function.iterate_succ_apply']
      exact F47.Shared.rphi_mem_aPos cs χ (ih b hb)
  cases s
  · simpa using hk k a ha
  · simpa using F47.Shared.sphi_mem_aPos cs χ (hk k a ha)

/-- **Dih is closed under composition** on `Φ_{≥-1}` (`R^k S = S R^{N - k}` with `N = h + 2`, `rot_order`). -/
theorem dih_comp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (k₁ k₂ : ℕ) (s₁ s₂ : Bool) :
    ∃ (k : ℕ) (s : Bool), ∀ a ∈ aPos cs,
      (if s₁ then Sphi χ else id) ((Rphi χ)^[k₁] ((if s₂ then Sphi χ else id) ((Rphi χ)^[k₂] a))) =
        (if s then Sphi χ else id) ((Rphi χ)^[k] a) := by
  have hN : ∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a := (rot_order cs hirr χ).1
  cases s₂
  · refine ⟨k₁ + k₂, s₁, fun a _ => ?_⟩
    show (if s₁ then Sphi χ else id) ((Rphi χ)^[k₁] ((Rphi χ)^[k₂] a)) =
      (if s₁ then Sphi χ else id) ((Rphi χ)^[k₁ + k₂] a)
    rw [Function.iterate_add_apply]
  · refine ⟨(χ.order + 1) * k₁ + k₂, !s₁, fun a ha => ?_⟩
    show (if s₁ then Sphi χ else id) ((Rphi χ)^[k₁] (Sphi χ ((Rphi χ)^[k₂] a))) =
      (if !s₁ then Sphi χ else id) ((Rphi χ)^[(χ.order + 1) * k₁ + k₂] a)
    rw [iter_rs_eq cs χ hN k₁ _ (iter_mem_aPos cs χ k₂ a ha), ← Function.iterate_add_apply]
    cases s₁
    · rfl
    · exact F47.Shared.sphi_sphi cs χ (iter_mem_aPos cs χ ((χ.order + 1) * k₁ + k₂) a ha)

/-- **Dih is closed under inverses** on `Φ_{≥-1}`. -/
theorem dih_inv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (k₁ : ℕ) (s₁ : Bool) :
    ∃ (k : ℕ) (s : Bool), ∀ a ∈ aPos cs,
      (if s then Sphi χ else id) ((Rphi χ)^[k] ((if s₁ then Sphi χ else id) ((Rphi χ)^[k₁] a))) = a := by
  have hN : ∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a := (rot_order cs hirr χ).1
  cases s₁
  · refine ⟨(χ.order + 1) * k₁, false, fun a ha => ?_⟩
    show (Rphi χ)^[(χ.order + 1) * k₁] ((Rphi χ)^[k₁] a) = a
    rw [← Function.iterate_add_apply]
    exact iter_period cs χ hN k₁ ha
  · refine ⟨k₁, true, fun a ha => ?_⟩
    show Sphi χ ((Rphi χ)^[k₁] (Sphi χ ((Rphi χ)^[k₁] a))) = a
    rw [iter_rs_eq cs χ hN k₁ _ (iter_mem_aPos cs χ k₁ a ha),
      F47.Shared.sphi_sphi cs χ (iter_mem_aPos cs χ ((χ.order + 1) * k₁) _ (iter_mem_aPos cs χ k₁ a ha)),
      ← Function.iterate_add_apply]
    exact iter_period cs χ hN k₁ ha

end Exports

end Base

end F51
