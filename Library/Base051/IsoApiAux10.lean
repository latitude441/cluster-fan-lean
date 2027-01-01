/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux2
public import Library.Base051.Base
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

namespace IsoApiAux10

open F1 F16 F18 IsoApiAux1 IsoApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Flip

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

/-- The opposite bicolouring. -/
def flipχ (χ : Bicolouring cs) : Bicolouring cs :=
  ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by
    cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)⟩

theorem flipχ_colour (χ : Bicolouring cs) (i : B) : (flipχ χ).colour i = !χ.colour i := rfl

theorem bool_not_eq_iff (c e : Bool) : ((!c) = e ↔ c = !e) := by
  cases c <;> cases e <;> simp

theorem prod_flip (χ : Bicolouring cs) (e : Bool) : (flipχ χ).prod e = χ.prod (!e) := by
  unfold Bicolouring.prod
  apply Finset.noncommProd_congr
  · exact Finset.filter_congr (fun i _ => bool_not_eq_iff (χ.colour i) e)
  · intros; rfl

theorem tauC_flip (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    F20.tauC (F20.Glue.ofF16 (flipχ χ)) e a = F20.tauC (F20.Glue.ofF16 χ) (!e) a := by
  unfold F20.tauC
  have hp : (F20.Glue.ofF16 (flipχ χ)).prod e = (F20.Glue.ofF16 χ).prod (!e) := prod_flip χ e
  have hc : (∃ i, (F20.Glue.ofF16 (flipχ χ)).colour i ≠ e ∧ a = -F20.simpleRoot i) ↔
      (∃ i, (F20.Glue.ofF16 χ).colour i ≠ !e ∧ a = -F20.simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, ?_, h⟩
      intro h2
      apply hi
      exact (bool_not_eq_iff _ _).2 h2
    · rintro ⟨i, hi, h⟩
      refine ⟨i, ?_, h⟩
      intro h2
      apply hi
      exact (bool_not_eq_iff _ _).1 h2
  by_cases h : ∃ i, (F20.Glue.ofF16 χ).colour i ≠ !e ∧ a = -F20.simpleRoot i
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, hp]

theorem sphi_flip (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi (flipχ χ) a = F20.tauC (F20.Glue.ofF16 χ) false a := by
  have h1 : Sphi (flipχ χ) a = F20.tauC (F20.Glue.ofF16 (flipχ χ)) true a :=
    (F20.tau_eq cs (F20.Glue.ofF16 (flipχ χ))).1 a
  rw [h1, tauC_flip]
  rfl

theorem rphi_flip (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi (flipχ χ) a = F20.tauC (F20.Glue.ofF16 χ) false (F20.tauC (F20.Glue.ofF16 χ) true a) := by
  have h1 : Rphi (flipχ χ) a = F20.tauC (F20.Glue.ofF16 (flipχ χ)) true
      (F20.tauC (F20.Glue.ofF16 (flipχ χ)) false a) := (F20.tau_eq cs (F20.Glue.ofF16 (flipχ χ))).2.1 a
  rw [h1, tauC_flip, tauC_flip]
  rfl

theorem tauC_aPos (χ : Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F20.tauC (F20.Glue.ofF16 χ) e a ∈ aPos cs :=
  F20.TauApi.TauInt.tauC_mem_aPos cs (F20.Glue.ofF16 χ) e ha

theorem tauC_invol (χ : Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F20.tauC (F20.Glue.ofF16 χ) e (F20.tauC (F20.Glue.ofF16 χ) e a) = a :=
  (F20.tau_eq cs (F20.Glue.ofF16 χ)).2.2.2 e a ha

theorem rphi_eq (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = F20.tauC (F20.Glue.ofF16 χ) true (F20.tauC (F20.Glue.ofF16 χ) false a) :=
  (F20.tau_eq cs (F20.Glue.ofF16 χ)).2.1 a

/-- `R̄ R = id` on `Φ_{≥-1}` for the opposite colouring. -/
theorem rphi_flip_rphi (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi (flipχ χ) (Rphi χ a) = a := by
  rw [rphi_flip, rphi_eq]
  rw [tauC_invol χ true (tauC_aPos χ false ha), tauC_invol χ false ha]

/-- `R R̄ = id` on `Φ_{≥-1}`. -/
theorem rphi_rphi_flip (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ (Rphi (flipχ χ) a) = a := by
  rw [rphi_flip, rphi_eq]
  rw [tauC_invol χ false (tauC_aPos χ true ha), tauC_invol χ true ha]

theorem rphi_period (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi χ)^[(χ.order + 2) * m] a = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, (F51.Base.rot_order cs hirr χ).1 a ha]
    exact ih

/-- `R̄ = R^{h+1}` on `Φ_{≥-1}` (`R` has order dividing `h + 2`). -/
theorem rphi_flip_eq (hirr : IsIrreducible M) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi (flipχ χ) a = (Rphi χ)^[χ.order + 1] a := by
  have h1 : (Rphi χ)^[χ.order + 1] a ∈ aPos cs := (rphi_iter_bijOn cs χ _).mapsTo ha
  have h2 : Rphi χ ((Rphi χ)^[χ.order + 1] a) = a := by
    have := (F51.Base.rot_order cs hirr χ).1 a ha
    rw [← Function.iterate_succ_apply' (Rphi χ) (χ.order + 1) a]
    exact this
  calc Rphi (flipχ χ) a = Rphi (flipχ χ) (Rphi χ ((Rphi χ)^[χ.order + 1] a)) := by rw [h2]
    _ = (Rphi χ)^[χ.order + 1] a := rphi_flip_rphi χ h1

theorem rphi_flip_iter (hirr : IsIrreducible M) (χ : Bicolouring cs) (k : ℕ) :
    ∀ {a : B →₀ ℝ}, a ∈ aPos cs → (Rphi (flipχ χ))^[k] a = (Rphi χ)^[(χ.order + 1) * k] a := by
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    rw [Function.iterate_succ_apply, rphi_flip_eq hirr χ ha, ih ((rphi_iter_bijOn cs χ _).mapsTo ha),
      ← Function.iterate_add_apply, Nat.mul_succ, add_comm]

theorem compat_flip (hirr : IsIrreducible M) (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) : Compat (flipχ χ) a b ↔ Compat χ a b := by
  constructor
  · rintro ⟨k, i, h1, h2⟩
    rw [rphi_flip_iter hirr χ k ha] at h1
    rw [rphi_flip_iter hirr χ k hb] at h2
    exact ⟨_, i, h1, h2⟩
  · rintro ⟨k, i, h1, h2⟩
    have hexp : (χ.order + 1) * ((χ.order + 1) * k) = k + (χ.order + 2) * (χ.order * k) := by ring
    have hk : ∀ {x : B →₀ ℝ}, x ∈ aPos cs →
        (Rphi (flipχ χ))^[(χ.order + 1) * k] x = (Rphi χ)^[k] x := by
      intro x hx
      rw [rphi_flip_iter hirr χ _ hx, hexp, Function.iterate_add_apply, rphi_period hirr χ _ hx]
    refine ⟨(χ.order + 1) * k, i, ?_, ?_⟩
    · rw [hk ha]; exact h1
    · rw [hk hb]; exact h2

theorem gammaC_flip (hirr : IsIrreducible M) (χ : Bicolouring cs) : gammaC (flipχ χ) = gammaC χ := by
  ext f
  rw [mem_gammaC, mem_gammaC]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun a ha b hb hab => (compat_flip hirr χ (hf ha) (hf hb)).1 (h a ha b hb hab)⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun a ha b hb hab => (compat_flip hirr χ (hf ha) (hf hb)).2 (h a ha b hb hab)⟩

end Flip

end IsoApiAux10

end F51
