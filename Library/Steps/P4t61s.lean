/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4T61S

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- (EX) for every `Q`, `F`, `w`: the vertex permutation `g = F ∘ w` exists, and for every such `g` induced maps exist. -/
def EX : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → ∃ φ, LTJ.Induced Q g φ

/-- for every `Q` and `w` there is one `ε ∈ {1, -1}` such that for both
sides `F` and all `g = F ∘ w`, `φ` induced by `g`: `(Λ Σ)(F, w) = ε N_F(w)` and `N_F(w) ≥ 0`. -/
def SAME : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
    ∀ (F : Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
      ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) = ε * SG3N.NF Q F w ∧
          0 ≤ SG3N.NF Q F w

/-- `(Λ Σ)(S, w) · (Λ Σ)(S R, w) ≥ 0`. -/
def PROD : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (g g' : Equiv.Perm (LTJ.Vt Q)),
    (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi Refl.S w v) → (∀ v, (g' v : CPFVtx Q.B) = Tmap Q.chi Refl.SR w v) →
    ∀ φ φ', LTJ.Induced Q g φ → LTJ.Induced Q g' φ' →
      0 ≤ (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q Refl.S)) *
        (LinearMap.trace ℚ _ (φ' (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q Refl.SR))

/-- the sentence "The sign is the same for both sides" of Theorem 6.1 of the earlier paper on fixed complexes and reflection traces. -/
def UNIT_P4T61S : Prop := EX ∧ SAME ∧ PROD

end P4T61S

namespace HXP4T61SAux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem sg_pm (k : ℤ) : LTJ.sg k = 1 ∨ LTJ.sg k = -1 := by
  unfold LTJ.sg
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> simp [h]

theorem ex61s : P4T61S.EX := by
  intro Q F w
  have h := SG3N.unitProof_SG3N.1 Q F w
  exact ⟨h.1, fun g hg => (h.2 g hg).1⟩

theorem same61s : P4T61S.SAME := by
  intro Q w
  refine ⟨LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ)), sg_pm _, ?_⟩
  intro F g hg φ hφ
  exact ⟨(((SG3N.unitProof_SG3N.1 Q F w).2 g hg).2 φ hφ).1.1, SG3N.unitProof_SG3N.2 Q F w⟩

theorem prod61s : P4T61S.PROD := by
  intro Q w g g' hg hg' φ φ' hφ hφ'
  obtain ⟨ε, hε, h⟩ := same61s Q w
  obtain ⟨e1, n1⟩ := h Refl.S g hg φ hφ
  obtain ⟨e2, n2⟩ := h Refl.SR g' hg' φ' hφ'
  rw [e1, e2]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have : ε * SG3N.NF Q Refl.S w * (ε * SG3N.NF Q Refl.SR w) =
      (ε * ε) * (SG3N.NF Q Refl.S w * SG3N.NF Q Refl.SR w) := by ring
  rw [this, hεε, one_mul]
  exact mul_nonneg n1 n2

end HXP4T61SAux

theorem P4T61S.unitProof_P4T61S : P4T61S.UNIT_P4T61S :=
  ⟨HXP4T61SAux.ex61s, HXP4T61SAux.same61s, HXP4T61SAux.prod61s⟩
