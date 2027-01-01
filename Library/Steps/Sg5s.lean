/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.Dneb
public import Library.Steps.Sg3n
public import Library.Steps.Sg5br

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG5S

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Proposition 15.5, the sign sentence.** For `W = W(D_n)`, `n ≥ 4`, `v` the signed permutation of `w`, `F`, and `g`, `φ` as in
Theorem 15.3: where `N_F(w) > 0`, the sign of `(Λ Σ)(F, w)` is `(-1)^(p(w))` exactly when `q(w)` is `0` or odd. -/
def S5S : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n), SG5BR.IsDModel Q n T →
    ∀ (w : Q.G) (v : LCDNE.SPerm n), LCDNE.InD v →
      (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) →
      ∀ (F : Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
        ∀ φ, LTJ.Induced Q g φ → 0 < SG3N.NF Q F w →
          (0 < LTJ.sg ((RHOP.nonreal Q w / 2 : ℕ) : ℤ) * (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F)) ↔
            (LCDNE.qneg v = 0 ∨ Odd (LCDNE.qneg v)))

def UNIT_SG5S : Prop := SG3N.UNIT_SG3N → LCDNE.UNIT_DNE → SG5BR.BR → S5S

end SG5S

namespace HXSG5SAux

theorem zero_iff_zero_or_odd {b q : ℕ} (hb : b ≤ 1)
    (hone : b = 1 ↔ 0 < q ∧ Even q) : b = 0 ↔ q = 0 ∨ Odd q := by
  rw [Nat.even_iff] at hone
  rw [Nat.odd_iff]
  omega

end HXSG5SAux

theorem SG5S.unitProof_SG5S : SG5S.UNIT_SG5S := by
  intro hSG3 hDNE hBR n hn Q T hT w v hv hact F g hg φ hφ hNF
  have htrace := ((hSG3.1 Q F w).2 g hg).2 φ hφ
  have hone := (hDNE n v hn hv).2.1
  rw [← hBR n hn Q T hT w v hact] at hone
  exact (htrace.2.1 hNF).trans (HXSG5SAux.zero_iff_zero_or_odd htrace.1.2 hone)
