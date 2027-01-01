/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG1

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Lemma 15.1 (Parity of the exponent).** For every finite irreducible Coxeter system with a bicolouring (`Q`), both
colour classes `J` (`F = S`: the white class, `F = SR`: the black class;
(a) the number of non-real eigenvalues is even and `2 (|J| - r_J(w)) = 2 p(w) + corr_J(w)`;
(b) `corr_J(w) + corr_J'(w) = 0` (`J'` the other class), and `corr_J(w) = 2 k` with `k ≡ b(w)` modulo `2`;
(c) `b(w) ≤ 1`, and `b(w) = 0` if the diagram of `W` has no branch node (no node with three neighbours, `Br`). -/
def UNIT_SG1 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    (Even (nonreal Q w) ∧
      2 * sizeJ Q F - twoR Q F w = 2 * ((nonreal Q w / 2 : ℕ) : ℤ) + corrJ Q F w) ∧
    (corrJ Q .S w + corrJ Q .SR w = 0 ∧
      ∃ k : ℤ, corrJ Q F w = 2 * k ∧ Even (k - (bw Q w : ℤ))) ∧
    (bw Q w ≤ 1 ∧ ((∀ b : Q.B, ¬ Br Q b) → bw Q w = 0))

end SG1

namespace SG1Aux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem partA (Q : CoxFactor) (F : F16.Refl) (w : Q.G) :
    Even (nonreal Q w) ∧ 2 * sizeJ Q F - twoR Q F w = 2 * ((nonreal Q w / 2 : ℕ) : ℤ) + corrJ Q F w := by
  have hE : Even (nonreal Q w) := (COR152.unitProof_C152.2.1 Q w).2.2.1
  refine ⟨hE, ?_⟩
  have h2 : 2 * (nonreal Q w / 2) = nonreal Q w := Nat.two_mul_div_two_of_even hE
  have h2' : (2 : ℤ) * ((nonreal Q w / 2 : ℕ) : ℤ) = (nonreal Q w : ℤ) := by exact_mod_cast h2
  have hs := (RHOP.unitProof_RHOP.2.1 Q w).2.2
  have hj := COR152Aux.sJsum Q F
  rw [h2']
  unfold twoR
  linarith

theorem partB (Q : CoxFactor) (F : F16.Refl) (w : Q.G) :
    corrJ Q .S w + corrJ Q .SR w = 0 ∧ ∃ k : ℤ, corrJ Q F w = 2 * k ∧ Even (k - (bw Q w : ℤ)) := by
  refine ⟨(RHOP.unitProof_RHOP.2.1 Q w).2.1, ?_⟩
  unfold corrJ
  split_ifs
  · exact ⟨-(bw Q w : ℤ), by ring, ⟨-(bw Q w : ℤ), by ring⟩⟩
  · exact ⟨(bw Q w : ℤ), by ring, ⟨0, by ring⟩⟩

theorem partC (Q : CoxFactor) (w : Q.G) : bw Q w ≤ 1 ∧ ((∀ b : Q.B, ¬ Br Q b) → bw Q w = 0) := by
  refine ⟨(RHOP.unitProof_RHOP.2.1 Q w).1, fun hno => ?_⟩
  rcases HXRHOPAux.bw_cases Q w with ⟨h0, -⟩ | ⟨-, C, b, hb⟩
  · exact h0
  · obtain ⟨g, I0, hg, -⟩ := HXDSYSAux.simple_system Q {x | grp Q w x = x ∨ grp Q w x = -x} 1
    obtain ⟨i, -, hi⟩ := HXRHOPAux.br_of_odd Q w g I0 hg C b hb
    exact absurd hi (hno i)

end SG1Aux

theorem SG1.unitProof_SG1 : SG1.UNIT_SG1 :=
  fun Q F w => ⟨SG1Aux.partA Q F w, SG1Aux.partB Q F w, SG1Aux.partC Q w⟩
