/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7c55s
public import Library.Steps.P6thmb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANWEDGE
open F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- for each `w` there is one number `k` such that, for both reflections `F`, `k` is the absolute value of the reduced
Euler characteristic of `K(F, w)`, and `K(F, w)` is homotopy equivalent to a wedge of `k` spheres of dimension `r_F(w) - 1`; if `r_F(w) = 0`, then `K(F, w) = {∅}` and `k = 1`. -/
def UNIT_FANWEDGE : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∃ k : ℕ, ∀ F : Refl,
    (k : ℤ) = |LCTRE.rchi (Kfw Q.cs Q.chi F w)| ∧
    (SG2.rJ Q F w = 0 → Kfw Q.cs Q.chi F w = {∅} ∧ k = 1) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (Kfw Q.cs Q.chi F w)) (P7C55S.SphereWedge (SG2.rJ Q F w - 1) k))
end FANWEDGE

namespace FANWEDGE
open F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Source. The fan paper, Corollary 7.4.

Hand proof. This theorem assembles two others. (a) `P7C55S.unitProof_P7C55S`: for each reflection F in {S, SR} the realization of K(F, w) is homotopy
equivalent to a wedge of N_F(w) spheres of dimension r_F(w) - 1, N_F(w) is the absolute value of the reduced Euler characteristic of
K(F, w), and if r_F(w) = 0 then K(F, w) = {empty set} and N_F(w) = 1. (b) `P6THMB.unitProof_P6THMB`: N_S(w) = N_SR(w). So the
two numbers of spheres are one number k, and all clauses hold for both reflections with this k.
This is not the printed route. The print takes the number of spheres and the homotopy type from the fixed fan and Lemma 7.6.

Fidelity. S and SR are the printed S_1 and S_2. The statement is stronger than the print: it names the dimension r_F(w) - 1 and gives k as the
absolute value of the reduced Euler characteristic. The convention that {empty set} is one sphere of dimension -1 is the clause for r_F(w) = 0. -/
theorem unitProof_FANWEDGE : UNIT_FANWEDGE := by
  intro Q w
  have h := P7C55S.unitProof_P7C55S Q
  have hN : SG2.NF Q Refl.S w = SG2.NF Q Refl.SR w := (P6THMB.unitProof_P6THMB Q w).2.2
  obtain ⟨k, hk, hS⟩ := (h Refl.S w).1
  obtain ⟨k', hk', hSR⟩ := (h Refl.SR w).1
  rw [← hk, ← hk'] at hN
  have hkk : k = k' := by exact_mod_cast hN
  subst hkk
  have key : ∀ F : Refl, (k : ℚ) = SG2.NF Q F w →
      Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (Kfw Q.cs Q.chi F w)) (P7C55S.SphereWedge (SG2.rJ Q F w - 1) k)) →
      (k : ℤ) = |LCTRE.rchi (Kfw Q.cs Q.chi F w)| ∧ (SG2.rJ Q F w = 0 → Kfw Q.cs Q.chi F w = {∅} ∧ k = 1) ∧
        Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (Kfw Q.cs Q.chi F w)) (P7C55S.SphereWedge (SG2.rJ Q F w - 1) k)) := by
    intro F hF hn
    refine ⟨?_, fun h0 => ⟨((h F w).2.2.1 h0).1, ?_⟩, hn⟩
    · have h1 := (h F w).2.1
      rw [← hF] at h1
      exact_mod_cast h1
    · have h1 := ((h F w).2.2.1 h0).2
      rw [← hF] at h1
      exact_mod_cast h1
  exact ⟨k, fun F => match F with
    | Refl.S => key _ hk hS
    | Refl.SR => key _ hk' hSR⟩
end FANWEDGE
