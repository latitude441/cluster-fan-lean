/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.G1d
public import Library.Steps.Cc
public import Library.Steps.Sg1
public import Library.Steps.Sg2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG3N

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `r_J(w)`, the closed formula of Section 14: -/
noncomputable def rJ (Q : CoxFactor) (F : Refl) (w : Q.G) : ℤ := RHOP.twoR Q F w / 2

noncomputable def NF (Q : CoxFactor) (F : Refl) (w : Q.G) : ℚ :=
  LTJ.sg (rJ Q F w - 1) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ)

/-- **Theorem 15.3 (The sign of a reflection trace).** For every finite irreducible Coxeter system with a bicolouring (`Q`),
`F ∈ {S, SR}` and `w ∈ W`, with `Λ(F, w)` the trace on `H~_(n-1)(CPF(W);
(1) `(Λ Σ)(F, w) = (-1)^(p(w) + b(w)) N_F(w)` and `b(w) ≤ 1`;
(2) where `N_F(w) > 0`: `(-1)^(p(w)) (Λ Σ)(F, w) > 0` (the sign is `(-1)^(p(w))`) if and only if `b(w) = 0`; `(Λ Σ)(F, w) = (-1)^(p(w)) N_F(w)`;
(4) `N_F(w) ≥ 0` (no hypothesis). -/
def UNIT_SG3N : Prop :=
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
      (∃ φ, LTJ.Induced Q g φ) ∧
      ∀ φ, LTJ.Induced Q g φ →
        (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ)) * NF Q F w ∧
          RHOP.bw Q w ≤ 1) ∧
        (0 < NF Q F w →
          (0 < LTJ.sg ((RHOP.nonreal Q w / 2 : ℕ) : ℤ) *
              (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F)) ↔ RHOP.bw Q w = 0)) ∧
        ((∀ b : Q.B, ¬ DIMC.Br Q b) →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg ((RHOP.nonreal Q w / 2 : ℕ) : ℤ) * NF Q F w)) ∧
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G), 0 ≤ NF Q F w)

end SG3N

theorem SG3N.rJ_bridge : SG3N.rJ = SG2.rJ := rfl

theorem SG3N.NF_bridge : SG3N.NF = SG2.NF := rfl

namespace HXSG3NAux

open Finset F1 F16 F18 LTJ Classical

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The sign identity: -/
theorem sg_par (Q : CoxFactor) (F : Refl) (w : Q.G) :
    sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * sg ((nJ' Q F : ℕ) : ℤ) =
      sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ)) * sg (SG3N.rJ Q F w - 1) := by
  rw [← HXLTJAux.sg_add, ← HXLTJAux.sg_add]
  apply HXLTJAux.sg_congr
  have hA := (SG1Aux.partA Q F w).2
  obtain ⟨k, hk, m, hm⟩ := (SG1Aux.partB Q F w).2
  have hj := HXLTJAux.nJ_eq Q F
  have hn := HXLTJAux.n_eq Q F
  unfold SG3N.rJ
  push_cast
  omega

theorem two_dim (hc : CC.CorrConj) (Q : CoxFactor) (F : Refl) (w : Q.G) :
    2 * (dim (Kfw Q.cs Q.chi F w) + 1) = RHOP.twoR Q F w := by
  obtain ⟨⟨t, L, hL⟩, hE⟩ := COR152.unitProof_C152.2.2.2.2 Q w
  rw [hE F t L hL, hc Q F t w, COR152.unitProof_C152.2.2.1 Q F w]

theorem nf_nonneg (hc : CC.CorrConj) (Q : CoxFactor) (F : Refl) (w : Q.G) : 0 ≤ SG3N.NF Q F w := by
  have hS := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  obtain ⟨N, Fc, hsh⟩ := hS
  obtain ⟨hinj, hcard, hgen, hshel⟩ := HXLTJAux.tre_hyps _ N Fc hsh
  have hTRE := LCTRE.unitProof_TRE (AtomOf (CPFVtx Q.B)) N (fun k : Fin N => Fc k) (Kfw Q.cs Q.chi F w)
    (dim (Kfw Q.cs Q.chi F w)) hsh.1 hinj hcard hgen hshel
  have h2 := two_dim hc Q F w
  have hr : SG3N.rJ Q F w - 1 = dim (Kfw Q.cs Q.chi F w) := by
    unfold SG3N.rJ; omega
  unfold SG3N.NF
  rw [hr, hTRE, Int.cast_mul, Int.cast_natCast]
  show (0 : ℚ) ≤ sg (dim (Kfw Q.cs Q.chi F w)) *
    (sg (dim (Kfw Q.cs Q.chi F w)) * ((LCTRE.Nsph (fun k : Fin N => Fc k) : ℕ) : ℚ))
  rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]
  exact Nat.cast_nonneg _

end HXSG3NAux

open Finset F1 F16 F18 LTJ Classical in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem SG3N.unitProof_SG3N : SG3N.UNIT_SG3N := by
  refine ⟨fun Q F w => ?_, fun Q F w => HXSG3NAux.nf_nonneg CC.unitProof_CC Q F w⟩
  refine ⟨HXLTJAux.exists_g Q F w, fun g hg => ?_⟩
  have hTRO := LCTRO.unitProof_TRO (Vt Q) (Xc Q) g (HXLTJAux.xc_isCx Q) (HXLTJAux.xc_map Q F w g hg)
  refine ⟨hTRO.1, fun φ hφ => ?_⟩
  have hL := HXSG2Aux.lam_eq Q F w g hg φ hφ
  have hs := HXLTJAux.sg_sq ((Fintype.card Q.B + 1 : ℕ) : ℤ)
  have hLam : LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
      sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) := by
    rw [← hL, ← mul_assoc, hs, one_mul]
  have hLS : LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * sg ((nJ' Q F : ℕ) : ℤ) =
      sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ)) * SG3N.NF Q F w := by
    rw [hLam]
    unfold SG3N.NF
    calc sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) * sg ((nJ' Q F : ℕ) : ℤ)
        = (sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * sg ((nJ' Q F : ℕ) : ℤ)) *
            ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) := by ring
      _ = _ := by rw [HXSG3NAux.sg_par Q F w]; ring
  have hC := SG1Aux.partC Q w
  refine ⟨⟨hLS, hC.1⟩, fun hpos => ?_, fun hno => ?_⟩
  · rw [hLS]
    have hsgb : sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ))) =
        sg (RHOP.bw Q w : ℤ) := HXLTJAux.sg_congr (by omega)
    rw [← mul_assoc, ← HXLTJAux.sg_add, hsgb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC.1 with h0 | h1
    · rw [h0, Nat.cast_zero, HXLTJAux.sg_zero, one_mul]
      exact iff_of_true hpos rfl
    · have hm : sg 1 = -1 := by unfold LTJ.sg; simp
      rw [h1, Nat.cast_one, hm]
      constructor
      · intro h; linarith
      · intro h; exact absurd h one_ne_zero
  · rw [hLS, hC.2 hno, Nat.cast_zero, add_zero]
