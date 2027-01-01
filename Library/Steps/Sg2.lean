/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G1d

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG2

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `r_J(w)`, the closed formula of Section 14: -/
noncomputable def rJ (Q : CoxFactor) (F : Refl) (w : Q.G) : ℤ := RHOP.twoR Q F w / 2

noncomputable def NF (Q : CoxFactor) (F : Refl) (w : Q.G) : ℚ :=
  LTJ.sg (rJ Q F w - 1) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ)

/-- **Lemma 15.2 (The trace formula).** For every finite irreducible Coxeter system with a bicolouring (`Q`), `F ∈ {S, SR}`
(the class `J = LTJ.InJ Q F`) and every `w ∈ W`: the vertex map `F ∘ w` of `CPF(W)` is a permutation `g` of its vertices; for
every such `g` the induced maps `φ` on reduced rational homology exist, and for every such family `φ`, with
`Λ(F, w)` the trace of `φ n` on `H~_(n-1)(CPF(W); ℚ)` (`n = |B|`) and `Σ(F) = (-1)^|J'|`:
`Λ(F, w) = (-1)^(n - r_J(w)) N_F(w)` and `(Λ Σ)(F, w) = (-1)^(|J| - r_J(w)) N_F(w)`. -/
def UNIT_SG2 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
      (∃ φ, LTJ.Induced Q g φ) ∧
      ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
            LTJ.sg ((Fintype.card Q.B : ℤ) - rJ Q F w) * NF Q F w ∧
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg ((LTJ.nJ Q F : ℤ) - rJ Q F w) * NF Q F w

end SG2

namespace HXSG2Aux

open Finset F1 F16 F18 LTJ Classical

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem lam_eq (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (φ : (k : ℕ) → (LCTRO.H (Vt Q) (Xc Q) k →ₗ[ℚ] LCTRO.H (Vt Q) (Xc Q) k)) (hφ : Induced Q g φ) :
    sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
      ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) := by
  have hG1 : LTJ.G1 := G1D.unitProof_G1D
  have hTRO := LCTRO.unitProof_TRO (Vt Q) (Xc Q) g (HXLTJAux.xc_isCx Q) (HXLTJAux.xc_map Q F w g hg)
  have hsum := hTRO.2 φ hφ
  rw [HXLTJAux.rchiK_eq Q F w g hg] at hsum
  have htop : ∑ k ∈ Finset.range (Fintype.card (Vt Q) + 1),
      (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ (LCTRO.H (Vt Q) (Xc Q) k) (φ k) =
      (-1 : ℚ) ^ (Fintype.card Q.B + 1) * LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) := by
    rw [Finset.sum_eq_single (Fintype.card Q.B)]
    · intro k _ hk
      haveI := hG1 Q k hk
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
    · intro hn'
      have hlt : Fintype.card (Vt Q) < Fintype.card Q.B := by
        simp only [Finset.mem_range] at hn'; omega
      haveI := HXLTJAux.H_sub_of_gt Q _ hlt
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  rw [htop] at hsum
  rw [← HXLTJAux.negpow_eq_sg, hsum]

end HXSG2Aux

open Finset F1 F16 F18 LTJ Classical in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem SG2.unitProof_SG2 : SG2.UNIT_SG2 := by
  intro Q F w
  refine ⟨HXLTJAux.exists_g Q F w, fun g hg => ?_⟩
  have hTRO := LCTRO.unitProof_TRO (Vt Q) (Xc Q) g (HXLTJAux.xc_isCx Q) (HXLTJAux.xc_map Q F w g hg)
  refine ⟨hTRO.1, fun φ hφ => ?_⟩
  have hL := HXSG2Aux.lam_eq Q F w g hg φ hφ
  have hn := HXLTJAux.n_eq Q F
  have hs := HXLTJAux.sg_sq ((Fintype.card Q.B + 1 : ℕ) : ℤ)
  have hLam : LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
      sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) := by
    rw [← hL, ← mul_assoc, hs, one_mul]
  unfold SG2.NF
  rw [hLam]
  constructor
  · rw [← mul_assoc, ← HXLTJAux.sg_add]
    congr 1
    apply HXLTJAux.sg_congr
    push_cast
    omega
  · have e : sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * sg ((nJ' Q F : ℕ) : ℤ) =
        sg ((nJ Q F : ℤ) - SG2.rJ Q F w) * sg (SG2.rJ Q F w - 1) := by
      rw [← HXLTJAux.sg_add, ← HXLTJAux.sg_add]
      apply HXLTJAux.sg_congr
      push_cast
      omega
    calc sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) * sg ((nJ' Q F : ℕ) : ℤ)
        = (sg ((Fintype.card Q.B + 1 : ℕ) : ℤ) * sg ((nJ' Q F : ℕ) : ℤ)) *
            ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) := by ring
      _ = sg ((nJ Q F : ℤ) - SG2.rJ Q F w) * (sg (SG2.rJ Q F w - 1) *
            ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ)) := by rw [e]; ring
