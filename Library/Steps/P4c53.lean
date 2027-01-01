/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.Sg1
public import Library.Steps.P4l41c
public import Library.Steps.Cc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4C53

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Corollary 5.3 of the earlier paper on fixed complexes and reflection traces (No real eigenvalue).** -/
def UNIT_P4C53 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), (∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) →
    Even (Fintype.card Q.B) ∧
    Kfw Q.cs Q.chi Refl.S w = {∅} ∧ Kfw Q.cs Q.chi Refl.SR w = {∅} ∧
    SG3N.NF Q Refl.S w = 1 ∧ SG3N.NF Q Refl.SR w = 1 ∧
    (∀ (F : Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
      ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
          LTJ.sg (((Fintype.card Q.B / 2 : ℕ) : ℤ) + (bw Q w : ℤ))) ∧
    (bw Q w = 1 ↔ ∃ b : Q.B, OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b))

end P4C53

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HXP4C53Aux

theorem fix_zero (Q : CoxFactor) (w : Q.G) (h : ∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) :
    RHOP.fixP Q w = 0 ∧ RHOP.fixN Q w = 0 := by
  have hp : LinearMap.ker (grp Q w - LinearMap.id) = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    change grp Q w x - x = 0 at hx
    exact h 1 x (by rw [one_smul]; exact sub_eq_zero.mp hx)
  have hn : LinearMap.ker (grp Q w + LinearMap.id) = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    change grp Q w x + x = 0 at hx
    exact h (-1) x (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left hx)
  unfold RHOP.fixP RHOP.fixN
  rw [hp, hn]
  simp

theorem twoR_zero (Q : CoxFactor) (w : Q.G) (hp : RHOP.fixP Q w = 0)
    (hn : RHOP.fixN Q w = 0) (F : Refl) : RHOP.twoR Q F w = 0 := by
  classical
  have hswap : RHOP.sizeJ' Q .S = RHOP.sizeJ Q .SR := by
    apply congrArg (fun s : Finset Q.B => (s.card : ℤ))
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (¬ Q.chi.colour i = false) ↔ Q.chi.colour i = true
    cases Q.chi.colour i <;> decide
  have hsum : RHOP.twoR Q .S w + RHOP.twoR Q .SR w = 0 := by
    have hc := (SG1.unitProof_SG1 Q .S w).2.1.1
    have hs := COR152Aux.sJsum Q .S
    have hr := COR152Aux.sJsum Q .SR
    unfold RHOP.twoR
    omega
  have nonneg (G : Refl) : 0 ≤ RHOP.twoR Q G w := by
    have hdim := HXSG3NAux.two_dim CC.unitProof_CC Q G w
    unfold F1.dim at hdim
    omega
  have hs := nonneg .S
  have hr := nonneg .SR
  cases F <;> omega

theorem faces_of_zero (Q : CoxFactor) (w : Q.G) (F : Refl) (h : RHOP.twoR Q F w = 0) :
    Kfw Q.cs Q.chi F w = {∅} := by
  classical
  have hdim := HXSG3NAux.two_dim CC.unitProof_CC Q F w
  rw [h] at hdim
  unfold F1.dim at hdim
  ext A
  rw [Finset.mem_singleton]
  constructor
  · intro hA
    have hle : A.card ≤ (Kfw Q.cs Q.chi F w).sup Finset.card := Finset.le_sup hA
    apply Finset.card_eq_zero.mp
    omega
  · rintro rfl
    exact (F16.Kfw_isComplex Q.cs Q.chi F w).1

theorem nf_one (Q : CoxFactor) (w : Q.G) (F : Refl) (h : RHOP.twoR Q F w = 0) : SG3N.NF Q F w = 1 := by
  have hr : SG3N.rJ Q F w = 0 := by simp [SG3N.rJ, h]
  rw [SG3N.NF, hr, faces_of_zero Q w F h]
  norm_num [LCTRE.rchi, LTJ.sg]

end HXP4C53Aux

theorem P4C53.unitProof_P4C53 : P4C53.UNIT_P4C53 := by
  classical
  intro Q w h
  obtain ⟨hP, hN⟩ := HXP4C53Aux.fix_zero Q w h
  have hR := HXP4C53Aux.twoR_zero Q w hP hN
  have hs := HXRHOPAux.spectral Q w
  have hev := (SG1.unitProof_SG1 Q Refl.S w).1.1
  have hnr : RHOP.nonreal Q w = Fintype.card Q.B := by omega
  have hcard : Even (Fintype.card Q.B) := hnr ▸ hev
  refine ⟨hcard, HXP4C53Aux.faces_of_zero Q w _ (hR _), HXP4C53Aux.faces_of_zero Q w _ (hR _),
    HXP4C53Aux.nf_one Q w _ (hR _), HXP4C53Aux.nf_one Q w _ (hR _), ?_, (P4L41C.unitProof_P4L41C Q w h).2⟩
  intro F g hg φ hφ
  have hmaps := ((SG3N.unitProof_SG3N.1 Q F w).2 g hg).2 φ hφ
  have htrace := hmaps.1.1
  rw [HXP4C53Aux.nf_one Q w F (hR F), mul_one, hnr] at htrace
  exact htrace
