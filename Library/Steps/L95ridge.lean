/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L89dcmx
public import Library.Steps.Sg3n
public import Library.Base010.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L95RIDGE

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Every ridge of `K(F, w)` lies in a second facet. -/
def RIDGE : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
  ∀ A ∈ Kfw Q.cs Q.chi F w, (A.card : ℤ) = dim (Kfw Q.cs Q.chi F w) + 1 → ∀ v ∈ A,
    ∃ B ∈ Kfw Q.cs Q.chi F w, (B.card : ℤ) = dim (Kfw Q.cs Q.chi F w) + 1 ∧ v ∉ B ∧ A.erase v ⊆ B

/-- In every shelling of `K(F, w)` the last facet is equal to its restriction face. -/
def LASTFULL : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B))),
  SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc →
    ∀ S, S ⊆ Fc (N - 1) → (∀ j < N - 1, ¬ S ⊆ Fc j) → S = Fc (N - 1)

/-- `N_F(w)` is positive. -/
def POS : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), 0 < SG3N.NF Q F w

def UNIT_L95RIDGE : Prop := RIDGE ∧ LASTFULL ∧ POS

/-- A complex whose vertex deletions are Cohen-Macaulay of the same dimension: each ridge lies in a second facet. -/
theorem ridge_of_dcm {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : P1C75RH.IsDCM K)
    {A : Finset V} (hA : A ∈ K) {v : V} (hv : v ∈ A) :
    ∃ B ∈ K, (B.card : ℤ) = dim K + 1 ∧ v ∉ B ∧ A.erase v ⊆ B := by
  have hvK : {v} ∈ K := hK.1.1.2 A hA _ (by simpa using hv)
  obtain ⟨hcm, hdim⟩ := hK.2 v hvK
  have hmem : A.erase v ∈ P1C75RH.del K v :=
    mem_filter.mpr ⟨hK.1.1.2 A hA _ (erase_subset v A), notMem_erase v A⟩
  obtain ⟨B, hAB, hB⟩ := (P1C75RH.del K v).exists_le_maximal hmem
  have hfac : B ∈ facets (P1C75RH.del K v) :=
    mem_filter.mpr ⟨hB.prop, fun t ht hBt => le_antisymm hBt (hB.le_of_ge ht hBt)⟩
  have hc := F10.isPure_of_isCM _ hcm B hfac
  obtain ⟨hBK, hvB⟩ := mem_filter.mp hB.prop
  exact ⟨B, hBK, by omega, hvB, hAB⟩

theorem ridge : RIDGE := by
  intro Q F w A hA _ v hv
  have hvK : {v} ∈ Kfw Q.cs Q.chi F w :=
    (F16.Kfw_isComplex Q.cs Q.chi F w).2 A hA _ (by simpa using hv)
  exact ridge_of_dcm (L89DCMX.unitProof_L89DCMX Q F w ⟨v, hvK⟩).1.1 hA hv

theorem lastfull : LASTFULL := by
  intro Q F w N Fc hsh S hS hnew
  obtain ⟨hN, hgen, hcard, _⟩ := hsh
  by_contra hne
  obtain ⟨v, hv, hvS⟩ := exists_of_ssubset (hS.ssubset_of_ne hne)
  have hl : N - 1 < N := by omega
  obtain ⟨B, hB, hBc, hvB, hsub⟩ :=
    ridge Q F w (Fc (N - 1)) ((hgen _).mpr ⟨_, hl, Subset.rfl⟩) (hcard _ hl) v hv
  obtain ⟨i, hi, hBi⟩ := (hgen B).mp hB
  have hSB : S ⊆ B := fun x hx => hsub (mem_erase.mpr ⟨fun h => hvS (h ▸ hx), hS hx⟩)
  have hiN : i ≠ N - 1 := by
    rintro rfl
    have he : B = Fc (N - 1) := eq_of_subset_of_card_le hBi (by have := hcard _ hl; omega)
    exact hvB (he ▸ hv)
  exact hnew i (by omega) (hSB.trans hBi)

theorem pos : POS := by
  intro Q F w
  obtain ⟨N, Fc, hsh⟩ := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  obtain ⟨hinj, hcard, hgen, hshel⟩ := HXLTJAux.tre_hyps _ N Fc hsh
  have hTRE := LCTRE.unitProof_TRE (AtomOf (CPFVtx Q.B)) N (fun k : Fin N => Fc k) (Kfw Q.cs Q.chi F w)
    (dim (Kfw Q.cs Q.chi F w)) hsh.1 hinj hcard hgen hshel
  have h2 := HXSG3NAux.two_dim CC.unitProof_CC Q F w
  have hr : SG3N.rJ Q F w - 1 = dim (Kfw Q.cs Q.chi F w) := by
    unfold SG3N.rJ; omega
  have hN := hsh.1
  have hpos : 0 < LCTRE.Nsph (fun k : Fin N => Fc k) := by
    classical
    unfold LCTRE.Nsph
    apply card_pos.mpr
    refine ⟨⟨N - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ⟨Subset.rfl, ?_⟩, ?_⟩⟩
    · intro j hj hle
      have hjN : (j : ℕ) < N - 1 := hj
      exact (hsh.2.2.2 j (N - 1) hjN (by omega)).1
        (eq_of_subset_of_card_le hle (by
          have h1 := hcard j
          have h3 := hcard ⟨N - 1, by omega⟩
          exact_mod_cast (h1.trans h3.symm).le)).symm
    · rintro S ⟨hS, hnew⟩
      exact (lastfull Q F w N Fc hsh S hS fun j hj => hnew ⟨j, by omega⟩ hj).ge
  unfold SG3N.NF
  rw [hr, hTRE, Int.cast_mul, Int.cast_natCast]
  change (0 : ℚ) < LTJ.sg (dim (Kfw Q.cs Q.chi F w)) *
    (LTJ.sg (dim (Kfw Q.cs Q.chi F w)) * ((LCTRE.Nsph (fun k : Fin N => Fc k) : ℕ) : ℚ))
  rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]
  exact_mod_cast hpos

theorem unitProof_L95RIDGE : UNIT_L95RIDGE := ⟨ridge, lastfull, pos⟩

end L95RIDGE
