/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2t1
public import Library.StepsTwo.P2c2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2PF

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- `χ(X, t) = ∑_{Y ⊆ X} μ(X, Y) t^(dim Y)` as a polynomial in `t` with complex coefficients (the sum over the flats `Y ⊆ X`); -/
noncomputable def chiPoly (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ)) : Polynomial ℂ :=
  ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y ∧ Y ≤ X),
    Polynomial.C ((μ X Y : ℤ) : ℂ) * Polynomial.X ^ Module.finrank ℝ Y

/-- The numbers `b_i^X`: the roots of `χ(X, t)`, with multiplicity (so that `χ(X, t) = ∏_i (t - b_i^X)`). -/
noncomputable def bX (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ)) : Multiset ℂ :=
  (chiPoly cs μ X).roots

/-- `χ_C(X_C, t)` of a component `C` as a polynomial in `t` with complex coefficients: `∑_{F ⊆ P} ν(P, F) t^(dim F - (n - rank_C))`,
the sum over the flats `F` of `C` below `P` (`P = P_C(X)`); -/
noncomputable def chiCPoly (cs : CoxeterSystem M W) (C : Set W) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (P : Submodule ℝ (B →₀ ℝ)) : Polynomial ℂ :=
  ∑ᶠ (F : Submodule ℝ (B →₀ ℝ)) (_ : P2L1F.IsCFlat cs C F ∧ F ≤ P),
    Polynomial.C ((ν P F : ℤ) : ℂ) * Polynomial.X ^ (Module.finrank ℝ F - (Fintype.card B - P2L1F.rankC cs C))

/-- The numbers `b_i^(X_C)` of a component `C`: the roots of `χ_C(X_C, t)` (`P = P_C(X)`), with multiplicity. -/
noncomputable def bXC (cs : CoxeterSystem M W) (C : Set W) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (P : Submodule ℝ (B →₀ ℝ)) : Multiset ℂ :=
  (chiCPoly cs C ν P).roots

end Defs

/-- **Theorem 1 of the earlier paper on refined enumeration, the product forms.** For every finite irreducible Coxeter group, every bipartition, `μ` the Möbius
function of its lattice of flats, every flat `X` (`k = dim X`) and every `m ≥ 1`: `χ(X, t) = ∏_i (t - b_i^X)` with `k` numbers
`b_i^X` (the roots of `χ(X, t)` with multiplicity; the polynomial takes the values `χ(X, t)` at the integers), and
`F(X; m) [N(X) : W_X] = (-1)^k χ(X, -m h - 1) = ∏_i (m h + 1 + b_i^X)`,
`F⁺(X; m) [N(X) : W_X] = (-1)^k χ(X, 1 - m h) = ∏_i (m h - 1 + b_i^X)` (the index cleared: `· |N(X)| = · |W_X|`). -/
def THM1PF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X →
      (∀ t : ℤ, (chiPoly cs μ X).eval (t : ℂ) = ((P2T1.chiX cs μ X t : ℤ) : ℂ)) ∧
      Multiset.card (bX cs μ X) = Module.finrank ℝ X ∧
      chiPoly cs μ X = ((bX cs μ X).map (fun b => Polynomial.X - Polynomial.C b)).prod ∧
      ∀ (m : ℕ), 1 ≤ m →
        (-1 : ℂ) ^ Module.finrank ℝ X * ((P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ)) - 1) : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) + 1 + b)).prod ∧
        ((P2L3.Fall cs χ X m : ℕ) : ℂ) * ((P2T1.cardN cs X : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) + 1 + b)).prod * ((P2T1.cardWX cs X : ℤ) : ℂ) ∧
        (-1 : ℂ) ^ Module.finrank ℝ X * ((P2T1.chiX cs μ X (1 - (m : ℤ) * (P2L2.hC χ : ℤ)) : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) - 1 + b)).prod ∧
        ((P2L2.Fpos cs χ X m : ℕ) : ℂ) * ((P2T1.cardN cs X : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) - 1 + b)).prod * ((P2T1.cardWX cs X : ℤ) : ℂ)

/-- **Corollary 2 of the earlier paper on refined enumeration, the product form.** For every finite irreducible Coxeter group, `μ` the Möbius function of its
lattice of flats, `ν C` that of the lattice of flats of each component `C` of each `W_Y`, and every flat `X` of dimension
`k ≥ 1`: `k ∏_i (h + 1 + b_i^X) = (h + 2) ∑_L P(W_L, X_L)`, the sum over the lines `L ⊆ X`, where `P(W_L, X_L)` is the product
over the components `C` of `W_L` of `∏_i (h_C + 1 + b_i^(X_C))`; each `χ_C(X_C, t) = ∏_i (t - b_i^(X_C))` with `dim X_C` numbers
(the roots with multiplicity; the polynomial takes the values `χ_C(X_C, t)` at the rationals). -/
def COR2PF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      (∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → 1 ≤ Module.finrank ℝ X →
      (∀ (L : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs L → Module.finrank ℝ L = 1 → L ≤ X → P2L1F.IsComp cs L C →
        (∀ t : ℚ, (chiCPoly cs C (ν C) (P2L1F.PC cs C X)).eval (t : ℂ) =
            ((P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) t : ℚ) : ℂ)) ∧
        Multiset.card (bXC cs C (ν C) (P2L1F.PC cs C X)) = P2L1F.dimXC cs C X ∧
        chiCPoly cs C (ν C) (P2L1F.PC cs C X) =
          ((bXC cs C (ν C) (P2L1F.PC cs C X)).map (fun b => Polynomial.X - Polynomial.C b)).prod) ∧
      (Module.finrank ℝ X : ℂ) * ((bX cs μ X).map (fun b => (P2L2.hC χ : ℂ) + 1 + b)).prod =
        ((P2L2.hC χ : ℂ) + 2) *
          ∑ᶠ (L : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X),
            ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs L C),
              ((bXC cs C (ν C) (P2L1F.PC cs C X)).map (fun b => ((P2L1F.coxNumC cs C : ℚ) : ℂ) + 1 + b)).prod

def UNIT_P2T1PF : Prop := THM1PF

def UNIT_P2C2PF : Prop := COR2PF

end P2PF

namespace HXP2C2PFAux

open P2PF P2L1F

private theorem monic_degree_of_unique_top {ι : Type*} {s : Set ι} (hs : s.Finite)
    (a : ι) (ha : a ∈ s) (w : ι → ℤ) (d : ι → ℕ) (hw : w a = 1)
    (hd : ∀ i ∈ s, i ≠ a → d i < d a) :
    let p := ∑ᶠ i ∈ s, Polynomial.C (w i : ℂ) * Polynomial.X ^ d i
    p.Monic ∧ p.natDegree = d a := by
  classical
  let term (i : ι) : Polynomial ℂ := Polynomial.C (w i : ℂ) * Polynomial.X ^ d i
  change (∑ᶠ i ∈ s, term i).Monic ∧ (∑ᶠ i ∈ s, term i).natDegree = d a
  rw [finsum_mem_eq_finite_toFinset_sum term hs]
  have hdeg : (∑ i ∈ hs.toFinset, term i).natDegree ≤ d a := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_C_mul_X_pow_le (w i : ℂ) (d i)).trans ?_
    by_cases he : i = a
    · rw [he]
    · exact (hd i (hs.mem_toFinset.mp hi) he).le
  have hcoeff : (∑ i ∈ hs.toFinset, term i).coeff (d a) = 1 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
    · simp [term, hw]
    · intro i hi he
      simp [term, (hd i (hs.mem_toFinset.mp hi) he).ne']
    · exact fun h => (h (hs.mem_toFinset.mpr ha)).elim
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoeff,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (by simp [hcoeff])⟩

/-- At a negative argument each linear factor supplies one minus sign. -/
theorem signed_eval_roots (p : Polynomial ℂ) (hm : p.Monic) (t : ℂ) :
    (-1 : ℂ) ^ p.natDegree * p.eval t = (p.roots.map (fun b => -t + b)).prod := by
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots_of_monic hm, hs.natDegree_eq_card_roots]
  simpa [Multiset.map_map, Function.comp_def, sub_eq_add_neg, add_comm] using
    (Multiset.prod_map_neg (p.roots.map (fun b => t - b))).symm

section Flats

variable {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

private theorem finite_flats_below (X : Space) : {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite :=
  (HXP2L1FAux.finite_flats cs).subset (fun _ h => h.1)

private theorem finite_cflats_below (C : Set W) (P : Space) :
    {F | IsCFlat cs C F ∧ F ≤ P}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro F ⟨⟨A, _, hF⟩, _⟩
  exact ⟨A, hF.symm⟩

theorem chiPoly_eval (μ : Space → Space → ℤ) (X : Space) (t : ℤ) :
    (chiPoly cs μ X).eval (t : ℂ) = (P2T1.chiX cs μ X t : ℂ) := by
  classical
  let s : Set Space := {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}
  have hs : s.Finite := finite_flats_below cs X
  change (∑ᶠ Y ∈ s, Polynomial.C (μ X Y : ℂ) * Polynomial.X ^ Module.finrank ℝ Y).eval (t : ℂ) =
    ((∑ᶠ Y ∈ s, μ X Y * t ^ Module.finrank ℝ Y : ℤ) : ℂ)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  simp [Polynomial.eval_finsetSum]

variable [Fintype B]

private theorem chiPoly_top (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Space) (hX : P2T1.IsFlat cs X) :
    (chiPoly cs μ X).Monic ∧ (chiPoly cs μ X).natDegree = Module.finrank ℝ X := by
  apply monic_degree_of_unique_top (finite_flats_below cs X) X ⟨hX, le_rfl⟩
    (μ X) (fun Y => Module.finrank ℝ Y) (hμ.1 X hX)
  intro Y hY hne
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hY.2 hne)

theorem chiPoly_monic (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Space) (hX : P2T1.IsFlat cs X) : (chiPoly cs μ X).Monic :=
  (chiPoly_top cs μ hμ X hX).1

theorem chiPoly_natDegree (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Space) (hX : P2T1.IsFlat cs X) :
    (chiPoly cs μ X).natDegree = Module.finrank ℝ X :=
  (chiPoly_top cs μ hμ X hX).2

omit [Fintype B] [Fintype W] in
theorem chiPoly_splits (μ : Space → Space → ℤ) (X : Space) : (chiPoly cs μ X).Splits :=
  IsAlgClosed.splits _

theorem bX_card (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Space) (hX : P2T1.IsFlat cs X) : (bX cs μ X).card = Module.finrank ℝ X :=
  (chiPoly_splits cs μ X).natDegree_eq_card_roots.symm.trans (chiPoly_natDegree cs μ hμ X hX)

theorem chiPoly_factor (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Space) (hX : P2T1.IsFlat cs X) :
    chiPoly cs μ X = ((bX cs μ X).map (fun b => Polynomial.X - Polynomial.C b)).prod :=
  (chiPoly_splits cs μ X).eq_prod_roots_of_monic (chiPoly_monic cs μ hμ X hX)

theorem chiX_signed_eval (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Space) (hX : P2T1.IsFlat cs X) (t : ℤ) :
    (-1 : ℂ) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X t : ℂ) =
      ((bX cs μ X).map (fun b => -(t : ℂ) + b)).prod := by
  rw [← chiPoly_eval cs μ X t, ← chiPoly_natDegree cs μ hμ X hX]
  exact signed_eval_roots _ (chiPoly_monic cs μ hμ X hX) _

theorem chiCPoly_eval (C : Set W) (ν : Space → Space → ℤ) (P : Space) (t : ℚ) :
    (chiCPoly cs C ν P).eval (t : ℂ) = (chiC cs C ν P t : ℂ) := by
  classical
  let s : Set Space := {F | IsCFlat cs C F ∧ F ≤ P}
  let d (F : Space) := Module.finrank ℝ F - (Fintype.card B - rankC cs C)
  have hs : s.Finite := finite_cflats_below cs C P
  change (∑ᶠ F ∈ s, Polynomial.C (ν P F : ℂ) * Polynomial.X ^ d F).eval (t : ℂ) =
    ((∑ᶠ F ∈ s, (ν P F : ℚ) * t ^ d F : ℚ) : ℂ)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  simp [Polynomial.eval_finsetSum]

omit [Fintype W] in
theorem cflat_exponent_lt {C : Set W} {F P : Space} (hF : IsCFlat cs C F) (hlt : F < P) :
    Module.finrank ℝ F - (Fintype.card B - rankC cs C) <
      Module.finrank ℝ P - (Fintype.card B - rankC cs C) := by
  have hle := Submodule.finrank_mono (HXP2L1FAux.interH_le_cflat cs hF)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hamb : Module.finrank ℝ (interH cs C) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (interH cs C).finrank_le
  unfold rankC
  omega

omit [Fintype W] in
theorem pc_exponent_eq_dimXC (C : Set W) (X : Space) :
    Module.finrank ℝ (PC cs C X) - (Fintype.card B - rankC cs C) = dimXC cs C X := by
  have hP : Module.finrank ℝ (PC cs C X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs C X).finrank_le
  simp only [dimXC, rankC]
  omega

private theorem chiCPoly_top (C : Set W) (ν : Space → Space → ℤ) (hν : IsMobiusC cs C ν)
    (P : Space) (hP : IsCFlat cs C P) :
    (chiCPoly cs C ν P).Monic ∧
      (chiCPoly cs C ν P).natDegree = Module.finrank ℝ P - (Fintype.card B - rankC cs C) := by
  apply monic_degree_of_unique_top (finite_cflats_below cs C P) P ⟨hP, le_rfl⟩
    (ν P) (fun F => Module.finrank ℝ F - (Fintype.card B - rankC cs C)) (hν.1 P hP)
  intro F hF hne
  exact cflat_exponent_lt cs hF.1 (lt_of_le_of_ne hF.2 hne)

theorem chiCPoly_monic (C : Set W) (ν : Space → Space → ℤ) (hν : IsMobiusC cs C ν)
    (P : Space) (hP : IsCFlat cs C P) : (chiCPoly cs C ν P).Monic :=
  (chiCPoly_top cs C ν hν P hP).1

theorem chiCPoly_natDegree (C : Set W) (ν : Space → Space → ℤ) (hν : IsMobiusC cs C ν)
    (X : Space) : (chiCPoly cs C ν (PC cs C X)).natDegree = dimXC cs C X :=
  ((chiCPoly_top cs C ν hν (PC cs C X) (HXP2L1FAux.interH_isCFlat cs C _ (fun _ h => h.1))).2).trans
    (pc_exponent_eq_dimXC cs C X)

omit [Fintype W] in
theorem chiCPoly_splits (C : Set W) (ν : Space → Space → ℤ) (P : Space) :
    (chiCPoly cs C ν P).Splits := IsAlgClosed.splits _

theorem bXC_card (C : Set W) (ν : Space → Space → ℤ) (hν : IsMobiusC cs C ν)
    (X : Space) : (bXC cs C ν (PC cs C X)).card = dimXC cs C X :=
  (chiCPoly_splits cs C ν _).natDegree_eq_card_roots.symm.trans (chiCPoly_natDegree cs C ν hν X)

theorem chiCPoly_factor (C : Set W) (ν : Space → Space → ℤ) (hν : IsMobiusC cs C ν)
    (P : Space) (hP : IsCFlat cs C P) :
    chiCPoly cs C ν P = ((bXC cs C ν P).map (fun b => Polynomial.X - Polynomial.C b)).prod :=
  (chiCPoly_splits cs C ν P).eq_prod_roots_of_monic (chiCPoly_monic cs C ν hν P hP)

theorem chiC_signed_eval (C : Set W) (ν : Space → Space → ℤ) (hν : IsMobiusC cs C ν)
    (X : Space) (t : ℚ) :
    (-1 : ℂ) ^ dimXC cs C X * (chiC cs C ν (PC cs C X) t : ℂ) =
      ((bXC cs C ν (PC cs C X)).map (fun b => -(t : ℂ) + b)).prod := by
  rw [← chiCPoly_eval, ← chiCPoly_natDegree cs C ν hν X]
  exact signed_eval_roots _ (chiCPoly_monic cs C ν hν (PC cs C X)
    (HXP2L1FAux.interH_isCFlat cs C _ (fun _ h => h.1))) _

end Flats

theorem cast_line_component_sum {ι κ : Type*} [Finite κ] {lines : Set ι} (hs : lines.Finite)
    (components : ι → Set κ) (u : κ → ℚ) (v : κ → ℂ)
    (h : ∀ L ∈ lines, ∀ C ∈ components L, (u C : ℂ) = v C) :
    ((∑ᶠ L ∈ lines, ∏ᶠ C ∈ components L, u C : ℚ) : ℂ) =
      ∑ᶠ L ∈ lines, ∏ᶠ C ∈ components L, v C := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro L hL
  have hc := Set.toFinite (components L)
  rw [finprod_mem_eq_finite_toFinset_prod _ hc, finprod_mem_eq_finite_toFinset_prod _ hc, Rat.cast_prod]
  exact Finset.prod_congr rfl (fun C hC => h L (hs.mem_toFinset.mp hL) C (hc.mem_toFinset.mp hC))

end HXP2C2PFAux

namespace P2C2PF

theorem unitProof_P2C2PF : P2PF.UNIT_P2C2PF := by
  classical
  intro B W _ _ _ _ _ M cs χ hirr μ hμ ν hν X hX hk
  constructor
  · intro L C hL _ _ hC
    have hm := hν L C hL hC
    have hP : P2L1F.IsCFlat cs C (P2L1F.PC cs C X) :=
      HXP2L1FAux.interH_isCFlat cs C _ (fun _ h => h.1)
    exact ⟨HXP2C2PFAux.chiCPoly_eval cs C (ν C) _, HXP2C2PFAux.bXC_card cs C (ν C) hm X,
      HXP2C2PFAux.chiCPoly_factor cs C (ν C) hm _ hP⟩
  · let lines : Set (Submodule ℝ (B →₀ ℝ)) :=
      {L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}
    let components (L : Submodule ℝ (B →₀ ℝ)) : Set (Set W) := {C | P2L1F.IsComp cs L C}
    let u (C : Set W) : ℚ := (-1) ^ P2L1F.dimXC cs C X *
      P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C))
    let v (C : Set W) : ℂ := ((P2PF.bXC cs C (ν C) (P2L1F.PC cs C X)).map
      (fun b => (P2L1F.coxNumC cs C : ℂ) + 1 + b)).prod
    have hlines : lines.Finite := (HXP2L1FAux.finite_flats cs).subset (fun _ h => h.1)
    have hsum := HXP2C2PFAux.cast_line_component_sum hlines components u v (by
      intro L hL C hC
      have h := HXP2C2PFAux.chiC_signed_eval cs C (ν C) (hν L C hL.1 hC) X
        (-(1 + P2L1F.coxNumC cs C))
      simpa [u, v, add_comm, add_left_comm, add_assoc] using h)
    have hprod : (-1 : ℂ) ^ Module.finrank ℝ X *
        (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℂ) =
        ((P2PF.bX cs μ X).map (fun b => (P2L2.hC χ : ℂ) + 1 + b)).prod := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        HXP2C2PFAux.chiX_signed_eval cs μ hμ X hX (-(P2L2.hC χ : ℤ) - 1)
    have hcor : (Module.finrank ℝ X : ℚ) * ((-1 : ℚ) ^ Module.finrank ℝ X *
        (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ)) =
        ((P2L2.hC χ : ℚ) + 2) * (∑ᶠ L ∈ lines, ∏ᶠ C ∈ components L, u C) := by
      simpa only [lines, components, u, Set.mem_ofPred_eq] using
        P2C2.unitProof_P2C2 B W M cs χ hirr μ hμ ν hν X hX hk
    have hcast : (Module.finrank ℝ X : ℂ) * ((-1 : ℂ) ^ Module.finrank ℝ X *
        (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℂ)) =
        ((P2L2.hC χ : ℂ) + 2) * ((∑ᶠ L ∈ lines, ∏ᶠ C ∈ components L, u C : ℚ) : ℂ) := by
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_intCast,
        Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat] using congrArg (fun q : ℚ => (q : ℂ)) hcor
    calc
      _ = _ := congrArg (fun z : ℂ => (Module.finrank ℝ X : ℂ) * z) hprod.symm
      _ = _ := hcast
      _ = _ := congrArg (fun z : ℂ => ((P2L2.hC χ : ℂ) + 2) * z) hsum

end P2C2PF
