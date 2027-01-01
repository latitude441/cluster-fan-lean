/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.StepsTwo.P2l1f

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2CS

open Classical in
/-- for every finite irreducible Coxeter system of rank at least three, every bipartition, the Moebius function and every flat X of dimension k >= 2, under the induction hypothesis (the first count of Theorem 1 for every irreducible system of smaller rank, or of the same rank and a flat of smaller dimension), the chain split D(a + 1) = D(a) + D(1), D(a) = K(W, X; a) |N(X)| - chi(X, a h + 1) |W_X| for every a >= 1. -/
def UNIT_P2CS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      ChainSplit

end P2CS

namespace P2PS

open Classical in
/-- for every finite irreducible Coxeter system of rank at least three, every bipartition, the Moebius function and every flat X of dimension k >= 2, under the induction hypothesis (the first count of Theorem 1 for every irreducible system of smaller rank, or of the same rank and a flat of smaller dimension), the proper parabolic sum |N(X)| sum over U != empty of s_U K_U(a) = (-1)^k |W_X| (chi(X, a h - 1) - chi(X, a h + 1)) for every a >= 1. -/
def UNIT_P2PS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      ProperParabolicSum

end P2PS

namespace P2T1A

/-- The remainder of Theorem 1 of the earlier paper on refined enumeration:  The other inputs are compiled: -/
def UNIT_P2T1A : Prop := P2PS.UNIT_P2PS → P2T1.THM1

end P2T1A

namespace P2C2

open Finset F1 F16

/-- **Corollary 2 of the earlier paper on refined enumeration (a recursion over the lines, `m = 1`).** For every finite irreducible Coxeter group, `μ` the
Möbius function of its lattice of flats and `ν C` that of the lattice of flats of each component `C` of each `W_Y`, and every flat
`X` of dimension `k ≥ 1`: `k ∏_i (h + 1 + b_i^X) = (h + 2) ∑_L P(W_L, X_L)`, the sum over the lines `L ⊆ X`, with
`∏_i (h + 1 + b_i^X) = (-1)^k χ(X, -h - 1)` and `P(W_L, X_L) = ∏_C (-1)^(dim X_C) χ_C(X_C, -(h_C + 1))` over the components `C`
of `W_L`. -/
def COR2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      (∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → 1 ≤ Module.finrank ℝ X →
      (Module.finrank ℝ X : ℚ) * ((-1) ^ Module.finrank ℝ X *
          (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ)) =
        ((P2L2.hC χ : ℚ) + 2) *
          ∑ᶠ (L : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X),
            ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs L C),
              (-1) ^ P2L1F.dimXC cs C X *
                P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C))

/-- Corollary 2, no hypothesis. -/
def UNIT_P2C2 : Prop := COR2

end P2C2

namespace P2C2A

def UNIT_P2C2A : Prop := P2T1.THM1 → P2C2.UNIT_P2C2

end P2C2A
