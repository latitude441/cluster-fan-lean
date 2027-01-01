/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Basic
public import Library.Base009.Main
public import Library.Base016.Glue
public import Library.Base018.RkPiece
public import Library.Base056.Main
public import Library.Base056.Base
public import Library.Base063.MemberMirror
public import Library.Tools034.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace Rows

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The Coxeter factor of `(cs, χ, hirr)`: the structure constructor with every field the given one (so `(factorOf cs hirr
χ).cs` is `cs` and `.chi` is `χ` by `rfl`; reducible, so `rw` and `simp` see through it). -/
abbrev factorOf {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) : CoxFactor :=
  { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }

/-- an edge row with `e₋(w) = 0` is CM, relative to `PieceNoNegCM`.
Proof: -/
theorem edge_isCM_of_eMinus (hP : PieceNoNegCM) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W)
    (h : F71.eMinus cs w = 0) : IsCM (Kfw cs χ F w) := by
  have h1 : IsColDiag (factorOf cs hirr χ) 1 := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have key := hP (factorOf cs hirr χ) F w 1 h1 (mul_one _) (fun _ => rfl)
    (HXT34.noNeg_of_eMinus (factorOf cs hirr χ) w h)
  have e : piece (factorOf cs hirr χ) (some F) w 1 = Kfw cs χ F w :=
    F18.RkPiece.piece_some_one (factorOf cs hirr χ) F w
  rw [← e]
  exact key

/-- `edge_isCM_of_ePlus_even` over a factor `Q` (the library's route). -/
private theorem edge_isCM_of_ePlus_even_factor (hP : PieceNoNegCM) (Q : CoxFactor)
    (heven : Q.chi.order % 2 = 0) (F : Refl) (w : Q.G) (h : F71.ePlus Q.cs w = 0) :
    IsCM (Kfw Q.cs Q.chi F w) := by
  obtain ⟨θ, hθ, hθd⟩ := F63.MemberMirror.exists_isOpp Q heven
  have hθι : ∀ i, θ i = F16.opp Q.cs Set.univ i := F63.MemberMirror.isOpp_apply Q θ hθ
  have hθθ : θ * θ = 1 := F63.MemberMirror.isOpp_mul_self Q θ hθ
  have hiota : ∀ i, F16.opp Q.cs Set.univ (θ i) = θ (F16.opp Q.cs Set.univ i) := by
    intro i
    rw [hθι i, hθι (F16.opp Q.cs Set.univ i)]
  have hcm : IsCM (piece Q (some (F56.Fpp Q F)) (w * F16.longest Q.cs Set.univ) θ) :=
    hP Q (F56.Fpp Q F) (w * F16.longest Q.cs Set.univ) θ hθd hθθ hiota
      (HXT34.noNeg_mirror Q θ hθ w h)
  have hsw : F56.swapAB '' (Set.univ : Set F39.Kind) = Set.univ :=
    Set.image_univ_of_surjective (fun k => ⟨F56.swapAB k, F56.Base.swapAB_swapAB k⟩)
  have iso := (F56.ac_eq_bc_twisted_opp Q heven θ hθ F w Set.univ).1
  rw [hsw, HXT34.kindSel_univ_Kfw Q F w,
    HXT34.kindSel_univ_piece Q (F56.Fpp Q F) (w * F16.longest Q.cs Set.univ) θ hθd hθθ] at iso
  exact (F16.Glue.simpIso_isCM _ _ iso).2 hcm

/-- an edge row with `e₊(w) = 0` and `h` even is CM, relative to
`PieceNoNegCM`.  Proof: -/
theorem edge_isCM_of_ePlus_even (hP : PieceNoNegCM) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (heven : χ.order % 2 = 0) (F : Refl) (w : W) (h : F71.ePlus cs w = 0) : IsCM (Kfw cs χ F w) := by
  exact edge_isCM_of_ePlus_even_factor hP (factorOf cs hirr χ) heven F w h

/--  Proof: `e₋ = 0`:
edge_isCM_of_eMinus; `e₊ = 0`, `h` odd: `h` even:
edge_isCM_of_ePlus_even. -/
theorem edge_isCM_of_pieceNoNegCM (hP : PieceNoNegCM) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W)
    (h : ¬ F71.BothEig cs w) : IsCM (Kfw cs χ F w) := by
  rcases HXT34.eplus_or_eminus cs w h with hp | hm
  · by_cases heven : χ.order % 2 = 0
    · exact edge_isCM_of_ePlus_even hP cs hirr χ heven F w hp
    · exact edge_isCM_of_eMinus hP cs hirr χ F w
        (HXT34.eminus_zero_of_odd cs hirr χ (Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp heven)) w hp)
  · exact edge_isCM_of_eMinus hP cs hirr χ F w hm

end Rows

end F75
