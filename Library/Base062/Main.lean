/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base062.Basic
public import Library.Base062.Shared
public import Library.Base062.Iso
public import Library.Base062.Exch
public import Library.Base062.Piece
public import Library.Base062.Kind
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F62

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (a, y) -> (a, -y) is a W-equivariant isomorphism CPF(chi) ->
CPF(chi')";  A face {(a_i, u x^chi_{a_i})} goes to
{(a_i, (u c^-1) x^{chi'}_{a_i})}": and `Φ ∘ u = u ∘ Φ` for every `u ∈ W`.  Route:  No named hypothesis. -/
theorem cswap_iso [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    SimpIso (cpf cs χ) (cpf cs (swapChi χ)) ∧
      Set.BijOn (negPt (B := B)) (verts (cpf cs χ) : Set (CPFVtx B)) (verts (cpf cs (swapChi χ)) : Set (CPFVtx B)) ∧
      (∀ s : Finset (CPFVtx B), s ⊆ verts (cpf cs χ) →
        (s ∈ cpf cs χ ↔ s.image negPt ∈ cpf cs (swapChi χ))) ∧
      ∀ (u : W) (v : CPFVtx B), negPt (act cs u v) = act cs u (negPt v) := by
  exact F62.Iso.cswap_iso cs χ

/-- tau_b of chi is tau_w of chi'.  Signs: by sx_eq and rx_eq, S^chi keeps the position
exactly on -Pi_white(chi) = -Pi_black(chi'), where (SR)^{chi'} keeps it": for every finite irreducible `W` with a bicolouring
(a factor `Q`), on every vertex `v` of `CPF(χ)`: `Φ (S^χ v) = (SR)^{χ'} (Φ v)` and `Φ ((SR)^χ v) = S^{χ'} (Φ v)`.  Route:  No named hypothesis. -/
theorem cswap_exch (Q : CoxFactor) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      negPt (Sx Q.chi v) = SRx (swapChi Q.chi) (negPt v) ∧
        negPt (SRx Q.chi v) = Sx (swapChi Q.chi) (negPt v) := by
  exact F62.Exch.cswap_exch Q

/-- `δ` acts by `Finsupp.mapDomain`;  No
named hypothesis. -/
theorem cswap_diag (Q : CoxFactor) (δ : Equiv.Perm Q.B) :
    (∀ v : CPFVtx Q.B, negPt (dact δ v) = dact δ (negPt v)) ∧ (IsColDiag Q δ ↔ IsColDiag (qSwap Q) δ) := by
  exact ⟨F62.Shared.negPt_dact δ, F62.Shared.isColDiag_qSwap Q δ⟩

end CORE1

section CORE2

/-- K^chi(SR, k) -> K^{chi'}(S, k) is an isomorphism
of members";
for a factor `Q`, a colour-preserving diagram automorphism `δ`, `u ∈ W` and the two reflections `F ≠ F'` of `{S, SR}`:  Route:  No named hypothesis. -/
theorem cswap_piece (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    (∀ v ∈ verts (cpf Q.cs Q.chi),
        negPt (pieceT Q (some F) u δ v) = pieceT (qSwap Q) (some F') u δ (negPt v)) ∧
      SimpIso (piece Q (some F) u δ) (piece (qSwap Q) (some F') u δ) := by
  exact F62.Piece.cswap_piece Q F F' hF u δ hδ

/--  Route:  No named hypothesis. -/
theorem cswap_kind (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    atoms (cpf (qSwap Q).cs (qSwap Q).chi) (pieceT (qSwap Q) (some F') u δ) =
        (atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)).image (fun α => α.image negPt) ∧
      (∀ α ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ), ∀ k : F39.Kind,
        F39.HasKind (pieceT (qSwap Q) (some F') u δ) (F39.eigH (qSwap Q) u δ) (α.image negPt) k ↔
          F39.HasKind (pieceT Q (some F) u δ) (F39.eigH Q u δ) α k) ∧
      ∀ X : Set F39.Kind,
        SimpIso (F39.kindSel (piece Q (some F) u δ) (pieceT Q (some F) u δ) (F39.eigH Q u δ) X)
          (F39.kindSel (piece (qSwap Q) (some F') u δ) (pieceT (qSwap Q) (some F') u δ) (F39.eigH (qSwap Q) u δ) X) := by
  exact F62.Kind.cswap_kind Q F F' hF u δ hδ

end CORE2

end F62
