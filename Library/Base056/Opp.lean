/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base
public import Library.Base056.Rot
public import Library.Base056.Half
public import Library.Base056.MKind
public import Library.Base056.Conj
public import Library.Base056.NegOne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Opp

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Route (AM steps 7-9): `MKind.mirror_kind` at `(F'', u w₀, δ)` with
`hTA := Half.twist_absorb_of_half .. (Half.lemma_half ..)` and `u w₀ w₀ = u` (`Base.w0_mul_self`); -/
theorem pair_twist (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ)
    (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (X : Set Kind) :
    SimpIso (kindSel (piece Q (some F) u δ) (pieceT Q (some F) u δ) (eigH Q u δ) X)
      (kindSel (piece Q (some (Fpp Q F)) (u * longest Q.cs Set.univ) (θ * δ))
        (pieceT Q (some (Fpp Q F)) (u * longest Q.cs Set.univ) (θ * δ))
        (eigH Q (u * longest Q.cs Set.univ) (θ * δ)) (swapAB '' X)) := by
  have hTA := Half.twist_absorb_of_half Q θ hθ heven (Half.lemma_half Q θ hθ heven)
  have hmk := MKind.mirror_kind Q θ hθ hTA (Fpp Q F) (u * longest Q.cs Set.univ) δ hδ
  have hww : u * longest Q.cs Set.univ * longest Q.cs Set.univ = u := by
    rw [mul_assoc, Base.w0_mul_self, mul_one]
  rw [hww] at hmk
  obtain ⟨-, -, hpc, hk⟩ := hmk
  have e1 : kindSel (piece Q (some (Fpp Q F)) (u * longest Q.cs Set.univ) (θ * δ))
        (pieceT Q (some (Fpp Q F)) (u * longest Q.cs Set.univ) (θ * δ))
        (eigH Q (u * longest Q.cs Set.univ) (θ * δ)) (swapAB '' X) =
      kindSel (piece Q (some (Fpp Q F)) (u * longest Q.cs Set.univ) (θ * δ))
        (TD Q (Fpp Q F) u δ) (eigH Q u δ) X := by
    refine Rot.kindSel_swap _ _ _ _ _ ?_ X
    intro a ha k
    apply hk a.val _ k
    exact (F18.JoinApi.mem_verts_orbitC_iff _ _ a).1 ha
  rw [e1, hpc]
  have h4 := (Conj.mirror_conj Q heven (Fpp Q F)).2.2.2 u δ hδ X
  rw [Base.Fpp_invol] at h4
  exact F16.Glue.simpIso_symm _ _ h4

theorem ac_eq_bc_twisted_opp (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (θ : Equiv.Perm Q.B)
    (hθ : IsOpp Q θ) (F : Refl) (w : Q.G) (X : Set Kind) :
    SimpIso (kindSel (Kfw Q.cs Q.chi F w) (Tmap Q.chi F w) (eigW Q.cs w) X)
        (kindSel (piece Q (some (Fpp Q F)) (w * longest Q.cs Set.univ) θ)
          (pieceT Q (some (Fpp Q F)) (w * longest Q.cs Set.univ) θ)
          (eigH Q (w * longest Q.cs Set.univ) θ) (swapAB '' X)) ∧
      SimpIso (kindSel (Kfw Q.cs Q.chi F w) (Tmap Q.chi F w) (eigW Q.cs w) {Kind.A, Kind.C})
        (posPart (piece Q (some (Fpp Q F)) (w * longest Q.cs Set.univ) θ)
          (pieceT Q (some (Fpp Q F)) (w * longest Q.cs Set.univ) θ)
          (eigH Q (w * longest Q.cs Set.univ) θ)) := by
  have h := fun X : Set Kind => pair_twist Q heven θ hθ F w 1 (Base.isColDiag_one Q) X
  simp only [mul_one, Base.piece_one, Base.pieceT_one, Base.eigH_one] at h
  refine ⟨h X, ?_⟩
  have h2 := h {Kind.A, Kind.C}
  rw [Base.swapAB_AC] at h2
  exact h2

theorem g2_ac_of_bc_M1 (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (hneg : NegOneIn Q) (F : Refl) (w : Q.G) :
    SimpIso (kindSel (Kfw Q.cs Q.chi F w) (Tmap Q.chi F w) (eigW Q.cs w) {Kind.A, Kind.C})
      (posPart (Kfw Q.cs Q.chi (Fpp Q F) (longest Q.cs Set.univ * w))
        (Tmap Q.chi (Fpp Q F) (longest Q.cs Set.univ * w))
        (eigW Q.cs (longest Q.cs Set.univ * w))) := by
  have h := (ac_eq_bc_twisted_opp Q heven 1 (NegOne.isOpp_one Q hneg) F w {Kind.A, Kind.C}).2
  simp only [Base.piece_one, Base.pieceT_one, Base.eigH_one] at h
  rw [NegOne.w0_comm Q hneg w]
  exact h

end Opp

end F56
