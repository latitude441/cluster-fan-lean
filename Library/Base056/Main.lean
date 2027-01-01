/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Basic
public import Library.Base056.Base
public import Library.Base056.Ocj
public import Library.Base056.Half
public import Library.Base056.MKind
public import Library.Base056.Rot
public import Library.Base056.Dih
public import Library.Base056.Conj
public import Library.Base056.NegOne
public import Library.Base056.Opp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/-- general, not mirror-specific. the hypothesis `hT₁` (`T₁` maps vertices to
vertices) is added;  For a complex
`Y`, a simplicial automorphism `ρ` of `Y` and vertex maps `T₁`, `T₂` with `ρ ∘ T₁ = T₂ ∘ ρ` on the vertices of `Y`:
`ρ` maps the atoms of `T₁` onto the atoms of `T₂`, and `O_{T₁}(Y) ≅ O_{T₂}(Y)`. -/
theorem orbit_conj {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y)
    (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) :
    atoms Y T₂ = (atoms Y T₁).image (fun α => α.image ρ) ∧ SimpIso (orbitC Y T₁) (orbitC Y T₂) := by
  exact Ocj.orbit_conj Y hY ρ T₁ T₂ hρ hT₁ hc

/-- A -> A, B -> B; C -> C by
conjugation ... the isomorphism restricts to the induced subcomplexes K[X] for every X";
under `orbit_conj`'s hypotheses and eigen data `E₁`, `E₂` with `E₂ (ρ v) ε ↔ E₁ v ε` on vertices, `ρ` keeps the
kind of every atom, and `K_{T₁}[X] ≅ K_{T₂}[X]` for every set of kinds `X`. -/
theorem orbit_conj_kindSel {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y)
    (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) (E₁ E₂ : V → ℝ → Prop)
    (hE : ∀ v ∈ verts Y, ∀ ε : ℝ, E₂ (ρ v) ε ↔ E₁ v ε) :
    (∀ α ∈ atoms Y T₁, ∀ k : Kind, HasKind T₂ E₂ (α.image ρ) k ↔ HasKind T₁ E₁ α k) ∧
      ∀ X : Set Kind, SimpIso (kindSel (orbitC Y T₁) T₁ E₁ X) (kindSel (orbitC Y T₂) T₂ E₂ X) := by
  exact Ocj.orbit_conj_kindSel Y hY ρ T₁ T₂ hρ hT₁ hc E₁ E₂ hE

/-- a glue: Dx = (Rx)^[(h+2)/2], dact theta = act on mapDomain"; -/
theorem lemma_half (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (heven : Q.chi.order % 2 = 0) :
    LemmaHalf Q θ := by
  exact Half.lemma_half Q θ hθ heven

/-- (I-2) from (I-1). the proof needs only `hHALF`. -/
theorem twist_absorb_of_half (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ)
    (heven : Q.chi.order % 2 = 0) (hHALF : LemmaHalf Q θ) :
    TwistAbsorb Q θ := by
  exact Half.twist_absorb_of_half Q θ hθ heven hHALF

/-- the presentations `(F, u, θ δ)` and `(F o D, u w₀, δ)` have the same atoms and the
same orbit complex; an atom is A for one iff it is B for the other; C is C. -/
theorem mirror_kind (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (hTA : TwistAbsorb Q θ)
    (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) :
    (∀ (v : CPFVtx Q.B) (ε : ℝ), eigH Q u (θ * δ) v ε ↔ eigH Q (u * longest Q.cs Set.univ) δ v (-ε)) ∧
      atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u (θ * δ)) =
        atoms (cpf Q.cs Q.chi) (TD Q F (u * longest Q.cs Set.univ) δ) ∧
      piece Q (some F) u (θ * δ) = orbitC (cpf Q.cs Q.chi) (TD Q F (u * longest Q.cs Set.univ) δ) ∧
      ∀ α ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u (θ * δ)), ∀ k : Kind,
        HasKind (pieceT Q (some F) u (θ * δ)) (eigH Q u (θ * δ)) α k ↔
          HasKind (TD Q F (u * longest Q.cs Set.univ) δ) (eigH Q (u * longest Q.cs Set.univ) δ) α (swapAB k) := by
  exact MKind.mirror_kind Q θ hθ hTA F u δ hδ

end CORE1

section CORE2

/-- for `h` even, `R^m ∘ (F ∘ D) = F'' ∘ R^m` on CPF vertices; `R^m` is a simplicial automorphism of CPF
acting on points by `±1`; -/
theorem mirror_conj (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (F : Refl) :
    (∀ v ∈ verts (cpf Q.cs Q.chi),
        (Rx Q.chi)^[mIdx Q F] (Fx Q.chi F (Dx Q v)) = Fx Q.chi (Fpp Q F) ((Rx Q.chi)^[mIdx Q F] v)) ∧
      IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[mIdx Q F]) ∧
      (∀ v ∈ verts (cpf Q.cs Q.chi),
        ((Rx Q.chi)^[mIdx Q F] v).pt = v.pt ∨ ((Rx Q.chi)^[mIdx Q F] v).pt = -v.pt) ∧
      ∀ (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ∀ X : Set Kind,
        SimpIso (kindSel (orbitC (cpf Q.cs Q.chi) (TD Q F u δ)) (TD Q F u δ) (eigH Q u δ) X)
          (kindSel (piece Q (some (Fpp Q F)) u δ) (pieceT Q (some (Fpp Q F)) u δ) (eigH Q u δ) X) := by
  exact Conj.mirror_conj Q heven F

/--
the cap sign (read with the common linear part `σ(u) δ`) is multiplied by the product of the point signs of `R^m` at
the two vertices of the cap. -/
theorem cap_sign_rule (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) (ε s t : ℝ)
    (hs : ((Rx Q.chi)^[mIdx Q F] v).pt = s • v.pt)
    (ht : ((Rx Q.chi)^[mIdx Q F] (TD Q F u δ v)).pt = t • (TD Q F u δ v).pt) :
    CapSign (TD Q F u δ) (linP Q u δ) v ε →
      CapSign (pieceT Q (some (Fpp Q F)) u δ) (linP Q u δ) ((Rx Q.chi)^[mIdx Q F] v) (s * t * ε) := by
  exact Conj.cap_sign_rule Q heven F u δ hδ v hv ε s t hs ht

/-- for `h`
even and `θ = θ_op`, for every set of kinds `X`, the `X` selection of the untwisted member `K(F, w)` is isomorphic to
the `swapAB X` selection of the `θ_op`-twisted member `O_{F'' (w w₀) θ}(CPF)`; in particular its `A u C` selection is
the `B u C` selection `P(·)` of the twisted member. -/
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
  exact Opp.ac_eq_bc_twisted_opp Q heven θ hθ F w X

/-- if `-1 ∈ W` (and `h` even), `K(F, w)[A u C] ≅ P(K(F'', -w))`,
`-w = w₀ w`. -/
theorem g2_ac_of_bc_M1 (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (hneg : NegOneIn Q) (F : Refl) (w : Q.G) :
    SimpIso (kindSel (Kfw Q.cs Q.chi F w) (Tmap Q.chi F w) (eigW Q.cs w) {Kind.A, Kind.C})
      (posPart (Kfw Q.cs Q.chi (Fpp Q F) (longest Q.cs Set.univ * w))
        (Tmap Q.chi (Fpp Q F) (longest Q.cs Set.univ * w))
        (eigW Q.cs (longest Q.cs Set.univ * w))) := by
  exact Opp.g2_ac_of_bc_M1 Q heven hneg F w

end CORE2

end F56
