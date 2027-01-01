/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Library.StepsL1l.M041

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM5

open DNM1 DNM2 DNM4A DNM4B

/-- The map `g = F ∘ w` on the vertices of the concrete `CPF(D_n)`: `(a, y) ↦ (F a, s_F(a) (w y))`. -/
def gAct (n : ℕ) (F : Fold) (w : SPerm n) (p : Vec n × Vec n) : Vec n × Vec n :=
  (Fmap n F p.1, sF n F p.1 • spAct w p.2)

/-- `g` on a finite set of vertices: the image. -/
def gImg (n : ℕ) (F : Fold) (w : SPerm n) (σ : Finset (Vec n × Vec n)) : Finset (Vec n × Vec n) :=
  σ.image (gAct n F w)

/-- `Ref_F` on the sides `(E, s)` of the elements (`s = false` the representative side, `s = true` its antipode):
`(Ref_F E, s)` if `ε_F(E) = 1`, `(Ref_F E, !s)` otherwise. -/
def refSide (n : ℕ) (F : Fold) (E : PE) (s : Bool) : PE × Bool :=
  (Ref n F E, if eps n F E = 1 then s else !s)

/-- The label of the side `s` of the element `E` with vertex vector `y`: -/
def sideLab {n : ℕ} (E : PE) (y : Vec n) (s : Bool) : Vec n :=
  if isChord E = true then lab y s else labD y s

/-- The vertex vector `u (xtwo E)` of the element `E` in the face `σ(f, u)`. -/
def fvec (n : ℕ) (u : SPerm n) (E : PE) : Vec n := spAct u (xtwo n E)

/-- `Ref_F f = f`, and for every `E ∈ f` and side `s` the label of `σ(f, u)` at the
side `Ref_F (E, s)` is `w` applied to its label at `(E, s)`. -/
def transCond (n : ℕ) (F : Fold) (w : SPerm n) (f : Finset PE) (u : SPerm n) : Prop :=
  f.image (Ref n F) = f ∧ ∀ E ∈ f, ∀ s : Bool,
    sideLab (refSide n F E s).1 (fvec n u (refSide n F E s).1) (refSide n F E s).2 =
      spAct w (sideLab E (fvec n u E) s)

/-- A finite set that holds every vertex of the concrete `CPF(D_n)`: the pairs `(a, y)`, `a ∈ Φ_{≥-1}`, every entry of
`y` in `[-2, 2]`. -/
def vbox (n : ℕ) : Finset (Vec n × Vec n) :=
  aPos n ×ˢ Fintype.piFinset fun _ : Fin n => ({-2, -1, 0, 1, 2} : Finset ℤ)

open Classical in
/-- The concrete `CPF(D_n)` as a finite set of faces: -/
noncomputable def cpfC (n : ℕ) : Finset (Finset (Vec n × Vec n)) :=
  (vbox n).powerset.filter fun σ => IsFace n σ

/-- the minimal nonempty `g`-invariant faces. -/
noncomputable def gAtoms (n : ℕ) (F : Fold) (w : SPerm n) : Finset (Finset (Vec n × Vec n)) :=
  (cpfC n).filter fun s => s.Nonempty ∧ gImg n F w s = s ∧
    ∀ t ∈ cpfC n, t ⊆ s → t.Nonempty → gImg n F w t = t → t = s

/-- A vertex of `K^c(F, w)`: an atom, as one vertex. -/
structure AtomC (n : ℕ) where
  val : Finset (Vec n × Vec n)

/-- the sets of atoms whose union is a face. -/
noncomputable def Kc (n : ℕ) (F : Fold) (w : SPerm n) : Finset (Finset (AtomC n)) :=
  ((gAtoms n F w).map ⟨AtomC.mk, fun _ _ h => AtomC.mk.inj h⟩).powerset.filter fun A => A.biUnion AtomC.val ∈ cpfC n

/-- The `F`-orbits on `f`: the sets `{E, Ref_F E}`, `E ∈ f`. -/
def fOrbits (n : ℕ) (F : Fold) (f : Finset PE) : Finset (Finset PE) :=
  f.image fun E => ({E, Ref n F E} : Finset PE)

/-- for every `n ≥ 4`, `F ∈ {S, SR}` and `w ∈ W(D_n)`: (CPF)
`cpfC n` holds exactly the faces; -/
def TRANSDIM : Prop :=
  DNM1.BIJ → DNM2.POLYS → ∀ n : ℕ, 4 ≤ n → ∀ F : Fold, ∀ w : SPerm n, IsEven w →
    (∀ σ : Finset (Vec n × Vec n), σ ∈ cpfC n ↔ IsFace n σ) ∧
    (∀ E ∈ polyElems n, ∀ u : SPerm n, ∀ s : Bool,
      (gAct n F w (Theta n E, fvec n u E)).1 = Theta n (Ref n F E) ∧
        sideLab (Ref n F E) (gAct n F w (Theta n E, fvec n u E)).2 (refSide n F E s).2 =
          spAct w (sideLab E (fvec n u E) s)) ∧
    (∀ f : Finset PE, f ⊆ polyElems n → IsCompat n f → ∀ u : SPerm n, IsEven u →
      (gImg n F w (sigma n f u) = sigma n f u ↔ transCond n F w f u)) ∧
    (∀ σ : Finset (Vec n × Vec n), IsFace n σ → gImg n F w σ = σ → ∀ τ : Finset (Vec n × Vec n),
      (IsFace n τ ∧ τ ⊆ σ ∧ gImg n F w τ = τ) ↔ (τ ⊆ σ ∧ ∀ p ∈ τ, gAct n F w p ∈ τ)) ∧
    ∀ f : Finset PE, f ⊆ polyElems n → IsCompat n f → ∀ u : SPerm n, IsEven u →
      gImg n F w (sigma n f u) = sigma n f u →
        (∀ E ∈ f, Ref n F (Ref n F E) = E) ∧
          ∃ A ∈ Kc n F w, A.biUnion AtomC.val = sigma n f u ∧ A.card = (fOrbits n F f).card ∧
            ∀ A' ∈ Kc n F w, A'.biUnion AtomC.val = sigma n f u → A' = A

end DNM5
