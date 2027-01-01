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
public import Library.Base016.Basic
public import Mathlib.Tactic
public import Library.Base016.OrbitApi
public import Library.Base016.CpfApi
public import Library.StepsL1l.M053

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM9

open DNM1 DNM2 DNM4A DNM4B DNM5

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

@[instance_reducible]
noncomputable def AtomC.linearOrder (n : ℕ) : LinearOrder (AtomC n) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] AtomC.linearOrder

/-- The Coxeter matrix of type `D_n` on the nodes `0, ..., n - 1`: `1` on the diagonal; `3` on the path edges
`{i, i + 1}` with `i + 1 ≤ n - 2` and on the fork edge `{n - 3, n - 1}`; `2` elsewhere. -/
def dM (n : ℕ) (i j : Fin n) : ℕ :=
  if i = j then 1
  else if (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3
  else 2

/-- The Coxeter matrix `M` on `Fin n` is of type `D_n`: its entries are `dM n i j`. -/
def IsTypeD (n : ℕ) (M : CoxeterMatrix (Fin n)) : Prop :=
  ∀ i j : Fin n, M.M i j = dM n i j

/-- `φ` realises `W` as signed permutations of `ℤ^n`: `φ (s_i)` acts as the reflection `t_{α_i}`, and `φ` is
multiplicative on the action (`φ (u u')` acts as `φ u` after `φ u'`). -/
def IsSP (n : ℕ) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)
    (φ : W → SPerm n) : Prop :=
  (∀ i : Fin n, ∀ v : Vec n, spAct (φ (cs.simple i)) v = refl (alpha n i.val) v) ∧
    ∀ u u' : W, ∀ v : Vec n, spAct (φ (u * u')) v = spAct (φ u) (spAct (φ u') v)

/-- some `φ : W → SPerm n` realises `W`, is
injective, and has image exactly the even signed permutations. -/
def COXD : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsTypeD n M →
    ∃ φ : W → SPerm n, IsSP n cs φ ∧ Function.Injective φ ∧ ∀ u : SPerm n, IsEven u ↔ ∃ w : W, φ w = u

noncomputable def eR (n : ℕ) (v : Fin n →₀ ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, v i * (alpha n i.val j : ℝ)

/-- A signed permutation acting on `ℝ^n` (the formula of `spAct`): `(u x)_j = ± x_{π⁻¹ j}`, `-` iff `s j`. -/
noncomputable def spActR {n : ℕ} (u : SPerm n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (if u.2 j then -1 else 1) * x (u.1.symm j)

def EBASIS : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsTypeD n M →
    ∀ φ : W → SPerm n, IsSP n cs φ → ∀ w : W, ∀ v : Fin n →₀ ℝ,
      eR n (F16.CoxeterSystem.geometricRepresentation cs w v) = spActR (φ w) (eR n v)

open Classical in
/-- The sign `s_S(a)` of the colouring `χ`: `+1` iff `a ∈ -Π_white`, `-1` otherwise. -/
noncomputable def sgS {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : Fin n →₀ ℝ) : ℝ :=
  if ∃ i, χ.colour i = false ∧ a = -F16.simpleRoot i then 1 else -1

open Classical in
/-- The sign `s_R(a)` of the colouring `χ`: `-1` iff `a ∈ Π_white ∪ -Π_black`, `+1` otherwise. -/
noncomputable def sgR {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : Fin n →₀ ℝ) : ℝ :=
  if (∃ i, χ.colour i = false ∧ a = F16.simpleRoot i) ∨ (∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i) then -1
  else 1

/-- `F` on the roots, colouring `χ`: -/
noncomputable def mapF {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) : F16.Refl → (Fin n →₀ ℝ) → (Fin n →₀ ℝ)
  | .S => F16.Sphi χ
  | .SR => fun a => F16.Sphi χ (F16.Rphi χ a)

/-- The sign `s_F(a)`, colouring `χ`: `s_S(a)`, or `s_SR(a) = s_R(a) s_S(R a)`. -/
noncomputable def signF {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) : F16.Refl → (Fin n →₀ ℝ) → ℝ
  | .S => sgS χ
  | .SR => fun a => sgR χ a * sgS χ (F16.Rphi χ a)

def VEC : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W),
    IsTypeD n M → ∀ (χ : F16.Bicolouring cs) (F : F16.Refl), ∀ s ∈ F16.cpf cs χ, ∀ v ∈ s,
      F16.Fx χ F v = ⟨mapF χ F v.root, signF χ F v.root • v.pt⟩

/-- The folding of the concrete model for the colouring `χ_0`: `S ↦ S`, `SR ↦ SR`. -/
def toFold : F16.Refl → Fold
  | .S => .S
  | .SR => .SR

/-- The folding of the concrete model for the colouring `χ_1`: the other one, `S ↦ SR`, `SR ↦ S`. -/
def swapF : F16.Refl → Fold
  | .S => .SR
  | .SR => .S

/-- for every `n ≥ 4`, every finite Coxeter system
of type `D_n` and every realisation `φ`: (COL) every bicolouring is `χ_0` (node `i` black iff `col n i = 0`) or `χ_1`
(iff `col n i = 1`); (ISO) for every bicolouring `χ`, `F ∈ {S, SR}` and `w ∈ W`: -/
def BRIDGE : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM → COXD → EBASIS → VEC →
    ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W),
      IsTypeD n M → ∀ φ : W → SPerm n, IsSP n cs φ →
        (∀ χ : F16.Bicolouring cs, (∀ i : Fin n, χ.colour i = decide (col n i.val = 0)) ∨
          ∀ i : Fin n, χ.colour i = decide (col n i.val = 1)) ∧
        ∀ (χ : F16.Bicolouring cs) (F : F16.Refl) (w : W), IsEven (φ w) ∧
          ((∀ i : Fin n, χ.colour i = decide (col n i.val = 0)) →
            F16.SimpIso (F16.Kfw cs χ F w) (Kc n (toFold F) (φ w))) ∧
          ((∀ i : Fin n, χ.colour i = decide (col n i.val = 1)) →
            F16.SimpIso (F16.Kfw cs χ F w) (Kc n (swapF F) (φ w)))

end DNM9
