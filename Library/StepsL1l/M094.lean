/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Base016.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.Base056.Main
public import Library.Base020.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace UCore

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## 1. Complexes -/

section Complexes

/-- the faces are
the sets of valid vertices that are pairwise adjacent (the clique complex; an order complex is the case
`adj = ` comparability). The quarter-model complexes of the labelled proof are literally of this form. -/
def flagC {X : Type*} [DecidableEq X] (vs : Finset X) (adj : X → X → Bool) : Finset (Finset X) :=
  vs.powerset.filter (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → adj x x' = true)

/-- the chain complex of `le` on `vs`. -/
def ordC {X : Type*} [DecidableEq X] (vs : Finset X) (le : X → X → Bool) : Finset (Finset X) :=
  vs.powerset.filter (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, le x x' = true ∨ le x' x = true)

variable {V : Type*} [LinearOrder V]

def PureCM (Δ : Finset (Finset V)) (d : ℤ) : Prop :=
  F1.IsPure Δ ∧ F1.IsCM Δ ∧ F1.dim Δ = d

/-- `H~_i(Δ; ℤ) = 0` for every `i < d`. -/
def Low (Δ : Finset (Finset V)) (d : ℤ) : Prop :=
  ∀ i : ℤ, i < d → Subsingleton (F1.homology Δ i)

/-- `H~_i(Δ; ℤ) = 0` for every `i`. -/
def Acyc (Δ : Finset (Finset V)) : Prop :=
  ∀ i : ℤ, Subsingleton (F1.homology Δ i)

end Complexes

section Models

/-- X → Y` with inverse `ψ` on the carrier sets `A` (of `X`) and `A'`
(of `Y`): `φ` maps `A` into `A'` and `ψ φ = id` on `A`; `ψ` maps `A'` into `A` and `φ ψ = id` on `A'`; a subset of `A`
is a face of `X` iff its image is a face of `Y`. The model statements and the conjugation statements of the families have this shape. -/
structure IsoOn {V V' : Type*} [DecidableEq V'] (X : Finset (Finset V)) (Y : Finset (Finset V'))
    (A : Finset V) (A' : Finset V') (φ : V → V') (ψ : V' → V) : Prop where
  fwd : ∀ a ∈ A, φ a ∈ A' ∧ ψ (φ a) = a
  bwd : ∀ x ∈ A', ψ x ∈ A ∧ φ (ψ x) = x
  face : ∀ s : Finset V, s ⊆ A → (s ∈ X ↔ s.image φ ∈ Y)

/-- the blocks of the labels in `A`
are non-empty and pairwise disjoint; a set `σ ⊆ A` is a face of `Q` iff the union of its blocks is a `T`-fixed face;
every `T`-fixed face is the union of the blocks of a face of `Q`. The folding statement of `A_n` has literally this shape. -/
structure AtomModel {V X : Type*} [DecidableEq V] (P : Finset V → Prop) (T : V → V)
    (Q : Finset (Finset X)) (A : Finset X) (atm : X → Finset V) : Prop where
  nonempty : ∀ x ∈ A, (atm x).Nonempty
  disjoint : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (atm x) (atm y)
  face : ∀ σ : Finset X, σ ⊆ A →
    (σ ∈ Q ↔ (P (σ.biUnion atm) ∧ (σ.biUnion atm).image T = σ.biUnion atm))
  cover : ∀ τ : Finset V, P τ → τ.image T = τ → ∃ σ ∈ Q, τ = σ.biUnion atm

def ATOMISO : Prop :=
  ∀ (V X : Type) [LinearOrder V] [LinearOrder X] (Y : Finset (Finset V)) (T : V → V)
    (Q : Finset (Finset X)) (atm : X → Finset V),
    IsComplex Y → IsComplex Q → AtomModel (fun τ => τ ∈ Y) T Q (verts Q) atm →
      SimpIso Q (orbitC Y T)

end Models

/-! ## 2. Coxeter data -/

section Coxeter

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def coxElt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W :=
  χ.prod true * χ.prod false

/-- the least number of reflections (conjugates of simple reflections, Mathlib's
`CoxeterSystem.IsReflection`) with product `w`. -/
noncomputable def reflLen (cs : CoxeterSystem M W) (w : W) : ℕ :=
  sInf {k : ℕ | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}

/-- `u ≤_T v` iff `ℓ_T(u) + ℓ_T(u⁻¹ v) = ℓ_T(v)`. -/
def absLe (cs : CoxeterSystem M W) (u v : W) : Prop :=
  reflLen cs u + reflLen cs (u⁻¹ * v) = reflLen cs v

def NC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Set W :=
  {u | absLe cs u (coxElt χ)}

/-- **FIX**: the fixed space of `w` in the geometric representation. -/
noncomputable def fixSpace (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1)

/-- **MOV**: the moved space `im(1 - w)` of `w` in the geometric representation. -/
noncomputable def movSpace (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.range (1 - F16.CoxeterSystem.geometricRepresentation cs w)

/-- black and white exchanged. The commutation field: `!a = !b` gives `a = b`
(`Bool.not_inj`), then `χ.comm`. -/
def swapCol {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour := fun i => !χ.colour i
  comm := fun i j h => χ.comm i j (Bool.not_inj h)

def swapRefl : Refl → Refl
  | .S => .SR
  | .SR => .S

/-- the colouring `χ` carried to the system `cs.reindex e` (Mathlib). The commutation
field: the simple reflection `i'` of `cs.reindex e` is the simple reflection `e⁻¹ i'` of `cs`
(`CoxeterSystem.reindex_simple`), so equal colours commute by `χ.comm`. -/
def reindexCol {B' : Type} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') :
    Bicolouring (cs.reindex e) where
  colour := fun i' => χ.colour (e.symm i')
  comm := fun i j h => by
    rw [CoxeterSystem.reindex_simple, CoxeterSystem.reindex_simple]
    exact χ.comm (e.symm i) (e.symm j) h

/-- `F` on the almost positive roots: -/
noncomputable def rootMap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Refl → (B →₀ ℝ) → (B →₀ ℝ)
  | .S => Sphi χ
  | .SR => fun a => Sphi χ (Rphi χ a)

/-- `Ψ` maps the vertices of `CPF(W)` bijectively onto the vertices of `Y'`, and a set of vertices is a face
iff its image is a face. -/
structure CpfModel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {V' : Type*} [LinearOrder V'] (Y' : Finset (Finset V')) (Ψ : CPFVtx B → V') : Prop where
  complex : IsComplex Y'
  bij : Set.BijOn Ψ (verts (cpf cs χ) : Set (CPFVtx B)) (verts Y' : Set V')
  face : ∀ t : Finset (CPFVtx B), t ⊆ verts (cpf cs χ) → (t ∈ cpf cs χ ↔ t.image Ψ ∈ Y')

/-- `Ψ (F (w v)) = g' (Ψ v)` on vertices. -/
def ModelsT [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {V' : Type*}
    (Ψ : CPFVtx B → V') (F : Refl) (w : W) (g' : V' → V') : Prop :=
  ∀ v ∈ verts (cpf cs χ), Ψ (Tmap χ F w v) = g' (Ψ v)

structure ApModel [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {P : Type*}
    (els : Finset P) (Θ : P → (B →₀ ℝ)) (ρ : P → P) (ref : Refl → P → P) (cmp : P → P → Bool) : Prop where
  onto : ∀ a : B →₀ ℝ, a ∈ aPos cs ↔ ∃ E ∈ els, Θ E = a
  inj : Set.InjOn Θ (els : Set P)
  rot : ∀ E ∈ els, ρ E ∈ els ∧ Rphi χ (Θ E) = Θ (ρ E)
  refl : ∀ F : Refl, ∀ E ∈ els, ref F E ∈ els ∧ rootMap χ F (Θ E) = Θ (ref F E)
  compat : ∀ E ∈ els, ∀ E' ∈ els, E ≠ E' → (Compat χ (Θ E) (Θ E') ↔ cmp E E' = true)

end Coxeter

/-! ## 3. Named types -/

section Types

inductive TypeName where
  | A (n : ℕ)
  | B (n : ℕ)
  | D (n : ℕ)
  | I2 (k : ℕ)
  | E6
  | E7
  | E8
  | F4
  | H3
  | H4

/-- The rank. -/
def TypeName.rank : TypeName → ℕ
  | .A n => n
  | .B n => n
  | .D n => n
  | .I2 _ => 2
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .H3 => 3
  | .H4 => 4

/-- The range of each name: -/
def TypeName.Valid : TypeName → Prop
  | .A n => 1 ≤ n
  | .B n => 2 ≤ n
  | .D n => 4 ≤ n
  | .I2 k => 3 ≤ k
  | _ => True

/-- `D_n` on `Fin n`: the path `0 - ... -/
def dEntry (n : ℕ) (i j : Fin n) : ℕ :=
  if i = j then 1
  else if (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3
  else 2

def i2Entry (k : ℕ) (i j : Fin 2) : ℕ :=
  if i = j then 1 else k

/-- The Coxeter matrix entries of a named type on `Fin rank`. `A_n`, `B_n` and the exceptional types: Mathlib's
matrices at the project pin (`A n`: the path `0 - 1 - ... - (n-1)`; `B n`: the path with the last edge
`(n-2) - (n-1)` labelled 4; `D_n`: `dEntry` (Mathlib's
`D n` at the pin is not the type-D matrix). `i2Entry`. -/
def TypeName.entry : (T : TypeName) → Fin T.rank → Fin T.rank → ℕ
  | .A n => fun i j => CoxeterMatrix.A n i j
  | .B n => fun i j => CoxeterMatrix.B n i j
  | .D n => dEntry n
  | .I2 k => i2Entry k
  | .E6 => fun i j => CoxeterMatrix.E₆ i j
  | .E7 => fun i j => CoxeterMatrix.E₇ i j
  | .E8 => fun i j => CoxeterMatrix.E₈ i j
  | .F4 => fun i j => CoxeterMatrix.F₄ i j
  | .H3 => fun i j => CoxeterMatrix.H₃ i j
  | .H4 => fun i j => CoxeterMatrix.H₄ i j

/-- `M` has the entries of the named type `T`. -/
def HasEntries (T : TypeName) (M : CoxeterMatrix (Fin T.rank)) : Prop :=
  ∀ i j : Fin T.rank, M.M i j = T.entry i j

end Types

/-! ## 4. The transform laws and the classification interface (statements) -/

section Laws

/-- B ≃ B'` of the index set carries the member `K(F, w)` of
`cs` to the member of the relabelled system `cs.reindex e`, for the relabelled colouring and the same `F`, `w`. A
symmetry of the Coxeter matrix (a diagram automorphism) is the case `B' = B`. -/
def RELABEL : Prop :=
  ∀ (B B' W : Type) [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] (M : CoxeterMatrix B) [Group W]
    [Finite W] (cs : CoxeterSystem M W) (e : B ≃ B'), IsIrreducible M →
      ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
        SimpIso (Kfw cs χ F w) (Kfw (cs.reindex e) (reindexCol χ e) F w)

def COLSWAP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M →
      ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
        SimpIso (Kfw cs (swapCol χ) F w) (Kfw cs χ (swapRefl F) w)

def CONJ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M →
      ∀ (χ : Bicolouring cs) (F : Refl) (w u : W),
        SimpIso (Kfw cs χ F w) (Kfw cs χ F (u * w * u⁻¹))

/-- a colouring and its swap. -/
def TWOCOL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ χ' : Bicolouring cs, χ' = χ ∨ χ' = swapCol χ

/-- after a relabelling
of the index set by `Fin rank`, the matrix has the entries of a named type in its range. -/
def CLASS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (_cs : CoxeterSystem M W), IsIrreducible M →
      ∃ (T : TypeName) (e : B ≃ Fin T.rank), T.Valid ∧ HasEntries T (CoxeterMatrix.reindex e M)

end Laws

/-! ## 5. The family statement and the end theorem on core objects -/

section Top

/-- every member `K(F, w)` of every irreducible Coxeter system on
`Fin rank` with the entries of `T` is Cohen-Macaulay over `ℤ`. (Irreducibility follows from the entries; it is kept
as a hypothesis so that a family proof may use the transforms, which need it.) -/
def CMStd (T : TypeName) : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin T.rank)) (cs : CoxeterSystem M W), HasEntries T M →
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (w : W), IsCM (Kfw cs χ F w)

def TOPCORE : Prop :=
  CLASS → RELABEL → (∀ T : TypeName, T.Valid → CMStd T) → MainTheorem

end Top

end UCore

namespace UCore

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- W ≃* W'` carrying every simple reflection to the simple reflection of the same index, and
bicolourings with the same colours: the member `K(F, w)` of the first system is isomorphic to the member `K(F, ι w)` of
the second, for the same `F`. -/
def GROUPISO : Prop :=
  ∀ (B W W' : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] [Group W'] [Finite W']
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') (ι : W ≃* W'), (∀ i, ι (cs.simple i) = cs'.simple i) →
      IsIrreducible M → ∀ (χ : Bicolouring cs) (χ' : Bicolouring cs'), (∀ i, χ'.colour i = χ.colour i) →
        ∀ (F : Refl) (w : W), SimpIso (Kfw cs χ F w) (Kfw cs' χ' F (ι w))

def ONESYS : Prop :=
  ∀ (T : TypeName) (W₀ : Type) [Group W₀] [Finite W₀] (M₀ : CoxeterMatrix (Fin T.rank)) (cs₀ : CoxeterSystem M₀ W₀),
    HasEntries T M₀ → (∀ (χ : Bicolouring cs₀) (F : Refl) (w : W₀), IsCM (Kfw cs₀ χ F w)) → CMStd T

/-- ONE Coxeter system with the entries of `T`, ONE bicolouring
`χ₀`, ONE coordinate model `(Y', Ψ)` of its `CPF` in which `g' F w` models `F ∘ w` for every `F` and `w`, and for
every `F` and `w` a conjugate `u w u⁻¹` at which the orbit complex of the model is CM, give the family statement of
`T` (every system with the entries of `T`, every colouring, both reflections, every `w`). -/
def FAMTEMPLATE : Prop :=
  ∀ (T : TypeName) (W₀ : Type) [Group W₀] [Finite W₀] (M₀ : CoxeterMatrix (Fin T.rank)) (cs₀ : CoxeterSystem M₀ W₀),
    HasEntries T M₀ → ∀ (χ₀ : Bicolouring cs₀) (V' : Type) [LinearOrder V'] (Y' : Finset (Finset V'))
      (Ψ : CPFVtx (Fin T.rank) → V'), CpfModel cs₀ χ₀ Y' Ψ → ∀ g' : Refl → W₀ → V' → V',
        (∀ (F : Refl) (w : W₀), ModelsT cs₀ χ₀ Ψ F w (g' F w)) →
          (∀ (F : Refl) (w : W₀), ∃ u : W₀, IsCM (orbitC Y' (g' F (u * w * u⁻¹)))) → CMStd T

/-- for a symmetry `e` of the Coxeter matrix and a
group automorphism `ε` with `ε (s_i) = s_{e i}`, and bicolourings `χ`, `χ'` with `χ'` the colouring carried by `e`
(`χ' (e i) = χ i`): -/
def DIAGAUT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (e : B ≃ B) (ε : W ≃* W), (∀ i j, M (e i) (e j) = M i j) → (∀ i, ε (cs.simple i) = cs.simple (e i)) →
      IsIrreducible M → ∀ (χ χ' : Bicolouring cs), (∀ i, χ'.colour (e i) = χ.colour i) →
        ∀ (F : Refl) (w : W), SimpIso (Kfw cs χ F w) (Kfw cs χ' F (ε w))

end UCore

namespace UCore

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- the other reflection of
`{S, SR}` when `h ≡ 0 mod 4`, the same `F` otherwise. -/
noncomputable def tradeRefl {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (F : Refl) : Refl :=
  if χ.order % 4 = 0 then swapRefl F else F

def TRADEARROW : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M →
      (∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
          SimpIso (Kfw cs χ F w) (Kfw cs χ (tradeRefl χ F) (longest cs Set.univ * w))

end UCore

namespace TRADEARROWAux

open F1 F16 F18 F39 F56

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- If `w₀` acts as `-1`, the opposition is the identity: `w₀ s_i w₀ = s_i` (`w₀` central, `w₀² = 1`). -/
theorem opp_eq_self (Q : CoxFactor) (hneg : NegOneIn Q) (i : Q.B) : F16.opp Q.cs Set.univ i = i := by
  apply F20.Glue.simple_injective Q.cs
  have h : F16.longest Q.cs Set.univ * Q.cs.simple i * F16.longest Q.cs Set.univ =
      Q.cs.simple (F16.opp Q.cs Set.univ i) := (F20.Glue.opp_univ_spec Q.cs).2.1 i
  rw [← h, F56.NegOne.w0_comm Q hneg (Q.cs.simple i), mul_assoc, F56.Base.w0_mul_self, mul_one]

theorem order_even (Q : CoxFactor) (hneg : NegOneIn Q) : Q.chi.order % 2 = 0 := by
  obtain ⟨i⟩ := Q.irr.1
  rcases Nat.even_or_odd Q.chi.order with he | ho
  · exact Nat.even_iff.mp he
  · exact absurd (opp_eq_self Q hneg i) ((F20.path_COR Q.cs Q.irr (F20.Glue.ofF16 Q.chi)).2.2.1 ho i)

theorem tradeRefl_eq_Fpp (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (F : Refl) :
    UCore.tradeRefl Q.chi F = F56.Fpp Q F := by
  unfold UCore.tradeRefl F56.Fpp F56.kH
  split_ifs with h4 hk hk <;> first | omega | rfl

/-- `R^m ∘ (F ∘ w) = (F'' ∘ w₀ w) ∘ R^m` on the vertices of CPF, when `w₀` acts as `-1` (`h` even): -/
theorem conj_tmap (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (hneg : NegOneIn Q) (F : Refl) (w : Q.G) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      (Rx Q.chi)^[mIdx Q F] (Tmap Q.chi F w v) =
        Tmap Q.chi (Fpp Q F) (longest Q.cs Set.univ * w) ((Rx Q.chi)^[mIdx Q F] v) := by
  intro v hv
  have hhalf := F56.lemma_half Q 1 (F56.NegOne.isOpp_one Q hneg) heven
  have hu : act Q.cs (longest Q.cs Set.univ * w) v ∈ verts (cpf Q.cs Q.chi) :=
    F56.Base.act_mem_verts Q _ hv
  have key := F56.Conj.conj_TD Q F (longest Q.cs Set.univ * w) (F56.Base.isColDiag_one Q) v hv
  have hT : TD Q F (longest Q.cs Set.univ * w) 1 v = Tmap Q.chi F w v := by
    show Fx Q.chi F (Dx Q (act Q.cs (longest Q.cs Set.univ * w) (dact 1 v))) = Fx Q.chi F (act Q.cs w v)
    rw [F56.Base.dact_one, hhalf _ hu, F56.Base.dact_one, ← F56.Base.act_mul, ← mul_assoc,
      F56.Base.w0_mul_self, one_mul]
  rw [← hT, key, F56.Base.pieceT_one]

theorem tradearrow_factor (Q : CoxFactor) (hneg : NegOneIn Q) (F : Refl) (w : Q.G) :
    SimpIso (Kfw Q.cs Q.chi F w) (Kfw Q.cs Q.chi (UCore.tradeRefl Q.chi F) (longest Q.cs Set.univ * w)) := by
  have heven := order_even Q hneg
  rw [tradeRefl_eq_Fpp Q heven F]
  exact (F56.orbit_conj (cpf Q.cs Q.chi) (F56.Base.cpf_isComplex' Q) ((Rx Q.chi)^[mIdx Q F])
    (Tmap Q.chi F w) (Tmap Q.chi (Fpp Q F) (longest Q.cs Set.univ * w)) (F56.mirror_conj Q heven F).2.1
    (fun v hv => F56.Base.fx_mem_verts Q F (F56.Base.act_mem_verts Q w hv))
    (conj_tmap Q heven hneg F w)).2

end TRADEARROWAux

theorem unitProof_TRADEARROW : UCore.TRADEARROW := by
  intro B W _ _ M _ _ cs hirr hneg χ F w
  exact TRADEARROWAux.tradearrow_factor ⟨B, M, W, cs, χ, hirr⟩ ⟨F16.longest cs Set.univ, hneg⟩ F w
