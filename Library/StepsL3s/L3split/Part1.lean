/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Tools486.Main
public import Library.Base040.Main
public import Library.Base044.MainOpt
public import Library.Base049.MainOpt
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.Base002.Main
public import Library.Base005.Main
public import Library.Base006.Main
public import Library.Base058.MainOpt
public import Library.Base025.Dom
public import Library.Base025.PFD
public import Library.Base047.MainOpt
public import Library.Base008.Main
public import Library.Base049.Main
public import Library.Base065.Main
public import Library.Base060.Main
public import Library.Base032.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.Base044.Main
public import Library.Base060.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.Base011.Main
public import Library.Base001.Main
public import Library.Base016.MainOpt
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.Base009.Main
public import Library.Base020.Main
public import Library.Base026.Main
public import Library.Base016.Basic
public import Library.Base018.Basic
public import Library.Base010.Glueing
public import Library.Base011.Iso
public import Library.Base015.Cite
public import Library.Base016.CpfApi
public import Library.Base016.OrbitApi
public import Library.Base039.Disj
public import Library.Base039.SxSign
public import Library.Base024.Glue
public import Library.Base017.Glue
public import Library.Base072.Main
public import Library.Base073.Main
public import Library.Base073.RootApi
public import Library.Base073.Bridge
public import Library.Base016.Glue
public import Library.Base008.PD

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Rel

variable {V : Type*} [LinearOrder V]

/-- integer coefficients on the `n`-faces of `B`
not in `A`.  With `A` void this is the augmented chain group of `B`. -/
abbrev relChains (B A : Finset (Finset V)) (n : ℤ) : Type _ :=
  Chains (B \ A) n

def relBd (B A : Finset (Finset V)) (m n : ℤ) : relChains B A m →ₗ[ℤ] relChains B A n :=
  bd (B \ A) m n

/-- Relative homology `H_n(B, A; -/
abbrev relHomology (B A : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (relBd B A n (n - 1)) ⧸
    (LinearMap.range (relBd B A (n + 1) n)).comap (LinearMap.ker (relBd B A n (n - 1))).subtype

/-- `H_*(U, O; ℤ)` is free and zero outside degree `d`. -/
def StepGood (U O : Finset (Finset V)) (d : ℤ) : Prop :=
  (∀ n : ℤ, n ≠ d → Subsingleton (relHomology U O n)) ∧ Module.Free ℤ (relHomology U O d)

/-- **(G)**: `H~_i(X; ℤ) = 0` for `i < dim X` and `H~_(dim X)` free. -/
def GoodG (X : Finset (Finset V)) : Prop :=
  LowerVanishing X ∧ Module.Free ℤ (homology X (dim X))

def PF {W : Type*} (X : Finset (Finset (AtomOf W))) : Prop :=
  ∀ σ ∈ facets X, (∀ A ∈ σ, A.val.card = 2) → (σ.card : ℤ) = dim X + 1

/-- **K connected**: the graph on the vertices of `X` with an edge for every 2-element face is connected. -/
def KConn (X : Finset (Finset V)) : Prop :=
  (SimpleGraph.fromRel fun (x y : verts X) => ({x.1, y.1} : Finset V) ∈ X).Connected

end Rel

/-! ## 1. Linear data of a member -/

section Lin

variable (Q : CoxFactor)

/-- The geometric representation of `u ∈ Q`. -/
noncomputable def grp (u : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation Q.cs u

/-- The diagram action of `δ` on `V` (`α_i ↦ α_{δ i}`). -/
noncomputable def dlin (δ : Equiv.Perm Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ δ

/-- `p = v D` acting on points (`pieceT` applies `δ` first, then `u`). -/
noncomputable def pLin (u : Q.G) (δ : Equiv.Perm Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (grp Q u).comp (dlin Q δ)

/-- `Fix(s p) = 0` (`s = 1`: `Fix(p) = 0`; `s = -1`: `Fix(-p) = 0`). -/
def FixTriv (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ) : Prop :=
  ∀ x, pLin Q u δ x = s • x → x = 0

/-- `Fix(p) ≠ 0` and `Fix(-p) ≠ 0`. -/
def Mixed (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  ¬ FixTriv Q u δ 1 ∧ ¬ FixTriv Q u δ (-1)

def HasMinusOne : Prop :=
  ∃ w : Q.G, ∀ x, grp Q w x = -x

/-- `δ ≠ 1` is the graph automorphism `-w_0` (`w_0 s_i w_0 = s_{δ i}`). -/
def IsHalfRot (δ : Equiv.Perm Q.B) : Prop :=
  δ ≠ 1 ∧ ∀ i, δ i = F16.opp Q.cs Set.univ i

/-- `δ ≠ 1` and not the half rotation (for a colour-keeping involution: the end swaps of
`D_(2l)`, block-layer sheet 1.2). -/
def IsEndSwap (δ : Equiv.Perm Q.B) : Prop :=
  δ ≠ 1 ∧ ¬ ∀ i, δ i = F16.opp Q.cs Set.univ i

/-- `δ(L) = L`, `u ∈ Q_L`, `Fix(p) = Fix(Q_L) ∩ Fix(δ)`. -/
def IsNF (L : Finset Q.B) (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i, i ∈ L ↔ δ i ∈ L) ∧ u ∈ F16.parabolic Q.cs ↑L ∧
    ∀ x, pLin Q u δ x = x ↔ ((∀ i ∈ L, grp Q (Q.cs.simple i) x = x) ∧ dlin Q δ x = x)

/-- `k ∈ J`: white for `F = S`, black for `F = SR` (`true` = black). -/
def InJ (F : F16.Refl) (k : Q.B) : Prop :=
  Q.chi.colour k = (match F with | F16.Refl.S => false | F16.Refl.SR => true)

/-- `c_w`, the product of the white simple reflections. -/
noncomputable def cw : Q.G := Q.chi.prod false

/-- Right descent: `l(z s_k) < l(z)`. -/
def DR (z : Q.G) (k : Q.B) : Prop :=
  Q.cs.length (z * Q.cs.simple k) < Q.cs.length z

/-- The roots `Φ_L` of `Q_L`. -/
def PhiL (L : Finset Q.B) : Set (Q.B →₀ ℝ) :=
  {β | ∃ w ∈ F16.parabolic Q.cs ↑L, ∃ i ∈ L, grp Q w (simpleRoot i) = β}

end Lin

/-! ## 2. Blocks, filtration, steps -/

section Blocks

variable (Q : CoxFactor)

/-- The face `σ` (a set of atoms) lies in the sheet `S_u`: every vertex is `(a, u x_a)`. -/
def InSheet (u : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ A ∈ σ, ∀ x ∈ A.val, x.pt = grp Q u (xv Q.chi x.root)

/-- `σ` lies in a sheet over the block `Q_L b`. -/
def InBlock (L : Finset Q.B) (b : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∃ g ∈ F16.parabolic Q.cs ↑L, InSheet Q (g * b) σ

/-- `κ(Q_L b) = min { l(g b c_w) : g ∈ Q_L }`. -/
noncomputable def kap (L : Finset Q.B) (b : Q.G) : ℕ :=
  sInf {n | ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * b * cw Q) = n}

/-- `z` is a minimum of the frame coset `Q_L b c_w` (the block minimum `z_0`). -/
def IsBlockMin (L : Finset Q.B) (b z : Q.G) : Prop :=
  (∃ g ∈ F16.parabolic Q.cs ↑L, z = g * b * cw Q) ∧ Q.cs.length z = kap Q L b

/-- A linear extension of `κ` on the blocks, ties in any order: `tb` is constant exactly on the right cosets
`Q_L b` and strictly increasing in `κ`. -/
def IsBlockOrder (L : Finset Q.B) (tb : Q.G → ℕ) : Prop :=
  (∀ b b', tb b = tb b' ↔ b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L) ∧ ∀ b b', kap Q L b < kap Q L b' → tb b < tb b'

variable (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)

open Classical in
/-- `U_β`, `β = Q_L b`, in the member `K = piece Q (some F) u δ`. -/
noncomputable def Ublk (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u δ).filter (InBlock Q L b)

open Classical in

noncomputable def Kbefore (tb : Q.G → ℕ) (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u δ).filter (fun σ => ∃ b', tb b' < tb b ∧ InBlock Q L b' σ)

open Classical in
/-- `O_β = U_β ∩ K_<β`. -/
noncomputable def Oblk (tb : Q.G → ℕ) (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (Ublk Q F u δ L b).filter (fun σ => σ ∈ Kbefore Q F u δ L tb b)

/-- a nonempty atom all of whose vertices carry an N-label `-α_k`, `k ∈ J`. -/
def IsNAtom (A : AtomOf (CPFVtx Q.B)) : Prop :=
  A.val.Nonempty ∧ ∀ x ∈ A.val, ∃ k, InJ Q F k ∧ x.root = -simpleRoot k

/-- `k` is a type of the atom `A`. -/
def HasType (A : AtomOf (CPFVtx Q.B)) (k : Q.B) : Prop :=
  ∃ x ∈ A.val, x.root = -simpleRoot k

open Classical in
/-- `A_β`: the N-atoms of the faces of `U_β`. -/
noncomputable def Ablk (b : Q.G) : Finset (AtomOf (CPFVtx Q.B)) :=
  ((Ublk Q F u δ L b).biUnion id).filter (IsNAtom Q F)

open Classical in
/-- `M_β`: the faces of `U_β` with no N-atom. -/
noncomputable def Mblk (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (Ublk Q F u δ L b).filter (fun σ => ∀ A ∈ σ, ¬ IsNAtom Q F A)

open Classical in
/-- `M'_β = {τ ∈ M_β : A_β ∪ τ is old}`. -/
noncomputable def Mpblk (tb : Q.G → ℕ) (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (Mblk Q F u δ L b).filter (fun τ => Ablk Q F u δ L b ∪ τ ∈ Kbefore Q F u δ L tb b)

open Classical in
/-- `R`: the atoms of `A_β` with a type in `D_R(z_0)`. -/
noncomputable def Rblk (b z : Q.G) : Finset (AtomOf (CPFVtx Q.B)) :=
  (Ablk Q F u δ L b).filter (fun A => ∃ k, HasType Q A k ∧ DR Q z k)

/-- a whole `δ`-orbit `{k, δ k}` of `J` inside `D_R(z_0)` (untwisted: one `k ∈ J`). -/
def JDescent (z : Q.G) : Prop :=
  ∃ k, InJ Q F k ∧ DR Q z k ∧ DR Q z (δ k)

/-- N-free and no J-descent. -/
def IsCoreBlock (b z : Q.G) : Prop :=
  Ablk Q F u δ L b = ∅ ∧ ¬ JDescent Q F δ z

open Classical in
/-- `J_out = ∅` (`z_0 α_j ∈ Φ_L` for all `j ∈ J`) and `|L| = |J|`. -/
def IsOrth (z : Q.G) : Prop :=
  (∀ j, InJ Q F j → grp Q z (simpleRoot j) ∈ PhiL Q L) ∧
    L.card = (Finset.univ.filter (fun j => InJ Q F j)).card

/-- `H_*(U_β, O_β; ℤ)` free and zero outside degree `d = dim K`. -/
def CoreAt (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  StepGood (Ublk Q F u δ L b) (Oblk Q F u δ L tb b) (dim (piece Q (some F) u δ))

/-- β has a new face. -/
def NewFace (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∃ σ ∈ Ublk Q F u δ L b, σ ∉ Oblk Q F u δ L tb b

/-- `O_β` has a vertex. -/
def ObVtx (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∃ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u δ L tb b

/-- `(V*)` AT β: every vertex of `U_β` is joined by a path of edges of `U_β` to a vertex of `O_β` (every component
of `|U_β|` has an old vertex). -/
def VStarAt (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∀ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b →
    ∃ A', ({A'} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u δ L tb b ∧
      Relation.ReflTransGen (fun x y => ({x, y} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b) A A'

def CoreSel (sel : Q.G → Q.G → Prop) : Prop :=
  ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u δ L b z → sel b z →
    CoreAt Q F u δ L tb b

/-- at every block with `R = A_β`, `H_*(M_β, M'_β; ℤ)` is free and zero outside degree `d - |A_β|`,
in every linear extension of `κ`. -/
def P2star : Prop :=
  ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → Rblk Q F u δ L b z = Ablk Q F u δ L b →
    StepGood (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b)
      (dim (piece Q (some F) u δ) - (Ablk Q F u δ L b).card)

/-- a nonempty face all of whose atoms are N-atoms (the N-simplex `A_β` of a block is one). -/
def IsNFace (A : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, IsNAtom Q F a

/-- purity Theorem 5(a), the form the split link reduction uses):
`dim lk_X(A) = dim X - |A|` for every N-face `A` of `X`, i.e. every N-face lies in a face of dimension `dim X`. -/
def NFacePure (X : Finset (Finset (AtomOf (CPFVtx Q.B)))) : Prop :=
  ∀ A ∈ X, IsNFace Q F A → dim (link X A) = dim X - (A.card : ℤ)

end Blocks

section Conv

variable (Q : CoxFactor)

/-- a maximal face of the cluster complex `Γ = gammaC`. -/
def IsCluster (C : Finset (Q.B →₀ ℝ)) : Prop :=
  C ∈ gammaC Q.chi ∧ ∀ C' ∈ gammaC Q.chi, C ⊆ C' → C = C'

/-- `λ_a = c_w x_a`. -/
noncomputable def lam (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (cw Q) (xv Q.chi a)

/-- for every root `r` and adjacent clusters `W ∪ {a}`, `W ∪ {b}` with
`t_a λ_a + t_b λ_b = Σ_w c_w λ_w`, `t_a, t_b > 0`: `t_a |(λ_a, r)| + t_b |(λ_b, r)| ≥ Σ_w c_w |(λ_w, r)|`. -/
def CONV : Prop :=
  ∀ r ∈ roots Q.cs, ∀ (Wf : Finset (Q.B →₀ ℝ)) (a b : Q.B →₀ ℝ), a ∉ Wf → b ∉ Wf → a ≠ b →
    IsCluster Q (insert a Wf) → IsCluster Q (insert b Wf) →
      ∀ (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ), 0 < ta → 0 < tb →
        ta • lam Q a + tb • lam Q b = ∑ w ∈ Wf, c w • lam Q w →
          ∑ w ∈ Wf, c w * |F16.CoxeterMatrix.geometricForm Q.M (lam Q w) r| ≤
            ta * |F16.CoxeterMatrix.geometricForm Q.M (lam Q a) r| +
              tb * |F16.CoxeterMatrix.geometricForm Q.M (lam Q b) r|

end Conv

/-! ## 4. The named Props (the hand route of `PieceLV_refl`) -/

/-- **R-EXT** [hand: leaf map v42 "untwisted with Fix(v) = 0 or Fix(-v) = 0"]: an untwisted
reflection member with `Fix(v) = 0` or `Fix(-v) = 0` has (G). -/
def R_Ext : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G), (FixTriv Q u 1 1 ∨ FixTriv Q u 1 (-1)) →
    GoodG (piece Q (some F) u 1)

/-- **NF-U** [hand: existence of a normal form: sheet 1.5 (Steinberg), not separately checked]: every mixed untwisted member is
isomorphic to a mixed member in normal form. -/
def NF_Untw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G), Mixed Q u 1 →
    ∃ (u' : Q.G) (L : Finset Q.B), IsNF Q L u' 1 ∧ Mixed Q u' 1 ∧
      SimpIso (piece Q (some F) u' 1) (piece Q (some F) u 1)

def ThmC_Untw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    P2star Q F u 1 L → GoodG (piece Q (some F) u 1)

def CoreUntwUpTo (n : ℕ) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), Fintype.card Q.B ≤ n → IsNF Q L u 1 →
    Mixed Q u 1 → CoreSel Q F u 1 L (fun _ _ => True)

/-- the purity hypothesis is (P_N), the only form the reduction uses, at the
N-simplex `A_β` of the blocks with `R = A_β ≠ ∅`; version 3 asked for full `IsPure`. -/
def Thm6_Untw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    CoreUntwUpTo (Fintype.card Q.B) → NFacePure Q F (piece Q (some F) u 1) → P2star Q F u 1 L

/--
checked by families, grade 2)]: -/
def CoreFirst : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    CoreSel Q F u 1 L (fun _ z => z = 1)

def CoreOrth : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    CoreSel Q F u 1 L (fun _ z => z ≠ 1 ∧ IsOrth Q F L z)

/-- proved given TC in high classical ranks, outright elsewhere; check queued]: -/
def ConvAll : Prop :=
  ∀ Q : CoxFactor, CONV Q

def CoreNonOrthD1 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    dim (piece Q (some F) u 1) = 1 →
      ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 →
        ¬ IsOrth Q F L z → NewFace Q F u 1 L tb b → VStarAt Q F u 1 L tb b → CoreAt Q F u 1 L tb b

/-- **(V*) AT d = 1** (name kept: `ObetaVertex`) [hand: DOM exact 402/402; -/
def ObetaVertex : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    dim (piece Q (some F) u 1) = 1 →
      ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 →
        ¬ IsOrth Q F L z → NewFace Q F u 1 L tb b → VStarAt Q F u 1 L tb b

/-- Theorem D + CP(T) at d ≥ 2; d ≤ 0 not separately in the
record]: -/
def CoreNonOrthOther : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    dim (piece Q (some F) u 1) ≠ 1 → CoreSel Q F u 1 L (fun _ z => z ≠ 1 ∧ ¬ IsOrth Q F L z)

/-- checked by families, grade 2; the untwisted
mixed members in normal form with `-1 ∈ W` are N-face pure. -/
def Pure_MinusOne : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    HasMinusOne Q → NFacePure Q F (piece Q (some F) u 1)

/-- N-face purity of the mixed members in normal form when `-1 ∉ W`.
(P_N) replaces version 3's full `IsPure`, which rested on a type split. -/
def Pure_NoMinusOne : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ¬ HasMinusOne Q → NFacePure Q F (piece Q (some F) u 1)

/-- a member twisted by `-w_0`
is isomorphic to an untwisted reflection member. -/
def HalfRot_Iso : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 →
    IsHalfRot Q δ → ∃ (F' : F16.Refl) (u' : Q.G), SimpIso (piece Q (some F') u' 1) (piece Q (some F) u δ)

/-- (G) for end-swap members with
`Fix(p) = 0` or `Fix(-p) = 0`. -/
def EndSwap_Ext : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 →
    IsEndSwap Q δ → ¬ Mixed Q u δ → GoodG (piece Q (some F) u δ)

/-- **NF-TW** [hand: existence of a twisted normal form: sheet 1.5, not separately checked]:
every mixed end-swap member is isomorphic to a mixed member in twisted normal form. -/
def NF_Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 →
    IsEndSwap Q δ → Mixed Q u δ →
      ∃ (u' : Q.G) (L : Finset Q.B), IsNF Q L u' δ ∧ Mixed Q u' δ ∧
        SimpIso (piece Q (some F) u' δ) (piece Q (some F) u δ)

def ThmC_Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsColDiag Q δ →
    δ * δ = 1 → IsEndSwap Q δ → IsNF Q L u δ → Mixed Q u δ → P2star Q F u δ L → GoodG (piece Q (some F) u δ)

def CoreAllUpTo (n : ℕ) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), Fintype.card Q.B ≤ n →
    IsColDiag Q δ → δ * δ = 1 → IsNF Q L u δ → Mixed Q u δ → CoreSel Q F u δ L (fun _ _ => True)

/-- swapped pairs are reducible, outside `CoxFactor`]. -/
def Thm6_Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsColDiag Q δ →
    δ * δ = 1 → IsEndSwap Q δ → IsNF Q L u δ → Mixed Q u δ → CoreAllUpTo (Fintype.card Q.B) →
      IsPure (piece Q (some F) u δ) → P2star Q F u δ L

def Core_Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsColDiag Q δ →
    δ * δ = 1 → δ ≠ 1 → IsNF Q L u δ → Mixed Q u δ → CoreSel Q F u δ L (fun _ _ => True)

/-- purity^tw <= connectivity + atom-link purity; open)]. -/
def Pure_Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsColDiag Q δ →
    δ * δ = 1 → IsEndSwap Q δ → IsNF Q L u δ → Mixed Q u δ → IsPure (piece Q (some F) u δ)

def FirstGood : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ∀ b, IsBlockMin Q L b 1 → IsCoreBlock Q F u 1 L b 1 → GoodG (Ublk Q F u 1 L b)

def FirstDim : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ∀ b, IsBlockMin Q L b 1 → IsCoreBlock Q F u 1 L b 1 →
      dim (Ublk Q F u 1 L b) = dim (piece Q (some F) u 1)

/-- `O_β` is void at the first block]. -/
def CoreFirst_rel : Prop :=
  FirstGood → FirstDim → CoreFirst

def CoreNonOrthGe2 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    2 ≤ dim (piece Q (some F) u 1) → CoreSel Q F u 1 L (fun _ z => z ≠ 1 ∧ ¬ IsOrth Q F L z)

/-- elementary]. -/
def CoreNonOrthOther_rel : Prop :=
  CoreNonOrthGe2 → CoreNonOrthOther

open Classical in
/-- `a_J`: the `J`-part of `a` (its coefficients on the `α_j`, `j ∈ J`; `J` white for `F = S`, black for `F = SR`). -/
noncomputable def partJ (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  a.filter (InJ Q F)

/-- `Φ^(K+)(Q_L)`: the positive roots of `Q` supported on `L` (the positive roots of `Q_L`) orthogonal to `α_k` for every
`k ∈ L \ J`. -/
def PhiKL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) : Set (Q.B →₀ ℝ) :=
  {a | a ∈ F16.positiveRoots Q.cs ∧ (∀ i, i ∉ L → a i = 0) ∧
    ∀ k ∈ L, ¬ InJ Q F k → F16.CoxeterMatrix.geometricForm Q.M a (simpleRoot k) = 0}

/-- `N_(Q_L)(y) = #{a ∈ Φ^(K+)(Q_L) : y a_J = -a_J}`. -/
noncomputable def NL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (y : Q.G) : ℕ :=
  {a | a ∈ PhiKL Q F L ∧ grp Q y (partJ Q F a) = -partJ Q F a}.ncard

/-- `N*_(Q_L)(v)`: the maximum of `N_(Q_L)` over the `Q_L`-class of `v`. -/
noncomputable def NstarL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (v : Q.G) : ℕ :=
  sSup {n | ∃ g ∈ F16.parabolic Q.cs ↑L, NL Q F L (g * v * g⁻¹) = n}

open Classical in
/-- `ρ(v, L) = #(J \ L) + N*_(Q_L)(v)` (mixdim section 0; the same value at every normal form of the class, mixdim
Theorem 6). -/
noncomputable def rhoL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (v : Q.G) : ℕ :=
  (Finset.univ.filter (fun j => InJ Q F j ∧ j ∉ L)).card + NstarL Q F L v

/-- checked by families, grade 2; in
every untwisted member in normal form, every face lying in no sheet that carries an N-vertex of the member has at most
`ρ(v, L)` atoms. -/
def UB0 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ φ ∈ piece Q (some F) u 1,
      (∀ z : Q.G, InSheet Q z φ → ∀ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ piece Q (some F) u 1 →
        InSheet Q z {A} → ¬ IsNAtom Q F A) →
      φ.card ≤ rhoL Q F L u

def Pure_MinusOne_rel : Prop :=
  UB0 → Pure_MinusOne

/-- the same Theorem 8 (P); it has no -1 hypothesis]. -/
def Pure_NoMinusOne_rel : Prop :=
  UB0 → Pure_NoMinusOne

/-- **DIM' below rank `n`**: `dim K + 1 = ρ(v, L)` for every untwisted member `K = K_Q(F, v)` of rank `< n` at every normal
form `(L, v)` (mixdim Theorem 8 (DIM'); every kind of `v`). -/
def DimRhoBelow (n : ℕ) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), Fintype.card Q.B < n → IsNF Q L u 1 →
    dim (piece Q (some F) u 1) + 1 = (rhoL Q F L u : ℤ)

/-- `dim lk_K(A) + |A| + 1 = ρ(v, L)` for every N-face `A` of every untwisted
member of rank `< n` in normal form `(L, v)`. -/
def NFaceDimBelow (n : ℕ) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), Fintype.card Q.B < n → IsNF Q L u 1 →
    ∀ A ∈ piece Q (some F) u 1, IsNFace Q F A →
      dim (link (piece Q (some F) u 1) A) + (A.card : ℤ) + 1 = (rhoL Q F L u : ℤ)

/-- `ρ(v, L)` is the same at every normal form of a conjugacy class. -/
def RhoInv : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L L' : Finset Q.B) (u g : Q.G), IsNF Q L u 1 → IsNF Q L' (g * u * g⁻¹) 1 →
    rhoL Q F L u = rhoL Q F L' (g * u * g⁻¹)

/-- `ρ_(P_j) = ρ_Q - 1`,
Theorem 3 (component sum), with INV]: DIM' below rank `n` gives the N-face link dimension up to rank `n`. -/
def NLinkStep : Prop :=
  RhoInv → ∀ n, DimRhoBelow n → NFaceDimBelow (n + 1)

/-- `ρ(v, L) ≤ d + 1` at every normal form with `J ⊆ L`. -/
def DimLowerJL : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → (∀ j, InJ Q F j → j ∈ L) →
    (rhoL Q F L u : ℤ) ≤ dim (piece Q (some F) u 1) + 1

/-- the N-vertex of type `k ∈ J \ L` at the normal-form frame; a face in a sheet with an N-vertex `A` joins `A`): -/
def DimStep : Prop :=
  UB0 → DimLowerJL → ∀ n, NFaceDimBelow n → DimRhoBelow n

def InScopeV (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) : Prop :=
  IsNF Q L u 1 ∧ Mixed Q u 1 ∧ dim (piece Q (some F) u 1) = 1 ∧ IsBlockOrder Q L tb ∧ IsBlockMin Q L b z ∧
    IsCoreBlock Q F u 1 L b z ∧ z ≠ 1 ∧ ¬ IsOrth Q F L z ∧ NewFace Q F u 1 L tb b

open Classical in
/-- `F c = c`, `P_c = 0`, `λ_c = M_c`: all its vertices carry one and the same root. -/
def IsFFixed (Q : CoxFactor) (A : AtomOf (CPFVtx Q.B)) : Prop :=
  (A.val.image CPFVtx.root).card = 1

/-- every sheet `g * b` (`g ∈ Q_L`) carrying an edge of `U_β` carries an
old vertex. -/
def LineOldAt (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∀ g ∈ F16.parabolic Q.cs ↑L, ∀ A B : AtomOf (CPFVtx Q.B), A ≠ B →
    ({A, B} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {A, B} →
      ∃ C, ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b ∧ InSheet Q (g * b) {C}

/-- exact 402/402]: two vertices of `U_β` on one sheet are joined by a path of edges of `U_β`. -/
def SheetPath : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → ∀ g ∈ F16.parabolic Q.cs ↑L, ∀ A A' : AtomOf (CPFVtx Q.B),
      ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {A} →
      ({A'} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {A'} →
        Relation.ReflTransGen (fun x y => ({x, y} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b) A A'

/-- exact 0 isolated vertices on 684 blocks]: every isolated vertex of
`U_β` is old. -/
def IsoOld : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → ∀ A : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b →
      (∀ B : AtomOf (CPFVtx Q.B), ({A, B} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → B = A) →
        ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b

/-- exact 662/662 blocks,
LCL 718/718 lines]. -/
def LineOldGe2 : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 ≠ Fintype.card Q.B → LineOldAt Q F u L tb b

/-- vstarc Corollary 6.1. -/
def LineOldD1 : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B → LineOldAt Q F u L tb b

/-- the `P_c` of the moved atoms of a face are
independent and lie in `E'`; at `dim E' = 1` every edge of
`U_β` has an F-fixed end. -/
def FixedEnd : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B →
      ∀ A B : AtomOf (CPFVtx Q.B), A ≠ B → ({A, B} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b →
        IsFFixed Q A ∨ IsFFixed Q B

/-- at `dim E' = 1` at most one F-fixed atom of `U_β` is new at `q`; with Lemma 1(a) and
"an F-fixed atom on a sheet is fixed by its root" this is the sheet form]: two distinct F-fixed vertices of `U_β` on one
sheet are not both new. -/
def New1U : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B → ∀ g ∈ F16.parabolic Q.cs ↑L,
      ∀ f C : AtomOf (CPFVtx Q.B), f ≠ C → IsFFixed Q f → IsFFixed Q C →
        ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {f} →
        ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {C} →
          ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b ∨
            ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b

/-- exact: every dim-1 line has an F-fixed atom, 0 failures on 208 blocks]: at
`dim E' = 1`, on a sheet carrying an edge of `U_β` with a new F-fixed end `f`, `U_β` has a second F-fixed vertex. -/
def Line1ii : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B → ∀ g ∈ F16.parabolic Q.cs ↑L,
      ∀ A B : AtomOf (CPFVtx Q.B), A ≠ B → ({A, B} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b →
        InSheet Q (g * b) {A, B} → ∀ f ∈ ({A, B} : Finset (AtomOf (CPFVtx Q.B))), IsFFixed Q f →
          ({f} : Finset (AtomOf (CPFVtx Q.B))) ∉ Oblk Q F u 1 L tb b →
            ∃ C : AtomOf (CPFVtx Q.B), C ≠ f ∧ IsFFixed Q C ∧
              ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {C}

/-- A twisted (`δ ≠ 1`) mixed member in normal form (the hypotheses of `Core_Tw`). -/
def TwCtx (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B) : Prop :=
  IsColDiag Q δ ∧ δ * δ = 1 ∧ δ ≠ 1 ∧ IsNF Q L u δ ∧ Mixed Q u δ

def CoreTwLe0 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) ≤ 0 → CoreSel Q F u δ L (fun _ _ => True)

def CoreTwD1 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 1 → CoreSel Q F u δ L (fun _ _ => True)

def CoreTwGe2 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    2 ≤ dim (piece Q (some F) u δ) → CoreSel Q F u δ L (fun _ _ => True)

/-- a twisted N-free first block has a vertex when `d ≥ 0`]: -/
def F0Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 0 → ∀ b, IsBlockMin Q L b 1 → IsCoreBlock Q F u δ L b 1 →
      ∃ A : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b

/-- the twisted (V*); -/
def D1cTw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z →
      IsCoreBlock Q F u δ L b z → z ≠ 1 → VStarAt Q F u δ L tb b

/-- `P` connected with a vertex on every wall `P_s`; -/
def F1Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 1 → ∀ b, IsBlockMin Q L b 1 → IsCoreBlock Q F u δ L b 1 →
      (∃ A : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b) ∧
        ∀ A A' : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b →
          ({A'} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b →
            Relation.ReflTransGen (fun x y => ({x, y} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b) A A'

/-- elementary: first block, `O_β` void, `H~(U_β)` is `ℤ` in degree `-1` iff `U_β = {∅}`, else free in degree 0]. -/
def CoreTwLe0_rel : Prop :=
  F0Tw → CoreTwLe0

/-- the homology of a graph pair: `H_1` is a subgroup of a free group, `H_0(U, O)` is free on the components
with no vertex of `O`, `H_(-1)` vanishes once `O` (non-first) or `U` (first) has the empty face and a vertex]. -/
def CoreTwD1_rel : Prop :=
  D1cTw → F1Tw → CoreTwD1

/-- every Coxeter matrix entry lies in `{1, 2, 3, 4, 6}` (for a finite irreducible factor). -/
def IsCryst (Q : CoxFactor) : Prop :=
  ∀ i j : Q.B, Q.M i j = 1 ∨ Q.M i j = 2 ∨ Q.M i j = 3 ∨ Q.M i j = 4 ∨ Q.M i j = 6

/-- `c_K`: the product of the simple reflections of the class `K` that `F` moves (black for `S`, white for `SR`). -/
noncomputable def cK (Q : CoxFactor) (F : F16.Refl) : Q.G :=
  Q.chi.prod (match F with | F16.Refl.S => true | F16.Refl.SR => false)

/-- `F b = c_K b` on vectors. -/
noncomputable def cKb (Q : CoxFactor) (F : F16.Refl) (v : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (cK Q F) v

/-- The kit form `( , )`. -/
noncomputable def bf (Q : CoxFactor) (x y : Q.B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm Q.M x y

open Classical in
/-- `y_K`: the part of `y` on the simple roots of `K`. -/
noncomputable def partK (Q : CoxFactor) (F : F16.Refl) (y : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  y.filter (fun k => ¬ InJ Q F k)

/-- A positive root of the library. -/
def IsPosRoot (Q : CoxFactor) (v : Q.B →₀ ℝ) : Prop :=
  v ∈ roots Q.cs ∧ ∀ i, 0 ≤ v i

/-- `a ∈ A = Φ⁺ ∩ α_K^⊥`. -/
def InA (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q a ∧ ∀ k, ¬ InJ Q F k → bf Q a (simpleRoot k) = 0

open Classical in
/-- `supp b = {k ∈ K : (b, α_k) ≠ 0}` (`= {k ∈ K : ⟨b, α_k^∨⟩ ≠ 0}`). -/
noncomputable def suppK (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Finset Q.B :=
  Finset.univ.filter (fun k => ¬ InJ Q F k ∧ bf Q b (simpleRoot k) ≠ 0)

/-- The atom `A` carries the root `a` (some vertex of `A` has root `a`). -/
def HasRoot (Q : CoxFactor) (A : AtomOf (CPFVtx Q.B)) (a : Q.B →₀ ℝ) : Prop :=
  ∃ x ∈ A.val, x.root = a

/-- POS is its "used freely" fact; -/
def TripleConcl (Q : CoxFactor) (F : F16.Refl) (a b : Q.B →₀ ℝ) : Prop :=
  (IsPosRoot Q b ∧ IsPosRoot Q (cKb Q F b)) ∧
  ((suppK Q F b).card = 1 ∨ (suppK Q F b).card = 2) ∧
  (∀ k, suppK Q F b = {k} → ∃ ρ, (ρ = b ∨ ρ = cKb Q F b) ∧ IsPosRoot Q ρ ∧ ρ k ≠ 0 ∧ bf Q ρ (partJ Q F a) = 0) ∧
  (bf Q b (partJ Q F a) = 0 ∨ bf Q (cKb Q F b) (partJ Q F a) = 0) ∧
  ((suppK Q F b).card = 2 → 0 < bf Q b (partK Q F b) ∧ 0 < bf Q (cKb Q F b) (partK Q F (cKb Q F b))) ∧
  ((suppK Q F b).card = 2 → (bf Q b (partJ Q F a) = 0 ↔ bf Q (cKb Q F b) (partJ Q F a) ≠ 0) →
    ∃ a2, InA Q F a2 ∧ a2 ≠ a ∧ ∃ s t : ℝ, partJ Q F a2 = s • partJ Q F a + t • partJ Q F b)

open Classical in
/-- Gabriel, Dlab-Ringel; NOT covered: for every `a ∈ A` and every `b` with
`c_K b ≠ b` and `{a, b, c_K b}` a face of the cluster complex, the five clauses hold. -/
def TripleCr : Prop :=
  ∀ (Q : CoxFactor), IsCryst Q → ∀ (F : F16.Refl) (a b : Q.B →₀ ℝ), InA Q F a → cKb Q F b ≠ b →
    ({a, b, cKb Q F b} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi → TripleConcl Q F a b

open Classical in
/-- face model (block-layer pack 1.1, 1.14; isoline section 0), new1 Lemma R (the
F-fixed atoms of an N-free block are the `{a}`, `a ∈ A`; a moved atom is `{b, F b}`, `F b = c_K b`) and the face rule of
CPF (a face's label set is a face of the cluster complex)]: at `dim E' = 1`, an edge of `U_β` joining an F-fixed vertex
with root `a` to a moved vertex gives `a ∈ A` and a triple `(a, r, c_K r)` with `r`, `c_K r` the roots of the moved atom. -/
def EdgeFace : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B →
      ∀ f c : AtomOf (CPFVtx Q.B), f ≠ c → ({f, c} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b →
        IsFFixed Q f → ¬ IsFFixed Q c → ∀ a, HasRoot Q f a →
          InA Q F a ∧ ∃ r, HasRoot Q c r ∧ HasRoot Q c (cKb Q F r) ∧ cKb Q F r ≠ r ∧
            ({a, r, cKb Q F r} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi

/-- some positive root orthogonal to every `λ` of the atom has `(ρ, q) < 0`; for `{a}`, `λ_a = ±a_J / 2`);
lineold Lemma 1 (q-form: `(b, q) = σ (b, b_K)`, `(F b, q) = -σ (F b, (F b)_K)`, `σ ≠ 0`; `supp b = {k}` gives `N(z_0) = {γ > 0 : γ_k > 0}`; at `dim E' = 1` one vector `q`
serves all three. -/
def QFrame : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B → ∃ q : Q.B →₀ ℝ,
      (∀ f : AtomOf (CPFVtx Q.B), ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → IsFFixed Q f →
        ∀ a, HasRoot Q f a → (∃ ρ, IsPosRoot Q ρ ∧ bf Q ρ (partJ Q F a) = 0 ∧ bf Q ρ q < 0) →
          ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b) ∧
      (∀ c : AtomOf (CPFVtx Q.B), ({c} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → ¬ IsFFixed Q c →
        ∀ r, HasRoot Q c r → HasRoot Q c (cKb Q F r) → cKb Q F r ≠ r →
          (∃ σ : ℝ, σ ≠ 0 ∧ bf Q r q = σ * bf Q r (partK Q F r) ∧
            bf Q (cKb Q F r) q = -σ * bf Q (cKb Q F r) (partK Q F (cKb Q F r))) ∧
          ∀ k, suppK Q F r = {k} → ∀ γ, IsPosRoot Q γ → (bf Q γ q < 0 ↔ 0 < γ k))

/-- if an F-fixed vertex with root `a` and a moved
vertex with root `r` lie on one sheet, every `a2 ∈ A` with `a2_J ∈ span(a_J, r_J)` is the root of an F-fixed vertex of
`U_β` on that sheet. -/
def SpanVertex : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B → ∀ g ∈ F16.parabolic Q.cs ↑L,
      ∀ f c : AtomOf (CPFVtx Q.B), ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {f} →
        IsFFixed Q f → ({c} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → InSheet Q (g * b) {c} →
          ¬ IsFFixed Q c → ∀ a r a2, HasRoot Q f a → HasRoot Q c r → InA Q F a2 →
            (∃ s t : ℝ, partJ Q F a2 = s • partJ Q F a + t • partJ Q F r) →
              ∃ C : AtomOf (CPFVtx Q.B), IsFFixed Q C ∧ HasRoot Q C a2 ∧
                ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {C}

/-- `Line1ii` at one factor `Q` (the body of `Line1ii`, verbatim). -/
def Line1iiAt (Q : CoxFactor) : Prop :=
  CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B → ∀ g ∈ F16.parabolic Q.cs ↑L,
      ∀ A B : AtomOf (CPFVtx Q.B), A ≠ B → ({A, B} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b →
        InSheet Q (g * b) {A, B} → ∀ f ∈ ({A, B} : Finset (AtomOf (CPFVtx Q.B))), IsFFixed Q f →
          ({f} : Finset (AtomOf (CPFVtx Q.B))) ∉ Oblk Q F u 1 L tb b →
            ∃ C : AtomOf (CPFVtx Q.B), C ≠ f ∧ IsFFixed Q C ∧
              ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {C}

/-- `Line1ii` on the crystallographic factors. -/
def Line1iiCr : Prop :=
  ∀ (Q : CoxFactor), IsCryst Q → Line1iiAt Q

def Line1iiNC : Prop :=
  ∀ (Q : CoxFactor), ¬ IsCryst Q → Line1iiAt Q

/-- case split: the other end F-fixed (done); `f` old, contradiction; a
second F-fixed vertex; one member has `(ρ, q) < 0`, newness: contradiction]. -/
def Line1ii_rel : Prop :=
  TripleCr → EdgeFace → QFrame → SpanVertex → Line1iiCr

/-- `ω_m` in kit normalisation: `(x, α_i) = δ_(i m)` for every simple root. -/
def IsOmega (Q : CoxFactor) (m : Q.B) (x : Q.B →₀ ℝ) : Prop :=
  ∀ i, bf Q x (simpleRoot i) = if i = m then 1 else 0

/-- The fundamental weight `ω_m` (kit normalisation), chosen by `Classical.epsilon`; -/
noncomputable def omegaV (Q : CoxFactor) (m : Q.B) : Q.B →₀ ℝ :=
  Classical.epsilon (IsOmega Q m)

open Classical in
/-- `e_L = Σ_{m ∉ L} ω_m` (dominant; stabiliser exactly `Q_L`, sheet 1.5). -/
noncomputable def eL (Q : CoxFactor) (L : Finset Q.B) : Q.B →₀ ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m => m ∉ L), omegaV Q m

/-- The frame vector `q = z_0⁻¹ e_L` (sheet 1.6). -/
noncomputable def qv (Q : CoxFactor) (L : Finset Q.B) (z : Q.G) : Q.B →₀ ℝ :=
  grp Q z⁻¹ (eL Q L)

/-- `E = Fix(Q_L)`: the vectors fixed by every `s_i`, `i ∈ L`. -/
noncomputable def EL (Q : CoxFactor) (L : Finset Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  ⨅ i ∈ L, LinearMap.ker (grp Q (Q.cs.simple i) - LinearMap.id)

/-- `E' = z_0⁻¹ E = Fix(G)`, `G = z_0⁻¹ Q_L z_0` (sheet 1.6). -/
noncomputable def Eprime (Q : CoxFactor) (L : Finset Q.B) (z : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  (EL Q L).comap (grp Q z)

/-- `v' = z_0⁻¹ v z_0` (the member's `v` is the library's `u`). -/
def vpr (Q : CoxFactor) (u z : Q.G) : Q.G :=
  z⁻¹ * u * z

/-- `E'^- = Fix(-v')` (sheet 1.6). -/
noncomputable def EpMinus (Q : CoxFactor) (u z : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker (grp Q (vpr Q u z) + LinearMap.id)

/-- `P_b = (λ_b - λ_(F b)) / 2` for a B-label `b` (`F b = c_K b`; sheet 1.4). -/
noncomputable def Pv (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (1 / 2 : ℝ) • (lam Q b - lam Q (cKb Q F b))

/-- `M_b = (λ_b + λ_(F b)) / 2` for a B-label `b` (sheet 1.4). -/
noncomputable def Mv (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (1 / 2 : ℝ) • (lam Q b + lam Q (cKb Q F b))

/-- `ε_J`: `-1` for `S`, `+1` for `SR` (lineold section 0). -/
def epsJ (F : F16.Refl) : ℝ :=
  match F with | F16.Refl.S => -1 | F16.Refl.SR => 1

/-- The atom weight of an F-fixed label: `λ_a = (ε_J / 2) a_J` (new1 Lemma R). -/
noncomputable def lamFix (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (epsJ F / 2) • partJ Q F a

/-- for `a ∈ A`, `x_a = c_w λ` with
`λ = (ε_J / 2) a_J` solves `x - c x = a`, and `1 - c` is invertible]: the library's `lam` is `lamFix` on `A`. -/
def LamTie : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ), InA Q F a → lam Q a = lamFix Q F a

/-- A negative root of the library. -/
def IsNegRoot (Q : CoxFactor) (v : Q.B →₀ ℝ) : Prop :=
  v ∈ roots Q.cs ∧ ∀ i, v i ≤ 0

/-- `γ ∈ N(z_0) = {γ > 0 : z_0 γ < 0}` (the inversion set; sheet 1.6). -/
def InNinv (Q : CoxFactor) (z : Q.G) (γ : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q γ ∧ IsNegRoot Q (grp Q z γ)

/-- **N(z_0) in q-form (hand fact, not asserted)** [sheet 1.6: `N(z_0) = {γ > 0 : (γ, q) < 0}` at a block minimum]. -/
def NinvForm (Q : CoxFactor) (L : Finset Q.B) (z : Q.G) : Prop :=
  ∀ γ, IsPosRoot Q γ → (InNinv Q z γ ↔ bf Q γ (qv Q L z) < 0)

/-- `N(z_0) = {γ > 0 : γ_k > 0}`. -/
def NOneNode (Q : CoxFactor) (z : Q.G) (k : Q.B) : Prop :=
  ∀ γ, IsPosRoot Q γ → (InNinv Q z γ ↔ 0 < γ k)

/-- OLD AT `q` (lineold section 0, "old through ρ"): some positive root is orthogonal to every `λ` of the atom and has
`(ρ, q) < 0`. -/
def OldAtQ (Q : CoxFactor) (q : Q.B →₀ ℝ) (f : AtomOf (CPFVtx Q.B)) : Prop :=
  ∃ ρ, IsPosRoot Q ρ ∧ (∀ x ∈ f.val, bf Q ρ (lam Q x.root) = 0) ∧ bf Q ρ q < 0

/-- a
vertex of `U_β` is old iff its atom is old at `q = z_0⁻¹ e_L`]. -/
def Newness : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → ∀ f : AtomOf (CPFVtx Q.B), ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b →
      (({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b ↔ OldAtQ Q (qv Q L z) f)

/-- `QFrame` at the frame vector `q = qv Q L z` (the three clauses of `QFrame`, verbatim, with `q` replaced; NOT
equivalent to `QFrame`, which only asks for some `q`: `qFrame_of_at` gives `QFrame` from it). -/
def QFrameAt : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → L.card + 1 = Fintype.card Q.B →
      (∀ f : AtomOf (CPFVtx Q.B), ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → IsFFixed Q f →
        ∀ a, HasRoot Q f a → (∃ ρ, IsPosRoot Q ρ ∧ bf Q ρ (partJ Q F a) = 0 ∧ bf Q ρ (qv Q L z) < 0) →
          ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b) ∧
      (∀ c : AtomOf (CPFVtx Q.B), ({c} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → ¬ IsFFixed Q c →
        ∀ r, HasRoot Q c r → HasRoot Q c (cKb Q F r) → cKb Q F r ≠ r →
          (∃ σ : ℝ, σ ≠ 0 ∧ bf Q r (qv Q L z) = σ * bf Q r (partK Q F r) ∧
            bf Q (cKb Q F r) (qv Q L z) = -σ * bf Q (cKb Q F r) (partK Q F (cKb Q F r))) ∧
          ∀ k, suppK Q F r = {k} → ∀ γ, IsPosRoot Q γ → (bf Q γ (qv Q L z) < 0 ↔ 0 < γ k))

/-! ### 4Q sanity lemmas (all proved) -/

/-- `QFrameAt` gives `QFrame` (witness `q = qv Q L z`). -/
theorem qFrame_of_at (h : QFrameAt) : QFrame := by
  intro Q hc F u L tb b z hs hn
  exact ⟨qv Q L z, h Q hc F u L tb b z hs hn⟩

/-- `omegaV` has its defining property whenever some vector has it. -/
theorem omegaV_spec (Q : CoxFactor) (m : Q.B) (h : ∃ x, IsOmega Q m x) : IsOmega Q m (omegaV Q m) :=
  Classical.epsilon_spec h

open Classical in
/-- `(e_L, α_i) = 0` for `i ∈ L` and `1` for `i ∉ L`, once the dual basis exists. -/
theorem eL_pair (Q : CoxFactor) (L : Finset Q.B) (h : ∀ m, ∃ x, IsOmega Q m x) (i : Q.B) :
    bf Q (eL Q L) (simpleRoot i) = if i ∈ L then 0 else 1 := by
  have hs : ∀ m, bf Q (omegaV Q m) (simpleRoot i) = if i = m then 1 else 0 :=
    fun m => omegaV_spec Q m (h m) i
  unfold eL
  unfold bf at hs ⊢
  rw [map_sum, LinearMap.sum_apply]
  simp only [hs]
  rw [Finset.sum_ite_eq]
  by_cases hi : i ∈ L <;> simp [hi]

/-- `q = e_L` at the first frame `z_0 = 1`. -/
theorem qv_one (Q : CoxFactor) (L : Finset Q.B) : qv Q L 1 = eL Q L := by
  simp [qv, grp]

/-- Membership in `E`: fixed by every `s_i`, `i ∈ L`. -/
theorem mem_EL (Q : CoxFactor) (L : Finset Q.B) (x : Q.B →₀ ℝ) :
    x ∈ EL Q L ↔ ∀ i ∈ L, grp Q (Q.cs.simple i) x = x := by
  simp [EL, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- `grp Q z` undoes `grp Q z⁻¹`. -/
theorem grp_inv_apply (Q : CoxFactor) (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z (grp Q z⁻¹ x) = x := by
  show (grp Q z * grp Q z⁻¹) x = x
  unfold grp
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- `q ∈ E'` iff `e_L ∈ E` (so `q` lies in `E'` exactly when `e_L` is `Q_L`-fixed). -/
theorem qv_mem_Eprime_iff (Q : CoxFactor) (L : Finset Q.B) (z : Q.G) :
    qv Q L z ∈ Eprime Q L z ↔ eL Q L ∈ EL Q L := by
  simp only [Eprime, Submodule.mem_comap, qv, grp_inv_apply]

/-- A kit root is nonzero. -/
theorem root_ne_zero' (Q : CoxFactor) {v : Q.B →₀ ℝ} (hv : v ∈ roots Q.cs) : v ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hv
  intro h
  have h2 : grp Q w⁻¹ (grp Q w (simpleRoot i)) = simpleRoot i := by
    have := grp_inv_apply Q w⁻¹ (simpleRoot i)
    rwa [inv_inv] at this
  have h3 : grp Q w (simpleRoot i) = 0 := h
  rw [h3, map_zero] at h2
  have h4 : (simpleRoot i : Q.B →₀ ℝ) i = 0 := by rw [← h2]; rfl
  simp [simpleRoot] at h4

/-- `N(1) = ∅`: the first frame inverts no positive root. -/
theorem not_inNinv_one (Q : CoxFactor) (γ : Q.B →₀ ℝ) : ¬ InNinv Q 1 γ := by
  rintro ⟨⟨hr, hp⟩, -, hn⟩
  have h1 : grp Q 1 γ = γ := by simp [grp]
  rw [h1] at hn
  apply root_ne_zero' Q hr
  ext i
  exact le_antisymm (hn i) (hp i)

/-- Given the q-form of `N(z_0)`, the one-node form is QFrame's third clause. -/
theorem nOneNode_iff (Q : CoxFactor) (L : Finset Q.B) (z : Q.G) (k : Q.B) (h : NinvForm Q L z) :
    NOneNode Q z k ↔ ∀ γ, IsPosRoot Q γ → (bf Q γ (qv Q L z) < 0 ↔ 0 < γ k) := by
  constructor
  · intro h1 γ hγ; rw [← h γ hγ]; exact h1 γ hγ
  · intro h1 γ hγ; rw [h γ hγ]; exact h1 γ hγ

/-- `ε_J / 2 ≠ 0`. -/
theorem epsJ_half_ne_zero (F : F16.Refl) : epsJ F / 2 ≠ 0 := by
  cases F <;> norm_num [epsJ]

/-- Orthogonality to `λ_a = (ε_J / 2) a_J` is orthogonality to `a_J`. -/
theorem bf_lamFix_eq_zero_iff (Q : CoxFactor) (F : F16.Refl) (ρ a : Q.B →₀ ℝ) :
    bf Q ρ (lamFix Q F a) = 0 ↔ bf Q ρ (partJ Q F a) = 0 := by
  unfold lamFix bf
  rw [map_smul, smul_eq_mul, mul_eq_zero]
  simp [epsJ_half_ne_zero F]

/-- `λ_b = P_b + M_b`. -/
theorem Pv_add_Mv (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Pv Q F b + Mv Q F b = lam Q b := by
  unfold Pv Mv
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ, smul_smul]
  norm_num

/-- With the root form, an F-fixed atom whose root `a ∈ A` has a positive root `ρ ⊥ a_J` with `(ρ, q) < 0` is old at `q`
(the newness side of QFrame's first clause). -/
theorem oldAtQ_of_fixed (Q : CoxFactor) (F : F16.Refl) (hT : LamTie) (q : Q.B →₀ ℝ) (f : AtomOf (CPFVtx Q.B))
    (hf : IsFFixed Q f) (a : Q.B →₀ ℝ) (ha : HasRoot Q f a) (hA : InA Q F a) (ρ : Q.B →₀ ℝ) (hρ : IsPosRoot Q ρ)
    (h0 : bf Q ρ (partJ Q F a) = 0) (hq : bf Q ρ q < 0) : OldAtQ Q q f := by
  refine ⟨ρ, hρ, fun x hx => ?_, hq⟩
  obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hf
  obtain ⟨y, hy, hya⟩ := ha
  have hx' : x.root ∈ f.val.image CPFVtx.root := Finset.mem_image_of_mem _ hx
  have hy' : y.root ∈ f.val.image CPFVtx.root := Finset.mem_image_of_mem _ hy
  rw [hr0, Finset.mem_singleton] at hx' hy'
  have hxa : x.root = a := hx'.trans (hy'.symm.trans hya)
  rw [hxa, hT Q F a hA, bf_lamFix_eq_zero_iff]
  exact h0

theorem clause1_of_newness (hN : Newness) (hT : LamTie) (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b z : Q.G) (hs : InScopeV Q F u L tb b z) (f : AtomOf (CPFVtx Q.B))
    (hfU : ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b) (hf : IsFFixed Q f) (a : Q.B →₀ ℝ)
    (ha : HasRoot Q f a) (hA : InA Q F a)
    (hρ : ∃ ρ, IsPosRoot Q ρ ∧ bf Q ρ (partJ Q F a) = 0 ∧ bf Q ρ (qv Q L z) < 0) :
    ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b := by
  obtain ⟨ρ, h1, h2, h3⟩ := hρ
  exact (hN Q F u L tb b z hs f hfU).mpr (oldAtQ_of_fixed Q F hT _ f hf a ha hA ρ h1 h2 h3)

open Classical in

def TripleAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (a b : Q.B →₀ ℝ), InA Q F a → cKb Q F b ≠ b →
    ({a, b, cKb Q F b} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi → TripleConcl Q F a b

/-- the case split of `Line1ii_rel`
with `TripleCr Q hCryst` replaced by `TripleAt Q`]: -/
def Line1iiAt_rel : Prop :=
  ∀ Q : CoxFactor, TripleAt Q → EdgeFace → QFrame → SpanVertex → Line1iiAt Q

/-- for a factor with two simple reflections (dihedral, any
`m ≥ 3`; irreducibility excludes `m = 2`), every untwisted reflection member has dimension `≤ 0`. -/
def Rank2Vac : Prop :=
  ∀ Q : CoxFactor, Fintype.card Q.B = 2 → ∀ (F : F16.Refl) (u : Q.G), dim (piece Q (some F) u 1) ≤ 0

/-! ### 4N sanity lemmas (all proved) -/

/-- `TripleCr` gives `TripleAt` at every crystallographic factor. -/
theorem tripleAt_of_cryst (h : TripleCr) (Q : CoxFactor) (hc : IsCryst Q) : TripleAt Q :=
  fun F a b ha hb hf => h Q hc F a b ha hb hf

/-- The per-factor form generalises `Line1ii_rel`. -/
theorem line1ii_rel_of_at (h : Line1iiAt_rel) : Line1ii_rel := by
  intro hT hE hQ hS Q hc
  exact h Q (tripleAt_of_cryst hT Q hc) hE hQ hS

/-- At a rank-2 factor no block is in scope (`InScopeV` needs `dim = 1`). -/
theorem not_inScopeV_of_rank2 (h : Rank2Vac) (Q : CoxFactor) (h2 : Fintype.card Q.B = 2) (F : F16.Refl) (u : Q.G)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) : ¬ InScopeV Q F u L tb b z := by
  intro hs
  have hd := h Q h2 F u
  rw [hs.2.2.1] at hd
  exact absurd hd (by norm_num)

/-- At a rank-2 factor `Line1iiAt` holds vacuously. -/
theorem line1iiAt_of_rank2 (h : Rank2Vac) (Q : CoxFactor) (h2 : Fintype.card Q.B = 2) : Line1iiAt Q := by
  intro _ F u L tb b z hs
  exact absurd hs (not_inScopeV_of_rank2 h Q h2 F u L tb b z)

/-- A factor of rank `≤ 1` is crystallographic (its only Coxeter matrix entry is a diagonal `1`). -/
theorem cryst_of_card_le_one (Q : CoxFactor) (h : Fintype.card Q.B ≤ 1) : IsCryst Q := by
  intro i j
  have hij : i = j := Fintype.card_le_one_iff.mp h i j
  subst hij
  exact Or.inl (Q.M.diagonal i)

theorem line1iiNC_of_rank2 (hA : Line1iiAt_rel) (h2 : Rank2Vac) (hE : EdgeFace) (hQ : QFrame) (hS : SpanVertex)
    (hT : ∀ Q : CoxFactor, ¬ IsCryst Q → 3 ≤ Fintype.card Q.B → TripleAt Q) : Line1iiNC := by
  intro Q hnc
  by_cases h1 : Fintype.card Q.B ≤ 1
  · exact absurd (cryst_of_card_le_one Q h1) hnc
  by_cases h22 : Fintype.card Q.B = 2
  · exact line1iiAt_of_rank2 h2 Q h22
  · exact hA Q (hT Q hnc (by omega)) hE hQ hS

end HXRF

namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. Sortable elements (Reading 2007; Reading-Speyer 2011) -/

section Sortable

variable {B W : Type} [DecidableEq B] [Group W] {M : CoxeterMatrix B}

/-- A Coxeter word: a word in which every index occurs exactly once (its product is a Coxeter element `c`). -/
def IsCoxWord (c : List B) : Prop :=
  c.Nodup ∧ ∀ i, i ∈ c

/-- read the letters of `c` from left to right and take the letter `s`
exactly when `s` is a left descent of what remains.  Returns the set of letters taken and the remainder.  (The
greedy choice is the lexicographically first reduced subword of `c^∞`: Reading's `c`-sorting word.) -/
noncomputable def passC (cs : CoxeterSystem M W) (c : List B) (w : W) : Finset B × W :=
  c.foldl (fun p s => if cs.length (cs.simple s * p.2) < cs.length p.2 then (insert s p.1, cs.simple s * p.2) else p)
    (∅, w)

/-- The remainder after `k` passes. -/
noncomputable def remC (cs : CoxeterSystem M W) (c : List B) : ℕ → W → W
  | 0, w => w
  | k + 1, w => remC cs c k (passC cs c w).2

/-- The `k`-th block `K_(k+1)` of the `c`-sorting word `c_(K_1) c_(K_2) ⋯` of `w` (empty from some `k` on). -/
noncomputable def blockC (cs : CoxeterSystem M W) (c : List B) (k : ℕ) (w : W) : Finset B :=
  (passC cs c (remC cs c k w)).1

/-- the blocks of its `c`-sorting word are nested, `K_1 ⊇ K_2 ⊇ ⋯`. -/
def CSortable (cs : CoxeterSystem M W) (c : List B) (w : W) : Prop :=
  ∀ k, blockC cs c (k + 1) w ⊆ blockC cs c k w

/-- `x = w_J`, the parabolic factor of `w` in `W_J`: `w = x · (x⁻¹ w)` with `x ∈ W_J` and `x⁻¹ w` having no left
descent in `J` (the minimal-length representative of `W_J w`). -/
def IsParFactor (cs : CoxeterSystem M W) (J : Set B) (w x : W) : Prop :=
  x ∈ F16.parabolic cs J ∧ ∀ j ∈ J, cs.length (x⁻¹ * w) < cs.length (cs.simple j * (x⁻¹ * w))

end Sortable

/-- Reading-Speyer, Trans. AMS 363 (2011), Proposition 3.13, uniform proof
from the reflection sequence of a `c`-sorting word; if `v` is
`c`-sortable and `J ⊆ S`, then `v_J` is `c'`-sortable, `c'` the restriction of `c` to `W_J` (the subword of `c` on
the letters of `J`).  Stated for every Coxeter system of finite rank, as in the paper. -/
def RS313 : Prop :=
  ∀ (B W : Type) [DecidableEq B] [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (c : List B),
    IsCoxWord c → ∀ (J : Finset B) (v x : W), CSortable cs c v → IsParFactor cs (↑J) v x →
      CSortable cs (c.filter (fun s => decide (s ∈ J))) x

/-! ## 2. The λ-fan and its parts in reflecting hyperplanes -/

section Fan

variable (Q : CoxFactor)

noncomputable def gf : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) :=
  F16.CoxeterMatrix.geometricForm Q.M

/-- The closed cone `pos S` of a finite set of vectors, as a set of functions `Q.B → ℝ`. -/
def coneF (S : Finset (Q.B →₀ ℝ)) : Set (Q.B → ℝ) :=
  {y | ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ v, 0 ≤ t v) ∧ y = ⇑(∑ v ∈ S, t v • v)}

open Classical in
/-- `Σ_t`: the union of the cones `pos Λ_T = pos {λ_a : a ∈ T}` (`T` a face of the cluster complex `Δ(Q) = gammaC`,
`λ_a = c_w x_a`) that lie in the hyperplane `t^⊥`. -/
def SigmaT (t : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {y | ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, gf Q t (lam Q a) = 0) ∧ y ∈ coneF Q (T.image (lam Q))}

/-- `Z_N := ⋃_(t ∈ N) Σ_t`. -/
def ZN (N : Set (Q.B →₀ ℝ)) : Set (Q.B → ℝ) :=
  {y | ∃ t ∈ N, y ∈ SigmaT Q t}

/-- `N = {r ∈ Φ⁺ : w r < 0}` for some `w ∈ W`. -/
def IsInvSet (N : Set (Q.B →₀ ℝ)) : Prop :=
  ∃ w : Q.G, ∀ r, r ∈ N ↔ r ∈ positiveRoots Q.cs ∧ ¬ IsNonneg (grp Q w r)

end Fan

/-- for every inversion set `N`, every connected component of `V - Z_N` is convex. -/
def ShardConv : Prop :=
  ∀ (Q : CoxFactor) (N : Set (Q.B →₀ ℝ)), IsInvSet Q N →
    ∀ y ∉ ZN Q N, Convex ℝ (connectedComponentIn (ZN Q N)ᶜ y)

/-! ## 3. The orthant complex `Ω`, root pieces, restricted chambers, the old part `O_q` -/

section Omega

variable (Q : CoxFactor) (F : F16.Refl)

/-- The colour of `J` (`InJ`): white (`false`) for `F = S`, black (`true`) for `F = SR`. -/
def jcol : F16.Refl → Bool
  | F16.Refl.S => false
  | F16.Refl.SR => true

/-- `c_K`, the product of the reflections of the other colour class `K`. -/
noncomputable def cK : Q.G :=
  Q.chi.prod (!(jcol F))

open Classical in

noncomputable def mJ : ℕ :=
  (Finset.univ.filter (fun j => InJ Q F j)).card

/-- an `F`-invariant B-face of `Δ(Q)` (`F = c_K` on B-labels) -- a face of `gammaC` of positive roots
outside `Π_K`, mapped onto itself by `c_K`. -/
def IsOmFace (T : Finset (Q.B →₀ ℝ)) : Prop :=
  T ∈ gammaC Q.chi ∧ (∀ a ∈ T, a ∈ positiveRoots Q.cs ∧ ∀ k, ¬ InJ Q F k → a ≠ simpleRoot k) ∧
    T.image (grp Q (cK Q F)) = T

open Classical in
/-- The atom `{a, c_K a}` of a root `a`. -/
noncomputable def atomOf (a : Q.B →₀ ℝ) : AtomOf (Q.B →₀ ℝ) :=
  ⟨{a, grp Q (cK Q F) a}⟩

open Classical in
/-- `Ω`: the complex of the `Ω`-faces, each a set of atoms (the triangulated orthant simplex, Lemma Omega). -/
noncomputable def Omega : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  ((gammaC Q.chi).filter (IsOmFace Q F)).image (fun T => T.image (atomOf Q F))

open Classical in
/-- the full subcomplex of `Ω` on the atoms whose label vectors `λ_a`, `λ_(c_K a)` are both
orthogonal to `r`. -/
noncomputable def OmPiece (r : Q.B →₀ ℝ) : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  (Omega Q F).filter (fun σ => ∀ A ∈ σ, ∀ a ∈ A.val, gf Q (lam Q a) r = 0)

/-- `q ∈ U = α_J^⊥` and `(r, q) ≠ 0` for every positive root `r`
outside `Φ_J` (a root with a nonzero coefficient outside `J`). -/
def IsRDatum (q : Q.B →₀ ℝ) : Prop :=
  (∀ j, InJ Q F j → gf Q (simpleRoot j) q = 0) ∧
    ∀ r ∈ positiveRoots Q.cs, (∃ k, ¬ InJ Q F k ∧ r k ≠ 0) → gf Q r q ≠ 0

/-- `N_q = {r ∈ Φ⁺ : (r, q) < 0}` (nonempty iff `q` is off the dominant restricted chamber `C_0`). -/
def Nq (q : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {r | r ∈ positiveRoots Q.cs ∧ gf Q r q < 0}

open Classical in

noncomputable def Oq (q : Q.B →₀ ℝ) : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  (Omega Q F).filter (fun σ => ∃ r ∈ Nq Q q, σ ∈ OmPiece Q F r)

def OrthDatum (q : Q.B →₀ ℝ) : Prop :=
  2 ≤ mJ Q F ∧ IsRDatum Q F q ∧ (Nq Q q).Nonempty

end Omega

/-! ## 4. The position realisation in `E = ℝ^J`, the fold, (SC), down-closure, CP(T) -/

section Real

variable (Q : CoxFactor) (F : F16.Refl)

abbrev EJ : Type :=
  {j : Q.B // InJ Q F j} → ℝ

/-- The position of a root: its `J`-coordinate vector. -/
def jpos (a : Q.B →₀ ℝ) : EJ Q F :=
  fun j => a j.1

open Classical in
/-- The realisation `|X| ⊆ ℝ^J` of a subcomplex `X` of `Ω`: the union of the closed cones spanned by the positions
of the atoms of its faces (the empty face gives `{0}`). -/
def realOf (X : Finset (Finset (AtomOf (Q.B →₀ ℝ)))) : Set (EJ Q F) :=
  {p | ∃ σ ∈ X, ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ t a) ∧ p = ∑ a ∈ σ.biUnion (fun A => A.val), t a • jpos Q F a}

def fold (p : EJ Q F) : EJ Q F :=
  fun j => |p j|

/-- `N_+ = (E ∩ R) - |O_q| - {0}`: the closed orthant minus the realisation of the old part, minus `0`. -/
def Nplus (q : Q.B →₀ ℝ) : Set (EJ Q F) :=
  {p | (∀ j, 0 ≤ p j) ∧ p ≠ 0 ∧ p ∉ realOf Q F (Oq Q F q)}

/-- **(SC) at `(Q, J, q)`**: every connected component of the unfolded new region `f⁻¹(N_+)` is convex. -/
def SC (q : Q.B →₀ ℝ) : Prop :=
  ∀ x ∈ fold Q F ⁻¹' Nplus Q F q, Convex ℝ (connectedComponentIn (fold Q F ⁻¹' Nplus Q F q) x)

/-- if a component `C` of `N_+` meets `{p_j = 0}`, then
`π_j x` (the coordinate `j` set to `0`) lies in `C` for every `x ∈ C`. -/
def DownClosureAt (q : Q.B →₀ ℝ) : Prop :=
  ∀ x0 ∈ Nplus Q F q, ∀ j : {j : Q.B // InJ Q F j},
    (∃ y ∈ connectedComponentIn (Nplus Q F q) x0, y j = 0) →
      ∀ x ∈ connectedComponentIn (Nplus Q F q) x0,
        Function.update x j 0 ∈ connectedComponentIn (Nplus Q F q) x0

open Classical in
/-- `A_T = O_q ∪ ⋃_(j ∈ T) F_j`, `F_j = Ω^(α_j)` the facet of `Ω` opposite the corner `j`. -/
noncomputable def AT (q : Q.B →₀ ℝ) (T : Finset Q.B) : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  (Omega Q F).filter (fun σ => σ ∈ Oq Q F q ∨ ∃ j ∈ T, σ ∈ OmPiece Q F (simpleRoot j))

/-- `A_T` has a vertex and `H~(A_T; ℤ)` is free and concentrated in
degree `m - 2`. -/
def CPT (q : Q.B →₀ ℝ) (T : Finset Q.B) : Prop :=
  (∃ A, ({A} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ AT Q F q T) ∧
    (∀ i : ℤ, i ≠ (mJ Q F : ℤ) - 2 → Subsingleton (homology (AT Q F q T) i)) ∧
      Module.Free ℤ (homology (AT Q F q T) ((mJ Q F : ℤ) - 2))

end Real

/-! ## 5. The named Props of the split -/

/-- (SC) at every orthogonal datum. -/
def SC_All : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), OrthDatum Q F q → SC Q F q

def DownClosure : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), OrthDatum Q F q → DownClosureAt Q F q

/-- CP(T) for every `T ⊆ J` at every orthogonal datum. -/
def CPT_All : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), OrthDatum Q F q →
    ∀ T : Finset Q.B, (∀ j ∈ T, InJ Q F j) → CPT Q F q T

/-- root evaluation `z ↦ (r, z)` on the function space carrying the λ-fan (a linear form; continuous since
`Q.B` is finite). -/
noncomputable def rootForm (Q : CoxFactor) (r : Q.B →₀ ℝ) : (Q.B → ℝ) →ₗ[ℝ] ℝ :=
  (gf Q r).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap

/-- the signed root form, `(p, true) ↦ (p.1, ·)` and `(p, false) ↦ -(p.1, ·)`. -/
noncomputable def signedForm (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) :
    (Q.B → ℝ) →ₗ[ℝ] ℝ := if p.2 then rootForm Q p.1 else -(rootForm Q p.1)

/-- `p ≠ r` is a positive root with
`r = k p + l b` (`b` a positive root, `k, l > 0`; `r` non-basic in a rank-two subsystem with basic root `p`), and every
λ-vector `λ_a` (`a` almost positive) lying in `r^⊥` is on the closed side chosen by the sign bit. -/
def SupportsShard (Q : CoxFactor) (r : Q.B →₀ ℝ) (p : (Q.B →₀ ℝ) × Bool) : Prop :=
  p.1 ∈ positiveRoots Q.cs ∧ p.1 ≠ r ∧
    (∃ b ∈ positiveRoots Q.cs, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • p.1 + l • b) ∧
    ∀ a ∈ aPos Q.cs, gf Q r (lam Q a) = 0 → 0 ≤ signedForm Q p (⇑(lam Q a))

/-- the part of the root hyperplane `r^⊥` cut out by every supporting cut. -/
def rankTwoCutRegion (Q : CoxFactor) (r : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {z | rootForm Q r z = 0 ∧ ∀ p, SupportsShard Q r p → 0 ≤ signedForm Q p z}

/-- Reading-Speyer, Cambrian fans, J. Eur. Math. Soc. 11 (2009), section 9,
Theorem 9.1 (the λ-fan of `gammaC` is the Cambrian fan of the white-first bipartite Coxeter element `c' = c_w c_b`);
Reading, Sortable elements and Cambrian lattices, Algebra Universalis 56 (2007), Theorem 1.1 (the sortable / Cambrian
congruence); the shard-and-wall step as in Reading (2004), section 3, Proposition 3.5, and Cambrian fans, section 3,
Corollary 3.9]: in rank at least 3, every point of a root hyperplane `r^⊥` that satisfies every
supporting rank-two cut lies in a cone `pos Λ_T` of the λ-fan (`T` a face of `gammaC`) contained in `r^⊥`; that is,
`rankTwoCutRegion Q r ⊆ SigmaT Q r` (the reverse inclusion is elementary).  Stated for every Coxeter factor. -/
def CF91 : Prop :=
  ∀ (Q : CoxFactor), 2 < Fintype.card Q.B → ∀ r ∈ positiveRoots Q.cs,
    ∀ z ∈ rankTwoCutRegion Q r, ∃ T ∈ gammaC Q.chi,
      (∀ a ∈ T, gf Q r (lam Q a) = 0) ∧ z ∈ coneF Q (T.image (lam Q))

def ShardConv_rel : Prop :=
  RS313 → CF91 → ShardConv

def DownClosure_rel : Prop :=
  ShardConv → DownClosure

/-- Lemma 3.1, 4.1, Proposition 5.1,
Corollary 5.3, Lemma 6.1]. -/
def ThmR_rel : Prop :=
  ShardConv → DownClosure → SC_All

/-- Alexander duality, fold retraction, Lemma T]. -/
def ThmC_rel : Prop :=
  SC_All → CPT_All

/-- `d = m - 1` to confirm]: CP(T) at every
orthogonal datum gives `CoreOrth`. -/
def ThmO_rel : Prop :=
  CPT_All → CoreOrth

def U06_rel : Prop :=
  RS313 → CF91 → ShardConv_rel → DownClosure_rel → ThmR_rel → ThmC_rel → ThmO_rel → CoreOrth

end HXU06

namespace HXL3

open F1 F16 F18 HXT486 HXRF HXU06

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def OldVertexAt (Q : CoxFactor) : Prop :=
  CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    dim (piece Q (some F) u 1) = 1 →
      ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 →
        ¬ IsOrth Q F L z → NewFace Q F u 1 L tb b → VStarAt Q F u 1 L tb b

/-- the old-vertex law at
every factor with at least three simple reflections. -/
def OldVertexGe3 : Prop :=
  ∀ Q : CoxFactor, 3 ≤ Fintype.card Q.B → OldVertexAt Q

end HXL3

namespace HXL3S

open F1 F16 F18 HXT486 HXRF HXU06

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def CoreNonOrthGe2Cr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    2 ≤ dim (piece Q (some F) u 1) → CoreSel Q F u 1 L (fun _ z => z ≠ 1 ∧ ¬ IsOrth Q F L z)

def UB0Cr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ φ ∈ piece Q (some F) u 1,
      (∀ z : Q.G, InSheet Q z φ → ∀ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ piece Q (some F) u 1 →
        InSheet Q z {A} → ¬ IsNAtom Q F A) →
      φ.card ≤ rhoL Q F L u

def OldVertexGe3Cr : Prop :=
  ∀ Q : CoxFactor, HXRF.IsCryst Q → 3 ≤ Fintype.card Q.B → HXL3.OldVertexAt Q

def F0TwCr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 0 → ∀ b, IsBlockMin Q L b 1 → IsCoreBlock Q F u δ L b 1 →
      ∃ A : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b

def D1cTwCr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z →
      IsCoreBlock Q F u δ L b z → z ≠ 1 → VStarAt Q F u δ L tb b

def F1TwCr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    dim (piece Q (some F) u δ) = 1 → ∀ b, IsBlockMin Q L b 1 → IsCoreBlock Q F u δ L b 1 →
      (∃ A : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b) ∧
        ∀ A A' : AtomOf (CPFVtx Q.B), ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b →
          ({A'} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b →
            Relation.ReflTransGen (fun x y => ({x, y} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b) A A'

def CoreTwGe2Cr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), TwCtx Q u δ L →
    2 ≤ dim (piece Q (some F) u δ) → CoreSel Q F u δ L (fun _ _ => True)

def Pure_TwCr : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsColDiag Q δ →
    δ * δ = 1 → IsEndSwap Q δ → IsNF Q L u δ → Mixed Q u δ → IsPure (piece Q (some F) u δ)

/-- hand: at a factor that is not
crystallographic, every colour-keeping diagram involution `δ` (`IsColDiag Q δ`, `δ * δ = 1`) is the identity. -/
def NOTWNC : Prop :=
  ∀ (Q : CoxFactor), ¬ HXRF.IsCryst Q → ∀ δ : Equiv.Perm Q.B, IsColDiag Q δ → δ * δ = 1 → δ = 1

/-- hand: -/
def UB0NC : Prop :=
  ∀ (Q : CoxFactor), ¬ HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ φ ∈ piece Q (some F) u 1,
      (∀ z : Q.G, InSheet Q z φ → ∀ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ piece Q (some F) u 1 →
        InSheet Q z {A} → ¬ IsNAtom Q F A) →
      φ.card ≤ rhoL Q F L u

end HXL3S

namespace HXT6

-- with its final newline)

def T6TW : Prop :=
  HXRF.Thm6_Tw

end HXT6

namespace HXFD

-- with its final newline)

def FDREL : Prop :=
  HXRF.UB0 → HXRF.FirstDim

end HXFD

namespace TWM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The colour of the nodes of `J` (the colour of `N_F`): white (`false`) for `F = S`, black (`true`) for `F = SR`. -/
def jcol : F16.Refl → Bool
  | F16.Refl.S => false
  | F16.Refl.SR => true

/-- `ε`: `+1` for `F = S`, `-1` for `F = SR` (the sign in `λ_(α_m) = ε ω_m`, `m ∈ K`). -/
def epsK : F16.Refl → ℝ
  | F16.Refl.S => 1
  | F16.Refl.SR => -1

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def corootPair (M : CoxeterMatrix B) (x : B →₀ ℝ) (i : B) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M x (F16.simpleRoot i) /
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot i)

open Classical in
/-- The fundamental weight `ω_m`: a vector with `(ω_m, α_j^∨) = 1` for `j = m` and `0` otherwise. -/
noncomputable def fundW (M : CoxeterMatrix B) (m : B) : B →₀ ℝ :=
  Classical.epsilon fun x : B →₀ ℝ => ∀ j : B, corootPair M x j = if j = m then 1 else 0

/-- `D` is a colour-keeping diagram involution: it keeps the Coxeter matrix and the colouring, and `D² = 1`. -/
def IsColDiagInv (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (D : Equiv.Perm B) : Prop :=
  (∀ i i' : B, M (D i) (D i') = M i i') ∧ (∀ i : B, χ.colour (D i) = χ.colour i) ∧ D * D = 1

/-- `φ` is the action of `D` on `W`: `φ (s_i) = s_(D i)` for every `i`. -/
def IsDiagLift (cs : CoxeterSystem M W) (D : Equiv.Perm B) (φ : W →* W) : Prop :=
  ∀ i : B, φ (cs.simple i) = cs.simple (D i)

/-- The twisted map `g = F ∘ v ∘ D` on the vertices of `CPF(W)` (`D` first, then `v`, then `F`). -/
noncomputable def twT [Fintype B] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (v : W)
    (D : Equiv.Perm B) : F16.CPFVtx B → F16.CPFVtx B :=
  F16.Fx χ F ∘ F16.act cs v ∘ F18.dact D

/-- The twisted member `K_Q(F, vD) = O_g(CPF(W))`. -/
noncomputable def Ktw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl)
    (v : W) (D : Equiv.Perm B) : Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
  F16.orbitC (F16.cpf cs χ) (twT cs χ F v D)

/-- The swapped-pair set at the frame `z`: `β_m^z = {(α_m, ε z ω_m), (-α_(Dm), -ε z ω_(Dm))}`. -/
noncomputable def pairAtom (cs : CoxeterSystem M W) (F : F16.Refl) (D : Equiv.Perm B) (m : B) (z : W) :
    Finset (F16.CPFVtx B) :=
  {⟨F16.simpleRoot m, epsK F • F16.CoxeterSystem.geometricRepresentation cs z (fundW M m)⟩,
    ⟨-F16.simpleRoot (D m), -(epsK F • F16.CoxeterSystem.geometricRepresentation cs z (fundW M (D m)))⟩}

/-- `(L, v)` is a twisted normal form of the sub-system `W(S)`: `L ⊆ S`, `D(L) = L`, `v ∈ W(L)`, and on
`V_S = span(α_i : i ∈ S)` the fixed space of `vD` is `Fix(W(L)) ∩ Fix(D)`. -/
def IsTwNF (cs : CoxeterSystem M W) (D : Equiv.Perm B) (S L : Finset B) (v : W) : Prop :=
  L ⊆ S ∧ (∀ i ∈ L, D i ∈ L) ∧ v ∈ F16.parabolic cs ↑L ∧
    ∀ x ∈ Submodule.span ℝ (F16.simpleRoot '' (↑S : Set B)),
      (F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D x) = x ↔
        (∀ u ∈ F16.parabolic cs ↑L, F16.CoxeterSystem.geometricRepresentation cs u x = x) ∧
          Finsupp.mapDomain D x = x)

open Classical in
/-- The number of `D`-orbits `{i, D i}` of the nodes in `X`. -/
noncomputable def orbCount (D : Equiv.Perm B) (X : Finset B) : ℕ :=
  (X.image fun i => ({i, D i} : Finset B)).card

open Classical in
/-- The number of `D`-swapped `K`-pairs `{m, Dm}` (`m ∈ S \ L` of the colour of `K`, `D m ≠ m`). -/
noncomputable def swK {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B)
    (S L : Finset B) : ℕ :=
  (((S \ L).filter fun m => χ.colour m ≠ jcol F ∧ D m ≠ m).image fun m => ({m, D m} : Finset B)).card

open Classical in
/-- `ρ^tw` of the sub-system `W(S)` at a twisted normal form `(L, v)`:
`#(D-orbits of J ∩ S \ L) + #(swapped K-pairs in S \ L) + dL + 1`, `dL` = `dim K_(Q_L)(F, vD)`. -/
noncomputable def rhoTw {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B)
    (S L : Finset B) (dL : ℤ) : ℤ :=
  (orbCount D ((S.filter fun i => χ.colour i = jcol F) \ L) : ℤ) + (swK χ F D S L : ℤ) + dL + 1

end Defs

-- its last line, with its final newline)
/-- for every
finite irreducible Coxeter system, bicolouring `χ`, `F ∈ {S, SR}`, colour-keeping diagram involution `D` with its action `φ` on
`W`, `v, z ∈ W` and every node `m` of `K` with `D m ≠ m`: the pair `β_m^z = {(α_m, ε z ω_m), (-α_(Dm), -ε z ω_(Dm))}`
is an atom of `K_Q(F, vD)` iff `v_z = z⁻¹ v φ(z)` lies in `W(Sim \ {m, Dm})`. -/
def PAIRATOM : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (φ : W →* W) (v z : W) (m : B),
    F16.IsIrreducible M → IsColDiagInv cs χ D → IsDiagLift cs D φ → χ.colour m ≠ jcol F → D m ≠ m →
    (pairAtom cs F D m z ∈ F16.atoms (F16.cpf cs χ) (twT cs χ F v D) ↔
      z⁻¹ * v * φ z ∈ F16.parabolic cs {i | i ≠ m ∧ i ≠ D m})

-- line, with its final newline)
open Classical in
/-- for every
finite Coxeter system, bicolouring `χ`, `F`, colour-keeping diagram involution `D`, and `I` a `D`-orbit `{k, Dk}` of
`J` or a swapped `K`-pair `{m, Dm}` (`D m ≠ m`): if `(L, v)` is a twisted normal form of `W(Sim \ I)`, then it is one of
`W`, and `ρ^tw_W(L, v) = 1 + ρ^tw_(W(Sim \ I))(L, v)` (the same `dim K_(Q_L)(F, vD)` on both sides). -/
def LIFT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (I L : Finset B) (v : W) (dL : ℤ),
    IsColDiagInv cs χ D →
    ((∃ k : B, χ.colour k = jcol F ∧ I = {k, D k}) ∨ (∃ m : B, χ.colour m ≠ jcol F ∧ D m ≠ m ∧ I = {m, D m})) →
    IsTwNF cs D (Finset.univ \ I) L v →
    IsTwNF cs D Finset.univ L v ∧
      rhoTw χ F D Finset.univ L dL = 1 + rhoTw χ F D (Finset.univ \ I) L dL

end TWM

namespace TWC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- `F'`: the other reflection (`S ↔ SR`). -/
def swapF : F16.Refl → F16.Refl
  | F16.Refl.S => F16.Refl.SR
  | F16.Refl.SR => F16.Refl.S

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `χ̄`: the reversed bicolouring (black and white exchanged). -/
def chiBar {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : F16.Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

/-- `σ(a, y) = (a, -y)` on vertices. -/
noncomputable def negPt (x : F16.CPFVtx B) : F16.CPFVtx B :=
  ⟨x.root, -x.pt⟩

open Classical in
/-- `σ` on atoms: the image of the atom's vertex set. -/
noncomputable def atomNeg (A : F16.AtomOf (F16.CPFVtx B)) : F16.AtomOf (F16.CPFVtx B) :=
  ⟨A.val.image negPt⟩

/-- `dim X = max |face| - 1` (`{∅}` and `∅` have dimension `-1`). -/
def cdim {V : Type*} (X : Finset (Finset V)) : ℤ :=
  ((X.sup fun s => s.card : ℕ) : ℤ) - 1

open Classical in
/-- `J = J^χ(F)`: the nodes of the colour `jcol F` of `N_F`. -/
noncomputable def jSet [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (F : F16.Refl) : Finset B :=
  Finset.univ.filter fun i => χ.colour i = TWM.jcol F

/-- `c(Sim, χ, F, v) = dim K_Q(F, vD) + 1 - #orb(J) - #swK(Sim)`. -/
noncomputable def cval [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl)
    (D : Equiv.Perm B) (v : W) : ℤ :=
  cdim (TWM.Ktw cs χ F v D) + 1 - (TWM.orbCount D (jSet χ F) : ℤ) - (TWM.swK χ F D Finset.univ ∅ : ℤ)

/-- `O` is a component of `L`: `O ⊆ L`, `O` connected in the Coxeter graph, and no node of `L \ O` is joined to `O`. -/
def IsComp (M : CoxeterMatrix B) (L O : Finset B) : Prop :=
  O ⊆ L ∧ ((F16.coxeterGraph M).induce (↑O : Set B)).Connected ∧ ∀ i ∈ O, ∀ j ∈ L, j ∉ O → M i j = 2

open Classical in
/-- `N_(Q_L)(y)`: the number of positive roots `a` of `Q_L` (support in `L`) orthogonal to every `α_k`, `k ∈ K ∩ L`,
with `y a_J = -a_J`, `a_J` the `(J ∩ L)`-part of `a`. -/
noncomputable def Ncount (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (L : Finset B) (y : W) :
    ℕ :=
  Set.ncard {a : B →₀ ℝ | a ∈ F16.positiveRoots cs ∧ (∀ i, i ∉ L → a i = 0) ∧
    (∀ k ∈ L, χ.colour k ≠ TWM.jcol F → F16.CoxeterMatrix.geometricForm M a (F16.simpleRoot k) = 0) ∧
    F16.CoxeterSystem.geometricRepresentation cs y (Finsupp.filter (fun i => i ∈ L ∧ χ.colour i = TWM.jcol F) a) =
      -(Finsupp.filter (fun i => i ∈ L ∧ χ.colour i = TWM.jcol F) a)}

/-- `N*_(Q_L)(x)`: the maximum of `N_(Q_L)` over the `Q_L`-class `{q x q⁻¹ : q ∈ W(L)}` of `x`. -/
noncomputable def Nstar (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (L : Finset B) (x : W) :
    ℕ :=
  sSup ((fun q : W => Ncount cs χ F L (q * x * q⁻¹)) '' (F16.parabolic cs ↑L : Set W))

/-- `(B', W', cs', χ')` presents `W(O)` through `e : B' → B` and `ι : W' →* W`: `e` is injective with image `O`,
`ι (s'_i) = s_(e i)`, the Coxeter matrix and the colouring are the restricted ones. -/
def IsParaOf {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (O : Finset B) (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs') (e : B' → B) (ι : W' →* W) : Prop :=
  Function.Injective e ∧ Set.range e = ↑O ∧ (∀ i, ι (cs'.simple i) = cs.simple (e i)) ∧
    (∀ i i', M' i i' = M (e i) (e i')) ∧ ∀ i, χ'.colour i = χ.colour (e i)

end Defs

open Classical in
/-- **INV** (mixdim Theorem 6): for every finite Coxeter system, bicolouring and `F`, `#(J \ L) + N*_(Q_L)(x)` takes
one value on the normal forms `(L, x)` of a `W`-class. -/
def INV : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (L L' : Finset B) (x g : W),
    TWM.IsTwNF cs 1 Finset.univ L x → TWM.IsTwNF cs 1 Finset.univ L' (g * x * g⁻¹) →
    ((jSet χ F \ L).card : ℤ) + (Nstar cs χ F L x : ℤ) = ((jSet χ F \ L').card : ℤ) + (Nstar cs χ F L' (g * x * g⁻¹) : ℤ)

/-- for every finite irreducible
Coxeter system, bicolouring, `F` and every `v` fixing no nonzero vector of `V`: `dim K(F, v) + 1 = N*_Q(v)`. -/
def MIXDIM3E : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (v : W),
    F16.IsIrreducible M → (∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs v x = x → x = 0) →
    cdim (F16.Kfw cs χ F v) + 1 = (Nstar cs χ F Finset.univ v : ℤ)

-- last line, with its final newline)
open Classical in
/-- for every finite
Coxeter system, colour-keeping diagram involution `D`, twisted normal form `(L, v)` of `W` and component `O` of `L` with
`D i = i` on `O`: `v` factors as `u u'` with `u ∈ W(O)`, `u' ∈ W(L \ O)`, and in every such factorisation the
`O`-factor `u = v_O` fixes no nonzero vector of `V_O = span(α_i : i ∈ O)`. -/
def LEMMAE : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (D : Equiv.Perm B) (L O : Finset B) (v : W),
    TWM.IsColDiagInv cs χ D → TWM.IsTwNF cs D Finset.univ L v → IsComp M L O → (∀ i ∈ O, D i = i) →
    (∃ u ∈ F16.parabolic cs ↑O, ∃ u' ∈ F16.parabolic cs ↑(L \ O), v = u * u') ∧
      ∀ u ∈ F16.parabolic cs ↑O, ∀ u' ∈ F16.parabolic cs ↑(L \ O), v = u * u' →
        ∀ x ∈ Submodule.span ℝ (F16.simpleRoot '' (↑O : Set B)),
          F16.CoxeterSystem.geometricRepresentation cs u x = x → x = 0

-- with its final newline)
open Classical in
/-- **CS** (the sigma map; hand claim CS of the D_O != 1 half of (CR'), rebuilt by a fresh check): for every finite
irreducible Coxeter system, bicolouring `χ`, `F`, colour-keeping diagram involution `D` and `v ∈ W`: `σ(a, y) = (a, -y)`
maps `K^(χ̄)(F, vD)` onto `K^χ(F', vD)` (image of every face, atom by atom), `J^(χ̄)(F) = J^χ(F')`, and
`c(Sim, χ̄, F, v) = c(Sim, χ, F', v)`. -/
def CS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (v : W),
    F16.IsIrreducible M → TWM.IsColDiagInv cs χ D →
    (TWM.Ktw cs (chiBar χ) F v D).image (fun s => s.image atomNeg) = TWM.Ktw cs χ (swapF F) v D ∧
      jSet (chiBar χ) F = jSet χ (swapF F) ∧
      cval cs (chiBar χ) F D v = cval cs χ (swapF F) D v

-- with its final newline)
open Classical in
/-- `N*_O(v; e) - #e = N*_O(v; e^c) - #e^c`, and `c(O, χ, F, v) = c(O, χ̄, F, v)` computed
in every presentation of `W(O)` as its own system. -/
def CR1 : Prop :=
  MIXDIM3E → INV →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (O : Finset B) (w : W) (ι : B → B) (v : W),
    TWM.IsColDiagInv cs χ D → (∀ i ∈ O, D i = i) → ((F16.coxeterGraph M).induce (↑O : Set B)).Connected →
    (∀ i ∈ O, F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (F16.simpleRoot i) = F16.simpleRoot (ι i)) →
    (∀ i ∈ O, χ.colour (ι i) ≠ χ.colour i) → v ∈ F16.parabolic cs ↑O →
    (∀ x ∈ Submodule.span ℝ (F16.simpleRoot '' (↑O : Set B)),
      F16.CoxeterSystem.geometricRepresentation cs v x = x → x = 0) →
    ((Nstar cs χ F O v : ℤ) - ((jSet χ F ∩ O).card : ℤ) =
        (Nstar cs (chiBar χ) F O v : ℤ) - ((jSet (chiBar χ) F ∩ O).card : ℤ)) ∧
      ∀ (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
        (χ' : F16.Bicolouring cs') (e : B' → B) (ι' : W' →* W) (v' : W'),
        IsParaOf cs χ O cs' χ' e ι' → ι' v' = v →
        cval cs' χ' F 1 v' = cval cs' (chiBar χ') F 1 v'

end TWC

namespace TWU

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ε_i`: `+1` on black nodes, `-1` on white nodes. -/
def epsCol {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) : ℝ :=
  if χ.colour i = true then 1 else -1

/-- `λ`: the linear map with `λ(α_i) = ε_i ω_i`, i.e. `λ(a) = Σ_i ε_i a_i ω_i`. -/
noncomputable def lamV {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  x.sum fun i t => (t * epsCol χ i) • TWM.fundW M i

/-- `a` is a B-label: an almost positive root that is not `-α_j` for a node `j` of `J`. -/
def IsBLab [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (F : F16.Refl) (a : B →₀ ℝ) :
    Prop :=
  a ∈ F16.aPos cs ∧ ∀ j : B, χ.colour j = TWM.jcol F → a ≠ -F16.simpleRoot j

/-- `E-(u D) = {y : u(D y) = -y}` for `u ∈ W` (`u = v`: `E-(p)`; `u = c_J`: `E-(c_J D)`). -/
noncomputable def Eminus (cs : CoxeterSystem M W) (u : W) (D : Equiv.Perm B) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ D) + LinearMap.id)

open Classical in
/-- `b(X) = #(D-orbits of J ∩ X) + #(swapped K-pairs {m, Dm}, m ∈ X, D m ≠ m)`. -/
noncomputable def bCount [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (F : F16.Refl)
    (D : Equiv.Perm B) (X : Finset B) : ℕ :=
  TWM.orbCount D (TWC.jSet χ F ∩ X) + TWM.swK χ F D X ∅

end Defs

-- with its final newline)
/-- for every
finite Coxeter system, bicolouring `χ`, `F` and colour-keeping diagram involution `D`: `λ c_K = -c_J λ` on `V`; `F` acts as
`c_K` on B-labels and fixes the N-labels `-α_j`, `j ∈ J`; and `λ(F(D a)) = -c_J D λ(a)` for every B-label `a`. -/
def LIN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B),
    TWM.IsColDiagInv cs χ D →
    (∀ x : B →₀ ℝ, lamV χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!TWM.jcol F)) x) =
        -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (TWM.jcol F)) (lamV χ x)) ∧
    (∀ a : B →₀ ℝ, IsBLab χ F a → ∀ y : B →₀ ℝ,
        (F16.Fx χ F ⟨a, y⟩).root = F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!TWM.jcol F)) a) ∧
    (∀ j : B, χ.colour j = TWM.jcol F → ∀ y : B →₀ ℝ,
        (F16.Fx χ F ⟨-F16.simpleRoot j, y⟩).root = -F16.simpleRoot j) ∧
    ∀ a : B →₀ ℝ, IsBLab χ F a → ∀ y : B →₀ ℝ,
      lamV χ (F16.Fx χ F ⟨Finsupp.mapDomain D a, y⟩).root =
        -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (TWM.jcol F)) (Finsupp.mapDomain D (lamV χ a))

/-- for every finite Coxeter system and bicolouring, the roots of every face of the cluster
complex `Γ` are linearly independent. -/
def FZLI : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (f : Finset (B →₀ ℝ)),
    f ∈ F16.gammaC χ → LinearIndependent ℝ (fun a : f => (a : B →₀ ℝ))

-- its last line, with its final newline)
open Classical in
/-- every B-face of `K_Q(F, vD)` has at most `b(Sim)` and at most `dim E-(vD)` atoms;
`dim E-(c_J D) = b(Sim)`; and at every twisted normal form `(L, v)`: `dim E-(vD) = e_L - f + b(Sim \ L)`. -/
def LEMMAETW : Prop :=
  FZLI →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (v : W),
    F16.IsIrreducible M → TWM.IsColDiagInv cs χ D →
    (∀ φ ∈ TWM.Ktw cs χ F v D,
      (∀ A ∈ φ, ∀ x ∈ A.val, ∀ j : B, χ.colour j = TWM.jcol F → x.root ≠ -F16.simpleRoot j) →
        φ.card ≤ bCount χ F D Finset.univ ∧ φ.card ≤ Module.finrank ℝ (Eminus cs v D)) ∧
    Module.finrank ℝ (Eminus cs (χ.prod (TWM.jcol F)) D) = bCount χ F D Finset.univ ∧
    ∀ L : Finset B, TWM.IsTwNF cs D Finset.univ L v →
      (Module.finrank ℝ (Eminus cs v D) : ℤ) =
        (Module.finrank ℝ ↥(Eminus cs v D ⊓ Submodule.span ℝ (F16.simpleRoot '' (↑L : Set B))) : ℤ) -
          (((TWC.jSet χ F \ L).filter fun i => D i = i).card : ℤ) + (bCount χ F D (Finset.univ \ L) : ℤ)

end TWU

namespace TWR

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `pres` presents the standard parabolic sub-system `W(S)` as the product of its irreducible components with the
restricted colouring: `y = 1`; `ι_j (s_i) = s_(e_j i)`; the Coxeter matrix and the colouring are inherited; `(j, i) ↦
e_j i` is injective; nodes of different factors are orthogonal (`m = 2`); every `ι_j` is injective; the factors cover
exactly `S`. -/
def IsStdPres (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (S : Finset B) (pres : F18.ParaPres B W) : Prop :=
  pres.y = 1 ∧
    (∀ j i, pres.iota j ((pres.Q j).cs.simple i) = cs.simple (pres.e j i)) ∧
    (∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i')) ∧
    (∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i)) ∧
    Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2) ∧
    (∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2) ∧
    (∀ j, Function.Injective (pres.iota j)) ∧
    (⋃ j, Set.range (pres.e j)) = (↑S : Set B)

/-- The twisted data of `K_(W(S))(F, xD)`: -/
def IsTwPres (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (D : Equiv.Perm B) (S : Finset B) (x : W)
    (pres : F18.ParaPres B W) (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
    (g : ∀ j, (pres.Q j).G) : Prop :=
  IsStdPres cs χ S pres ∧ (∀ j i, pres.e (π j) (δ j i) = D (pres.e j i)) ∧ F18.pelt pres g = x

/-- The twisted map `g = F^ ∘ x ∘ D^` on the vertices of `CPF(W(S)) = *_j CPF(P_j)`: -/
noncomputable def twP (pres : F18.ParaPres B W) (F : F16.Refl) (π : Equiv.Perm (Fin pres.r))
    (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B) (g : ∀ j, (pres.Q j).G) (x : F18.PVtx pres) : F18.PVtx pres :=
  toLex ⟨π (ofLex x).1, F16.Fx (pres.Q (π (ofLex x).1)).chi F
    (F16.act (pres.Q (π (ofLex x).1)).cs (g (π (ofLex x).1))
      ⟨Finsupp.mapDomain (δ (ofLex x).1) (ofLex x).2.root, Finsupp.mapDomain (δ (ofLex x).1) (ofLex x).2.pt⟩)⟩

/-- The twisted member of the possibly reducible sub-system: -/
noncomputable def KR (pres : F18.ParaPres B W) (F : F16.Refl) (π : Equiv.Perm (Fin pres.r))
    (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B) (g : ∀ j, (pres.Q j).G) :
    Finset (Finset (F16.AtomOf (F18.PVtx pres))) :=
  F18.memberK pres (twP pres F π δ g)

end Defs

-- with its final newline)
open Classical in
/-- `v_z = z⁻¹ v φ(z)` lies
  in `P_m = W(Sim \ {m, Dm})`, and `lk_K(β_m^z) ≅ K_(P_m)(F, v_z D)` for some twisted data of `(P_m, v_z)`;
* (DIM) for every proper `D`-stable set `S` of nodes, every `x` with twisted data of `(W(S), x)` is twisted-conjugate
  in `W(S)` to some `x'` with a twisted normal form `(L', x')` of `W(S)` and twisted data of `(Q_(L'), x')` such that
  `dim K_(W(S))(F, xD) + 1 = ρ^tw_(W(S))(x', L')`;
then every face `Φ` of `K` with an atom containing a vertex of label `-α_k`, `k` a node of `K`, has
`|Φ| ≤ ρ^tw_Q(v, L)`, where `dim K_(Q_L)(F, vD)` is taken from any twisted data of `(Q_L, v)`. -/
def PA : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (φ : W →* W) (L : Finset B) (v : W),
    F16.IsIrreducible M → TWM.IsColDiagInv cs χ D → TWM.IsDiagLift cs D φ → TWM.IsTwNF cs D Finset.univ L v →
    (∀ (m : B) (z : W), χ.colour m ≠ TWM.jcol F → D m ≠ m →
      TWM.pairAtom cs F D m z ∈ F16.atoms (F16.cpf cs χ) (TWM.twT cs χ F v D) →
        z⁻¹ * v * φ z ∈ F16.parabolic cs {i | i ≠ m ∧ i ≠ D m} ∧
        ∃ (pres : F18.ParaPres B W) (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
          (g : ∀ j, (pres.Q j).G),
          IsTwPres cs χ D (Finset.univ \ {m, D m}) (z⁻¹ * v * φ z) pres π δ g ∧
            F16.SimpIso (F1.link (TWM.Ktw cs χ F v D) {(⟨TWM.pairAtom cs F D m z⟩ : F16.AtomOf (F16.CPFVtx B))})
              (KR pres F π δ g)) →
    (∀ (S : Finset B) (x : W), S ≠ Finset.univ → (∀ i ∈ S, D i ∈ S) →
      ∀ (pres : F18.ParaPres B W) (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
        (g : ∀ j, (pres.Q j).G), IsTwPres cs χ D S x pres π δ g →
        ∃ (L' : Finset B) (x' p : W) (pres' : F18.ParaPres B W) (π' : Equiv.Perm (Fin pres'.r))
          (δ' : ∀ j, (pres'.Q j).B → (pres'.Q (π' j)).B) (g' : ∀ j, (pres'.Q j).G),
          p ∈ F16.parabolic cs ↑S ∧ x' = p⁻¹ * x * φ p ∧ TWM.IsTwNF cs D S L' x' ∧
            IsTwPres cs χ D L' x' pres' π' δ' g' ∧
            TWC.cdim (KR pres F π δ g) + 1 = TWM.rhoTw χ F D S L' (TWC.cdim (KR pres' F π' δ' g'))) →
    TWM.LIFT →
    (∀ (L₁ L₂ : Finset B) (x₁ x₂ p : W), TWM.IsTwNF cs D Finset.univ L₁ x₁ → TWM.IsTwNF cs D Finset.univ L₂ x₂ →
      x₂ = p⁻¹ * x₁ * φ p →
      ∀ (pres₁ : F18.ParaPres B W) (π₁ : Equiv.Perm (Fin pres₁.r)) (δ₁ : ∀ j, (pres₁.Q j).B → (pres₁.Q (π₁ j)).B)
        (g₁ : ∀ j, (pres₁.Q j).G) (pres₂ : F18.ParaPres B W) (π₂ : Equiv.Perm (Fin pres₂.r))
        (δ₂ : ∀ j, (pres₂.Q j).B → (pres₂.Q (π₂ j)).B) (g₂ : ∀ j, (pres₂.Q j).G),
        IsTwPres cs χ D L₁ x₁ pres₁ π₁ δ₁ g₁ → IsTwPres cs χ D L₂ x₂ pres₂ π₂ δ₂ g₂ →
          TWM.rhoTw χ F D Finset.univ L₁ (TWC.cdim (KR pres₁ F π₁ δ₁ g₁)) =
            TWM.rhoTw χ F D Finset.univ L₂ (TWC.cdim (KR pres₂ F π₂ δ₂ g₂))) →
    ∀ (pres : F18.ParaPres B W) (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
      (g : ∀ j, (pres.Q j).G), IsTwPres cs χ D L v pres π δ g →
      ∀ Φ ∈ TWM.Ktw cs χ F v D, ∀ A ∈ Φ, ∀ k : B, χ.colour k ≠ TWM.jcol F →
        (∃ x ∈ A.val, x.root = -F16.simpleRoot k) →
          (Φ.card : ℤ) ≤ TWM.rhoTw χ F D Finset.univ L (TWC.cdim (KR pres F π δ g))

end TWR

namespace TWF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The vertex `x = (a, y)` lies at the frame `z`: `y = z λ(a)`. -/
def AtFrame (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (z : W) (x : F16.CPFVtx B) : Prop :=
  x.pt = F16.CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ x.root)

open Classical in
/-- The first block `U_first` at `(L, v)`: the faces `Φ` of `K_Q(F, vD)` with one frame `z ∈ W(L)` at which every vertex
of every atom of `Φ` lies. -/
noncomputable def Ufirst [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl)
    (v : W) (D : Equiv.Perm B) (L : Finset B) : Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
  (TWM.Ktw cs χ F v D).filter fun Φ => ∃ z ∈ F16.parabolic cs ↑L, ∀ A ∈ Φ, ∀ x ∈ A.val, AtFrame cs χ z x

open Classical in
/-- The N-free part of `U_first`: its faces with no vertex of label `-α_j`, `j ∈ J`. -/
noncomputable def UNfree [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl)
    (v : W) (D : Equiv.Perm B) (L : Finset B) : Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
  (Ufirst cs χ F v D L).filter fun Φ =>
    ∀ A ∈ Φ, ∀ x ∈ A.val, ∀ j : B, χ.colour j = TWM.jcol F → x.root ≠ -F16.simpleRoot j

end Defs

/-- The simplex `Δ^(r-1)`: every subset of `Fin r` (`r = 0`: the complex `{∅}`). -/
def simplexC (r : ℕ) : Finset (Finset (Fin r)) :=
  (Finset.univ : Finset (Fin r)).powerset

/-- `S^0`: two isolated vertices. -/
def sphere0 : Finset (Finset Bool) :=
  {∅, {false}, {true}}

/-- `(S^0)^(*s)`: `s = 0`: the complex `{∅}`. -/
def crossC (s : ℕ) : Finset (Finset (Σₗ _ : Fin s, Bool)) :=
  F18.joinF fun _ : Fin s => sphere0

-- line, with its final newline)
open Classical in
/-- for every finite irreducible Coxeter system, bicolouring `χ`, `F`, colour-keeping diagram
involution `D`, twisted normal form `(L, v)` and twisted data of `(Q_L, v)`, with `r` = the number of `D`-orbits of
`J \ L` and `s` = the number of swapped `K`-pairs outside `L`: `U_first ≅ Δ^(r-1) * U_first^Nfree` (simplicial);
`U_first` and `Δ^(r-1) * K_(Q_L)(F, vD) * (S^0)^(*s)` have equal dimension and isomorphic reduced homology over `ℤ`;
`dim U_first = dim K_(Q_L)(F, vD) + r + s`; and `dim U_first ≤ dim K_Q(F, vD)`. -/
def FBLOCK : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B) (L : Finset B) (v : W),
    F16.IsIrreducible M → TWM.IsColDiagInv cs χ D → TWM.IsTwNF cs D Finset.univ L v →
    ∀ (pres : F18.ParaPres B W) (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
      (g : ∀ j, (pres.Q j).G), TWR.IsTwPres cs χ D L v pres π δ g →
      F16.SimpIso (Ufirst cs χ F v D L)
          (F16.join (simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (UNfree cs χ F v D L)) ∧
        F16.HomIso (Ufirst cs χ F v D L)
          (F16.join (F16.join (simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWR.KR pres F π δ g))
            (crossC (TWM.swK χ F D Finset.univ L))) ∧
        TWC.cdim (Ufirst cs χ F v D L) =
          TWC.cdim (TWR.KR pres F π δ g) + (TWM.orbCount D (TWC.jSet χ F \ L) : ℤ) +
            (TWM.swK χ F D Finset.univ L : ℤ) ∧
        TWC.cdim (Ufirst cs χ F v D L) ≤ TWC.cdim (TWM.Ktw cs χ F v D)

end TWF

namespace TWJ

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

-- with its final newline)
/-- for every finite irreducible
Coxeter system `Q` with a bicolouring, `F ∈ {S, SR}`, `u ∈ Q` and every face `σ` of `K_Q(F, u)`: `σ` has at most `#J` atoms,
and if it has exactly `#J` atoms then `u² = 1`. -/
def LD1 : Prop :=
  ∀ (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G) (σ : Finset (F16.AtomOf (F16.CPFVtx Q.B))),
    σ ∈ F18.piece Q (some F) u 1 →
    σ.card ≤ (TWC.jSet Q.chi F).card ∧ (σ.card = (TWC.jSet Q.chi F).card → u * u = 1)

end TWJ

namespace TWK

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

-- with its final newline)
/-- for every finite irreducible Coxeter system `Q` with a bicolouring, `F ∈ {S, SR}` with
`#J ≤ 2` and `u ∈ Q`: `dim K_Q(F, u) ≤ 1`, and `dim K_Q(F, u) = 1` forces `u² = 1`. -/
def LD2 : Prop :=
  ∀ (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G), (TWC.jSet Q.chi F).card ≤ 2 →
    F1.dim (F18.piece Q (some F) u 1) ≤ 1 ∧
      (F1.dim (F18.piece Q (some F) u 1) = 1 → u * u = 1)

end TWK

namespace HXLD3

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def FixedOn (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b g : Q.G) (f : AtomOf (CPFVtx Q.B)) : Prop :=
  IsFFixed Q f ∧ ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {f}

/-- at an in-scope involution block with `dim E' = 1`, every sheet
carries exactly one F-fixed vertex, and it is old, or exactly two, and they are joined by an edge of `U_β`. -/
def LD3A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → u * u = 1 → L.card + 1 = Fintype.card Q.B → ∀ g ∈ F16.parabolic Q.cs ↑L,
      (∃ f, FixedOn Q F u L b g f ∧ (∀ D, FixedOn Q F u L b g D → D = f) ∧
        ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b) ∨
      (∃ f C, f ≠ C ∧ FixedOn Q F u L b g f ∧ FixedOn Q F u L b g C ∧
        (∀ D, FixedOn Q F u L b g D → D = f ∨ D = C) ∧ ({f, C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b)

/-- at an in-scope involution block with
`dim E' = 1`, if a sheet carries exactly two F-fixed vertices, one of them is old. -/
def LD3B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → u * u = 1 → L.card + 1 = Fintype.card Q.B → ∀ g ∈ F16.parabolic Q.cs ↑L,
      ∀ f C : AtomOf (CPFVtx Q.B), f ≠ C → FixedOn Q F u L b g f → FixedOn Q F u L b g C →
        (∀ D, FixedOn Q F u L b g D → D = f ∨ D = C) →
          ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b ∨
            ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b

/-- every vertex of `U_β` is joined by edges of `U_β` to an old vertex. -/
def LD3 : Prop :=
  ∀ Q : CoxFactor, CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → u * u = 1 → L.card + 1 = Fintype.card Q.B → VStarAt Q F u 1 L tb b

def LD3Glue : Prop := SheetPath → LD3A → LD3B → LD3

end HXLD3

namespace HXLD4

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def OldVertexAtF (Q : CoxFactor) (F : F16.Refl) : Prop :=
  CONV Q → ∀ (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    dim (piece Q (some F) u 1) = 1 →
      ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 →
        ¬ IsOrth Q F L z → NewFace Q F u 1 L tb b → VStarAt Q F u 1 L tb b

def OldVertexAt (Q : CoxFactor) : Prop :=
  CONV Q → ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    dim (piece Q (some F) u 1) = 1 →
      ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 →
        ¬ IsOrth Q F L z → NewFace Q F u 1 L tb b → VStarAt Q F u 1 L tb b

/-- if the colour class `J` of `F` has at most two nodes and the rank is at most four, the old-vertex law holds at `Q`
for this `F`. -/
def LD4 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl), (TWC.jSet Q.chi F).card ≤ 2 → Fintype.card Q.B ≤ 4 → OldVertexAtF Q F

def LD4Q : Prop :=
  ∀ Q : CoxFactor, (∀ c : Bool, (Finset.univ.filter fun i : Q.B => Q.chi.colour i = c).card ≤ 2) → Fintype.card Q.B ≤ 4 →
    OldVertexAt Q

/-- if `#J ≤ 2` and the rank is at most four, then at an in-scope block every
`z α_j`, `j ∈ J`, is a root of `Φ_L` (`α_J` lies in `V' = z⁻¹ V_L`; "J_out is empty"). -/
def LD4A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    (TWC.jSet Q.chi F).card ≤ 2 → Fintype.card Q.B ≤ 4 → InScopeV Q F u L tb b z →
      ∀ j, InJ Q F j → grp Q z (simpleRoot j) ∈ PhiL Q L

def LD4Glue : Prop := TWJ.LD1 → TWK.LD2 → HXLD3.LD3 → HXRF.Rank2Vac → LD4A → LD4

/-! ### Sanity lemmas (all proved): the copies against `ObetaVertex`, `InScopeV`, `InJ` -/

/-- `ObetaVertex` is `OldVertexAt` at every factor. -/
theorem obeta_iff : ObetaVertex ↔ ∀ Q, OldVertexAt Q := Iff.rfl

/-- `OldVertexAt` is `OldVertexAtF` for both `F`. -/
theorem oldVertexAt_iff (Q : CoxFactor) : OldVertexAt Q ↔ ∀ F, OldVertexAtF Q F :=
  ⟨fun h F hC => h hC F, fun h hC F => h F hC⟩

/-- `OldVertexAtF` over the in-scope blocks. -/
theorem oldVertexAtF_iff (Q : CoxFactor) (F : F16.Refl) : OldVertexAtF Q F ↔
    (CONV Q → ∀ (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z → VStarAt Q F u 1 L tb b) :=
  ⟨fun h hC u L tb b z hs => h hC u L hs.1 hs.2.1 hs.2.2.1 tb hs.2.2.2.1 b z hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
      hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2,
    fun h hC u L h1 h2 h3 tb h4 b z h5 h6 h7 h8 h9 => h hC u L tb b z ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

theorem mem_jSet (Q : CoxFactor) (F : F16.Refl) (j : Q.B) : j ∈ TWC.jSet Q.chi F ↔ InJ Q F j := by
  unfold TWC.jSet
  rw [Finset.mem_filter]
  cases F <;> simp [TWM.jcol, InJ]

theorem ld4Q_of_ld4 (h : LD4) : LD4Q := by
  intro Q hc hn
  refine (oldVertexAt_iff Q).2 fun F => h Q F ?_ hn
  cases F
  · refine le_trans (Finset.card_le_card fun j hj => ?_) (hc false)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_jSet Q F16.Refl.S j).1 hj⟩
  · refine le_trans (Finset.card_le_card fun j hj => ?_) (hc true)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_jSet Q F16.Refl.SR j).1 hj⟩

end HXLD4

namespace TWN

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open F18

/-- every Coxeter matrix entry lies in `{1, 2, 3, 4, 6}` (for a finite irreducible factor). -/
def IsCryst (Q : CoxFactor) : Prop :=
  ∀ i j : Q.B, Q.M i j = 1 ∨ Q.M i j = 2 ∨ Q.M i j = 3 ∨ Q.M i j = 4 ∨ Q.M i j = 6

-- with its final newline)
/-- Level 3 plan of record: a finite irreducible bicoloured factor `Q` that is not crystallographic
and has rank at least 3 has at most two nodes in every colour class and rank at most 4. -/
def LD5 : Prop :=
  ∀ Q : F18.CoxFactor, ¬ IsCryst Q → 3 ≤ Fintype.card Q.B →
    (∀ c : Bool, (Finset.univ.filter fun i : Q.B => Q.chi.colour i = c).card ≤ 2) ∧ Fintype.card Q.B ≤ 4

end TWN

set_option linter.all false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U01Aux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Part 1: Top Homology Freeness & Cone Vanishing -/

lemma free_top_homology {V : Type*} [LinearOrder V] (X : Finset (Finset V)) :
    Module.Free ℤ (homology X (dim X)) := by
  have hempty : IsEmpty (faces X (dim X + 1)) :=
    F40.Shared.isEmpty_faces_of_gt X (dim X + 1) (by omega)
  have hbd0 : bd X (dim X + 1) (dim X) = 0 := by
    ext x y
    exact isEmptyElim x
  have hrange : LinearMap.range (bd X (dim X + 1) (dim X)) = ⊥ := by
    rw [hbd0, LinearMap.range_zero]
  have hcomap : (LinearMap.range (bd X (dim X + 1) (dim X))).comap
      (LinearMap.ker (bd X (dim X) (dim X - 1))).subtype = ⊥ := by
    ext ⟨x, hx⟩
    simp [hrange]
  let e : homology X (dim X) ≃ₗ[ℤ] LinearMap.ker (bd X (dim X) (dim X - 1)) :=
    Submodule.quotEquivOfEqBot _ hcomap
  have : Module.Finite ℤ (LinearMap.ker (bd X (dim X) (dim X - 1))) := inferInstance
  have : Module.IsTorsionFree ℤ (LinearMap.ker (bd X (dim X) (dim X - 1))) := inferInstance
  have : Module.Free ℤ (LinearMap.ker (bd X (dim X) (dim X - 1))) :=
    Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv e.symm

lemma goodG_of_lowerVanishing {V : Type*} [LinearOrder V] {X : Finset (Finset V)}
    (h : LowerVanishing X) : GoodG X :=
  ⟨h, free_top_homology X⟩

lemma goodG_of_simpIso {V W : Type} [LinearOrder V] [LinearOrder W] {X : Finset (Finset V)}
    {Y : Finset (Finset W)} (hiso : SimpIso X Y) (hX : GoodG X) : GoodG Y :=
  goodG_of_lowerVanishing ((F11.simpIso_lowerVanishing X Y hiso).mp hX.1)

lemma sign_sq {V : Type*} [LinearOrder V] (s : Finset V) (v : V) :
    sign s v * sign s v = 1 := by
  unfold sign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma sign_insert_lt {V : Type*} [LinearOrder V] {t : Finset V} {u v₀ : V}
    (hu : u ∉ t) (_hv₀ : v₀ ∈ t) (huv : u < v₀) :
    sign (insert u t) u = sign (insert u (t.erase v₀)) u ∧
      sign (insert u t) v₀ = -sign t v₀ := by
  unfold sign
  have h1 : (insert u t).filter (fun x => x < u) =
      (insert u (t.erase v₀)).filter (fun x => x < u) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | hxt, hxu⟩
      · exact absurd hxu (lt_irrefl _)
      · exact ⟨Or.inr ⟨fun h => by rw [h] at hxu; exact absurd (huv.trans hxu) (lt_irrefl _), hxt⟩, hxu⟩
    · rintro ⟨rfl | ⟨_, hxt⟩, hxu⟩
      · exact absurd hxu (lt_irrefl _)
      · exact ⟨Or.inr hxt, hxu⟩
  have h2 : (insert u t).filter (fun x => x < v₀) =
      insert u (t.filter (fun x => x < v₀)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxt, hxv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxt, hxv⟩
    · rintro (rfl | ⟨hxt, hxv⟩)
      · exact ⟨Or.inl rfl, huv⟩
      · exact ⟨Or.inr hxt, hxv⟩
  have hu_not : u ∉ t.filter (fun x => x < v₀) := fun h => hu (Finset.mem_filter.mp h).1
  rw [h1, h2, Finset.card_insert_of_notMem hu_not, pow_succ]
  exact ⟨rfl, by ring⟩

lemma sign_insert_gt {V : Type*} [LinearOrder V] {t : Finset V} {u v₀ : V}
    (hu : u ∉ t) (hv₀ : v₀ ∈ t) (hvu : v₀ < u) :
    sign (insert u t) v₀ = sign t v₀ ∧
      sign (insert u t) u = -sign (insert u (t.erase v₀)) u := by
  unfold sign
  have h1 : (insert u t).filter (fun x => x < v₀) = t.filter (fun x => x < v₀) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxt, hxv⟩
      · exact absurd (hvu.trans hxv) (lt_irrefl _)
      · exact ⟨hxt, hxv⟩
    · rintro ⟨hxt, hxv⟩
      exact ⟨Or.inr hxt, hxv⟩
  have h2 : (insert u t).filter (fun x => x < u) =
      insert v₀ ((insert u (t.erase v₀)).filter (fun x => x < u)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | hxt, hxu⟩
      · exact absurd hxu (lt_irrefl _)
      · by_cases hxv : x = v₀
        · exact Or.inl hxv
        · exact Or.inr ⟨Or.inr ⟨hxv, hxt⟩, hxu⟩
    · rintro (rfl | ⟨rfl | ⟨_, hxt⟩, hxu⟩)
      · exact ⟨Or.inr hv₀, hvu⟩
      · exact absurd hxu (lt_irrefl _)
      · exact ⟨Or.inr hxt, hxu⟩
  have hv₀_not : v₀ ∉ (insert u (t.erase v₀)).filter (fun x => x < u) := by
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, not_and]
    intro h
    rcases h with h | h
    · exact absurd h hvu.ne
    · exact absurd rfl h.1
  rw [h1, h2, Finset.card_insert_of_notMem hv₀_not, pow_succ]
  exact ⟨rfl, by ring⟩

lemma bd_apply_eq_sum {V : Type*} [LinearOrder V] (S : Finset (Finset V)) (m n : ℤ)
    (c : Chains S m) (t : faces S n) :
    bd S m n c t = ∑ s : faces S m, ∑ u ∈ s.1,
      (if s.1.erase u = t.1 then sign s.1 u * c s else 0) := by
  unfold bd
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold bdMatrix
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

lemma erase_comm' {V : Type*} [DecidableEq V] (a : Finset V) (x y : V) :
    (a.erase x).erase y = (a.erase y).erase x := by
  ext z
  simp [and_left_comm]

lemma homology_subsingleton_of_cone {V : Type*} [LinearOrder V] (S : Finset (Finset V)) (v₀ : V)
    (hins : ∀ s ∈ S, insert v₀ s ∈ S) (hera : ∀ s ∈ S, s.erase v₀ ∈ S) (n : ℤ) :
    Subsingleton (homology S n) := by
  let hMap : Chains S n →ₗ[ℤ] Chains S (n + 1) :=
    { toFun := fun c s =>
        if hv : v₀ ∈ s.1 then
          have hs' : s.1.erase v₀ ∈ faces S n := by
            have hs := Finset.mem_filter.mp s.2
            have hcard : (s.1.erase v₀).card + 1 = s.1.card := Finset.card_erase_add_one hv
            exact Finset.mem_filter.mpr ⟨hera s.1 hs.1, by omega⟩
          sign s.1 v₀ * c ⟨s.1.erase v₀, hs'⟩
        else 0
      map_add' := fun c₁ c₂ => by
        ext s
        simp only [Pi.add_apply]
        split_ifs with hv
        · ring
        · rfl
      map_smul' := fun r c => by
        ext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hv
        · ring
        · simp }
  let hMapPrev : Chains S (n - 1) →ₗ[ℤ] Chains S n :=
    { toFun := fun c s =>
        if hv : v₀ ∈ s.1 then
          have hs' : s.1.erase v₀ ∈ faces S (n - 1) := by
            have hs := Finset.mem_filter.mp s.2
            have hcard : (s.1.erase v₀).card + 1 = s.1.card := Finset.card_erase_add_one hv
            exact Finset.mem_filter.mpr ⟨hera s.1 hs.1, by omega⟩
          sign s.1 v₀ * c ⟨s.1.erase v₀, hs'⟩
        else 0
      map_add' := fun c₁ c₂ => by
        ext s
        simp only [Pi.add_apply]
        split_ifs with hv
        · ring
        · rfl
      map_smul' := fun r c => by
        ext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hv
        · ring
        · simp }
  have hhom : ∀ (c : Chains S n) (t : faces S n),
      bd S (n + 1) n (hMap c) t + hMapPrev (bd S n (n - 1) c) t = c t := by
    intro c t
    have htS : t.1 ∈ S := (Finset.mem_filter.mp t.2).1
    have htn : (t.1.card : ℤ) = n + 1 := (Finset.mem_filter.mp t.2).2
    let g₁ : faces S (n + 1) → ℤ := fun s =>
      if hv : v₀ ∈ s.1 then
        have hs' : s.1.erase v₀ ∈ faces S n := by
          have hs := Finset.mem_filter.mp s.2
          have hcard : (s.1.erase v₀).card + 1 = s.1.card := Finset.card_erase_add_one hv
          exact Finset.mem_filter.mpr ⟨hera s.1 hs.1, by omega⟩
        (∑ u ∈ s.1, if s.1.erase u = t.1 then sign s.1 u * sign s.1 v₀ else 0) * c ⟨s.1.erase v₀, hs'⟩
      else 0
    have hbd_eq : bd S (n + 1) n (hMap c) t = ∑ s : faces S (n + 1), g₁ s := by
      rw [bd_apply_eq_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hMap, LinearMap.coe_mk, AddHom.coe_mk, g₁]
      split_ifs with hv
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      · simp
    let g₁' : faces S n → ℤ := fun s' =>
      if hv' : v₀ ∉ s'.1 then
        have hs : insert v₀ s'.1 ∈ faces S (n + 1) := by
          have hs' := Finset.mem_filter.mp s'.2
          have hcard : (insert v₀ s'.1).card = s'.1.card + 1 := Finset.card_insert_of_notMem hv'
          exact Finset.mem_filter.mpr ⟨hins s'.1 hs'.1, by omega⟩
        (∑ u ∈ insert v₀ s'.1, if (insert v₀ s'.1).erase u = t.1 then
          sign (insert v₀ s'.1) u * sign (insert v₀ s'.1) v₀ else 0) * c s'
      else 0
    have hbij_sum : ∑ s : faces S (n + 1), g₁ s = ∑ s' : faces S n, g₁' s' := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (faces S (n + 1))) (fun s => v₀ ∈ s.1)]
      have hzero : ∑ s ∈ Finset.univ.filter (fun s : faces S (n + 1) => ¬ v₀ ∈ s.1), g₁ s = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        have hnv : ¬ v₀ ∈ s.1 := (Finset.mem_filter.mp hs).2
        simp [g₁, hnv]
      rw [hzero, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (faces S n)) (fun s' => v₀ ∉ s'.1)]
      have hzero' : ∑ s' ∈ Finset.univ.filter (fun s' : faces S n => ¬ v₀ ∉ s'.1), g₁' s' = 0 := by
        apply Finset.sum_eq_zero
        intro s' hs'
        have hnv : ¬ v₀ ∉ s'.1 := (Finset.mem_filter.mp hs').2
        simp [g₁', hnv]
      rw [hzero', add_zero]
      refine Finset.sum_bij (fun s hs => ⟨s.1.erase v₀, by
        have h1 := Finset.mem_filter.mp s.2
        have hv : v₀ ∈ s.1 := (Finset.mem_filter.mp hs).2
        have hcard : (s.1.erase v₀).card + 1 = s.1.card := Finset.card_erase_add_one hv
        exact Finset.mem_filter.mpr ⟨hera s.1 h1.1, by omega⟩⟩) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.notMem_erase v₀ s.1⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hv₁ : v₀ ∈ s₁.1 := (Finset.mem_filter.mp hs₁).2
        have hv₂ : v₀ ∈ s₂.1 := (Finset.mem_filter.mp hs₂).2
        have heq1 : s₁.1.erase v₀ = s₂.1.erase v₀ := congrArg Subtype.val heq
        apply Subtype.ext
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq1]
      · intro s' hs'
        have hv' : v₀ ∉ s'.1 := (Finset.mem_filter.mp hs').2
        have hs_mem : insert v₀ s'.1 ∈ faces S (n + 1) := by
          have hs'm := Finset.mem_filter.mp s'.2
          have hcard : (insert v₀ s'.1).card = s'.1.card + 1 := Finset.card_insert_of_notMem hv'
          exact Finset.mem_filter.mpr ⟨hins s'.1 hs'm.1, by omega⟩
        refine ⟨⟨insert v₀ s'.1, hs_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v₀ s'.1⟩, ?_⟩
        apply Subtype.ext
        exact Finset.erase_insert hv'
      · intro s hs
        have hv : v₀ ∈ s.1 := (Finset.mem_filter.mp hs).2
        have hnv : v₀ ∉ s.1.erase v₀ := Finset.notMem_erase v₀ s.1
        simp only [g₁, g₁', dite_eq_left hv, dite_eq_left hnv]
        have hins_eq : insert v₀ (s.1.erase v₀) = s.1 := Finset.insert_erase hv
        simp only [hins_eq]
    rw [hbd_eq, hbij_sum]
    by_cases hv₀ : v₀ ∈ t.1
    · let g₂ : faces S n → ℤ := fun s' =>
        sign t.1 v₀ * (∑ u ∈ s'.1, if s'.1.erase u = t.1.erase v₀ then sign s'.1 u else 0) * c s'
      have hbd_eq2 : hMapPrev (bd S n (n - 1) c) t = ∑ s' : faces S n, g₂ s' := by
        simp only [hMapPrev, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hv₀]
        rw [bd_apply_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        simp only [g₂]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      rw [hbd_eq2, ← Finset.sum_add_distrib]
      have hpoint : ∀ s' : faces S n, g₁' s' + g₂ s' = if s' = t then c t else 0 := by
        intro s'
        by_cases hst : s' = t
        · rw [hst]
          have hnv : ¬ v₀ ∉ t.1 := not_not.mpr hv₀
          simp only [g₁', g₂, dite_eq_right hnv, zero_add]
          rw [ite_true]
          have hsum_t : (∑ u ∈ t.1, if t.1.erase u = t.1.erase v₀ then sign t.1 u else 0) = sign t.1 v₀ := by
            rw [Finset.sum_eq_single v₀]
            · simp
            · intro u hut huv
              rw [ite_eq_right]
              intro heq
              have h1 : insert u (t.1.erase u) = insert u (t.1.erase v₀) := by rw [heq]
              rw [Finset.insert_erase hut] at h1
              have hmem : v₀ ∈ insert u (t.1.erase v₀) := h1 ▸ hv₀
              rcases Finset.mem_insert.mp hmem with rfl | h2
              · exact huv rfl
              · exact Finset.notMem_erase v₀ t.1 h2
            · intro hnt; exact absurd hv₀ hnt
          rw [hsum_t]
          calc
            sign t.1 v₀ * sign t.1 v₀ * c t = (sign t.1 v₀ * sign t.1 v₀) * c t := by ring
            _ = 1 * c t := by rw [sign_sq]
            _ = c t := one_mul _
        · rw [ite_eq_right hst]
          by_cases hv' : v₀ ∈ s'.1
          · have hnv : ¬ v₀ ∉ s'.1 := not_not.mpr hv'
            simp only [g₁', g₂, dite_eq_right hnv, zero_add]
            have hsum0 : (∑ u ∈ s'.1, if s'.1.erase u = t.1.erase v₀ then sign s'.1 u else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro u hus'
              rw [ite_eq_right]
              intro heq
              by_cases huv : u = v₀
              · subst huv
                apply hst
                apply Subtype.ext
                rw [← Finset.insert_erase hv', ← Finset.insert_erase hv₀, heq]
              · have : v₀ ∈ s'.1.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv'⟩
                rw [heq] at this
                exact Finset.notMem_erase v₀ t.1 this
            rw [hsum0, mul_zero, zero_mul]
          · simp only [g₁', g₂, dite_eq_left hv']
            by_cases hex : ∃ u ∈ s'.1, s'.1.erase u = t.1.erase v₀
            · obtain ⟨u, hus', hu_eq⟩ := hex
              have huv₀ : u ≠ v₀ := fun h => hv' (h ▸ hus')
              have hut : u ∉ t.1 := by
                intro hut
                have : u ∈ t.1.erase v₀ := Finset.mem_erase.mpr ⟨huv₀, hut⟩
                rw [← hu_eq] at this
                exact Finset.notMem_erase u s'.1 this
              have hs_eq : s'.1 = insert u (t.1.erase v₀) := by
                rw [← hu_eq, Finset.insert_erase hus']
              have hins_eq : insert v₀ s'.1 = insert u t.1 := by
                rw [hs_eq]
                ext z
                simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | rfl | ⟨_, hzt⟩)
                  · exact Or.inr hv₀
                  · exact Or.inl rfl
                  · exact Or.inr hzt
                · rintro (rfl | hzt)
                  · exact Or.inr (Or.inl rfl)
                  · by_cases hzv : z = v₀
                    · exact Or.inl hzv
                    · exact Or.inr (Or.inr ⟨hzv, hzt⟩)
              have hsum1 : (∑ w ∈ insert v₀ s'.1, if (insert v₀ s'.1).erase w = t.1 then
                    sign (insert v₀ s'.1) w * sign (insert v₀ s'.1) v₀ else 0) =
                  sign (insert u t.1) u * sign (insert u t.1) v₀ := by
                rw [Finset.sum_eq_single u]
                · rw [hins_eq, Finset.erase_insert hut, ite_eq_left rfl]
                · intro w hws hwu
                  rw [ite_eq_right]
                  intro hweq
                  rw [hins_eq] at hweq
                  have hmem : u ∈ (insert u t.1).erase w :=
                    Finset.mem_erase.mpr ⟨hwu.symm, Finset.mem_insert_self u t.1⟩
                  rw [hweq] at hmem
                  exact hut hmem
                · intro hnu; exact absurd (Finset.mem_insert_of_mem hus') hnu
              have hsum2 : (∑ w ∈ s'.1, if s'.1.erase w = t.1.erase v₀ then sign s'.1 w else 0) =
                  sign (insert u (t.1.erase v₀)) u := by
                rw [Finset.sum_eq_single u]
                · rw [ite_eq_left hu_eq, hs_eq]
                · intro w hws' hwu
                  rw [ite_eq_right]
                  intro hweq
                  have hmem : u ∈ s'.1.erase w := Finset.mem_erase.mpr ⟨hwu.symm, hus'⟩
                  rw [hweq] at hmem
                  exact hut (Finset.erase_subset v₀ t.1 hmem)
                · intro hnu; exact absurd hus' hnu
              rw [hsum1, hsum2]
              rcases lt_trichotomy u v₀ with huv | rfl | hvu
              · obtain ⟨hs1, hs2⟩ := sign_insert_lt hut hv₀ huv
                rw [hs1, hs2]
                ring
              · exact absurd rfl huv₀
              · obtain ⟨hs1, hs2⟩ := sign_insert_gt hut hv₀ hvu
                rw [hs1, hs2]
                ring
            · push Not at hex
              have hsum1 : (∑ w ∈ insert v₀ s'.1, if (insert v₀ s'.1).erase w = t.1 then
                    sign (insert v₀ s'.1) w * sign (insert v₀ s'.1) v₀ else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro w hws
                rw [ite_eq_right]
                intro hweq
                have hwv : w ≠ v₀ := fun h => by
                  rw [h, Finset.erase_insert hv'] at hweq
                  exact hv' (hweq ▸ hv₀)
                have hws' : w ∈ s'.1 := (Finset.mem_insert.mp hws).resolve_left hwv
                apply hex w hws'
                rw [← hweq]
                exact ((erase_comm' (insert v₀ s'.1) w v₀).trans (congrArg (·.erase w) (Finset.erase_insert hv'))).symm
              have hsum2 : (∑ u ∈ s'.1, if s'.1.erase u = t.1.erase v₀ then sign s'.1 u else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro u hus'
                rw [ite_eq_right (hex u hus')]
              rw [hsum1, hsum2]
              ring
      simp only [hpoint, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    · simp only [hMapPrev, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hv₀, add_zero]
      have hpoint : ∀ s' : faces S n, g₁' s' = if s' = t then c t else 0 := by
        intro s'
        by_cases hst : s' = t
        · rw [hst]
          simp only [g₁', dite_eq_left hv₀]
          rw [ite_true]
          have hsum_t : (∑ u ∈ insert v₀ t.1, if (insert v₀ t.1).erase u = t.1 then
                sign (insert v₀ t.1) u * sign (insert v₀ t.1) v₀ else 0) = 1 := by
            rw [Finset.sum_eq_single v₀]
            · rw [Finset.erase_insert hv₀, ite_eq_left rfl, sign_sq]
            · intro u hut huv
              rw [ite_eq_right]
              intro heq
              have : v₀ ∈ (insert v₀ t.1).erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_insert_self v₀ t.1⟩
              rw [heq] at this
              exact hv₀ this
            · intro hnt; exact absurd (Finset.mem_insert_self v₀ t.1) hnt
          rw [hsum_t, one_mul]
        · rw [ite_eq_right hst]
          by_cases hv' : v₀ ∈ s'.1
          · simp [g₁', hv']
          · simp only [g₁', dite_eq_left hv']
            have hsum0 : (∑ u ∈ insert v₀ s'.1, if (insert v₀ s'.1).erase u = t.1 then
                  sign (insert v₀ s'.1) u * sign (insert v₀ s'.1) v₀ else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro u hus
              rw [ite_eq_right]
              intro heq
              have huv₀ : u = v₀ := by
                by_contra hne
                have : v₀ ∈ (insert v₀ s'.1).erase u := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_insert_self v₀ s'.1⟩
                rw [heq] at this
                exact hv₀ this
              subst huv₀
              rw [Finset.erase_insert hv'] at heq
              exact hst (Subtype.ext heq)
            rw [hsum0, zero_mul]
      simp only [hpoint, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with | _ a =>
  induction b using Submodule.Quotient.induction_on with | _ b =>
  have hsub : ∀ x, ∀ hx : x ∈ LinearMap.ker (bd S n (n - 1)),
      (Submodule.Quotient.mk ⟨x, hx⟩ : homology S n) = 0 := by
    intro x hx
    rw [Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨hMap x, ?_⟩
    ext t
    have h1 := hhom x t
    have hx0 : bd S n (n - 1) x = 0 := hx
    rw [hx0, map_zero, Pi.zero_apply, add_zero] at h1
    exact h1
  rw [hsub a.1 a.2, hsub b.1 b.2]

lemma lowerVanishing_powerset {V : Type*} [LinearOrder V] (F : Finset V) (hF : F.Nonempty) :
    LowerVanishing F.powerset := by
  obtain ⟨v₀, hv₀⟩ := hF
  intro i _
  refine homology_subsingleton_of_cone F.powerset v₀ ?_ ?_ i
  · intro s hs
    rw [Finset.mem_powerset] at hs ⊢
    exact Finset.insert_subset_iff.mpr ⟨hv₀, hs⟩
  · intro s hs
    rw [Finset.mem_powerset] at hs ⊢
    exact (Finset.erase_subset v₀ s).trans hs

/-! ## Part 2: Conjugation Isomorphisms of `orbitC` -/

lemma subset_verts_of_mem {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} (hY : IsComplex Y)
    {s : Finset V} (hs : s ∈ Y) : s ⊆ verts Y := by
  intro v hv
  rw [verts, Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.mpr ⟨s, hs, hv⟩, hY.2 s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩

lemma orbitC_simpIso_of_conj {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y)
    (T₁ T₂ φ : V → V) (hφ : IsSimpAut Y φ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hcomm : ∀ v ∈ verts Y, φ (T₁ v) = T₂ (φ v)) :
    SimpIso (orbitC Y T₁) (orbitC Y T₂) := by
  have hbij := hφ.1
  let ψ : V → V := fun w =>
    if hw : w ∈ (verts Y : Set V) then Classical.choose (hbij.2.2 hw) else w
  have hψ_maps : Set.MapsTo ψ ↑(verts Y) ↑(verts Y) := by
    intro w hw
    simp only [ψ, dite_eq_left hw]
    exact (Classical.choose_spec (hbij.2.2 hw)).1
  have hφψ : ∀ w ∈ verts Y, φ (ψ w) = w := by
    intro w hw
    have hw' : w ∈ (verts Y : Set V) := hw
    simp only [ψ, dite_eq_left hw']
    exact (Classical.choose_spec (hbij.2.2 hw')).2
  have hψφ : ∀ v ∈ verts Y, ψ (φ v) = v := fun v hv =>
    hbij.2.1 (hψ_maps (hbij.1 hv)) hv (hφψ (φ v) (hbij.1 hv))
  have himg_ψφ : ∀ s : Finset V, s ⊆ verts Y → (s.image φ).image ψ = s := by
    intro s hs
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hψφ u (hs hu)]
    · intro hv
      exact ⟨φ v, ⟨v, hv, rfl⟩, hψφ v (hs hv)⟩
  have himg_φψ : ∀ t : Finset V, t ⊆ verts Y → (t.image ψ).image φ = t := by
    intro t ht
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hφψ u (ht hu)]
    · intro hw
      exact ⟨ψ w, ⟨w, hw, rfl⟩, hφψ w (ht hw)⟩
  have hψ_face : ∀ t : Finset V, t ⊆ verts Y → (t ∈ Y ↔ t.image ψ ∈ Y) := by
    intro t ht
    have hsub : t.image ψ ⊆ verts Y := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact hψ_maps (ht hw)
    rw [hφ.2 (t.image ψ) hsub, himg_φψ t ht]
  have hcomm_ψ : ∀ w ∈ verts Y, T₂ w ∈ verts Y → ψ (T₂ w) = T₁ (ψ w) := by
    intro w hw hT₂w
    have hψw : ψ w ∈ verts Y := hψ_maps hw
    rw [← hψφ (T₁ (ψ w)) (hT₁ (ψ w) hψw), hcomm (ψ w) hψw, hφψ w hw]
  have hatom_fwd : ∀ a ∈ atoms Y T₁, a.image φ ∈ atoms Y T₂ := by
    intro a ha
    have ha_spec := atoms_spec Y T₁ a ha
    have ha_sub : a ⊆ verts Y := subset_verts_of_mem hY ha_spec.1
    rw [atoms, Finset.mem_filter]
    refine ⟨(hφ.2 a ha_sub).mp ha_spec.1, ha_spec.2.1.image φ, ?_, ?_⟩
    · ext w
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
        rw [← hcomm v (ha_sub hv)]
        refine ⟨T₁ v, ?_, rfl⟩
        rw [← ha_spec.2.2]
        exact Finset.mem_image_of_mem T₁ hv
      · rintro ⟨v, hv, rfl⟩
        have hv' : v ∈ a.image T₁ := ha_spec.2.2.symm ▸ hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv'
        exact ⟨φ u, ⟨u, hu, rfl⟩, (hcomm u (ha_sub hu)).symm⟩
    · intro t ht hta htne htT₂
      have ht_sub : t ⊆ verts Y := subset_verts_of_mem hY ht
      have hψt_sub : t.image ψ ⊆ a := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hta hw)
        rwa [hψφ u (ha_sub hu)]
      have hψt_T₁ : (t.image ψ).image T₁ = t.image ψ := by
        ext v
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
          have hwT₂ : T₂ w ∈ t := htT₂ ▸ Finset.mem_image_of_mem T₂ hw
          exact ⟨T₂ w, hwT₂, hcomm_ψ w (ht_sub hw) (ht_sub hwT₂)⟩
        · rintro ⟨w, hw, rfl⟩
          have hw' : w ∈ t.image T₂ := htT₂.symm ▸ hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
          exact ⟨ψ u, ⟨u, hu, rfl⟩, (hcomm_ψ u (ht_sub hu) (ht_sub hw)).symm⟩
      have ha_min := (Finset.mem_filter.mp ha).2.2.2 (t.image ψ) ((hψ_face t ht_sub).mp ht)
        hψt_sub (htne.image ψ) hψt_T₁
      rw [← himg_φψ t ht_sub, ha_min]
  have hatom_bwd : ∀ b ∈ atoms Y T₂, b.image ψ ∈ atoms Y T₁ := by
    intro b hb
    have hb_spec := atoms_spec Y T₂ b hb
    have hb_sub : b ⊆ verts Y := subset_verts_of_mem hY hb_spec.1
    rw [atoms, Finset.mem_filter]
    refine ⟨(hψ_face b hb_sub).mp hb_spec.1, hb_spec.2.1.image ψ, ?_, ?_⟩
    · ext v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
        have hwT₂ : T₂ w ∈ b := hb_spec.2.2 ▸ Finset.mem_image_of_mem T₂ hw
        exact ⟨T₂ w, hwT₂, hcomm_ψ w (hb_sub hw) (hb_sub hwT₂)⟩
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ b.image T₂ := hb_spec.2.2.symm ▸ hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
        exact ⟨ψ u, ⟨u, hu, rfl⟩, (hcomm_ψ u (hb_sub hu) (hb_sub hw)).symm⟩
    · intro s hs hsb hsne hsT₁
      have hs_sub : s ⊆ verts Y := subset_verts_of_mem hY hs
      have hφs_sub : s.image φ ⊆ b := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hsb hv)
        rwa [hφψ u (hb_sub hu)]
      have hφs_T₂ : (s.image φ).image T₂ = s.image φ := by
        ext w
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
          rw [← hcomm v (hs_sub hv)]
          exact ⟨T₁ v, hsT₁ ▸ Finset.mem_image_of_mem T₁ hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          have hv' : v ∈ s.image T₁ := hsT₁.symm ▸ hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv'
          exact ⟨φ u, ⟨u, hu, rfl⟩, (hcomm u (hs_sub hu)).symm⟩
      have hb_min := (Finset.mem_filter.mp hb).2.2.2 (s.image φ) ((hφ.2 s hs_sub).mp hs)
        hφs_sub (hsne.image φ) hφs_T₂
      rw [← himg_ψφ s hs_sub, hb_min]
  have hmem_v1 : ∀ A : AtomOf V, A ∈ verts (orbitC Y T₁) ↔ A.val ∈ atoms Y T₁ := by
    intro A
    rw [verts_orbitC, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro ha; exact ⟨A.val, ha, by cases A; rfl⟩
  have hmem_v2 : ∀ B : AtomOf V, B ∈ verts (orbitC Y T₂) ↔ B.val ∈ atoms Y T₂ := by
    intro B
    rw [verts_orbitC, Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro hb; exact ⟨B.val, hb, by cases B; rfl⟩
  let toFun : verts (orbitC Y T₁) → verts (orbitC Y T₂) := fun A =>
    ⟨AtomOf.mk (A.1.val.image φ), (hmem_v2 _).mpr (hatom_fwd A.1.val ((hmem_v1 A.1).mp A.2))⟩
  let invFun : verts (orbitC Y T₂) → verts (orbitC Y T₁) := fun B =>
    ⟨AtomOf.mk (B.1.val.image ψ), (hmem_v1 _).mpr (hatom_bwd B.1.val ((hmem_v2 B.1).mp B.2))⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro A
    apply Subtype.ext
    rcases A with ⟨⟨val⟩, hA⟩
    exact congrArg AtomOf.mk (himg_ψφ val (subset_verts_of_mem hY (atoms_spec Y T₁ val ((hmem_v1 ⟨val⟩).mp hA)).1))
  have hright : Function.RightInverse invFun toFun := by
    intro B
    apply Subtype.ext
    rcases B with ⟨⟨val⟩, hB⟩
    exact congrArg AtomOf.mk (himg_φψ val (subset_verts_of_mem hY (atoms_spec Y T₂ val ((hmem_v2 ⟨val⟩).mp hB)).1))
  let e : verts (orbitC Y T₁) ≃ verts (orbitC Y T₂) := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro s hs A hA
    have hs_sub : s ⊆ (atoms Y T₁).map (AtomOf.emb V) := by
      rw [orbitC, Finset.mem_filter, Finset.mem_powerset] at hs
      exact hs.1
    rw [verts_orbitC]
    exact hs_sub hA
  · intro t ht B hB
    have ht_sub : t ⊆ (atoms Y T₂).map (AtomOf.emb V) := by
      rw [orbitC, Finset.mem_filter, Finset.mem_powerset] at ht
      exact ht.1
    rw [verts_orbitC]
    exact ht_sub hB
  · intro s
    let s1 : Finset (AtomOf V) := s.map (Function.Embedding.subtype (· ∈ verts (orbitC Y T₁)))
    let s2 : Finset (AtomOf V) := (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts (orbitC Y T₂)))
    have hs1_sub : s1 ⊆ (atoms Y T₁).map (AtomOf.emb V) := by
      intro A hA
      rw [← verts_orbitC]
      obtain ⟨A', _, rfl⟩ := Finset.mem_map.mp hA
      exact A'.2
    have hs2_sub : s2 ⊆ (atoms Y T₂).map (AtomOf.emb V) := by
      intro B hB
      rw [← verts_orbitC]
      obtain ⟨B', _, rfl⟩ := Finset.mem_map.mp hB
      exact B'.2
    have hunion1 : s1.biUnion AtomOf.val ⊆ verts Y := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨A, hA, hvA⟩ := hv
      have hAa := (hmem_v1 A).mp (verts_orbitC Y T₁ ▸ hs1_sub hA)
      exact subset_verts_of_mem hY (atoms_spec Y T₁ A.val hAa).1 hvA
    have hunion2 : s2.biUnion AtomOf.val = (s1.biUnion AtomOf.val).image φ := by
      ext w
      simp only [s1, s2, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coe_subtype,
        Equiv.toEmbedding_apply, Finset.mem_image]
      constructor
      · rintro ⟨B, ⟨B', ⟨A, hA, rfl⟩, rfl⟩, hwB⟩
        change w ∈ A.1.val.image φ at hwB
        obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hwB
        exact ⟨v, ⟨A.1, ⟨A, hA, rfl⟩, hvA⟩, rfl⟩
      · rintro ⟨v, ⟨A, ⟨A', hA', rfl⟩, hvA⟩, rfl⟩
        exact ⟨(e A').1, ⟨e A', ⟨A', hA', rfl⟩, rfl⟩, Finset.mem_image_of_mem φ hvA⟩
    simp only [orbitC, Finset.mem_filter, Finset.mem_powerset]
    change (s1 ⊆ (atoms Y T₁).map (AtomOf.emb V) ∧ s1.biUnion AtomOf.val ∈ Y) ↔
      (s2 ⊆ (atoms Y T₂).map (AtomOf.emb V) ∧ s2.biUnion AtomOf.val ∈ Y)
    rw [hunion2, ← hφ.2 (s1.biUnion AtomOf.val) hunion1]
    exact ⟨fun ⟨_, h⟩ => ⟨hs2_sub, h⟩, fun ⟨_, h⟩ => ⟨hs1_sub, h⟩⟩

lemma act_mem_verts_cpf (Q : CoxFactor) (g : Q.G) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : act Q.cs g v ∈ verts (cpf Q.cs Q.chi) := by
  have hsing : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hv).2
  have himg := act_mem_cpf Q.cs Q.chi {v} hsing g
  rw [Finset.image_singleton] at himg
  rw [verts, Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.mpr ⟨{act Q.cs g v}, himg, Finset.mem_singleton_self _⟩, himg⟩

lemma act_isSimpAut_cpf (Q : CoxFactor) (g : Q.G) :
    IsSimpAut (cpf Q.cs Q.chi) (act Q.cs g) := by
  have hmul : ∀ a b x, act Q.cs a (act Q.cs b x) = act Q.cs (a * b) x := by
    intro a b x
    simp [act, map_mul, Module.End.mul_apply]
  have hone : ∀ x, act Q.cs 1 x = x := by
    intro x
    simp [act, map_one, Module.End.one_apply]
  refine ⟨⟨fun v hv => act_mem_verts_cpf Q g hv, ?_, ?_⟩, ?_⟩
  · intro v₁ _ v₂ _ heq
    have := congrArg (act Q.cs g⁻¹) heq
    simpa [hmul, hone] using this
  · intro w hw
    refine ⟨act Q.cs g⁻¹ w, act_mem_verts_cpf Q g⁻¹ hw, ?_⟩
    simp [hmul, hone]
  · intro s _
    constructor
    · intro hs
      exact act_mem_cpf Q.cs Q.chi s hs g
    · intro hs
      have h1 := act_mem_cpf Q.cs Q.chi (s.image (act Q.cs g)) hs g⁻¹
      have h2 : (s.image (act Q.cs g)).image (act Q.cs g⁻¹) = s := by
        ext x
        simp [hmul, hone]
      rwa [h2] at h1

lemma dact_one_eq_id {B : Type} (v : CPFVtx B) : dact (1 : Equiv.Perm B) v = v := by
  cases v
  simp [dact, Equiv.Perm.one_apply]

lemma piece_simpIso_conj (Q : CoxFactor) (F : F16.Refl) (u t : Q.G) :
    SimpIso (piece Q (some F) (t * u * t⁻¹) 1) (piece Q (some F) u 1) := by
  have hjv := F44.jvtgt Q F
  refine orbitC_simpIso_of_conj (cpf Q.cs Q.chi) (cpf_isComplex Q.cs Q.chi)
    (pieceT Q (some F) (t * u * t⁻¹) 1) (pieceT Q (some F) u 1) (act Q.cs t⁻¹)
    (act_isSimpAut_cpf Q t⁻¹) ?_ ?_
  · intro v hv
    simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
    have hact1 := act_mem_verts_cpf Q (t * u * t⁻¹) hv
    exact hjv.1.1.1 hact1
  · intro v hv
    simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
    have hact1 := act_mem_verts_cpf Q (t * u * t⁻¹) hv
    rw [← hjv.2.1 t⁻¹ _ hact1]
    congr 1
    simp only [act, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group

/-! ## Part 3: Reduction of `FixTriv Q u 1 1` to twisted `FixTriv ... (-1)` -/

noncomputable def oppPerm (Q : CoxFactor) : Equiv.Perm Q.B :=
  (F9.opp_univ_involutive Q.cs).1.toPerm (F16.opp Q.cs Set.univ)

lemma oppPerm_apply (Q : CoxFactor) (i : Q.B) : oppPerm Q i = F16.opp Q.cs Set.univ i :=
  rfl

lemma longest_mul_self16 (Q : CoxFactor) :
    longest Q.cs Set.univ * longest Q.cs Set.univ = 1 :=
  F9.Glue.longest_mul_self Q.cs

lemma longest_inv16 (Q : CoxFactor) :
    (longest Q.cs Set.univ)⁻¹ = longest Q.cs Set.univ :=
  F9.Glue.longest_inv Q.cs

lemma longest_simpleRoot16 (Q : CoxFactor) (i : Q.B) :
    grp Q (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot (oppPerm Q i) :=
  F9.longest_simpleRoot Q.cs i

lemma opp_conj_simple16 (Q : CoxFactor) (i : Q.B) :
    longest Q.cs Set.univ * Q.cs.simple i * longest Q.cs Set.univ = Q.cs.simple (oppPerm Q i) :=
  (F9.Glue.opp_univ_spec Q.cs).2.1 i

lemma Fx_S (Q : CoxFactor) : Fx Q.chi Refl.S = Sx Q.chi := rfl
lemma Fx_SR (Q : CoxFactor) : Fx Q.chi Refl.SR = SRx Q.chi := rfl

lemma isColDiag_oppPerm (Q : CoxFactor) (heven : Even Q.chi.order) :
    IsColDiag Q (oppPerm Q) ∧ oppPerm Q * oppPerm Q = 1 := by
  have hopp := F9.opp_univ_involutive Q.cs
  have hcc := (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1.mp heven
  refine ⟨⟨fun i i' => hopp.2 i i', fun i => hcc i⟩, ?_⟩
  ext i
  exact hopp.1 i

lemma dlin_simpleRoot (Q : CoxFactor) (δ : Equiv.Perm Q.B) (i : Q.B) :
    dlin Q δ (simpleRoot i) = simpleRoot (δ i) := by
  simp [dlin, simpleRoot, Finsupp.lmapDomain_apply]

lemma grp_longest_comp_dlin_opp (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    grp Q (longest Q.cs Set.univ) (dlin Q (oppPerm Q) x) = -x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single i r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    have h1 : dlin Q (oppPerm Q) (Finsupp.single i (1 : ℝ)) = simpleRoot (oppPerm Q i) :=
      dlin_simpleRoot Q (oppPerm Q) i
    rw [h1]
    have h2 : grp Q (longest Q.cs Set.univ) (simpleRoot (oppPerm Q i)) =
        -simpleRoot (oppPerm Q (oppPerm Q i)) :=
      longest_simpleRoot16 Q (oppPerm Q i)
    have hopp2 : oppPerm Q (oppPerm Q i) = i := (F9.opp_univ_involutive Q.cs).1 i
    rw [h2, hopp2]
    simp [simpleRoot]

lemma Rx_mem_verts_cpf (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi v ∈ verts (cpf Q.cs Q.chi) := by
  have hsing : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hv).2
  have hv_apos : v.root ∈ aPos Q.cs := ((F16.singleton_mem_cpf Q.cs Q.chi v).mp hsing).1
  have hR_apos : Rphi Q.chi v.root ∈ aPos Q.cs :=
    (F49.BaseApi.tau_aPos16 Q.cs Q.chi).2.1 hv_apos
  have hsingR : ({Rx Q.chi v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := by
    rw [F16.singleton_mem_cpf]
    exact ⟨hR_apos, chooseU Q.chi v.root v.pt * kappa Q.chi v.root, rfl⟩
  rw [verts, Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.mpr ⟨{Rx Q.chi v}, hsingR, Finset.mem_singleton_self _⟩, hsingR⟩

lemma Rx_eq_Sx_SRx (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi v = Sx Q.chi (SRx Q.chi v) := by
  have hS := (F44.jvtgt Q Refl.S).2.2 (Rx Q.chi v) (Rx_mem_verts_cpf Q hv)
  exact hS.symm

lemma Rx_pow_mem_verts_cpf (Q : CoxFactor) :
    ∀ m, ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[m] v ∈ verts (cpf Q.cs Q.chi)
  | 0, _, hv => hv
  | m + 1, v, hv => by
    rw [Function.iterate_succ_apply']
    exact Rx_mem_verts_cpf Q (Rx_pow_mem_verts_cpf Q m v hv)

lemma Rx_isSimpAut (Q : CoxFactor) : IsSimpAut (cpf Q.cs Q.chi) (Rx Q.chi) := by
  have hS := F44.jvtgt Q Refl.S
  have hSR := F44.jvtgt Q Refl.SR
  have hSR_mem : ∀ v ∈ verts (cpf Q.cs Q.chi), SRx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
    fun v hv => hSR.1.1.1 hv
  have hS_mem : ∀ v ∈ verts (cpf Q.cs Q.chi), Sx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
    fun v hv => hS.1.1.1 hv
  refine ⟨⟨fun v hv => Rx_mem_verts_cpf Q hv, ?_, ?_⟩, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := congrArg (fun x => SRx Q.chi (Sx Q.chi x)) heq
    change SRx Q.chi (Sx Q.chi (Rx Q.chi v₁)) = SRx Q.chi (Sx Q.chi (Rx Q.chi v₂)) at h1
    rw [Rx_eq_Sx_SRx Q hv₁, Rx_eq_Sx_SRx Q hv₂] at h1
    have hS1 : Sx Q.chi (Sx Q.chi (SRx Q.chi v₁)) = SRx Q.chi v₁ := hS.2.2 _ (hSR_mem _ hv₁)
    have hS2 : Sx Q.chi (Sx Q.chi (SRx Q.chi v₂)) = SRx Q.chi v₂ := hS.2.2 _ (hSR_mem _ hv₂)
    have hSR1 : SRx Q.chi (SRx Q.chi v₁) = v₁ := hSR.2.2 _ hv₁
    have hSR2 : SRx Q.chi (SRx Q.chi v₂) = v₂ := hSR.2.2 _ hv₂
    rw [hS1, hS2, hSR1, hSR2] at h1
    exact h1
  · intro w hw
    refine ⟨SRx Q.chi (Sx Q.chi w), hSR_mem _ (hS_mem _ hw), ?_⟩
    rw [Rx_eq_Sx_SRx Q (hSR_mem _ (hS_mem _ hw))]
    have hSR1 : SRx Q.chi (SRx Q.chi (Sx Q.chi w)) = Sx Q.chi w := hSR.2.2 _ (hS_mem _ hw)
    have hS1 : Sx Q.chi (Sx Q.chi w) = w := hS.2.2 _ hw
    rw [hSR1, hS1]
  · intro s hs
    have himg : s.image (Rx Q.chi) = (s.image (SRx Q.chi)).image (Sx Q.chi) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun v hv => ?_
      exact Rx_eq_Sx_SRx Q (hs hv)
    have hsSR : s.image (SRx Q.chi) ⊆ verts (cpf Q.cs Q.chi) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact hSR_mem v (hs hv)
    rw [himg, ← Fx_S Q, ← hS.1.2 (s.image (SRx Q.chi)) hsSR, ← Fx_SR Q, ← hSR.1.2 s hs]

lemma Rx_pow_isSimpAut (Q : CoxFactor) (m : ℕ) :
    IsSimpAut (cpf Q.cs Q.chi) (Rx Q.chi)^[m] := by
  induction m with
  | zero =>
    refine ⟨Set.bijOn_id _, fun s _ => by simp⟩
  | succ m ih =>
    have hR := Rx_isSimpAut Q
    refine ⟨?_, ?_⟩
    · have hfn : (Rx Q.chi)^[m + 1] = Rx Q.chi ∘ (Rx Q.chi)^[m] := by
        ext v; exact Function.iterate_succ_apply' _ _ _
      rw [hfn]
      exact hR.1.comp ih.1
    · intro s hs
      have hfn : s.image (Rx Q.chi)^[m + 1] = (s.image (Rx Q.chi)^[m]).image (Rx Q.chi) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun v _ => Function.iterate_succ_apply' _ _ _
      have hs' : s.image (Rx Q.chi)^[m] ⊆ verts (cpf Q.cs Q.chi) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        exact ih.1.1 (hs hv)
      rw [hfn, ← hR.2 _ hs', ← ih.2 s hs]

lemma Rx_pow_comm_act (Q : CoxFactor) (m : ℕ) (g : Q.G) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      (Rx Q.chi)^[m] (act Q.cs g v) = act Q.cs g ((Rx Q.chi)^[m] v) := by
  have hR1 : ∀ v ∈ verts (cpf Q.cs Q.chi), Rx Q.chi (act Q.cs g v) = act Q.cs g (Rx Q.chi v) := by
    intro v hv
    have hg := act_mem_verts_cpf Q g hv
    rw [Rx_eq_Sx_SRx Q hg, Rx_eq_Sx_SRx Q hv]
    have hSR : SRx Q.chi (act Q.cs g v) = act Q.cs g (SRx Q.chi v) :=
      (F44.jvtgt Q Refl.SR).2.1 g v hv
    have hS : Sx Q.chi (act Q.cs g (SRx Q.chi v)) = act Q.cs g (Sx Q.chi (SRx Q.chi v)) :=
      (F44.jvtgt Q Refl.S).2.1 g (SRx Q.chi v) ((F44.jvtgt Q Refl.SR).1.1.1 hv)
    rw [hSR, hS]
  induction m with
  | zero => intro v _; rfl
  | succ m ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih v hv, hR1 _ (Rx_pow_mem_verts_cpf Q m v hv)]

lemma Rx_iterate_intertwine (Q : CoxFactor) (m : ℕ) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      (Rx Q.chi)^[m] (Sx Q.chi v) = Sx Q.chi ((SRx Q.chi ∘ Sx Q.chi)^[m] v) ∧
      (Rx Q.chi)^[m] (SRx Q.chi v) = SRx Q.chi ((SRx Q.chi ∘ Sx Q.chi)^[m] v) := by
  have hS := F44.jvtgt Q Refl.S
  have hSR := F44.jvtgt Q Refl.SR
  have h1 : ∀ w ∈ verts (cpf Q.cs Q.chi),
      Rx Q.chi (Sx Q.chi w) = Sx Q.chi (SRx Q.chi (Sx Q.chi w)) ∧
      Rx Q.chi (SRx Q.chi w) = SRx Q.chi (SRx Q.chi (Sx Q.chi w)) := by
    intro w hw
    have hSw : Sx Q.chi w ∈ verts (cpf Q.cs Q.chi) := hS.1.1.1 hw
    have hSRw : SRx Q.chi w ∈ verts (cpf Q.cs Q.chi) := hSR.1.1.1 hw
    constructor
    · rw [Rx_eq_Sx_SRx Q hSw]
    · rw [Rx_eq_Sx_SRx Q hSRw]
      have hSR1 : SRx Q.chi (SRx Q.chi w) = w := hSR.2.2 w hw
      have hSR2 : SRx Q.chi (SRx Q.chi (Sx Q.chi w)) = Sx Q.chi w := hSR.2.2 _ hSw
      rw [hSR1, hSR2]
  have hinv_mem : ∀ k, ∀ v ∈ verts (cpf Q.cs Q.chi),
      (SRx Q.chi ∘ Sx Q.chi)^[k] v ∈ verts (cpf Q.cs Q.chi) := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact hSR.1.1.1 (hS.1.1.1 (ih v hv))
  induction m with
  | zero => intro v _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro v hv
    have hm_mem := hinv_mem m v hv
    obtain ⟨ihS, ihSR⟩ := ih v hv
    constructor
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihS, (h1 _ hm_mem).1]
      rfl
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihSR, (h1 _ hm_mem).2]
      rfl

lemma thetaV_eq_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (x : Q.B →₀ ℝ) :
    F20.thetaV δ x = dlin Q δ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i r =>
    ext k
    rw [← Finsupp.smul_single_one, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    congr 1
    rw [dlin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      ← Equiv.apply_symm_apply δ k, F20.Glue.thetaV_apply]
    simp only [Finsupp.single_apply, Equiv.eq_symm_apply, Equiv.apply_symm_apply]

lemma Rphi_comm_dlin_opp (Q : CoxFactor) (heven : Even Q.chi.order) (a : Q.B →₀ ℝ) :
    dlin Q (oppPerm Q) (Rphi Q.chi a) = Rphi Q.chi (dlin Q (oppPerm Q) a) := by
  have hcol := isColDiag_oppPerm Q heven
  have h1 := ((F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) (oppPerm Q) hcol.1.1 hcol.1.2).2.2.2 a).2.1
  rwa [thetaV_eq_dlin, thetaV_eq_dlin] at h1

lemma lev_mem_aPos (Q : CoxFactor) (hL1 : F44.LevelsL1 Q.chi) {i : ℕ} (hi : i ≤ Q.chi.order + 1)
    {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi i) : a ∈ aPos Q.cs :=
  hL1.1 i hi ha

lemma Rphi_iter_mem_lev (Q : CoxFactor) (hL1 : F44.LevelsL1 Q.chi) :
    ∀ k i, i + 2 * k ≤ Q.chi.order + 1 → ∀ a ∈ lev Q.chi i,
      (Rphi Q.chi)^[k] a ∈ lev Q.chi (i + 2 * k)
  | 0, _, _, _, ha => ha
  | k + 1, i, hik, a, ha => by
    have hik0 : i + 2 * k ≤ Q.chi.order + 1 := by omega
    have ih := Rphi_iter_mem_lev Q hL1 k i hik0 a ha
    have himg := hL1.2.2 (i + 2 * k) hik0
    have hmod : (i + 2 * k + 2) % (Q.chi.order + 2) = i + 2 * (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      ring
    rw [hmod] at himg
    rw [Function.iterate_succ_apply', ← himg]
    exact Set.mem_image_of_mem _ ih

lemma Rphi_eq_grp_of_mem_lev_lt (Q : CoxFactor) (hL1 : F44.LevelsL1 Q.chi) {i : ℕ}
    (hi : i < Q.chi.order) {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi i) :
    Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a := by
  have ha_pos : a ∈ aPos Q.cs := hL1.1 i (by omega) ha
  obtain ⟨j, ⟨_, hjmem⟩, hjuniq⟩ := hL1.2.1 a ha_pos
  have hij : i = j := hjuniq i ⟨by omega, ha⟩
  subst hij
  obtain ⟨htop_w, htop_b⟩ := F44.top_levels Q.cs Q.chi hL1
  have hne1 : ¬ ∃ k, Q.chi.colour k = false ∧ a = simpleRoot k := by
    intro hk
    have ha_h : a ∈ lev Q.chi Q.chi.order := htop_w.symm ▸ hk
    have heq := hjuniq Q.chi.order ⟨by omega, ha_h⟩
    omega
  have hne2 : ¬ ∃ k, Q.chi.colour k = true ∧ a = -simpleRoot k := by
    intro hk
    have ha_h1 : a ∈ lev Q.chi (Q.chi.order + 1) := htop_b.symm ▸ hk
    have heq := hjuniq (Q.chi.order + 1) ⟨le_rfl, ha_h1⟩
    omega
  unfold Rphi
  rw [ite_eq_right hne1, ite_eq_right hne2]
  rfl

lemma Rphi_pow_half_succ_base (Q : CoxFactor) (heven : Even Q.chi.order) :
    ∀ a ∈ lev Q.chi 0 ∪ lev Q.chi 1,
      (Rphi Q.chi)^[(Q.chi.order + 2) / 2] a = dlin Q (oppPerm Q) a := by
  have hL1 := F44.levels_L1 Q
  have ⟨m, hm⟩ := heven
  have hord : Q.chi.order = 2 * m := by omega
  have hr : (Q.chi.order + 2) / 2 = m + 1 := by omega
  rw [hr]
  have hw0 : longest Q.cs Set.univ = (Q.chi.prod true * Q.chi.prod false) ^ m := by
    have hcor := (F20.path_COR Q.cs Q.irr (F20.Glue.ofF16 Q.chi)).1 heven
    change longest Q.cs Set.univ = (Q.chi.prod true * Q.chi.prod false) ^ (Q.chi.order / 2) at hcor
    have hdiv : Q.chi.order / 2 = m := by omega
    rw [hdiv] at hcor
    exact hcor
  have hgrp_iter : ∀ k i, i + 2 * k ≤ Q.chi.order → ∀ a ∈ lev Q.chi i,
      (Rphi Q.chi)^[k] a = grp Q ((Q.chi.prod true * Q.chi.prod false) ^ k) a := by
    intro k
    induction k with
    | zero => intro i _ a _; simp [grp]
    | succ k ih =>
      intro i hik a ha
      have hik0 : i + 2 * k < Q.chi.order := by omega
      have ih' := ih i (by omega) a ha
      have hmem := Rphi_iter_mem_lev Q hL1 k i (by omega) a ha
      rw [Function.iterate_succ_apply', Rphi_eq_grp_of_mem_lev_lt Q hL1 hik0 hmem, ih']
      simp only [grp, pow_succ', map_mul, Module.End.mul_apply]
  have hcol := (isColDiag_oppPerm Q heven).1.2
  intro a ha
  rcases ha with ha0 | ha1
  · obtain ⟨t, ht, rfl⟩ : ∃ t, Q.chi.colour t = false ∧ a = -simpleRoot t := by
      simpa [lev] using ha0
    have hm_le : 0 + 2 * m ≤ Q.chi.order := by omega
    rw [Function.iterate_succ_apply', hgrp_iter m 0 hm_le (-simpleRoot t) ha0, ← hw0]
    have hlon : grp Q (longest Q.cs Set.univ) (-simpleRoot t) = simpleRoot (oppPerm Q t) := by
      rw [grp, map_neg]
      change -(grp Q (longest Q.cs Set.univ) (simpleRoot t)) = simpleRoot (oppPerm Q t)
      rw [longest_simpleRoot16 Q t, neg_neg]
    rw [hlon]
    unfold Rphi
    rw [ite_eq_left ⟨oppPerm Q t, hcol t ▸ ht, rfl⟩]
    rw [dlin, map_neg, Finsupp.lmapDomain_apply]
    simp [simpleRoot, oppPerm_apply]
  · obtain ⟨t, ht, rfl⟩ : ∃ t, Q.chi.colour t = true ∧ a = simpleRoot t := by
      simpa [lev] using ha1
    by_cases hm0 : m = 0
    · have hord0 : Q.chi.order = 0 := by omega
      have hpos : 0 < Q.chi.order := orderOf_pos _
      omega
    · have hm1 : 1 + 2 * (m - 1) < Q.chi.order := by omega
      have hpow_m : (Rphi Q.chi)^[m] (simpleRoot t) =
          grp Q ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot t) := by
        have h1 := hgrp_iter (m - 1) 1 (by omega) (simpleRoot t) ha1
        have hmem := Rphi_iter_mem_lev Q hL1 (m - 1) 1 (by omega) (simpleRoot t) ha1
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq, Function.iterate_succ_apply', Rphi_eq_grp_of_mem_lev_lt Q hL1 hm1 hmem, h1]
        simp only [grp, pow_succ', map_mul, Module.End.mul_apply]
      rw [Function.iterate_succ_apply', hpow_m, ← hw0]
      have hlon : grp Q (longest Q.cs Set.univ) (simpleRoot t) = -simpleRoot (oppPerm Q t) :=
        longest_simpleRoot16 Q t
      rw [hlon]
      have hne1 : ¬ ∃ k, Q.chi.colour k = false ∧ (-simpleRoot (oppPerm Q t) : Q.B →₀ ℝ) = simpleRoot k := by
        rintro ⟨k, _, hk⟩
        have h := congrArg (fun f : Q.B →₀ ℝ => f k) hk
        simp [simpleRoot, Finsupp.single_apply] at h
        split_ifs at h <;> linarith
      unfold Rphi
      rw [ite_eq_right hne1, ite_eq_left ⟨oppPerm Q t, hcol t ▸ ht, rfl⟩, neg_neg]
      exact (dlin_simpleRoot Q (oppPerm Q) t).symm

lemma mem_lev_iff_iter (Q : CoxFactor) (i : ℕ) (a : Q.B →₀ ℝ) :
    a ∈ lev Q.chi i ↔ ∃ a₀ ∈ lev Q.chi (i % 2), (Rphi Q.chi)^[i / 2] a₀ = a := by
  unfold lev
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

lemma Rphi_pow_half_succ (Q : CoxFactor) (heven : Even Q.chi.order) {a : Q.B →₀ ℝ}
    (ha : a ∈ aPos Q.cs) :
    (Rphi Q.chi)^[(Q.chi.order + 2) / 2] a = dlin Q (oppPerm Q) a := by
  have hL1 := F44.levels_L1 Q
  obtain ⟨i, ⟨_, ha_lev⟩, _⟩ := hL1.2.1 a ha
  rw [mem_lev_iff_iter] at ha_lev
  obtain ⟨a₀, ha₀, rfl⟩ := ha_lev
  have ha₀_base : a₀ ∈ lev Q.chi 0 ∪ lev Q.chi 1 := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] at ha₀
    · exact Or.inl ha₀
    · exact Or.inr ha₀
  have hcomm : ∀ k x, (Rphi Q.chi)^[k] (dlin Q (oppPerm Q) x) =
      dlin Q (oppPerm Q) ((Rphi Q.chi)^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x, Rphi_comm_dlin_opp Q heven]
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    Rphi_pow_half_succ_base Q heven a₀ ha₀_base, hcomm]

lemma Rx_pow_half_succ (Q : CoxFactor) (heven : Even Q.chi.order) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[(Q.chi.order + 2) / 2] v =
      act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v) := by
  classical
  have hL1 := F44.levels_L1 Q
  have ⟨m, hm⟩ := heven
  have hord : Q.chi.order = 2 * m := by omega
  have hr : (Q.chi.order + 2) / 2 = m + 1 := by omega
  have hsing : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hv).2
  have hv_apos : v.root ∈ aPos Q.cs := ((F16.singleton_mem_cpf Q.cs Q.chi v).mp hsing).1
  have hroot_iter : ∀ k (w : CPFVtx Q.B), ((Rx Q.chi)^[k] w).root = (Rphi Q.chi)^[k] w.root := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (F16.root_Rx_Sx Q.chi _).1, ih]
  have hroot : ((Rx Q.chi)^[(Q.chi.order + 2) / 2] v).root =
      (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)).root := by
    rw [hroot_iter, Rphi_pow_half_succ Q heven hv_apos]
    rfl
  obtain ⟨i, ⟨hile, ha_lev⟩, _⟩ := hL1.2.1 v.root hv_apos
  obtain ⟨htop_w, htop_b⟩ := F44.top_levels Q.cs Q.chi hL1
  have hRx_pt : ∀ (w : CPFVtx Q.B), w ∈ verts (cpf Q.cs Q.chi) →
      (Rx Q.chi w).pt = if w.root ∈ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) then -w.pt else w.pt := by
    intro w hw
    have hrx := (F44.rx_eq Q.cs Q.chi hL1 w hw).1
    rw [hrx]
    dsimp only
    congr 1
    apply propext
    rw [Set.mem_union, htop_w, htop_b]
    rfl
  have hkeep_range : ∀ a s t, s + 2 * t ≤ Q.chi.order + 1 →
      ∀ (w : CPFVtx Q.B), w ∈ verts (cpf Q.cs Q.chi) → w.root ∈ lev Q.chi s →
      (∀ l, l < a → s + 2 * l < Q.chi.order) →
      ((Rx Q.chi)^[a] w).pt = w.pt := by
    intro a
    induction a with
    | zero => intro _ _ _ _ _ _ _; rfl
    | succ a ih =>
      intro s t hst w hw hw_lev hla
      have ha_lt : s + 2 * a < Q.chi.order := hla a (Nat.lt_succ_self a)
      have hw' : (Rx Q.chi)^[a] w ∈ verts (cpf Q.cs Q.chi) := Rx_pow_mem_verts_cpf Q a w hw
      have hw'_lev : ((Rx Q.chi)^[a] w).root ∈ lev Q.chi (s + 2 * a) := by
        rw [hroot_iter]
        exact Rphi_iter_mem_lev Q hL1 a s (by omega) w.root hw_lev
      have hw'_pos : ((Rx Q.chi)^[a] w).root ∈ aPos Q.cs := hL1.1 (s + 2 * a) (by omega) hw'_lev
      obtain ⟨_, _, huniq⟩ := hL1.2.1 _ hw'_pos
      have hnot : ((Rx Q.chi)^[a] w).root ∉ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
        rintro (h1 | h1)
        · have := huniq Q.chi.order ⟨by omega, h1⟩
          have := huniq (s + 2 * a) ⟨by omega, hw'_lev⟩
          omega
        · have := huniq (Q.chi.order + 1) ⟨le_rfl, h1⟩
          have := huniq (s + 2 * a) ⟨by omega, hw'_lev⟩
          omega
      rw [Function.iterate_succ_apply', hRx_pt _ hw', ite_eq_right hnot]
      exact ih s t hst w hw hw_lev (fun l hl => hla l (Nat.lt_succ_of_lt hl))
  have hpt : ((Rx Q.chi)^[(Q.chi.order + 2) / 2] v).pt =
      (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)).pt := by
    have hlong : (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)).pt = -v.pt :=
      grp_longest_comp_dlin_opp Q v.pt
    rw [hlong]
    let j := i / 2
    have hj : j ≤ m := by omega
    let j' := m - j
    have hj'_sum : j + 1 + j' = (Q.chi.order + 2) / 2 := by omega
    rw [← hj'_sum, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have hw_j' := Rx_pow_mem_verts_cpf Q j' v hv
    have hw_j'_pt : ((Rx Q.chi)^[j'] v).pt = v.pt :=
      hkeep_range j' i 0 (by omega) v hv ha_lev (fun l hl => by omega)
    have hj'_lev : ((Rx Q.chi)^[j'] v).root ∈ lev Q.chi (i + 2 * j') := by
      rw [hroot_iter]
      exact Rphi_iter_mem_lev Q hL1 j' i (by omega) v.root ha_lev
    have hhit : ((Rx Q.chi)^[j'] v).root ∈ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
      rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
      · have heq : i + 2 * j' = Q.chi.order := by omega
        rw [heq] at hj'_lev
        exact Or.inl hj'_lev
      · have heq : i + 2 * j' = Q.chi.order + 1 := by omega
        rw [heq] at hj'_lev
        exact Or.inr hj'_lev
    have hflip : (Rx Q.chi ((Rx Q.chi)^[j'] v)).pt = -v.pt := by
      rw [hRx_pt _ hw_j', ite_eq_left hhit, hw_j'_pt]
    have hw_j'1 := Rx_mem_verts_cpf Q hw_j'
    have hlev_next : (Rx Q.chi ((Rx Q.chi)^[j'] v)).root ∈ lev Q.chi (i % 2) := by
      have himg := hL1.2.2 (i + 2 * j') (by omega)
      have hmod : (i + 2 * j' + 2) % (Q.chi.order + 2) = i % 2 := by
        rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
        · have heq : i + 2 * j' + 2 = Q.chi.order + 2 := by omega
          rw [heq, Nat.mod_self, hi2]
        · have heq : i + 2 * j' + 2 = (Q.chi.order + 2) + 1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hi2]
      rw [hmod] at himg
      rw [(F16.root_Rx_Sx Q.chi _).1, ← himg]
      exact Set.mem_image_of_mem _ hj'_lev
    have htail := hkeep_range j (i % 2) 0 (by omega) (Rx Q.chi ((Rx Q.chi)^[j'] v)) hw_j'1 hlev_next
      (fun l hl => by omega)
    rw [htail, hflip]
  cases hL : (Rx Q.chi)^[(Q.chi.order + 2) / 2] v
  cases hR : act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)
  rw [hL] at hroot hpt
  rw [hR] at hroot hpt
  congr

lemma dlin_grp_simple (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j)
    (i : Q.B) (x : Q.B →₀ ℝ) :
    dlin Q δ (grp Q (Q.cs.simple i) x) = grp Q (Q.cs.simple (δ i)) (dlin Q δ x) := by
  rw [grp, grp, F16.Glue.geometricRepresentation_simple_apply,
    F16.Glue.geometricRepresentation_simple_apply]
  rw [map_sub, map_smul, dlin_simpleRoot]
  congr 1
  congr 1
  congr 1
  exact (F49.BaseApi.form_mapDomain δ (fun k l => (hM k l).symm) i x).symm

noncomputable def diagAut (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j) :
    Q.G →* Q.G :=
  (F49.BaseApi.exists_lift Q.cs Q.cs δ (fun k l => (hM k l).symm)).choose

lemma diagAut_simple (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j) (i : Q.B) :
    diagAut Q δ hM (Q.cs.simple i) = Q.cs.simple (δ i) :=
  (F49.BaseApi.exists_lift Q.cs Q.cs δ (fun k l => (hM k l).symm)).choose_spec i

lemma grp_mul (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a * b) x = grp Q a (grp Q b x) := by
  simp [grp, map_mul, Module.End.mul_apply]

lemma dlin_grp_eq_grp_diagAut (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j)
    (w : Q.G) (x : Q.B →₀ ℝ) :
    dlin Q δ (grp Q w x) = grp Q (diagAut Q δ hM w) (dlin Q δ x) := by
  induction w using CoxeterSystem.simple_induction_left Q.cs with
  | one => simp [grp]
  | mul_simple_left w i ih =>
    rw [grp_mul, map_mul, grp_mul, dlin_grp_simple Q δ hM, ih, diagAut_simple]

lemma dact_mem_verts_cpf (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact δ v ∈ verts (cpf Q.cs Q.chi) := by
  have hsing : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hv).2
  obtain ⟨hv_apos, g, hg⟩ := (F16.singleton_mem_cpf Q.cs Q.chi v).mp hsing
  change v.pt = grp Q g (xv Q.chi v.root) at hg
  have hstab := (F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) δ hcol.1 hcol.2).1
  have hcomm : dlin Q δ (xv Q.chi v.root) = xv Q.chi (dlin Q δ v.root) := by
    have h1 := (F20.lemma0_comm Q.cs (F20.Glue.ofF16 Q.chi) δ hcol.1 hcol.2).2.2.2 v.root
    rwa [thetaV_eq_dlin, thetaV_eq_dlin] at h1
  have hroot_pos : (dact δ v).root ∈ aPos Q.cs := by
    have hmem' : F20.thetaV δ v.root ∈ F20.thetaV δ '' (F20.aPos Q.cs : Set (Q.B →₀ ℝ)) :=
      Set.mem_image_of_mem _ hv_apos
    rw [hstab] at hmem'
    rwa [thetaV_eq_dlin] at hmem'
  have hpt_eq : (dact δ v).pt = grp Q (diagAut Q δ hcol.1 g) (xv Q.chi (dact δ v).root) := by
    change dlin Q δ v.pt = grp Q (diagAut Q δ hcol.1 g) (xv Q.chi (dlin Q δ v.root))
    rw [hg, dlin_grp_eq_grp_diagAut Q δ hcol.1 g (xv Q.chi v.root), hcomm]
  have hsing' : ({dact δ v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi :=
    (F16.singleton_mem_cpf Q.cs Q.chi (dact δ v)).mpr ⟨hroot_pos, diagAut Q δ hcol.1 g, hpt_eq⟩
  rw [verts, Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.mpr ⟨{dact δ v}, hsing', Finset.mem_singleton_self _⟩, hsing'⟩

lemma Rx_pow_two_r (Q : CoxFactor) (heven : Even Q.chi.order) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[2 * ((Q.chi.order + 2) / 2)] v = v := by
  have hcol := isColDiag_oppPerm Q heven
  have hr : 2 * ((Q.chi.order + 2) / 2) = (Q.chi.order + 2) / 2 + (Q.chi.order + 2) / 2 := by omega
  rw [hr, Function.iterate_add_apply, Rx_pow_half_succ Q heven hv]
  have hw_mem : act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v) ∈ verts (cpf Q.cs Q.chi) :=
    act_mem_verts_cpf Q _ (dact_mem_verts_cpf Q _ hcol.1 hv)
  rw [Rx_pow_half_succ Q heven hw_mem]
  have hcomp : ∀ x : Q.B →₀ ℝ, dlin Q (oppPerm Q) (dlin Q (oppPerm Q) x) = x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single i r =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul]
      change r • dlin Q (oppPerm Q) (dlin Q (oppPerm Q) (simpleRoot i)) = r • Finsupp.single i 1
      have hopp2 : oppPerm Q (oppPerm Q i) = i := (F9.opp_univ_involutive Q.cs).1 i
      rw [dlin_simpleRoot, dlin_simpleRoot, hopp2]
      rfl
  have hroot : (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q)
      (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)))).root = v.root :=
    hcomp v.root
  have hpt : (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q)
      (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)))).pt = v.pt := by
    change grp Q (longest Q.cs Set.univ) (dlin Q (oppPerm Q)
      (grp Q (longest Q.cs Set.univ) (dlin Q (oppPerm Q) v.pt))) = v.pt
    rw [grp_longest_comp_dlin_opp, grp_longest_comp_dlin_opp, neg_neg]
  cases hv_eq : act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q)
      (act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v)))
  cases v
  rw [hv_eq] at hroot hpt
  congr

lemma SRx_Sx_cancel_Rx (Q : CoxFactor) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (SRx Q.chi ∘ Sx Q.chi)^[k] ((Rx Q.chi)^[k] v) = v := by
  have hS := F44.jvtgt Q Refl.S
  have hSR := F44.jvtgt Q Refl.SR
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hv' : (Rx Q.chi)^[k] v ∈ verts (cpf Q.cs Q.chi) := Rx_pow_mem_verts_cpf Q k v hv
    have h1 : (SRx Q.chi ∘ Sx Q.chi) (Rx Q.chi ((Rx Q.chi)^[k] v)) = (Rx Q.chi)^[k] v := by
      dsimp only [Function.comp_apply]
      rw [Rx_eq_Sx_SRx Q hv']
      have hS1 : Sx Q.chi (Sx Q.chi (SRx Q.chi ((Rx Q.chi)^[k] v))) = SRx Q.chi ((Rx Q.chi)^[k] v) :=
        hS.2.2 _ (hSR.1.1.1 hv')
      have hSR1 : SRx Q.chi (SRx Q.chi ((Rx Q.chi)^[k] v)) = (Rx Q.chi)^[k] v :=
        hSR.2.2 _ hv'
      rw [hS1, hSR1]
    rw [h1]
    exact ih hv

lemma SRx_Sx_eq_Rx_of_add (Q : CoxFactor) (heven : Even Q.chi.order) {k l : ℕ}
    (hkl : k + l = 2 * ((Q.chi.order + 2) / 2)) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (SRx Q.chi ∘ Sx Q.chi)^[k] v = (Rx Q.chi)^[l] v := by
  have h1 := SRx_Sx_cancel_Rx Q k (Rx_pow_mem_verts_cpf Q l v hv)
  rw [← Function.iterate_add_apply, hkl, Rx_pow_two_r Q heven hv] at h1
  exact h1

lemma pieceT_mem_verts_cpf (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u δ v ∈ verts (cpf Q.cs Q.chi) := by
  simp only [pieceT, Function.comp_apply, FxO]
  exact (F44.jvtgt Q F).1.1.1 (act_mem_verts_cpf Q u (dact_mem_verts_cpf Q δ hcol hv))

lemma dlin_opp_grp (Q : CoxFactor) (u : Q.G) (x : Q.B →₀ ℝ) :
    dlin Q (oppPerm Q) (grp Q u x) =
      grp Q (longest Q.cs Set.univ * u * longest Q.cs Set.univ) (dlin Q (oppPerm Q) x) := by
  have hw0_sq : longest Q.cs Set.univ * longest Q.cs Set.univ = 1 := longest_mul_self16 Q
  induction u using CoxeterSystem.simple_induction_left Q.cs with
  | one =>
    rw [mul_one, hw0_sq]
    simp [grp]
  | mul_simple_left u i ih =>
    have hmul : longest Q.cs Set.univ * (Q.cs.simple i * u) * longest Q.cs Set.univ =
        (longest Q.cs Set.univ * Q.cs.simple i * longest Q.cs Set.univ) *
          (longest Q.cs Set.univ * u * longest Q.cs Set.univ) := by
      calc longest Q.cs Set.univ * (Q.cs.simple i * u) * longest Q.cs Set.univ
          = longest Q.cs Set.univ * Q.cs.simple i * 1 * u * longest Q.cs Set.univ := by simp [mul_assoc]
        _ = longest Q.cs Set.univ * Q.cs.simple i * (longest Q.cs Set.univ * longest Q.cs Set.univ) *
              u * longest Q.cs Set.univ := by rw [hw0_sq]
        _ = (longest Q.cs Set.univ * Q.cs.simple i * longest Q.cs Set.univ) *
              (longest Q.cs Set.univ * u * longest Q.cs Set.univ) := by simp [mul_assoc]
    rw [hmul, grp_mul, grp_mul]
    rw [dlin_grp_simple Q (oppPerm Q) (F9.opp_univ_involutive Q.cs).2 i, ih, opp_conj_simple16 Q i]

lemma act_longest_dact_opp_act (Q : CoxFactor) (u : Q.G) (w : CPFVtx Q.B) :
    act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) (act Q.cs u w)) =
      act Q.cs (u * longest Q.cs Set.univ) (dact (oppPerm Q) w) := by
  have hw0_sq : longest Q.cs Set.univ * longest Q.cs Set.univ = 1 := longest_mul_self16 Q
  cases w with | mk root pt =>
  simp only [act, dact]
  congr 1
  rw [← Finsupp.lmapDomain_apply ℝ ℝ (oppPerm Q)]
  change grp Q (longest Q.cs Set.univ) (dlin Q (oppPerm Q) (grp Q u pt)) =
    grp Q (u * longest Q.cs Set.univ) (dlin Q (oppPerm Q) pt)
  rw [dlin_opp_grp Q u pt, grp, grp, ← Module.End.mul_apply, ← map_mul]
  congr 2
  calc longest Q.cs Set.univ * (longest Q.cs Set.univ * u * longest Q.cs Set.univ)
      = (longest Q.cs Set.univ * longest Q.cs Set.univ) * u * longest Q.cs Set.univ := by
        simp [mul_assoc]
    _ = u * longest Q.cs Set.univ := by rw [hw0_sq, one_mul]

lemma exists_refl_simpIso_halfRot (Q : CoxFactor) (heven : Even Q.chi.order) (F : F16.Refl) (u : Q.G) :
    ∃ F' : F16.Refl, SimpIso (piece Q (some F) u 1)
      (piece Q (some F') (u * longest Q.cs Set.univ) (oppPerm Q)) := by
  let r := (Q.chi.order + 2) / 2
  have hcol := isColDiag_oppPerm Q heven
  have hS := F44.jvtgt Q Refl.S
  have hSR := F44.jvtgt Q Refl.SR
  have hhalf : ∀ v ∈ verts (cpf Q.cs Q.chi),
      (Rx Q.chi)^[r] v = act Q.cs (longest Q.cs Set.univ) (dact (oppPerm Q) v) :=
    fun v hv => Rx_pow_half_succ Q heven hv
  rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨F, orbitC_simpIso_of_conj (cpf Q.cs Q.chi) (cpf_isComplex Q.cs Q.chi)
        (pieceT Q (some F) u 1) (pieceT Q (some F) (u * longest Q.cs Set.univ) (oppPerm Q))
        (Rx Q.chi)^[m] (Rx_pow_isSimpAut Q m) ?_ ?_⟩
    · intro v hv
      simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
      exact (F44.jvtgt Q F).1.1.1 (act_mem_verts_cpf Q u hv)
    · intro v hv
      simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
      have huv := act_mem_verts_cpf Q u hv
      have hkl : m + (r + m) = 2 * r := by omega
      have hcomm_iter := Rx_iterate_intertwine Q m (act Q.cs u v) huv
      have heq_it : (SRx Q.chi ∘ Sx Q.chi)^[m] (act Q.cs u v) = (Rx Q.chi)^[r + m] (act Q.cs u v) :=
        SRx_Sx_eq_Rx_of_add Q heven hkl huv
      have htail : (Rx Q.chi)^[r + m] (act Q.cs u v) =
          act Q.cs (u * longest Q.cs Set.univ) (dact (oppPerm Q) ((Rx Q.chi)^[m] v)) := by
        rw [Function.iterate_add_apply, Rx_pow_comm_act Q m u v hv,
          hhalf _ (act_mem_verts_cpf Q u (Rx_pow_mem_verts_cpf Q m v hv)),
          act_longest_dact_opp_act]
      cases F
      · rw [Fx_S, hcomm_iter.1, heq_it, htail]
      · rw [Fx_SR, hcomm_iter.2, heq_it, htail]
  · cases F
    · refine ⟨Refl.SR, orbitC_simpIso_of_conj (cpf Q.cs Q.chi) (cpf_isComplex Q.cs Q.chi)
          (pieceT Q (some Refl.S) u 1)
          (pieceT Q (some Refl.SR) (u * longest Q.cs Set.univ) (oppPerm Q))
          (Rx Q.chi)^[m] (Rx_pow_isSimpAut Q m) ?_ ?_⟩
      · intro v hv
        simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
        exact hS.1.1.1 (act_mem_verts_cpf Q u hv)
      · intro v hv
        simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
        have huv := act_mem_verts_cpf Q u hv
        have hkl : m + (1 + (r + m)) = 2 * r := by omega
        have hcomm_iter := Rx_iterate_intertwine Q m (act Q.cs u v) huv
        have heq_it : (SRx Q.chi ∘ Sx Q.chi)^[m] (act Q.cs u v) =
            (Rx Q.chi)^[1 + (r + m)] (act Q.cs u v) :=
          SRx_Sx_eq_Rx_of_add Q heven hkl huv
        have htail : (Rx Q.chi)^[1 + (r + m)] (act Q.cs u v) =
            Rx Q.chi (act Q.cs (u * longest Q.cs Set.univ) (dact (oppPerm Q) ((Rx Q.chi)^[m] v))) := by
          rw [Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply,
            Rx_pow_comm_act Q m u v hv,
            hhalf _ (act_mem_verts_cpf Q u (Rx_pow_mem_verts_cpf Q m v hv)),
            act_longest_dact_opp_act]
        rw [Fx_S, hcomm_iter.1, heq_it, htail]
        rfl
    · refine ⟨Refl.S, orbitC_simpIso_of_conj (cpf Q.cs Q.chi) (cpf_isComplex Q.cs Q.chi)
          (pieceT Q (some Refl.SR) u 1)
          (pieceT Q (some Refl.S) (u * longest Q.cs Set.univ) (oppPerm Q))
          (Rx Q.chi)^[m + 1] (Rx_pow_isSimpAut Q (m + 1)) ?_ ?_⟩
      · intro v hv
        simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
        exact hSR.1.1.1 (act_mem_verts_cpf Q u hv)
      · intro v hv
        simp only [pieceT, Function.comp_apply, FxO, dact_one_eq_id]
        have huv := act_mem_verts_cpf Q u hv
        have hkl : m + (r + (m + 1)) = 2 * r := by omega
        have hcomm_iter := Rx_iterate_intertwine Q (m + 1) (act Q.cs u v) huv
        have hstep : SRx Q.chi ((SRx Q.chi ∘ Sx Q.chi)^[m + 1] (act Q.cs u v)) =
            Sx Q.chi ((SRx Q.chi ∘ Sx Q.chi)^[m] (act Q.cs u v)) := by
          rw [Function.iterate_succ_apply']
          dsimp only [Function.comp_apply]
          have hmem : (SRx Q.chi ∘ Sx Q.chi)^[m] (act Q.cs u v) ∈ verts (cpf Q.cs Q.chi) := by
            have h1 := SRx_Sx_eq_Rx_of_add Q heven (show m + (r + m + 1) = 2 * r by omega) huv
            rw [h1]
            exact Rx_pow_mem_verts_cpf Q (r + m + 1) _ huv
          exact hSR.2.2 _ (hS.1.1.1 hmem)
        have heq_it : (SRx Q.chi ∘ Sx Q.chi)^[m] (act Q.cs u v) =
            (Rx Q.chi)^[r + (m + 1)] (act Q.cs u v) :=
          SRx_Sx_eq_Rx_of_add Q heven hkl huv
        have htail : (Rx Q.chi)^[r + (m + 1)] (act Q.cs u v) =
            act Q.cs (u * longest Q.cs Set.univ) (dact (oppPerm Q) ((Rx Q.chi)^[m + 1] v)) := by
          rw [Function.iterate_add_apply, Rx_pow_comm_act Q (m + 1) u v hv,
            hhalf _ (act_mem_verts_cpf Q u (Rx_pow_mem_verts_cpf Q (m + 1) v hv)),
            act_longest_dact_opp_act]
        rw [Fx_SR, hcomm_iter.2, hstep, heq_it, htail]
        rfl

/-! ## Part 4: Normal Form Existence -/

lemma grp_mem_parabolic_fix {Q : CoxFactor} {L : Finset Q.B} {w : Q.G}
    (hw : w ∈ parabolic Q.cs ↑L) {x : Q.B →₀ ℝ}
    (hx : ∀ i ∈ L, grp Q (Q.cs.simple i) x = x) : grp Q w x = x := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact hx i hi
  | one => simp [grp]
  | mul a b _ _ iha ihb =>
    simp only [grp, map_mul, Module.End.mul_apply] at iha ihb ⊢
    rw [ihb, iha]
  | inv a _ iha =>
    have h1 := F16.Glue.geometricRepresentation_inv_apply_apply Q.cs a x
    change grp Q a⁻¹ (grp Q a x) = x at h1
    rwa [iha] at h1

lemma exists_isNF_one_of_fixTrivNeg (Q : CoxFactor) (F : F16.Refl) (u : Q.G)
    (hfix : FixTriv Q u 1 (-1)) :
    ∃ (u' : Q.G) (L : Finset Q.B), IsNF Q L u' 1 ∧ FixTriv Q u' 1 (-1) ∧
      SimpIso (piece Q (some F) u' 1) (piece Q (some F) u 1) := by
  let U : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (grp Q u - LinearMap.id)
  have hU : ∀ x, x ∈ U ↔ grp Q u x = x := by
    intro x
    simp [U, LinearMap.mem_ker, sub_eq_zero]
  obtain ⟨p₀, hp₀U, hp₀_gen⟩ := F49.OptStab.exists_generic Q.cs U
  obtain ⟨t, ht⟩ := F9.Glue.exists_mem_closedChamber Q.cs p₀
  let p' := grp Q t p₀
  let u' := t * u * t⁻¹
  let L : Finset Q.B := Finset.univ.filter (fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p' = 0)
  have hp'_wall : (↑L : Set Q.B) = F9.wallIndices Q.M p' := by
    ext i
    simp [L, F9.wallIndices]
    rfl
  have hp₀_eq : grp Q u p₀ = p₀ := (hU p₀).mp hp₀U
  have hu'_fix_p' : grp Q u' p' = p' := by
    simp only [u', p', grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
    change grp Q t (grp Q u p₀) = grp Q t p₀
    rw [hp₀_eq]
  have hu'_mem : u' ∈ parabolic Q.cs ↑L := by
    rw [hp'_wall, F16.Glue.parabolic_eq_F9]
    exact (F9.Glue.fix_iff_mem_parabolic Q.cs ht u').1 hu'_fix_p'
  have hNF : IsNF Q L u' 1 := by
    refine ⟨fun _ => Iff.rfl, hu'_mem, fun x => ?_⟩
    constructor
    · intro hx
      have hxu' : grp Q u' x = x := by
        simpa [pLin, dlin] using hx
      refine ⟨fun i hi => ?_, by simp [dlin]⟩
      have hi_wall : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p' = 0 :=
        (Finset.mem_filter.mp hi).2
      have hsi_p' : grp Q (Q.cs.simple i) p' = p' := by
        rw [grp, F16.Glue.geometricRepresentation_simple_apply, hi_wall]
        simp
      have hs_refl : Q.cs.IsReflection (t⁻¹ * Q.cs.simple i * t) := ⟨t⁻¹, i, by rw [inv_inv]⟩
      have hs_p₀ : grp Q (t⁻¹ * Q.cs.simple i * t) p₀ = p₀ := by
        simp only [grp, map_mul, Module.End.mul_apply]
        change grp Q t⁻¹ (grp Q (Q.cs.simple i) p') = p₀
        rw [hsi_p']
        exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t p₀
      have htx_U : grp Q t⁻¹ x ∈ U := by
        rw [hU]
        have h1 := congrArg (grp Q t⁻¹) hxu'
        simpa [u', grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply] using h1
      have hfix_tx := hp₀_gen (t⁻¹ * Q.cs.simple i * t) hs_refl hs_p₀ (grp Q t⁻¹ x) htx_U
      have h2 := congrArg (grp Q t) hfix_tx
      simpa [grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply] using h2
    · rintro ⟨hxL, _⟩
      simp only [pLin, LinearMap.comp_apply]
      have hd1 : dlin Q 1 x = x := by simp [dlin]
      rw [hd1]
      exact grp_mem_parabolic_fix hu'_mem hxL
  have hfix' : FixTriv Q u' 1 (-1) := by
    intro x hx
    have hxu' : grp Q u' x = -x := by simpa [pLin, dlin] using hx
    have htx : grp Q u (grp Q t⁻¹ x) = -(grp Q t⁻¹ x) := by
      have h1 := congrArg (grp Q t⁻¹) hxu'
      simpa [u', grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply] using h1
    have h0 := hfix (grp Q t⁻¹ x) (by simpa [pLin, dlin] using htx)
    have h1 := congrArg (grp Q t) h0
    simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using h1
  exact ⟨u', L, hNF, hfix', piece_simpIso_conj Q F u t⟩

lemma exists_isNF_opp_of_fixTrivPos (Q : CoxFactor) (_heven : Even Q.chi.order) (u : Q.G)
    (hfix : FixTriv Q u 1 1) :
    ∃ (u' : Q.G) (L : Finset Q.B) (t : Q.G), IsNF Q L u' (oppPerm Q) ∧ FixTriv Q u' (oppPerm Q) (-1) ∧
      u' = (t * u * t⁻¹) * longest Q.cs Set.univ := by
  let U : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (grp Q u + LinearMap.id)
  have hU : ∀ x, x ∈ U ↔ grp Q u x = -x := by
    intro x
    simp [U, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  obtain ⟨p₀, hp₀U, hp₀_gen⟩ := F49.OptStab.exists_generic Q.cs U
  obtain ⟨t, ht⟩ := F9.Glue.exists_mem_closedChamber Q.cs p₀
  let p' := grp Q t p₀
  let u₁ := t * u * t⁻¹
  let w₀ := longest Q.cs Set.univ
  let u' := u₁ * w₀
  let L : Finset Q.B := Finset.univ.filter (fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p' = 0)
  have hw₀_sq : w₀ * w₀ = 1 := longest_mul_self16 Q
  have hw₀_inv : w₀⁻¹ = w₀ := longest_inv16 Q
  have hp'_wall : (↑L : Set Q.B) = F9.wallIndices Q.M p' := by
    ext i
    simp [L, F9.wallIndices]
    rfl
  have hp₀_eq : grp Q u p₀ = -p₀ := (hU p₀).mp hp₀U
  have hu₁_neg : grp Q u₁ p' = -p' := by
    simp only [u₁, p', grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
    change grp Q t (grp Q u p₀) = -(grp Q t p₀)
    rw [hp₀_eq, map_neg]
  have hw₀_neg_ch : grp Q w₀ (-p') ∈ F9.closedChamber Q.M := by
    intro i
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q w₀ (-p'))
    have hcomm : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q w₀ (-p')) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q w₀ (simpleRoot i)) (-p') := by
      have h1 := F16.Glue.geometricForm_geometricRepresentation Q.cs w₀ (grp Q w₀ (simpleRoot i)) (-p')
      have hw0_act : F16.CoxeterSystem.geometricRepresentation Q.cs w₀ (grp Q w₀ (simpleRoot i)) = simpleRoot i := by
        change grp Q w₀ (grp Q w₀ (simpleRoot i)) = simpleRoot i
        rw [← grp_mul, hw₀_sq]
        simp [grp]
      rwa [hw0_act] at h1
    rw [hcomm, longest_simpleRoot16 Q i, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact ht (oppPerm Q i)
  have hw₀_u₁_eq : grp Q (w₀ * u₁) p' = p' := by
    have h1 : grp Q (w₀ * u₁) p' = grp Q w₀ (-p') := by
      simp only [grp, map_mul, Module.End.mul_apply]
      change grp Q w₀ (grp Q u₁ p') = grp Q w₀ (-p')
      rw [hu₁_neg]
    have hw₀_u₁_ch : F9.CoxeterSystem.geometricRepresentation Q.cs (w₀ * u₁) p' ∈ F9.closedChamber Q.M := by
      change grp Q (w₀ * u₁) p' ∈ F9.closedChamber Q.M
      rw [h1]
      exact hw₀_neg_ch
    exact F9.Glue.eq_of_mem_closedChamber Q.cs ht hw₀_u₁_ch
  have hw₀_u₁_mem : w₀ * u₁ ∈ parabolic Q.cs ↑L := by
    rw [hp'_wall, F16.Glue.parabolic_eq_F9]
    exact (F9.Glue.fix_iff_mem_parabolic Q.cs ht (w₀ * u₁)).1 hw₀_u₁_eq
  have hdlin_p' : dlin Q (oppPerm Q) p' = p' := by
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs w₀
    change grp Q w₀ (dlin Q (oppPerm Q) p') = grp Q w₀ p'
    rw [grp_longest_comp_dlin_opp]
    have h2 : grp Q w₀ p' = grp Q w₀ (grp Q (w₀ * u₁) p') := by rw [hw₀_u₁_eq]
    rw [h2, grp, grp, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, hw₀_sq, one_mul]
    exact hu₁_neg.symm
  have hL_opp : ∀ i, i ∈ L ↔ oppPerm Q i ∈ L := by
    have hform : ∀ i, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (oppPerm Q i)) p' =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p' := by
      intro i
      conv_lhs => rw [← hdlin_p']
      have hcol : ∀ k l, Q.M (oppPerm Q k) (oppPerm Q l) = Q.M k l := (F9.opp_univ_involutive Q.cs).2
      exact F49.BaseApi.form_mapDomain (oppPerm Q) (fun k l => (hcol k l).symm) i p'
    intro i
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hform]
  have hu'_mem : u' ∈ parabolic Q.cs ↑L := by
    have heq : u' = w₀ * (w₀ * u₁) * w₀ := by
      calc u' = 1 * u₁ * w₀ := by simp [u']
        _ = (w₀ * w₀) * u₁ * w₀ := by rw [hw₀_sq]
        _ = w₀ * (w₀ * u₁) * w₀ := by simp [mul_assoc]
    rw [heq]
    have hconj : ∀ g ∈ parabolic Q.cs ↑L, w₀ * g * w₀ ∈ parabolic Q.cs ↑L := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        obtain ⟨i, hi, rfl⟩ := hs
        rw [opp_conj_simple16 Q i]
        exact F16.Glue.simple_mem_parabolic Q.cs ((hL_opp i).mp hi)
      | one =>
        rw [mul_one, hw₀_sq]
        exact Subgroup.one_mem _
      | mul a b _ _ iha ihb =>
        have e : w₀ * (a * b) * w₀ = (w₀ * a * w₀) * (w₀ * b * w₀) := by
          calc w₀ * (a * b) * w₀ = w₀ * a * 1 * b * w₀ := by simp [mul_assoc]
            _ = w₀ * a * (w₀ * w₀) * b * w₀ := by rw [hw₀_sq]
            _ = (w₀ * a * w₀) * (w₀ * b * w₀) := by simp [mul_assoc]
        rw [e]
        exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha =>
        have e : w₀ * a⁻¹ * w₀ = (w₀ * a * w₀)⁻¹ := by
          calc w₀ * a⁻¹ * w₀ = w₀⁻¹ * a⁻¹ * w₀⁻¹ := by rw [hw₀_inv]
            _ = (w₀ * a * w₀)⁻¹ := by simp [mul_assoc]
        rw [e]
        exact Subgroup.inv_mem _ iha
    exact hconj (w₀ * u₁) hw₀_u₁_mem
  have hpLin_eq : ∀ x, pLin Q u' (oppPerm Q) x = -grp Q u₁ x := by
    intro x
    simp only [pLin, LinearMap.comp_apply, u']
    rw [grp, map_mul, Module.End.mul_apply]
    change grp Q u₁ (grp Q w₀ (dlin Q (oppPerm Q) x)) = -grp Q u₁ x
    rw [grp_longest_comp_dlin_opp, map_neg]
  have hNF : IsNF Q L u' (oppPerm Q) := by
    refine ⟨hL_opp, hu'_mem, fun x => ?_⟩
    constructor
    · intro hx
      have hxu₁ : grp Q u₁ x = -x := by
        rw [hpLin_eq] at hx
        have := congrArg Neg.neg hx
        simpa using this
      have hxL : ∀ i ∈ L, grp Q (Q.cs.simple i) x = x := by
        intro i hi
        have hi_wall : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p' = 0 :=
          (Finset.mem_filter.mp hi).2
        have hsi_p' : grp Q (Q.cs.simple i) p' = p' := by
          rw [grp, F16.Glue.geometricRepresentation_simple_apply, hi_wall]
          simp
        have hs_refl : Q.cs.IsReflection (t⁻¹ * Q.cs.simple i * t) := ⟨t⁻¹, i, by rw [inv_inv]⟩
        have hs_p₀ : grp Q (t⁻¹ * Q.cs.simple i * t) p₀ = p₀ := by
          simp only [grp, map_mul, Module.End.mul_apply]
          change grp Q t⁻¹ (grp Q (Q.cs.simple i) p') = p₀
          rw [hsi_p']
          exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t p₀
        have htx_U : grp Q t⁻¹ x ∈ U := by
          rw [hU]
          have h1 := congrArg (grp Q t⁻¹) hxu₁
          simpa [u₁, grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
            map_neg] using h1
        have hfix_tx := hp₀_gen (t⁻¹ * Q.cs.simple i * t) hs_refl hs_p₀ (grp Q t⁻¹ x) htx_U
        have h2 := congrArg (grp Q t) hfix_tx
        simpa [grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply] using h2
      refine ⟨hxL, ?_⟩
      apply F16.Glue.geometricRepresentation_apply_injective Q.cs u'
      change grp Q u' (dlin Q (oppPerm Q) x) = grp Q u' x
      rw [grp_mem_parabolic_fix hu'_mem hxL]
      exact hx
    · rintro ⟨hxL, hdx⟩
      simp only [pLin, LinearMap.comp_apply, hdx]
      exact grp_mem_parabolic_fix hu'_mem hxL
  have hfix' : FixTriv Q u' (oppPerm Q) (-1) := by
    intro x hx
    rw [hpLin_eq, neg_one_smul] at hx
    have hxu₁ : grp Q u₁ x = x := neg_inj.mp hx
    have htx : grp Q u (grp Q t⁻¹ x) = (1 : ℝ) • (grp Q t⁻¹ x) := by
      rw [one_smul]
      have h1 := congrArg (grp Q t⁻¹) hxu₁
      simpa [u₁, grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply] using h1
    have h0 := hfix (grp Q t⁻¹ x) (by simpa [pLin, dlin] using htx)
    have h1 := congrArg (grp Q t) h0
    simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using h1
  exact ⟨u', L, t, hNF, hfix', rfl⟩

/-! ## Part 5: Coxeter Theory for `Q^δ` and Uniform Deodhar Colour Count -/

lemma length_lt_of_nonpos {Q : CoxFactor} {w : Q.G} {i : Q.B}
    (h : F9.IsNonpos (grp Q w (simpleRoot i))) :
    Q.cs.length (w * Q.cs.simple i) < Q.cs.length w := by
  rcases Q.cs.length_mul_simple w i with hlt | hgt
  · exfalso
    have hnn : F9.IsNonneg (grp Q w (simpleRoot i)) :=
      F9.Glue.nonneg_of_length_lt Q.cs w i (by omega)
    exact (F9.Glue.root_nonneg_or_nonpos Q.cs _ ⟨w, i, rfl⟩).2 ⟨hnn, h⟩
  · omega

lemma length_gt_of_nonneg {Q : CoxFactor} {w : Q.G} {i : Q.B}
    (h : F9.IsNonneg (grp Q w (simpleRoot i))) :
    Q.cs.length w < Q.cs.length (w * Q.cs.simple i) := by
  rcases Q.cs.length_mul_simple w i with hlt | hgt
  · omega
  · exfalso
    have hnp : F9.IsNonpos (grp Q w (simpleRoot i)) :=
      F9.Glue.nonpos_of_length_gt Q.cs w i (by omega)
    exact (F9.Glue.root_nonneg_or_nonpos Q.cs _ ⟨w, i, rfl⟩).2 ⟨h, hnp⟩

lemma diagAut_inv_apply (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j)
    (hinv : δ * δ = 1) (w : Q.G) : diagAut Q δ hM (diagAut Q δ hM w) = w := by
  have hδ : ∀ i, δ (δ i) = i := fun i => congrArg (fun p : Equiv.Perm Q.B => p i) hinv
  induction w using CoxeterSystem.simple_induction_left Q.cs with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, map_mul, diagAut_simple, diagAut_simple, hδ i, ih]

lemma dlin_apply (Q : CoxFactor) (δ : Equiv.Perm Q.B) (v : Q.B →₀ ℝ) (k : Q.B) :
    dlin Q δ v k = v (δ.symm k) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i r =>
    simp [dlin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply,
      Equiv.eq_symm_apply]

lemma length_diagAut_le (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j)
    (w : Q.G) : Q.cs.length (diagAut Q δ hM w) ≤ Q.cs.length w := by
  obtain ⟨n, hn⟩ : ∃ n, Q.cs.length w = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases hw1 : w = 1
  · subst hw1; simp
  · obtain ⟨i, hi_desc⟩ := Q.cs.exists_rightDescent_of_ne_one hw1
    let w' := w * Q.cs.simple i
    have hw_eq : w' * Q.cs.simple i = w := by simp [w', mul_assoc]
    have hw'_lt : Q.cs.length w' < Q.cs.length w := hi_desc
    have hlen : Q.cs.length w = Q.cs.length w' + 1 := by
      rcases Q.cs.length_mul_simple w i with h1 | h2
      · change Q.cs.length w' = Q.cs.length w + 1 at h1; omega
      · change Q.cs.length w' + 1 = Q.cs.length w at h2; exact h2.symm
    have hih := ih (Q.cs.length w') (hn ▸ hw'_lt) w' rfl
    have hmul : diagAut Q δ hM w = diagAut Q δ hM w' * Q.cs.simple (δ i) := by
      rw [← hw_eq, map_mul, diagAut_simple]
    rw [hmul]
    have hstep : Q.cs.length (diagAut Q δ hM w' * Q.cs.simple (δ i)) ≤ Q.cs.length (diagAut Q δ hM w') + 1 := by
      rcases Q.cs.length_mul_simple (diagAut Q δ hM w') (δ i) with h1 | h2 <;> omega
    omega

lemma length_diagAut (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j)
    (hinv : δ * δ = 1) (w : Q.G) : Q.cs.length (diagAut Q δ hM w) = Q.cs.length w := by
  refine le_antisymm (length_diagAut_le Q δ hM w) ?_
  calc Q.cs.length w = Q.cs.length (diagAut Q δ hM (diagAut Q δ hM w)) := by
        rw [diagAut_inv_apply Q δ hM hinv]
    _ ≤ Q.cs.length (diagAut Q δ hM w) := length_diagAut_le Q δ hM _

def Qdelta (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Subgroup Q.G where
  carrier := {w | ∀ v, dlin Q δ (grp Q w v) = grp Q w (dlin Q δ v)}
  one_mem' _ := by simp [grp]
  mul_mem' {a b} ha hb v := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [grp_mul, grp_mul, ha, hb]
  inv_mem' {a} ha v := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs a
    change grp Q a (dlin Q δ (grp Q a⁻¹ v)) = grp Q a (grp Q a⁻¹ (dlin Q δ v))
    rw [← ha (grp Q a⁻¹ v)]
    simp only [grp, F16.Glue.geometricRepresentation_apply_inv_apply]

lemma mem_Qdelta_iff_diagAut (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j) (w : Q.G) :
    w ∈ Qdelta Q δ ↔ diagAut Q δ hM w = w := by
  constructor
  · intro hw
    apply F16.Glue.geometricRepresentation_injective Q.cs
    refine LinearMap.ext fun x => ?_
    have h1 := dlin_grp_eq_grp_diagAut Q δ hM w ((dlin Q δ⁻¹) x)
    have h2 : dlin Q δ (dlin Q δ⁻¹ x) = x := by
      ext k
      rw [dlin_apply, dlin_apply]
      change x (δ (δ.symm k)) = x k
      rw [Equiv.apply_symm_apply]
    have h3 := hw (dlin Q δ⁻¹ x)
    rw [h2] at h1 h3
    exact h1.symm.trans h3
  · intro hw v
    rw [dlin_grp_eq_grp_diagAut Q δ hM w v, hw]

noncomputable def sOrb (Q : CoxFactor) (δ : Equiv.Perm Q.B) (i : Q.B) : Q.G :=
  if δ i = i then Q.cs.simple i else Q.cs.simple i * Q.cs.simple (δ i)

lemma sOrb_mem_Qdelta (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (i : Q.B) : sOrb Q δ i ∈ Qdelta Q δ := by
  rw [mem_Qdelta_iff_diagAut Q δ hcol.1]
  unfold sOrb
  split_ifs with h
  · rw [diagAut_simple, h]
  · have hδ : δ (δ i) = i := congrArg (fun p : Equiv.Perm Q.B => p i) hinv
    have hcomm : Commute (Q.cs.simple i) (Q.cs.simple (δ i)) :=
      Q.chi.comm i (δ i) (hcol.2 i).symm
    rw [map_mul, diagAut_simple, diagAut_simple, hδ, hcomm.eq]

lemma sOrb_mem_parabolic (Q : CoxFactor) (δ : Equiv.Perm Q.B) {K : Set Q.B}
    (hK : ∀ i, i ∈ K ↔ δ i ∈ K) {i : Q.B} (hi : i ∈ K) :
    sOrb Q δ i ∈ parabolic Q.cs K := by
  unfold sOrb
  split_ifs
  · exact F16.Glue.simple_mem_parabolic Q.cs hi
  · exact Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs hi)
      (F16.Glue.simple_mem_parabolic Q.cs ((hK i).mp hi))

lemma length_mul_sOrb_lt (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    {x : Q.G} (hx : x ∈ Qdelta Q δ) {i : Q.B}
    (hlt : Q.cs.length (x * Q.cs.simple i) < Q.cs.length x) :
    Q.cs.length (x * sOrb Q δ i) < Q.cs.length x := by
  unfold sOrb
  split_ifs with h
  · exact hlt
  · rw [← mul_assoc]
    have hnp_i : F9.IsNonpos (grp Q x (simpleRoot i)) :=
      F9.Glue.nonpos_of_length_gt Q.cs x i hlt
    have hnp_di : F9.IsNonpos (grp Q x (simpleRoot (δ i))) := by
      rw [← dlin_simpleRoot Q δ i, ← hx (simpleRoot i)]
      intro k
      rw [dlin_apply]
      exact hnp_i (δ.symm k)
    have hform0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot (δ i)) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm h) (hcol.2 i).symm
    have hfix_si : grp Q (Q.cs.simple i) (simpleRoot (δ i)) = simpleRoot (δ i) := by
      rw [grp, F16.Glue.geometricRepresentation_simple_apply, hform0, mul_zero, zero_smul, sub_zero]
    have hnp_xsi : F9.IsNonpos (grp Q (x * Q.cs.simple i) (simpleRoot (δ i))) := by
      rw [grp_mul, hfix_si]
      exact hnp_di
    exact (length_lt_of_nonpos hnp_xsi).trans hlt

lemma form_eq_sum16 (Q : CoxFactor) (v x : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M v x =
      ∑ k ∈ v.support, v k * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

lemma finsupp_sum_apply {ι : Type*} (Q : CoxFactor) (s : Finset ι) (f : ι → (Q.B →₀ ℝ)) (k : Q.B) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  simp

lemma grp_mem_parabolic_support (Q : CoxFactor) {K : Set Q.B} {w : Q.G}
    (hw : w ∈ parabolic Q.cs K) {v : Q.B →₀ ℝ} (hv : ∀ k, k ∉ K → v k = 0) :
    ∀ k, k ∉ K → (grp Q w v) k = 0 := by
  rw [F16.Glue.parabolic_eq_F9] at hw
  have hmem := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hw
  obtain ⟨ω, hωK, rfl⟩ := hmem
  clear hw
  induction ω with
  | nil => simpa [grp]
  | cons i ω ih =>
    simp only [CoxeterSystem.wordProd_cons, grp_mul]
    have hrec : ∀ k, k ∉ K → (grp Q (Q.cs.wordProd ω) v) k = 0 :=
      ih (fun j hj => hωK j (List.mem_cons_of_mem i hj))
    intro k hk
    rw [grp, F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, simpleRoot, Finsupp.single_apply]
    have hik : i ≠ k := fun h => hk (h ▸ hωK i List.mem_cons_self)
    rw [ite_eq_right hik, mul_zero, sub_zero, hrec k hk]

lemma grp_mem_parabolic_diff_support (Q : CoxFactor) {K : Set Q.B} {w : Q.G}
    (hw : w ∈ parabolic Q.cs K) (v : Q.B →₀ ℝ) :
    ∀ k, k ∉ K → (grp Q w v) k = v k := by
  rw [F16.Glue.parabolic_eq_F9] at hw
  obtain ⟨ω, hωK, rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hw
  clear hw
  induction ω with
  | nil => simp [grp]
  | cons i ω ih =>
    simp only [CoxeterSystem.wordProd_cons, grp_mul]
    intro k hk
    rw [grp, F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, simpleRoot, Finsupp.single_apply]
    have hik : i ≠ k := fun h => hk (h ▸ hωK i List.mem_cons_self)
    rw [ite_eq_right hik, mul_zero, sub_zero, ih (fun j hj => hωK j (List.mem_cons_of_mem i hj)) k hk]

lemma grp_nonneg_support_of_min (Q : CoxFactor) {K : Set Q.B} {x : Q.G}
    (hmin : ∀ i ∈ K, Q.cs.length x < Q.cs.length (x * Q.cs.simple i))
    {v : Q.B →₀ ℝ} (hv_nn : F9.IsNonneg v) (hv_sup : ∀ k, k ∉ K → v k = 0) :
    F9.IsNonneg (grp Q x v) := by
  intro k
  conv_rhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, finsupp_sum_apply]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hiK : i ∈ K := by
    by_contra hni
    exact Finsupp.mem_support_iff.mp hi (hv_sup i hni)
  have hxi : F9.IsNonneg (grp Q x (simpleRoot i)) :=
    F9.Glue.nonneg_of_length_lt Q.cs x i (hmin i hiK)
  exact mul_nonneg (hv_nn i) (hxi k)

lemma length_mul_eq_add_of_min (Q : CoxFactor) {K : Set Q.B} {x w : Q.G}
    (hw : w ∈ parabolic Q.cs K) (hmin : ∀ i ∈ K, Q.cs.length x < Q.cs.length (x * Q.cs.simple i)) :
    Q.cs.length (x * w) = Q.cs.length x + Q.cs.length w := by
  obtain ⟨n, hn⟩ : ∃ n, Q.cs.length w = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases hw1 : w = 1
  · subst hw1; simp
  · obtain ⟨i, hiK, hdesc⟩ := F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one Q.cs hw hw1
    let w' := w * Q.cs.simple i
    have hw'_mem : w' ∈ parabolic Q.cs K := Subgroup.mul_mem _ hw (F16.Glue.simple_mem_parabolic Q.cs hiK)
    have hw_eq : w' * Q.cs.simple i = w := by simp [w', mul_assoc]
    have hw'_lt : Q.cs.length w' < Q.cs.length w := hdesc
    have hlen_w : Q.cs.length w = Q.cs.length w' + 1 := by
      rcases Q.cs.length_mul_simple w i with h1 | h2
      · change Q.cs.length w' = Q.cs.length w + 1 at h1; omega
      · change Q.cs.length w' + 1 = Q.cs.length w at h2; exact h2.symm
    have hw'_pos : Q.cs.length w' < Q.cs.length (w' * Q.cs.simple i) := by
      rw [hw_eq]; exact hw'_lt
    have hv_nn : F9.IsNonneg (grp Q w' (simpleRoot i)) :=
      F9.Glue.nonneg_of_length_lt Q.cs w' i hw'_pos
    have hv_sup : ∀ k, k ∉ K → (grp Q w' (simpleRoot i)) k = 0 := by
      refine grp_mem_parabolic_support Q hw'_mem fun k hk => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hiK)
      simp [simpleRoot, Finsupp.single_apply, ite_eq_right hik]
    have hxv_nn : F9.IsNonneg (grp Q (x * w') (simpleRoot i)) := by
      rw [grp_mul]
      exact grp_nonneg_support_of_min Q hmin hv_nn hv_sup
    have hx_gt : Q.cs.length (x * w') < Q.cs.length ((x * w') * Q.cs.simple i) :=
      length_gt_of_nonneg hxv_nn
    have hx_eq : Q.cs.length ((x * w') * Q.cs.simple i) = Q.cs.length (x * w') + 1 := by
      rcases Q.cs.length_mul_simple (x * w') i with h1 | h2
      · exact h1
      · omega
    have hih := ih (Q.cs.length w') (by omega) hw'_mem rfl
    have hxw : x * w = (x * w') * Q.cs.simple i := by rw [mul_assoc, hw_eq]
    rw [hxw, hx_eq, hih]
    omega

lemma parabolic_fix_eq_of_chamber (Q : CoxFactor) (K₀ : Set Q.B) (z : Q.B →₀ ℝ)
    (hz : ∀ i ∈ K₀, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) z)
    {g : Q.G} (hg : g ∈ parabolic Q.cs K₀) :
    grp Q g z = z ↔ g ∈ parabolic Q.cs {i ∈ K₀ | F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) z = 0} := by
  constructor
  · intro hfix
    obtain ⟨n, hn⟩ : ∃ n, Q.cs.length g = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing g with
    | _ n ih =>
    by_cases hg1 : g = 1
    · subst hg1; exact Subgroup.one_mem _
    · obtain ⟨i, hiK, hdesc⟩ := F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one Q.cs hg hg1
      have hnp : F9.IsNonpos (grp Q g (simpleRoot i)) := F9.Glue.nonpos_of_length_gt Q.cs g i hdesc
      have hsup : ∀ k, k ∉ K₀ → (grp Q g (simpleRoot i)) k = 0 := by
        refine grp_mem_parabolic_support Q hg fun k hk => ?_
        have hik : i ≠ k := fun h => hk (h ▸ hiK)
        simp [simpleRoot, Finsupp.single_apply, ite_eq_right hik]
      have hB_le : F16.CoxeterMatrix.geometricForm Q.M (grp Q g (simpleRoot i)) z ≤ 0 := by
        rw [form_eq_sum16]
        refine Finset.sum_nonpos fun k _ => ?_
        by_cases hkK : k ∈ K₀
        · exact mul_nonpos_of_nonpos_of_nonneg (hnp k) (hz k hkK)
        · rw [hsup k hkK, zero_mul]
      have hB_eq : F16.CoxeterMatrix.geometricForm Q.M (grp Q g (simpleRoot i)) z =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) z := by
        conv_lhs => rw [← hfix]
        exact F16.Glue.geometricForm_geometricRepresentation Q.cs g (simpleRoot i) z
      have hi0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) z = 0 :=
        le_antisymm (hB_eq ▸ hB_le) (hz i hiK)
      have hsi_fix : grp Q (Q.cs.simple i) z = z := by
        rw [grp, F16.Glue.geometricRepresentation_simple_apply, hi0, mul_zero, zero_smul, sub_zero]
      have hg'_mem : g * Q.cs.simple i ∈ parabolic Q.cs K₀ :=
        Subgroup.mul_mem _ hg (F16.Glue.simple_mem_parabolic Q.cs hiK)
      have hg'_fix : grp Q (g * Q.cs.simple i) z = z := by
        rw [grp_mul, hsi_fix, hfix]
      have hg'_sub := ih (Q.cs.length (g * Q.cs.simple i)) (hn ▸ hdesc) hg'_mem hg'_fix rfl
      have hsi_sub : Q.cs.simple i ∈ parabolic Q.cs {i ∈ K₀ | F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) z = 0} :=
        F16.Glue.simple_mem_parabolic Q.cs ⟨hiK, hi0⟩
      have hmul : (g * Q.cs.simple i) * Q.cs.simple i = g := by simp [mul_assoc]
      rw [← hmul]
      exact Subgroup.mul_mem _ hg'_sub hsi_sub
  · intro hg_sub
    clear hg
    rw [F16.Glue.parabolic_eq_F9] at hg_sub
    obtain ⟨ω, hω, rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hg_sub
    clear hg_sub
    induction ω with
    | nil => simp [grp]
    | cons i ω ih =>
      simp only [CoxeterSystem.wordProd_cons, grp_mul]
      rw [ih (fun j hj => hω j (List.mem_cons_of_mem i hj))]
      have hi0 := (hω i List.mem_cons_self).2
      rw [grp, F16.Glue.geometricRepresentation_simple_apply, hi0, mul_zero, zero_smul, sub_zero]

lemma exists_mem_closedChamber_Qdelta (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) {v : Q.B →₀ ℝ} (hv : dlin Q δ v = v) :
    ∃ h ∈ Qdelta Q δ, grp Q h v ∈ F9.closedChamber Q.M := by
  classical
  have : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  let ρ : Q.B →₀ ℝ := ∑ k : Q.B, ω k
  have hBρ : ∀ i : Q.B, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) ρ = 1 := by
    intro i
    simp only [ρ, map_sum]
    rw [Finset.sum_eq_single i]
    · exact (hω i i).trans (ite_eq_left rfl)
    · intro k _ hki
      exact (hω k i).trans (ite_eq_right hki.symm)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let S : Finset Q.G := Finset.univ.filter (fun g : Q.G => g ∈ Qdelta Q δ)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (Qdelta Q δ).one_mem⟩⟩
  obtain ⟨h, hhS, hhmax⟩ := Finset.exists_max_image S
    (fun g => F16.CoxeterMatrix.geometricForm Q.M (grp Q g v) ρ) hS_ne
  have hhQd : h ∈ Qdelta Q δ := (Finset.mem_filter.mp hhS).2
  refine ⟨h, hhQd, fun i => ?_⟩
  change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q h v)
  by_contra hlt
  rw [not_le] at hlt
  let w := grp Q h v
  have hwδ : dlin Q δ w = w := by
    simp only [w, hhQd v, hv]
  have hB_di : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) w =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w := by
    conv_lhs => rw [← hwδ]
    exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) i w
  let h' := sOrb Q δ i * h
  have hh'S : h' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ h', (Qdelta Q δ).mul_mem (sOrb_mem_Qdelta Q δ hcol hinv i) hhQd⟩
  have hmax := hhmax h' hh'S
  have hval : F16.CoxeterMatrix.geometricForm Q.M (grp Q h' v) ρ =
      if δ i = i then
        F16.CoxeterMatrix.geometricForm Q.M w ρ - 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w
      else
        F16.CoxeterMatrix.geometricForm Q.M w ρ - 4 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w := by
    simp only [h', grp_mul]
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q (sOrb Q δ i) w) ρ = _
    unfold sOrb
    split_ifs with hdi
    · simp only [grp, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← F16.Glue.geometricForm_comm,
        hBρ i, mul_one]
    · have hform0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot (δ i)) = 0 :=
        F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm hdi) (hcol.2 i).symm
      rw [grp_mul]
      simp only [grp, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← F16.Glue.geometricForm_comm,
        hform0, mul_zero, zero_smul, sub_zero, hBρ i, hBρ (δ i), hB_di]
      ring
  rw [hval] at hmax
  split_ifs at hmax <;> linarith

lemma parabolic_longest_spec (Q : CoxFactor) (K : Set Q.B) :
    longest Q.cs K ∈ parabolic Q.cs K ∧
      (∀ s ∈ K, Q.cs.length (longest Q.cs K * Q.cs.simple s) < Q.cs.length (longest Q.cs K)) ∧
      (∀ v ∈ parabolic Q.cs K, Q.cs.length (longest Q.cs K * v) + Q.cs.length v = Q.cs.length (longest Q.cs K)) ∧
      Q.cs.length (longest Q.cs K) =
        Nat.card {t : Q.G // ∃ w ∈ parabolic Q.cs K, ∃ i ∈ K, t = w * Q.cs.simple i * w⁻¹} ∧
      longest Q.cs K * longest Q.cs K = 1 ∧
      (∀ v ∈ parabolic Q.cs K, Q.cs.length v ≤ Q.cs.length (longest Q.cs K)) ∧
      (∀ v ∈ parabolic Q.cs K, Q.cs.length v = Q.cs.length (longest Q.cs K) → v = longest Q.cs K) :=
  F7.longest_spec Q.cs K Subtype.finite

lemma parabolic_opp_spec (Q : CoxFactor) (K : Set Q.B) :
    (∀ i ∈ K, F16.opp Q.cs K i ∈ K ∧
        longest Q.cs K * Q.cs.simple i * longest Q.cs K = Q.cs.simple (F16.opp Q.cs K i)) ∧
      (∀ i ∈ K, F16.opp Q.cs K (F16.opp Q.cs K i) = i) ∧
      (∀ i ∈ K, ∀ j ∈ K, Q.M (F16.opp Q.cs K i) (F16.opp Q.cs K j) = Q.M i j) :=
  F7.opp_spec Q.cs K Subtype.finite

lemma eq_longest_of_all_descents (Q : CoxFactor) {K : Set Q.B} {w : Q.G}
    (hw : w ∈ parabolic Q.cs K) (hdesc : ∀ i ∈ K, Q.cs.length (w * Q.cs.simple i) < Q.cs.length w) :
    w = longest Q.cs K := by
  have hspec := parabolic_longest_spec Q K
  let w₀ := longest Q.cs K
  let v := w₀ * w
  have hv_mem : v ∈ parabolic Q.cs K := Subgroup.mul_mem _ hspec.1 hw
  have hw₀_sq : w₀ * w₀ = 1 := hspec.2.2.2.2.1
  have hwv : w₀ * v = w := by simp [v, ← mul_assoc, hw₀_sq]
  by_cases hv1 : v = 1
  · rw [← hwv, hv1, mul_one]
  · exfalso
    obtain ⟨i, hiK, hvi⟩ := F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one Q.cs hv_mem hv1
    have hvi_lt : Q.cs.length (v * Q.cs.simple i) < Q.cs.length v := by
      dsimp [CoxeterSystem.IsRightDescent] at hvi
      exact hvi
    have h1 := hspec.2.2.1 v hv_mem
    have h2 := hspec.2.2.1 (v * Q.cs.simple i) (Subgroup.mul_mem _ hv_mem (F16.Glue.simple_mem_parabolic Q.cs hiK))
    have hw_si : w₀ * (v * Q.cs.simple i) = w * Q.cs.simple i := by rw [← mul_assoc, hwv]
    rw [hwv] at h1
    rw [hw_si] at h2
    have hwi := hdesc i hiK
    omega

lemma grp_longest_parabolic_simpleRoot (Q : CoxFactor) {K : Set Q.B} {i : Q.B} (hi : i ∈ K) :
    grp Q (longest Q.cs K) (simpleRoot i) = -simpleRoot (F16.opp Q.cs K i) := by
  have hls := parabolic_longest_spec Q K
  have hos := parabolic_opp_spec Q K
  let j := F16.opp Q.cs K i
  let w₀ := longest Q.cs K
  have hw₀_sq : w₀ * w₀ = 1 := hls.2.2.2.2.1
  have hconj : w₀ * Q.cs.simple i = Q.cs.simple j * w₀ := by
    calc w₀ * Q.cs.simple i = w₀ * Q.cs.simple i * 1 := by simp
      _ = w₀ * Q.cs.simple i * (w₀ * w₀) := by rw [hw₀_sq]
      _ = (w₀ * Q.cs.simple i * w₀) * w₀ := by simp [mul_assoc]
      _ = Q.cs.simple j * w₀ := by rw [(hos.1 i hi).2]
  let β := grp Q w₀ (simpleRoot i)
  have hsj_neg : grp Q (Q.cs.simple j) β = -β := by
    change grp Q (Q.cs.simple j) (grp Q w₀ (simpleRoot i)) = -grp Q w₀ (simpleRoot i)
    have hsi : grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i :=
      F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs i
    rw [← grp_mul, ← hconj, grp_mul, hsi, map_neg]
  have hsj_refl : grp Q (Q.cs.simple j) β =
      β - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β) • simpleRoot j := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply]
  have hβ_smul : β = F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β • simpleRoot j := by
    have h2 : (2 : ℝ) • β = (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β) • simpleRoot j := by
      have hsub := hsj_neg.symm.trans hsj_refl
      calc (2 : ℝ) • β = β - (-β) := by module
        _ = β - (β - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β) • simpleRoot j) := by rw [hsub]
        _ = (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β) • simpleRoot j := by module
    have hmul := congrArg (fun x : Q.B →₀ ℝ => ((1 / 2 : ℝ) • x)) h2
    simpa [smul_smul] using hmul
  have hB1 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β *
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β = 1 := by
    have hself : F16.CoxeterMatrix.geometricForm Q.M β β = 1 :=
      F16.Glue.geometricForm_root_self Q.cs w₀ i
    conv_lhs at hself => rw [hβ_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      F16.Glue.geometricForm_simpleRoot_self] at hself
    linarith
  have hnp : F9.IsNonpos β := F9.Glue.nonpos_of_length_gt Q.cs w₀ i (hls.2.1 i hi)
  have hle0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) β ≤ 0 := by
    have hj := hnp j
    conv_lhs at hj => rw [hβ_smul]
    simpa [simpleRoot] using hj
  rcases mul_self_eq_one_iff.mp hB1 with h1 | hm1
  · linarith
  · change β = -simpleRoot j
    rw [hβ_smul, hm1, neg_one_smul]

lemma longest_mem_Qdelta (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j) (hinv : δ * δ = 1)
    {K : Set Q.B} (hK : ∀ i, i ∈ K ↔ δ i ∈ K) :
    longest Q.cs K ∈ Qdelta Q δ := by
  rw [mem_Qdelta_iff_diagAut Q δ hM]
  refine eq_longest_of_all_descents Q ?_ ?_
  · have hmem := (parabolic_longest_spec Q K).1
    rw [F16.Glue.parabolic_eq_F9] at hmem ⊢
    obtain ⟨ω, hω, hprod⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hmem
    rw [← hprod]
    clear hmem hprod
    induction ω with
    | nil => simp
    | cons i ω ih =>
      simp only [CoxeterSystem.wordProd_cons, map_mul, diagAut_simple]
      exact Subgroup.mul_mem _
        (F16.Glue.simple_mem_parabolic Q.cs ((hK i).mp (hω i List.mem_cons_self)))
        (ih (fun j hj => hω j (List.mem_cons_of_mem i hj)))
  · intro i hi
    have hδ : δ (δ i) = i := congrArg (fun p : Equiv.Perm Q.B => p i) hinv
    have h1 : diagAut Q δ hM (longest Q.cs K) * Q.cs.simple i =
        diagAut Q δ hM (longest Q.cs K * Q.cs.simple (δ i)) := by
      rw [map_mul, diagAut_simple, hδ]
    rw [h1, length_diagAut Q δ hM hinv, length_diagAut Q δ hM hinv]
    exact (parabolic_longest_spec Q K).2.1 (δ i) ((hK i).mp hi)

lemma opp_comm_delta (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j) (hinv : δ * δ = 1)
    {K : Set Q.B} (hK : ∀ i, i ∈ K ↔ δ i ∈ K) {i : Q.B} (hi : i ∈ K) :
    F16.opp Q.cs K (δ i) = δ (F16.opp Q.cs K i) := by
  have hw₀ := longest_mem_Qdelta Q δ hM hinv hK
  have h1 : grp Q (longest Q.cs K) (simpleRoot (δ i)) =
      -simpleRoot (F16.opp Q.cs K (δ i)) :=
    grp_longest_parabolic_simpleRoot Q ((hK i).mp hi)
  have h2 : grp Q (longest Q.cs K) (simpleRoot (δ i)) =
      -simpleRoot (δ (F16.opp Q.cs K i)) := by
    rw [← dlin_simpleRoot Q δ i, ← hw₀ (simpleRoot i),
      grp_longest_parabolic_simpleRoot Q hi, map_neg, dlin_simpleRoot]
  have h3 := congrArg (fun f : Q.B →₀ ℝ => f (F16.opp Q.cs K (δ i))) (h1.symm.trans h2)
  simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, ite_true] at h3
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h3
  linarith

noncomputable def compGraph (Q : CoxFactor) (Mset : Finset Q.B) : SimpleGraph Q.B :=
  SimpleGraph.fromRel (fun a b : Q.B => a ∈ Mset ∧ b ∈ Mset ∧ a ≠ b ∧ Q.M a b ≠ 2)

lemma linearIndependent_simpleRoot_sub (Q : CoxFactor) (C : Finset Q.B) :
    LinearIndependent ℝ (fun k : ↥C => (simpleRoot k.1 : Q.B →₀ ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h0 := congrArg (fun f : Q.B →₀ ℝ => f k.1) hc
  rw [finsupp_sum_apply, Finsupp.zero_apply, Finset.sum_eq_single k] at h0
  · simpa [Finsupp.smul_apply, simpleRoot] using h0
  · intro j _ hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
    rw [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply, ite_eq_right hne, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma sum_simpleRoot_apply (Q : CoxFactor) (f : Q.B → ℝ) (S : Finset Q.B) (k : Q.B) :
    (∑ j ∈ S, f j • simpleRoot j) k = if k ∈ S then f k else 0 := by
  rw [finsupp_sum_apply]
  have hterm : ∀ j ∈ S, (f j • simpleRoot j) k = if j = k then f k else 0 := by
    intro j _
    rw [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hjk => ite_eq_right hjk) (fun h => absurd hk h), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j hj => ite_eq_right fun (h : j = k) => hk (h ▸ hj)

lemma finrank_span_simpleRoot (Q : CoxFactor) (C : Finset Q.B) :
    Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (fun k : ↥C => (simpleRoot k.1 : Q.B →₀ ℝ)))) =
      C.card := by
  classical
  let V := Submodule.span ℝ (Set.range (fun k : ↥C => (simpleRoot k.1 : Q.B →₀ ℝ)))
  let φ : (↥C →₀ ℝ) →ₗ[ℝ] ↥V :=
    { toFun := fun c => ⟨∑ k : ↥C, c k • simpleRoot k.1,
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
      map_add' := fun a b => Subtype.ext (by
        simp [Finset.sum_add_distrib, add_smul])
      map_smul' := fun r a => Subtype.ext (by
        simp [Finset.smul_sum, smul_smul]) }
  have hinj : Function.Injective φ := by
    intro a b hab
    have hsub : ∑ k : ↥C, a k • (simpleRoot k.1 : Q.B →₀ ℝ) =
        ∑ k : ↥C, b k • (simpleRoot k.1 : Q.B →₀ ℝ) :=
      congrArg (fun x : ↥V => (x : Q.B →₀ ℝ)) hab
    have h0 : ∑ k : ↥C, (a k - b k) • (simpleRoot k.1 : Q.B →₀ ℝ) = 0 := by
      have hsub' := sub_eq_zero.mpr hsub
      rw [← Finset.sum_sub_distrib] at hsub'
      simpa only [← sub_smul] using hsub'
    have hc := (Fintype.linearIndependent_iff.mp (linearIndependent_simpleRoot_sub Q C)) (a - b) h0
    ext k
    exact sub_eq_zero.mp (hc k)
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨k, rfl⟩ := hy
      refine ⟨Finsupp.single k 1, Subtype.ext ?_⟩
      change ∑ k' : ↥C, (Finsupp.single k (1 : ℝ)) k' • simpleRoot k'.1 = simpleRoot k.1
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Finsupp.single_apply, ite_eq_right hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    | zero => exact ⟨0, by simp [φ]⟩
    | add x y _ _ hx' hy' =>
      obtain ⟨a, ha⟩ := hx'
      obtain ⟨b, hb⟩ := hy'
      exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | smul r x _ hx' =>
      obtain ⟨a, ha⟩ := hx'
      exact ⟨r • a, by rw [map_smul, ha]; rfl⟩
  let e : (↥C →₀ ℝ) ≃ₗ[ℝ] ↥V := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact (e.finrank_eq.symm.trans (Module.finrank_finsupp_self ℝ)).trans (Fintype.card_coe C)

lemma even_card_comp_erase (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    {L : Finset Q.B} {u : Q.G} (hNF : IsNF Q L u δ) (hfix : FixTriv Q u δ (-1))
    {s : Q.B} (hsL : s ∉ L) (hsδ : δ s = s) :
    Q.chi.colour (F16.opp Q.cs ↑(insert s L) s) = Q.chi.colour s := by
  classical
  let Mset := insert s L
  let Γ := Mset.filter (fun i => (compGraph Q Mset).Reachable s i)
  have hMset_δ : ∀ i, i ∈ Mset ↔ δ i ∈ Mset := by
    intro i
    simp only [Mset, Finset.mem_insert]
    constructor
    · rintro (rfl | hiL)
      · exact Or.inl hsδ
      · exact Or.inr ((hNF.1 i).mp hiL)
    · rintro (hi | hiL)
      · have hδs : δ (δ i) = i := congrArg (fun p : Equiv.Perm Q.B => p i) hinv
        have hi_eq : i = s := by
          have := congrArg δ hi
          rwa [hsδ, hδs] at this
        exact Or.inl hi_eq
      · exact Or.inr ((hNF.1 i).mpr hiL)
  have hsΓ : s ∈ Γ := Finset.mem_filter.mpr ⟨Finset.mem_insert_self s L, SimpleGraph.Reachable.refl s⟩
  have hΓ_sub : Γ ⊆ Mset := Finset.filter_subset _ _
  have hC_sub : Γ.erase s ⊆ L := by
    intro i hi
    rcases Finset.mem_insert.mp (hΓ_sub (Finset.mem_of_mem_erase hi)) with h | hiL
    · exact absurd (h ▸ hi) (Finset.notMem_erase s Γ)
    · exact hiL
  have horth : ∀ j ∈ Mset, j ∉ Γ → ∀ k ∈ Γ, j ≠ k ∧ Q.M j k = 2 := by
    intro j hjM hjΓ k hkΓ
    have hkM := hΓ_sub hkΓ
    have hjk : j ≠ k := fun h => hjΓ (h ▸ hkΓ)
    refine ⟨hjk, ?_⟩
    by_contra hne2
    have hadj : (compGraph Q Mset).Adj k j :=
      (SimpleGraph.fromRel_adj _ k j).mpr ⟨hjk.symm, Or.inl ⟨hkM, hjM, hjk.symm, by rwa [Q.M.symmetric]⟩⟩
    exact hjΓ (Finset.mem_filter.mpr ⟨hjM, (Finset.mem_filter.mp hkΓ).2.trans hadj.reachable⟩)
  have hcomp_δ : ∀ i j, (compGraph Q Mset).Adj i j → (compGraph Q Mset).Adj (δ i) (δ j) := by
    intro i j hij
    rcases (SimpleGraph.fromRel_adj _ i j).mp hij with ⟨hne, ⟨hiM, hjM, _, hM⟩ | ⟨hjM, hiM, _, hM⟩⟩
    · refine (SimpleGraph.fromRel_adj _ (δ i) (δ j)).mpr
        ⟨fun e => hne (δ.injective e), Or.inl ⟨(hMset_δ i).mp hiM, (hMset_δ j).mp hjM,
          fun e => hne (δ.injective e), by rwa [hcol.1]⟩⟩
    · refine (SimpleGraph.fromRel_adj _ (δ i) (δ j)).mpr
        ⟨fun e => hne (δ.injective e), Or.inr ⟨(hMset_δ j).mp hjM, (hMset_δ i).mp hiM,
          fun e => hne (δ.injective e.symm), by rwa [hcol.1]⟩⟩
  have hreach_walk : ∀ {a b}, (compGraph Q Mset).Walk a b → (compGraph Q Mset).Reachable (δ a) (δ b) := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hcomp_δ _ _ h).reachable.trans ih
  have hreach_δ : ∀ i, (compGraph Q Mset).Reachable s i → (compGraph Q Mset).Reachable s (δ i) := by
    intro i ⟨w⟩
    rw [← hsδ]
    exact hreach_walk w
  have hΓ_δ : ∀ i, i ∈ Γ ↔ δ i ∈ Γ := by
    have hδ2 : ∀ i, δ (δ i) = i := fun i => congrArg (fun p : Equiv.Perm Q.B => p i) hinv
    intro i
    simp only [Γ, Finset.mem_filter]
    constructor
    · rintro ⟨hiM, hri⟩
      exact ⟨(hMset_δ i).mp hiM, hreach_δ i hri⟩
    · rintro ⟨hdiM, hrdi⟩
      refine ⟨(hMset_δ i).mpr hdiM, ?_⟩
      have h1 := hreach_δ (δ i) hrdi
      rwa [hδ2 i] at h1
  let C := Γ.erase s
  have hC_δ : ∀ i, i ∈ C ↔ δ i ∈ C := by
    intro i
    simp only [C, Finset.mem_erase]
    constructor
    · rintro ⟨his, hiΓ⟩
      exact ⟨fun h => his (δ.injective (h.trans hsδ.symm)), (hΓ_δ i).mp hiΓ⟩
    · rintro ⟨hdis, hdiΓ⟩
      exact ⟨fun h => hdis (by rw [h, hsδ]), (hΓ_δ i).mpr hdiΓ⟩
  let V_C : Submodule ℝ (Q.B →₀ ℝ) :=
    Submodule.span ℝ (Set.range (fun k : ↥C => (simpleRoot k.1 : Q.B →₀ ℝ)))
  have hp_pres : ∀ x ∈ V_C, pLin Q u δ x ∈ V_C := by
    have hd_pres : ∀ x ∈ V_C, dlin Q δ x ∈ V_C := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨⟨k, hkC⟩, rfl⟩ := hy
        have hk' : δ k ∈ C := (hC_δ k).mp hkC
        rw [dlin_simpleRoot]
        exact Submodule.subset_span ⟨⟨δ k, hk'⟩, rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    have hg_pres : ∀ w ∈ parabolic Q.cs ↑L, ∀ x ∈ V_C, grp Q w x ∈ V_C := by
      intro w hw
      rw [F16.Glue.parabolic_eq_F9] at hw
      obtain ⟨ω, hω, rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hw
      clear hw
      induction ω with
      | nil => intro x hx; simpa [grp] using hx
      | cons j ω ih =>
        intro x hx
        simp only [CoxeterSystem.wordProd_cons, grp_mul]
        have hx' := ih (fun a ha => hω a (List.mem_cons_of_mem j ha)) x hx
        have hjL : j ∈ L := hω j List.mem_cons_self
        rw [grp, F16.Glue.geometricRepresentation_simple_apply]
        by_cases hjC : j ∈ C
        · exact Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjC⟩, rfl⟩))
        · have hjΓ : j ∉ Γ := fun h => hjC (Finset.mem_erase.mpr ⟨fun e => hsL (e ▸ hjL), h⟩)
          have hform0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q (Q.cs.wordProd ω) x) = 0 := by
            have hform_VC : ∀ y ∈ V_C, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) y = 0 := by
              intro y hy
              induction hy using Submodule.span_induction with
              | mem _ hy' =>
                obtain ⟨⟨k, hkC⟩, rfl⟩ := hy'
                have hjk := horth j (Finset.mem_insert_of_mem hjL) hjΓ k (Finset.mem_of_mem_erase hkC)
                dsimp only
                rw [F16.Glue.geometricForm_eq_F9]
                change F9.CoxeterMatrix.geometricForm Q.M (F9.simpleRoot j) (F9.simpleRoot k) = 0
                rw [F9.Glue.geometricForm_simpleRoot_simpleRoot, hjk.2]
                simp [Real.cos_pi_div_two]
              | zero => simp
              | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
              | smul r _ _ ha => rw [map_smul, smul_eq_mul, ha, mul_zero]
            exact hform_VC _ hx'
          rwa [hform0, mul_zero, zero_smul, sub_zero]
    intro x hx
    exact hg_pres u hNF.2.1 _ (hd_pres x hx)
  let core : InnerProductSpace.Core ℝ ↥V_C :=
    { inner := fun x y => F16.CoxeterMatrix.geometricForm Q.M x.1 y.1
      conj_inner_symm := fun x y => by
        show (starRingEnd ℝ) (F16.CoxeterMatrix.geometricForm Q.M y.1 x.1) =
          F16.CoxeterMatrix.geometricForm Q.M x.1 y.1
        rw [conj_trivial]
        exact F16.Glue.geometricForm_comm y.1 x.1
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (F16.CoxeterMatrix.geometricForm Q.M x.1 x.1)
        rw [RCLike.re_to_real]
        by_cases hx : x.1 = 0
        · rw [hx]; simp
        · exact le_of_lt (F16.Glue.geometricForm_pos Q.cs x.1 hx)
      add_left := fun x y z => LinearMap.map_add₂ (F16.CoxeterMatrix.geometricForm Q.M) x.1 y.1 z.1
      smul_left := fun x y r => by
        show F16.CoxeterMatrix.geometricForm Q.M (r • x.1) y.1 =
          (starRingEnd ℝ) r * F16.CoxeterMatrix.geometricForm Q.M x.1 y.1
        rw [conj_trivial]
        exact LinearMap.map_smul₂ (F16.CoxeterMatrix.geometricForm Q.M) r x.1 y.1
      definite := fun x hx => Subtype.ext (by
        by_contra hne
        exact (F16.Glue.geometricForm_pos Q.cs x.1 hne).ne' hx) }
  have hp_isom : ∀ x y : Q.B →₀ ℝ,
      F16.CoxeterMatrix.geometricForm Q.M (pLin Q u δ x) (pLin Q u δ y) =
        F16.CoxeterMatrix.geometricForm Q.M x y := by
    intro x y
    dsimp only [pLin, LinearMap.comp_apply, grp]
    rw [F16.Glue.geometricForm_geometricRepresentation]
    have hdx : dlin Q δ x = Finsupp.mapDomain δ x := by simp [dlin, Finsupp.lmapDomain_apply]
    have hdy : dlin Q δ y = Finsupp.mapDomain δ y := by simp [dlin, Finsupp.lmapDomain_apply]
    rw [hdx, hdy]
    clear hdx hdy
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hf, hg]
    | single i r =>
      rw [← Finsupp.smul_single_one, Finsupp.mapDomain_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, Finsupp.mapDomain_single]
      congr 1
      exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) i y
  let g_C : ↥V_C →ₗ[ℝ] ↥V_C := (pLin Q u δ).restrict hp_pres
  let iN : NormedAddCommGroup ↥V_C := @InnerProductSpace.Core.toNormedAddCommGroup ℝ ↥V_C _ _ _ core
  let iI : InnerProductSpace ℝ ↥V_C := InnerProductSpace.ofCore core.toCore
  have : FiniteDimensional ℝ ↥V_C := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  let g_C_iso : ↥V_C →ₗᵢ[ℝ] ↥V_C := LinearMap.isometryOfInner g_C (fun x y => hp_isom x.1 y.1)
  have hker_pos : LinearMap.ker (g_C_iso.toLinearMap - LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have hx_p : pLin Q u δ x.1 = x.1 := congrArg Subtype.val hx
    have hx_L : ∀ i ∈ L, grp Q (Q.cs.simple i) x.1 = x.1 := ((hNF.2.2 x.1).mp hx_p).1
    have horth_x : ∀ y ∈ V_C, F16.CoxeterMatrix.geometricForm Q.M y x.1 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hy' =>
        obtain ⟨⟨k, hkC⟩, rfl⟩ := hy'
        have hsk : grp Q (Q.cs.simple k) x.1 = x.1 := hx_L k (hC_sub hkC)
        rw [grp, F16.Glue.geometricRepresentation_simple_apply, sub_eq_self, smul_eq_zero] at hsk
        rcases hsk with h0 | hsr
        · dsimp only; linarith
        · exact absurd hsr (F9.Glue.simpleRoot_ne_zero k)
      | zero => simp
      | add _ _ _ _ ha hb => rw [LinearMap.map_add₂, ha, hb, add_zero]
      | smul r _ _ ha => rw [LinearMap.map_smul₂, smul_eq_mul, ha, mul_zero]
    have hself0 : F16.CoxeterMatrix.geometricForm Q.M x.1 x.1 = 0 := horth_x x.1 x.2
    apply Subtype.ext
    by_contra hne
    exact (F16.Glue.geometricForm_pos Q.cs x.1 hne).ne' hself0
  have hker_neg : LinearMap.ker (g_C_iso.toLinearMap + LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hx
    have hx_p : pLin Q u δ x.1 = (-1 : ℝ) • x.1 := by
      rw [neg_one_smul]
      exact congrArg Subtype.val hx
    exact Subtype.ext (hfix x.1 hx_p)
  have hpar := F9.Glue.parity_finrank_ker g_C_iso
  rw [hker_pos, hker_neg, finrank_bot] at hpar
  have hdim_eq : Module.finrank ℝ ↥V_C = C.card := finrank_span_simpleRoot Q C
  have heven_C : Even C.card := by
    rw [← hdim_eq]
    have hpar' : Even ((Module.finrank ℝ ↥V_C : ℤ)) := by simpa using hpar
    obtain ⟨k, hk⟩ := hpar'
    exact ⟨k.natAbs, by omega⟩
  let V_Γ : Submodule ℝ (Q.B →₀ ℝ) :=
    Submodule.span ℝ (Set.range (fun k : ↥Γ => (simpleRoot k.1 : Q.B →₀ ℝ)))
  have hVΓ_pres : ∀ w ∈ parabolic Q.cs ↑Mset, ∀ x ∈ V_Γ, grp Q w x ∈ V_Γ := by
    intro w hw
    rw [F16.Glue.parabolic_eq_F9] at hw
    obtain ⟨ω, hω, rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hw
    clear hw
    induction ω with
    | nil => intro x hx; simpa [grp] using hx
    | cons j ω ih =>
      intro x hx
      simp only [CoxeterSystem.wordProd_cons, grp_mul]
      have hx' := ih (fun a ha => hω a (List.mem_cons_of_mem j ha)) x hx
      have hjM : j ∈ Mset := hω j List.mem_cons_self
      rw [grp, F16.Glue.geometricRepresentation_simple_apply]
      by_cases hjΓ : j ∈ Γ
      · exact Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjΓ⟩, rfl⟩))
      · have hform0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q (Q.cs.wordProd ω) x) = 0 := by
          have hform_VG : ∀ y ∈ V_Γ, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) y = 0 := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem _ hy' =>
              obtain ⟨⟨k, hkΓ⟩, rfl⟩ := hy'
              have hjk := horth j hjM hjΓ k hkΓ
              dsimp only
              rw [F16.Glue.geometricForm_eq_F9]
              change F9.CoxeterMatrix.geometricForm Q.M (F9.simpleRoot j) (F9.simpleRoot k) = 0
              rw [F9.Glue.geometricForm_simpleRoot_simpleRoot, hjk.2]
              simp [Real.cos_pi_div_two]
            | zero => simp
            | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
            | smul r _ _ ha => rw [map_smul, smul_eq_mul, ha, mul_zero]
          exact hform_VG _ hx'
        rwa [hform0, mul_zero, zero_smul, sub_zero]
  have hopp_s : F16.opp Q.cs ↑Mset s ∈ Γ := by
    have hlong_s : grp Q (longest Q.cs ↑Mset) (simpleRoot s) ∈ V_Γ :=
      hVΓ_pres _ (parabolic_longest_spec Q ↑Mset).1 (simpleRoot s) (Submodule.subset_span ⟨⟨s, hsΓ⟩, rfl⟩)
    have hsM : s ∈ (Mset : Set Q.B) := Finset.mem_insert_self s L
    rw [grp_longest_parabolic_simpleRoot Q hsM] at hlong_s
    have hneg_mem : simpleRoot (F16.opp Q.cs ↑Mset s) ∈ V_Γ := by
      have := Submodule.neg_mem V_Γ hlong_s
      simpa using this
    by_contra hnot
    have hval0 : ∀ x ∈ V_Γ, x (F16.opp Q.cs ↑Mset s) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨⟨k, hkΓ⟩, rfl⟩ := hy
        have hne : k ≠ F16.opp Q.cs ↑Mset s := fun h => hnot (h ▸ hkΓ)
        simp [simpleRoot, Finsupp.single_apply, ite_eq_right hne]
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul r _ _ ha => simp [ha]
    have h1 := hval0 _ hneg_mem
    simp [simpleRoot] at h1
  have hos := parabolic_opp_spec Q ↑Mset
  have hopp_Γ : ∀ i ∈ Γ, F16.opp Q.cs ↑Mset i ∈ Γ := by
    intro i hiΓ
    have hreach := (Finset.mem_filter.mp hiΓ).2
    refine Finset.mem_filter.mpr ⟨(hos.1 i (hΓ_sub hiΓ)).1, ?_⟩
    have hopp_adj : ∀ a b, (compGraph Q Mset).Adj a b →
        (compGraph Q Mset).Adj (F16.opp Q.cs ↑Mset a) (F16.opp Q.cs ↑Mset b) := by
      intro a b hab
      have hm : a ∈ Mset ∧ b ∈ Mset ∧ Q.M a b ≠ 2 := by
        rcases (SimpleGraph.fromRel_adj _ a b).mp hab with ⟨_, ⟨haM, hbM, _, hM⟩ | ⟨hbM, haM, _, hM⟩⟩
        · exact ⟨haM, hbM, hM⟩
        · exact ⟨haM, hbM, by rwa [Q.M.symmetric]⟩
      have hne : a ≠ b := hab.ne
      have ho_ne : F16.opp Q.cs ↑Mset a ≠ F16.opp Q.cs ↑Mset b := by
        intro h
        have := congrArg (F16.opp Q.cs ↑Mset) h
        rw [hos.2.1 a hm.1, hos.2.1 b hm.2.1] at this
        exact hne this
      have hMne : Q.M (F16.opp Q.cs ↑Mset a) (F16.opp Q.cs ↑Mset b) ≠ 2 := by
        rw [hos.2.2 a hm.1 b hm.2.1]
        exact hm.2.2
      exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨ho_ne, Or.inl ⟨(hos.1 a hm.1).1, (hos.1 b hm.2.1).1, ho_ne, hMne⟩⟩
    have hopp_walk : ∀ {a b}, (compGraph Q Mset).Walk a b →
        (compGraph Q Mset).Reachable (F16.opp Q.cs ↑Mset a) (F16.opp Q.cs ↑Mset b) := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hab _ ih => exact (hopp_adj _ _ hab).reachable.trans ih
    have hreach_opp : (compGraph Q Mset).Reachable (F16.opp Q.cs ↑Mset s) (F16.opp Q.cs ↑Mset i) := by
      obtain ⟨w⟩ := hreach
      exact hopp_walk w
    exact (Finset.mem_filter.mp hopp_s).2.trans hreach_opp
  let M_Γ : CoxeterMatrix ↥Γ :=
    { M := fun a b => Q.M a.1 b.1
      isSymm := by ext a b; exact Q.M.symmetric b.1 a.1
      diagonal := fun a => Q.M.diagonal a.1
      off_diagonal := fun a b hab => Q.M.off_diagonal a.1 b.1 (fun h => hab (Subtype.ext h)) }
  have hwalk_reach : ∀ {a b} (w : (compGraph Q Mset).Walk a b) (ha : a ∈ Γ),
      ∃ hb : b ∈ Γ, (F9.coxeterGraph M_Γ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b w
    induction w with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons u x v hux _ ih =>
      intro hu
      have hxM : x ∈ Mset ∧ Q.M u x ≠ 2 := by
        rcases (SimpleGraph.fromRel_adj _ u x).mp hux with ⟨_, ⟨_, hxM, _, hM⟩ | ⟨hxM, _, _, hM⟩⟩
        · exact ⟨hxM, hM⟩
        · exact ⟨hxM, by rwa [Q.M.symmetric]⟩
      have hxΓ : x ∈ Γ := Finset.mem_filter.mpr ⟨hxM.1, (Finset.mem_filter.mp hu).2.trans hux.reachable⟩
      obtain ⟨hv, hrx⟩ := ih hxΓ
      have hadj : (F9.coxeterGraph M_Γ).Adj ⟨u, hu⟩ ⟨x, hxΓ⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨fun h => hux.ne (congrArg Subtype.val h), Or.inl hxM.2⟩
      exact ⟨hv, hadj.reachable.trans hrx⟩
  have hconn : (F9.coxeterGraph M_Γ).Connected := by
    have : Nonempty ↥Γ := ⟨⟨s, hsΓ⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w₁⟩ := (Finset.mem_filter.mp a.2).2
    obtain ⟨w₂⟩ := (Finset.mem_filter.mp b.2).2
    obtain ⟨_, hr₁⟩ := hwalk_reach w₁ hsΓ
    obtain ⟨_, hr₂⟩ := hwalk_reach w₂ hsΓ
    exact hr₁.symm.trans hr₂
  have hc : ∀ a b : ↥Γ, a ≠ b → Q.chi.colour a.1 = Q.chi.colour b.1 → M_Γ a b = 2 := by
    intro a b hab hc_eq
    exact F16.Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi (fun h => hab (Subtype.ext h)) hc_eq
  let σ : ↥Γ → ↥Γ := fun a => ⟨F16.opp Q.cs ↑Mset a.1, hopp_Γ a.1 a.2⟩
  have hσ : Function.Involutive σ := fun a => Subtype.ext (hos.2.1 a.1 (hΓ_sub a.2))
  have hMσ : ∀ a b : ↥Γ, M_Γ (σ a) (σ b) = M_Γ a b :=
    fun a b => hos.2.2 a.1 (hΓ_sub a.2) b.1 (hΓ_sub b.2)
  have hbip := F9.Glue.bip_coxeterGraph M_Γ hconn (fun a => Q.chi.colour a.1) hc σ hσ hMσ
  have hcard_Γ : Fintype.card ↥Γ = C.card + 1 := by
    rw [Fintype.card_coe]
    exact (Finset.card_erase_add_one hsΓ).symm
  have hodd_Γ : ¬ Even (Fintype.card ↥Γ) := by
    rw [hcard_Γ]
    obtain ⟨k, hk⟩ := heven_C
    rintro ⟨m, hm⟩
    omega
  rcases hbip.1 with hkeep | hswap
  · exact hkeep ⟨s, hsΓ⟩
  · exact absurd (hbip.2 hswap).2 hodd_Γ

lemma conj_simpleRoots_of_parabolic_conj (Q : CoxFactor) (L L' : Finset Q.B) (y : Q.G)
    (hconj : ∀ j ∈ L', y * Q.cs.simple j * y⁻¹ ∈ parabolic Q.cs ↑L)
    (hconj' : ∀ l ∈ L, y⁻¹ * Q.cs.simple l * y ∈ parabolic Q.cs ↑L')
    (hpos : ∀ j ∈ L', F9.IsNonneg (grp Q y (simpleRoot j))) :
    (∀ l ∈ L, ∃ j ∈ L', grp Q y⁻¹ (simpleRoot l) = simpleRoot j) ∧
      (∀ j ∈ L', ∃ l ∈ L, grp Q y (simpleRoot j) = simpleRoot l) := by
  classical
  have hfwd : ∀ l ∈ L, ∃ j ∈ L', grp Q y⁻¹ (simpleRoot l) = simpleRoot j := by
    intro l hl
    let t := y⁻¹ * Q.cs.simple l * y
    have ht : t ∈ parabolic Q.cs ↑L' := hconj' l hl
    let v := grp Q y⁻¹ (simpleRoot l)
    have htv : grp Q t v = -v := by
      simp only [t, v, ← grp_mul]
      have heq : y⁻¹ * Q.cs.simple l * y * y⁻¹ = y⁻¹ * Q.cs.simple l := by simp [mul_assoc]
      have hsl : grp Q (Q.cs.simple l) (simpleRoot l) = -simpleRoot l :=
        F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs l
      rw [heq, grp_mul, hsl, map_neg]
    have hv_sup : ∀ k, k ∉ L' → v k = 0 := by
      intro k hk
      have hk1 := grp_mem_parabolic_diff_support Q ht v k hk
      rw [htv, Finsupp.neg_apply] at hk1
      linarith
    have hv_sum : v = ∑ j ∈ L', v j • simpleRoot j := by
      ext k
      rw [sum_simpleRoot_apply]
      split_ifs with hk
      · rfl
      · exact hv_sup k hk
    have hy_sum : simpleRoot l = ∑ j ∈ L', v j • grp Q y (simpleRoot j) := by
      have h1 := congrArg (grp Q y) hv_sum
      simp only [map_sum, map_smul] at h1
      have h2 : grp Q y v = simpleRoot l := by
        simp only [v, ← grp_mul, mul_inv_cancel]
        simp [grp]
      exact h2.symm.trans h1
    have hv_nn : F9.IsNonneg v := by
      rcases (F9.Glue.root_nonneg_or_nonpos Q.cs v ⟨y⁻¹, l, rfl⟩).1 with hnn | hnp
      · exact hnn
      · exfalso
        have hl1 := congrArg (fun f : Q.B →₀ ℝ => f l) hy_sum
        rw [finsupp_sum_apply, simpleRoot, Finsupp.single_apply, ite_eq_left rfl] at hl1
        have hsum_eq : ∑ j ∈ L', (v j • grp Q y (simpleRoot j)) l =
            ∑ j ∈ L', v j * (grp Q y (simpleRoot j)) l :=
          Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul]
        rw [hsum_eq] at hl1
        have hle0 : ∑ j ∈ L', v j * (grp Q y (simpleRoot j)) l ≤ 0 :=
          Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (hnp j) (hpos j hj l)
        linarith
    have hex_j : ∃ j ∈ L', 0 < v j := by
      by_contra hnot
      push Not at hnot
      have hl1 := congrArg (fun f : Q.B →₀ ℝ => f l) hy_sum
      rw [finsupp_sum_apply, simpleRoot, Finsupp.single_apply, ite_eq_left rfl] at hl1
      have hsum_eq : ∑ j ∈ L', (v j • grp Q y (simpleRoot j)) l =
          ∑ j ∈ L', v j * (grp Q y (simpleRoot j)) l :=
        Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul]
      rw [hsum_eq] at hl1
      have h0 : ∑ j ∈ L', v j * (grp Q y (simpleRoot j)) l = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hvj0 : v j = 0 := le_antisymm (hnot j hj) (hv_nn j)
        rw [hvj0, zero_mul]
      linarith
    obtain ⟨j, hjL', hvj_pos⟩ := hex_j
    have hzero_off : ∀ k, k ≠ l → (grp Q y (simpleRoot j)) k = 0 := by
      intro k hkl
      have hk1 := congrArg (fun f : Q.B →₀ ℝ => f k) hy_sum
      rw [finsupp_sum_apply, simpleRoot, Finsupp.single_apply, ite_eq_right hkl.symm] at hk1
      have hsum_eq : ∑ j' ∈ L', (v j' • grp Q y (simpleRoot j')) k =
          ∑ j' ∈ L', v j' * (grp Q y (simpleRoot j')) k :=
        Finset.sum_congr rfl fun j' _ => by rw [Finsupp.smul_apply, smul_eq_mul]
      rw [hsum_eq] at hk1
      have hterm0 : v j * (grp Q y (simpleRoot j)) k = 0 := by
        have hsum_nn : ∀ j' ∈ L', 0 ≤ v j' * (grp Q y (simpleRoot j')) k :=
          fun j' hj' => mul_nonneg (hv_nn j') (hpos j' hj' k)
        exact (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp hk1.symm j hjL'
      exact (mul_eq_zero.mp hterm0).resolve_left hvj_pos.ne'
    have hsmul : grp Q y (simpleRoot j) = (grp Q y (simpleRoot j)) l • simpleRoot l := by
      ext k
      by_cases hkl : k = l
      · subst hkl; simp [simpleRoot]
      · have hk0 := hzero_off k hkl
        rw [hk0]
        symm
        simp only [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply,
          ite_eq_right (Ne.symm hkl), mul_zero]
    have hB1 : (grp Q y (simpleRoot j)) l * (grp Q y (simpleRoot j)) l = 1 := by
      have hself := F16.Glue.geometricForm_root_self Q.cs y j
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q y (simpleRoot j)) (grp Q y (simpleRoot j)) = 1 at hself
      rw [hsmul] at hself
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        F16.Glue.geometricForm_simpleRoot_self] at hself
      linarith
    have hge0 : 0 ≤ (grp Q y (simpleRoot j)) l := hpos j hjL' l
    have heq1 : (grp Q y (simpleRoot j)) l = 1 := by
      rcases mul_self_eq_one_iff.mp hB1 with h1 | hm1
      · exact h1
      · linarith
    have hyj : grp Q y (simpleRoot j) = simpleRoot l := by
      rw [hsmul, heq1, one_smul]
    refine ⟨j, hjL', ?_⟩
    rw [← hyj, ← grp_mul, inv_mul_cancel]
    simp [grp]
  have hcard_le : L.card ≤ L'.card := by
    choose f hfL' hf_eq using hfwd
    have hinj : Function.Injective (fun l : ↥L => (⟨f l.1 l.2, hfL' l.1 l.2⟩ : ↥L')) := by
      intro l₁ l₂ heq
      have heq1 : f l₁.1 l₁.2 = f l₂.1 l₂.2 := congrArg Subtype.val heq
      have h1 : grp Q y⁻¹ (simpleRoot l₁.1) = grp Q y⁻¹ (simpleRoot l₂.1) := by
        rw [hf_eq l₁.1 l₁.2, hf_eq l₂.1 l₂.2, heq1]
      have h2 := F16.Glue.geometricRepresentation_apply_injective Q.cs y⁻¹ h1
      have h3 := congrArg (fun g : Q.B →₀ ℝ => g l₁.1) h2
      simp only [simpleRoot, Finsupp.single_apply, ite_true] at h3
      apply Subtype.ext
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at h3
      linarith
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  let V_L : Submodule ℝ (Q.B →₀ ℝ) :=
    Submodule.span ℝ (Set.range fun l : ↥L => (simpleRoot l.1 : Q.B →₀ ℝ))
  have hy_in_VL : ∀ j ∈ L', grp Q y (simpleRoot j) ∈ V_L := by
    intro j hj
    let t := y * Q.cs.simple j * y⁻¹
    have ht : t ∈ parabolic Q.cs ↑L := hconj j hj
    let w := grp Q y (simpleRoot j)
    have htw : grp Q t w = -w := by
      simp only [t, w, ← grp_mul]
      have heq : y * Q.cs.simple j * y⁻¹ * y = y * Q.cs.simple j := by simp [mul_assoc]
      have hsj : grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j :=
        F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs j
      rw [heq, grp_mul, hsj, map_neg]
    have hw_sup : ∀ k, k ∉ L → w k = 0 := by
      intro k hk
      have hk1 := grp_mem_parabolic_diff_support Q ht w k hk
      rw [htw, Finsupp.neg_apply] at hk1
      linarith
    have hw_sum : w = ∑ l ∈ L, w l • simpleRoot l := by
      ext k
      rw [sum_simpleRoot_apply]
      split_ifs with hk
      · rfl
      · exact hw_sup k hk
    change w ∈ V_L
    rw [hw_sum]
    exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩)
  let V_L' : Submodule ℝ (Q.B →₀ ℝ) :=
    Submodule.span ℝ (Set.range fun j : ↥L' => (simpleRoot j.1 : Q.B →₀ ℝ))
  let W : Submodule ℝ (Q.B →₀ ℝ) :=
    Submodule.span ℝ (Set.range fun j : ↥L' => grp Q y (simpleRoot j.1))
  have hW_le : W ≤ V_L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hy_in_VL j.1 j.2
  have hmap_W : ∀ x ∈ V_L', grp Q y x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  have hmap_VL' : ∀ x ∈ W, grp Q y⁻¹ x ∈ V_L' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, rfl⟩ := hy
      have hinv_eq : grp Q y⁻¹ (grp Q y (simpleRoot j.1)) = simpleRoot j.1 := by
        rw [← grp_mul, inv_mul_cancel]; simp [grp]
      rw [hinv_eq]
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  let eW : ↥V_L' ≃ₗ[ℝ] ↥W :=
    { toFun := fun x => ⟨grp Q y x.1, hmap_W x.1 x.2⟩
      invFun := fun x => ⟨grp Q y⁻¹ x.1, hmap_VL' x.1 x.2⟩
      left_inv := fun x => Subtype.ext (by simp only [← grp_mul, inv_mul_cancel]; simp [grp])
      right_inv := fun x => Subtype.ext (by simp only [← grp_mul, mul_inv_cancel]; simp [grp])
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun r a => Subtype.ext (map_smul _ _ _) }
  have hcard_le' : L'.card ≤ L.card := by
    have h1 : Module.finrank ℝ ↥V_L' = L'.card := finrank_span_simpleRoot Q L'
    have h2 : Module.finrank ℝ ↥V_L = L.card := finrank_span_simpleRoot Q L
    have h3 : Module.finrank ℝ ↥W ≤ Module.finrank ℝ ↥V_L := Submodule.finrank_mono hW_le
    rw [← eW.finrank_eq, h1, h2] at h3
    exact h3
  have hcard_eq : L.card = L'.card := le_antisymm hcard_le hcard_le'
  refine ⟨hfwd, fun j hj => ?_⟩
  choose f hfL' hf_eq using hfwd
  have hinj : Function.Injective (fun l : ↥L => (⟨f l.1 l.2, hfL' l.1 l.2⟩ : ↥L')) := by
    intro l₁ l₂ heq
    have heq1 : f l₁.1 l₁.2 = f l₂.1 l₂.2 := congrArg Subtype.val heq
    have h1 : grp Q y⁻¹ (simpleRoot l₁.1) = grp Q y⁻¹ (simpleRoot l₂.1) := by
      rw [hf_eq l₁.1 l₁.2, hf_eq l₂.1 l₂.2, heq1]
    have h2 := F16.Glue.geometricRepresentation_apply_injective Q.cs y⁻¹ h1
    have h3 := congrArg (fun g : Q.B →₀ ℝ => g l₁.1) h2
    simp only [simpleRoot, Finsupp.single_apply, ite_true] at h3
    apply Subtype.ext
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h3
    linarith
  have hsurj := (Fintype.bijective_iff_injective_and_card (fun l : ↥L =>
    (⟨f l.1 l.2, hfL' l.1 l.2⟩ : ↥L'))).mpr ⟨hinj, by simp [hcard_eq]⟩ |>.2
  obtain ⟨⟨l, hl⟩, heq⟩ := hsurj ⟨j, hj⟩
  have heq1 : f l hl = j := congrArg Subtype.val heq
  refine ⟨l, hl, ?_⟩
  have hinv_eq := hf_eq l hl
  rw [heq1] at hinv_eq
  have hres := congrArg (grp Q y) hinv_eq
  simp only [← grp_mul, mul_inv_cancel] at hres
  simpa [grp] using hres.symm

open Classical in
lemma colour_count_of_conj_Qdelta (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (L : Finset Q.B) (u : Q.G) (hNF : IsNF Q L u δ) (hfix : FixTriv Q u δ (-1))
    (L' : Finset Q.B) (hL'd : ∀ i, i ∈ L' ↔ δ i ∈ L')
    (y : Q.G) (hyQd : y ∈ Qdelta Q δ)
    (hmap : ∀ i ∈ L, ∃ j ∈ L', grp Q y (simpleRoot i) = simpleRoot j)
    (hmap' : ∀ j ∈ L', ∃ i ∈ L, grp Q y⁻¹ (simpleRoot j) = simpleRoot i) :
    (Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ L)).card =
      (Finset.univ.filter (fun j => InJ Q F j ∧ δ j = j ∧ j ∈ L')).card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Q.cs.length y = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing L u y with
  | _ n ih =>
  by_cases hy1 : y = 1
  · subst hy1
    have hLL' : L = L' := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, hj_eq⟩ := hmap i hi
        simp only [grp, map_one, Module.End.one_apply] at hj_eq
        have h0 := congrArg (fun f : Q.B →₀ ℝ => f i) hj_eq
        simp only [simpleRoot, Finsupp.single_apply, ite_true] at h0
        by_cases hij : j = i
        · exact hij ▸ hj
        · rw [ite_eq_right hij] at h0; linarith
      · intro hj'
        obtain ⟨k, hk, hk_eq⟩ := hmap' i hj'
        simp only [inv_one, grp, map_one, Module.End.one_apply] at hk_eq
        have h0 := congrArg (fun f : Q.B →₀ ℝ => f i) hk_eq
        simp only [simpleRoot, Finsupp.single_apply, ite_true] at h0
        by_cases hki : k = i
        · exact hki ▸ hk
        · rw [ite_eq_right hki] at h0; linarith
    subst hLL'; rfl
  · obtain ⟨s, hs_desc⟩ := Q.cs.exists_rightDescent_of_ne_one hy1
    have hsL : s ∉ L := by
      intro hsL
      obtain ⟨j, _, hj_eq⟩ := hmap s hsL
      have hnp : F9.IsNonpos (grp Q y (simpleRoot s)) := F9.Glue.nonpos_of_length_gt Q.cs y s hs_desc
      have h0 := hnp j
      rw [hj_eq] at h0
      simp [simpleRoot] at h0
      linarith
    have hδsL : δ s ∉ L := fun h => hsL ((hNF.1 s).mpr h)
    let Mset := L ∪ {s, δ s}
    have hMset_δ : ∀ i, i ∈ Mset ↔ δ i ∈ Mset := by
      have hδ2 : ∀ i, δ (δ i) = i := fun i => congrArg (fun p : Equiv.Perm Q.B => p i) hinv
      intro i
      simp only [Mset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hiL | rfl | rfl)
        · exact Or.inl ((hNF.1 i).mp hiL)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (hδ2 s))
      · rintro (hdiL | heq | heq)
        · exact Or.inl ((hNF.1 i).mpr hdiL)
        · exact Or.inr (Or.inr (by rw [← hδ2 i, heq]))
        · exact Or.inr (Or.inl (δ.injective heq))
    let wM := longest Q.cs ↑Mset
    let wL := longest Q.cs ↑L
    let z := wM * wL
    have hwM_Qd : wM ∈ Qdelta Q δ := longest_mem_Qdelta Q δ hcol.1 hinv hMset_δ
    have hwL_Qd : wL ∈ Qdelta Q δ := longest_mem_Qdelta Q δ hcol.1 hinv hNF.1
    have hz_Qd : z ∈ Qdelta Q δ := (Qdelta Q δ).mul_mem hwM_Qd hwL_Qd
    have hls_M := parabolic_longest_spec Q ↑Mset
    have hls_L := parabolic_longest_spec Q ↑L
    have hos_M := parabolic_opp_spec Q ↑Mset
    have hos_L := parabolic_opp_spec Q ↑L
    have hwM_sq : wM * wM = 1 := hls_M.2.2.2.2.1
    have hwL_sq : wL * wL = 1 := hls_L.2.2.2.2.1
    have hz_inv : z⁻¹ = wL * wM := by
      have hwM_inv : wM⁻¹ = wM := inv_eq_of_mul_eq_one_right hwM_sq
      have hwL_inv : wL⁻¹ = wL := inv_eq_of_mul_eq_one_right hwL_sq
      rw [mul_inv_rev, hwL_inv, hwM_inv]
    let L₁ := L.image (F16.opp Q.cs ↑Mset)
    have hL_sub_M : ∀ i ∈ L, i ∈ Mset := fun i hi => Finset.mem_union_left _ hi
    have hL₁_d : ∀ i, i ∈ L₁ ↔ δ i ∈ L₁ := by
      have hδ2 : ∀ i, δ (δ i) = i := fun i => congrArg (fun p : Equiv.Perm Q.B => p i) hinv
      intro i
      simp only [L₁, Finset.mem_image]
      constructor
      · rintro ⟨a, haL, rfl⟩
        refine ⟨δ a, (hNF.1 a).mp haL, ?_⟩
        exact opp_comm_delta Q δ hcol.1 hinv hMset_δ (hL_sub_M a haL)
      · rintro ⟨a, haL, ha_eq⟩
        refine ⟨δ a, (hNF.1 a).mp haL, ?_⟩
        have h1 := opp_comm_delta Q δ hcol.1 hinv hMset_δ (hL_sub_M a haL)
        rw [h1, ha_eq, hδ2 i]
    have hconj_z : ∀ i ∈ L, z * Q.cs.simple i * z⁻¹ =
        Q.cs.simple (F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L i)) := by
      intro i hi
      have h1 : wL * Q.cs.simple i * wL = Q.cs.simple (F16.opp Q.cs ↑L i) := (hos_L.1 i hi).2
      have hoL_M : F16.opp Q.cs ↑L i ∈ Mset := hL_sub_M _ (hos_L.1 i hi).1
      have h2 : wM * Q.cs.simple (F16.opp Q.cs ↑L i) * wM =
          Q.cs.simple (F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L i)) :=
        (hos_M.1 _ hoL_M).2
      calc z * Q.cs.simple i * z⁻¹
          = wM * (wL * Q.cs.simple i * wL) * wM := by simp [z, hz_inv, mul_assoc]
        _ = wM * Q.cs.simple (F16.opp Q.cs ↑L i) * wM := by rw [h1]
        _ = Q.cs.simple (F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L i)) := h2
    have hconj_z_inv : ∀ k ∈ L₁, z⁻¹ * Q.cs.simple k * z ∈ parabolic Q.cs ↑L := by
      intro k hk
      obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hk
      let i := F16.opp Q.cs ↑L j
      have hiL : i ∈ L := (hos_L.1 j hjL).1
      have hj_eq : F16.opp Q.cs ↑L i = j := hos_L.2.1 j hjL
      have hk_eq := hconj_z i hiL
      rw [hj_eq] at hk_eq
      have heq_si : z⁻¹ * Q.cs.simple (F16.opp Q.cs ↑Mset j) * z = Q.cs.simple i := by
        rw [← hk_eq]
        simp [mul_assoc]
      rw [heq_si]
      exact F16.Glue.simple_mem_parabolic Q.cs hiL
    let u₁ := z * u * z⁻¹
    have hu₁_mem : u₁ ∈ parabolic Q.cs ↑L₁ := by
      have hu := hNF.2.1
      rw [F16.Glue.parabolic_eq_F9] at hu
      obtain ⟨ω, hω, hprod⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hu
      dsimp only [u₁]
      rw [← hprod]
      clear hu hprod
      induction ω with
      | nil => simp
      | cons i ω ih =>
        simp only [CoxeterSystem.wordProd_cons]
        have hiL : i ∈ L := hω i List.mem_cons_self
        have e : z * (Q.cs.simple i * Q.cs.wordProd ω) * z⁻¹ =
            (z * Q.cs.simple i * z⁻¹) * (z * Q.cs.wordProd ω * z⁻¹) := by simp [mul_assoc]
        change z * (Q.cs.simple i * Q.cs.wordProd ω) * z⁻¹ ∈ parabolic Q.cs ↑L₁
        rw [e, hconj_z i hiL]
        refine Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs ?_)
          (ih fun a ha => hω a (List.mem_cons_of_mem i ha))
        exact Finset.mem_image.mpr ⟨F16.opp Q.cs ↑L i, (hos_L.1 i hiL).1, rfl⟩
    have hpLin_u₁ : ∀ x, pLin Q u₁ δ (grp Q z x) = grp Q z (pLin Q u δ x) := by
      intro x
      simp only [pLin, LinearMap.comp_apply, u₁]
      rw [hz_Qd x, ← grp_mul, ← grp_mul]
      congr 2
      simp [mul_assoc]
    have hNF₁ : IsNF Q L₁ u₁ δ := by
      refine ⟨hL₁_d, hu₁_mem, fun x => ?_⟩
      have hxz : pLin Q u₁ δ x = pLin Q u₁ δ (grp Q z (grp Q z⁻¹ x)) := by
        rw [← grp_mul, mul_inv_cancel]; simp [grp]
      rw [hxz, hpLin_u₁]
      constructor
      · intro hx
        have hx' : pLin Q u δ (grp Q z⁻¹ x) = grp Q z⁻¹ x := by
          apply F16.Glue.geometricRepresentation_apply_injective Q.cs z
          change grp Q z (pLin Q u δ (grp Q z⁻¹ x)) = grp Q z (grp Q z⁻¹ x)
          rw [hx, ← grp_mul, mul_inv_cancel]; simp [grp]
        obtain ⟨hL_fix, hδ_fix⟩ := (hNF.2.2 _).mp hx'
        constructor
        · intro k hk
          have hzk := hconj_z_inv k hk
          have hfix_L := grp_mem_parabolic_fix hzk hL_fix
          have h1 := congrArg (grp Q z) hfix_L
          simp only [← grp_mul, mul_assoc, mul_inv_cancel, mul_one] at h1
          simpa [grp] using h1
        · have h1 := congrArg (grp Q z) hδ_fix
          rw [← hz_Qd (grp Q z⁻¹ x)] at h1
          have hzx : grp Q z (grp Q z⁻¹ x) = x := by rw [← grp_mul, mul_inv_cancel]; simp [grp]
          rwa [hzx] at h1
      · rintro ⟨hk_fix, hδ_fix⟩
        have hL_fix : ∀ i ∈ L, grp Q (Q.cs.simple i) (grp Q z⁻¹ x) = grp Q z⁻¹ x := by
          intro i hi
          have hkL₁ : F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L i) ∈ L₁ :=
            Finset.mem_image.mpr ⟨F16.opp Q.cs ↑L i, (hos_L.1 i hi).1, rfl⟩
          have hzk := hconj_z i hi
          have h1 := congrArg (grp Q z⁻¹) (hk_fix _ hkL₁)
          rw [← hzk] at h1
          simpa [← grp_mul, mul_assoc] using h1
        have hδ_fix' : dlin Q δ (grp Q z⁻¹ x) = grp Q z⁻¹ x := by
          rw [(Qdelta Q δ).inv_mem hz_Qd x, hδ_fix]
        have hu_fix := (hNF.2.2 (grp Q z⁻¹ x)).mpr ⟨hL_fix, hδ_fix'⟩
        rw [hu_fix, ← grp_mul, mul_inv_cancel]
        simp [grp]
    have hfix₁ : FixTriv Q u₁ δ (-1) := by
      intro x hx
      have hx' : pLin Q u₁ δ (grp Q z (grp Q z⁻¹ x)) = (-1 : ℝ) • grp Q z (grp Q z⁻¹ x) := by
        have hzx : grp Q z (grp Q z⁻¹ x) = x := by rw [← grp_mul, mul_inv_cancel]; simp [grp]
        rwa [hzx]
      rw [hpLin_u₁] at hx'
      have hx'' : grp Q z (pLin Q u δ (grp Q z⁻¹ x)) = grp Q z ((-1 : ℝ) • grp Q z⁻¹ x) := by
        rwa [map_smul]
      have h0 := hfix _ (F16.Glue.geometricRepresentation_apply_injective Q.cs z hx'')
      have h1 := congrArg (grp Q z) h0
      simp only [← grp_mul, mul_inv_cancel, map_zero] at h1
      simpa [grp] using h1
    let y₁ := y * wL * wM
    have hy₁_Qd : y₁ ∈ Qdelta Q δ := (Qdelta Q δ).mul_mem ((Qdelta Q δ).mul_mem hyQd hwL_Qd) hwM_Qd
    have hy₁_eq : y₁ = y * z⁻¹ := by simp [y₁, hz_inv, mul_assoc]
    have hz_simpleRoot : ∀ i ∈ L, grp Q z (simpleRoot i) =
        simpleRoot (F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L i)) := by
      intro i hi
      change grp Q (wM * wL) (simpleRoot i) = _
      rw [grp_mul, grp_longest_parabolic_simpleRoot Q hi, map_neg,
        grp_longest_parabolic_simpleRoot Q (hL_sub_M _ (hos_L.1 i hi).1), neg_neg]
    have hmap₁ : ∀ k ∈ L₁, ∃ j ∈ L', grp Q y₁ (simpleRoot k) = simpleRoot j := by
      intro k hk
      obtain ⟨a, haL, rfl⟩ := Finset.mem_image.mp hk
      let i := F16.opp Q.cs ↑L a
      have hiL : i ∈ L := (hos_L.1 a haL).1
      have ha_eq : F16.opp Q.cs ↑L i = a := hos_L.2.1 a haL
      have hzk := hz_simpleRoot i hiL
      rw [ha_eq] at hzk
      obtain ⟨j, hjL', hj_eq⟩ := hmap i hiL
      refine ⟨j, hjL', ?_⟩
      calc grp Q y₁ (simpleRoot (F16.opp Q.cs ↑Mset a))
          = grp Q (y * z⁻¹) (grp Q z (simpleRoot i)) := by rw [hy₁_eq, hzk]
        _ = grp Q y (simpleRoot i) := by rw [← grp_mul, mul_assoc, inv_mul_cancel, mul_one]
        _ = simpleRoot j := hj_eq
    have hmap₁' : ∀ j ∈ L', ∃ k ∈ L₁, grp Q y₁⁻¹ (simpleRoot j) = simpleRoot k := by
      intro j hj
      obtain ⟨i, hiL, hi_eq⟩ := hmap' j hj
      refine ⟨F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L i),
        Finset.mem_image.mpr ⟨F16.opp Q.cs ↑L i, (hos_L.1 i hiL).1, rfl⟩, ?_⟩
      rw [hy₁_eq, mul_inv_rev, inv_inv, grp_mul, hi_eq, hz_simpleRoot i hiL]
    have : Fintype Q.G := Fintype.ofFinite Q.G
    let S_cos : Finset Q.G := Finset.univ.filter (fun g : Q.G => g⁻¹ * y ∈ parabolic Q.cs ↑Mset)
    have hs_in_Scos : y * Q.cs.simple s ∈ S_cos := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (y * Q.cs.simple s)⁻¹ * y = Q.cs.simple s := by simp [mul_assoc]
      rw [heq]
      exact F16.Glue.simple_mem_parabolic Q.cs (Finset.mem_union_right _ (Finset.mem_insert_self s _))
    obtain ⟨ymin, hymin_S, hymin_min⟩ := Finset.exists_min_image S_cos Q.cs.length ⟨y * Q.cs.simple s, hs_in_Scos⟩
    have hv_mem : ymin⁻¹ * y ∈ parabolic Q.cs ↑Mset := (Finset.mem_filter.mp hymin_S).2
    have hymin_lt : Q.cs.length ymin < Q.cs.length y :=
      lt_of_le_of_lt (hymin_min _ hs_in_Scos) hs_desc
    have hymin_nom : ∀ k ∈ Mset, Q.cs.length ymin < Q.cs.length (ymin * Q.cs.simple k) := by
      intro k hk
      have hkS : ymin * Q.cs.simple k ∈ S_cos := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : (ymin * Q.cs.simple k)⁻¹ * y = Q.cs.simple k * (ymin⁻¹ * y) := by simp [mul_assoc]
        rw [heq]
        exact Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs hk) hv_mem
      have hle := hymin_min _ hkS
      rcases Q.cs.length_mul_simple ymin k with h1 | h2
      · omega
      · omega
    let v := ymin⁻¹ * y
    have hvwL : v * wL = wM := by
      have hvwL_mem : v * wL ∈ parabolic Q.cs ↑Mset := by
        refine Subgroup.mul_mem _ hv_mem ?_
        have hwL := hls_L.1
        rw [F16.Glue.parabolic_eq_F9] at hwL ⊢
        obtain ⟨ω, hω, hprod⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hwL
        have hmem := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mpr ⟨ω, fun i hi => hL_sub_M i (hω i hi), rfl⟩
        rwa [hprod] at hmem
      refine eq_longest_of_all_descents Q hvwL_mem fun k hkM => ?_
      refine length_lt_of_nonpos ?_
      by_contra hnot_np
      have hnn : F9.IsNonneg (grp Q (v * wL) (simpleRoot k)) := by
        rcases (F9.Glue.root_nonneg_or_nonpos Q.cs _ ⟨v * wL, k, rfl⟩).1 with h1 | h2
        · exact h1
        · exact absurd h2 hnot_np
      have hsup_M : ∀ m, m ∉ (Mset : Set Q.B) → (grp Q (v * wL) (simpleRoot k)) m = 0 := by
        refine grp_mem_parabolic_support Q hvwL_mem fun m hm => ?_
        have hkm : k ≠ m := fun h => hm (h ▸ hkM)
        simp [simpleRoot, Finsupp.single_apply, ite_eq_right hkm]
      have hywL_nn : F9.IsNonneg (grp Q (y * wL) (simpleRoot k)) := by
        have hy_eq : y * wL = ymin * (v * wL) := by simp [v, mul_assoc]
        rw [hy_eq, grp_mul]
        exact grp_nonneg_support_of_min Q hymin_nom hnn hsup_M
      by_cases hkL : k ∈ L
      · rw [grp_mul, grp_longest_parabolic_simpleRoot Q hkL, map_neg] at hywL_nn
        obtain ⟨j, _, hj_eq⟩ := hmap (F16.opp Q.cs ↑L k) (hos_L.1 k hkL).1
        rw [hj_eq] at hywL_nn
        have h0 := hywL_nn j
        simp [simpleRoot] at h0
        linarith
      · have hkO : k = s ∨ k = δ s := by
          rcases Finset.mem_union.mp hkM with h | h
          · exact absurd h hkL
          · simpa using h
        have hyk_desc : Q.cs.length (y * Q.cs.simple k) < Q.cs.length y := by
          rcases hkO with rfl | rfl
          · exact hs_desc
          · have h1 : diagAut Q δ hcol.1 (y * Q.cs.simple s) = y * Q.cs.simple (δ s) := by
              rw [map_mul, (mem_Qdelta_iff_diagAut Q δ hcol.1 y).mp hyQd, diagAut_simple]
            have h2 := length_diagAut Q δ hcol.1 hinv (y * Q.cs.simple s)
            rw [h1] at h2
            rw [h2]
            exact hs_desc
        have hyk_np : F9.IsNonpos (grp Q y (simpleRoot k)) :=
          F9.Glue.nonpos_of_length_gt Q.cs y k hyk_desc
        have hdiff_sup : ∀ m, m ∉ (L : Set Q.B) →
            (grp Q wL (simpleRoot k) - simpleRoot k) m = 0 := by
          intro m hm
          rw [Finsupp.sub_apply, grp_mem_parabolic_diff_support Q hls_L.1 (simpleRoot k) m hm, sub_self]
        let γ := grp Q wL (simpleRoot k) - simpleRoot k
        have hγ_eq : γ = ∑ l ∈ L, γ l • simpleRoot l := by
          ext m
          rw [sum_simpleRoot_apply]
          split_ifs with hm
          · rfl
          · exact hdiff_sup m hm
        have hyγ_off : ∀ m, m ∉ L' → (grp Q y γ) m = 0 := by
          intro m hm
          rw [hγ_eq, map_sum, finsupp_sum_apply]
          apply Finset.sum_eq_zero
          intro l hl
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          obtain ⟨j, hjL', hj_eq⟩ := hmap l hl
          have hjm : j ≠ m := fun h => hm (h ▸ hjL')
          rw [hj_eq, simpleRoot, Finsupp.single_apply, ite_eq_right hjm, mul_zero]
        have hex_m0 : ∃ m₀ ∉ L', (grp Q y (simpleRoot k)) m₀ ≠ 0 := by
          by_contra hnot
          push Not at hnot
          let r := grp Q y (simpleRoot k)
          have hr_eq : r = ∑ j ∈ L', r j • simpleRoot j := by
            ext m
            rw [sum_simpleRoot_apply]
            split_ifs with hm
            · rfl
            · exact hnot m hm
          have hr_inv := congrArg (grp Q y⁻¹) hr_eq
          simp only [map_sum, map_smul] at hr_inv
          have hr_k : simpleRoot k = ∑ j ∈ L', r j • grp Q y⁻¹ (simpleRoot j) := by
            have hr_y : grp Q y⁻¹ r = simpleRoot k := by
              simp only [r, ← grp_mul, inv_mul_cancel]; simp [grp]
            exact hr_y.symm.trans hr_inv
          have hk_val := congrArg (fun f : Q.B →₀ ℝ => f k) hr_k
          rw [finsupp_sum_apply, simpleRoot, Finsupp.single_apply, ite_eq_left rfl] at hk_val
          have hsum_eq : ∑ j ∈ L', (r j • grp Q y⁻¹ (simpleRoot j)) k =
              ∑ j ∈ L', r j * (grp Q y⁻¹ (simpleRoot j)) k :=
            Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul]
          rw [hsum_eq] at hk_val
          have hsum0 : ∑ j ∈ L', r j * (grp Q y⁻¹ (simpleRoot j)) k = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            obtain ⟨i, hiL, hi_eq⟩ := hmap' j hj
            have hik : i ≠ k := fun h => hkL (h ▸ hiL)
            rw [hi_eq, simpleRoot, Finsupp.single_apply, ite_eq_right hik, mul_zero]
          linarith
        obtain ⟨m₀, hm₀L', hm₀_ne⟩ := hex_m0
        have hm₀_lt : (grp Q y (simpleRoot k)) m₀ < 0 := lt_of_le_of_ne (hyk_np m₀) hm₀_ne
        have hywL_eq : grp Q (y * wL) (simpleRoot k) = grp Q y (simpleRoot k) + grp Q y γ := by
          rw [grp_mul, ← map_add, show simpleRoot k + γ = grp Q wL (simpleRoot k) by simp [γ]]
        have hbad := hywL_nn m₀
        rw [hywL_eq, Finsupp.add_apply, hyγ_off m₀ hm₀L', add_zero] at hbad
        linarith
    have hy₁_min : y₁ = ymin := by
      calc y₁ = y * wL * wM := rfl
        _ = (ymin * v) * wL * wM := by simp [v, mul_assoc]
        _ = ymin * (v * wL) * wM := by simp [mul_assoc]
        _ = ymin * wM * wM := by rw [hvwL]
        _ = ymin := by simp [mul_assoc, hwM_sq]
    have hih := ih (Q.cs.length y₁) (by rw [hy₁_min, ← hn]; exact hymin_lt) L₁ u₁ hNF₁ hfix₁ y₁ hy₁_Qd hmap₁ hmap₁' rfl
    rw [← hih]
    by_cases hsδ : δ s = s
    · have hMset_eq : Mset = insert s L := by
        ext i
        simp [Mset, hsδ]
      let s' := F16.opp Q.cs ↑Mset s
      have hs'δ : δ s' = s' := by
        exact (opp_comm_delta Q δ hcol.1 hinv hMset_δ (Finset.mem_union_right _ (Finset.mem_insert_self s _))).symm.trans (by rw [hsδ])
      have hs'M : s' ∈ Mset := (hos_M.1 s (Finset.mem_union_right _ (Finset.mem_insert_self s _))).1
      have hs'L₁ : s' ∉ L₁ := by
        intro hs'L₁
        obtain ⟨a, haL, ha_eq⟩ := Finset.mem_image.mp hs'L₁
        have h1 := congrArg (F16.opp Q.cs ↑Mset) ha_eq
        rw [hos_M.2.1 a (hL_sub_M a haL), hos_M.2.1 s (Finset.mem_union_right _ (Finset.mem_insert_self s _))] at h1
        exact hsL (h1 ▸ haL)
      have hM_eq_L₁ : Mset = insert s' L₁ := by
        ext i
        simp only [Finset.mem_insert, L₁, Finset.mem_image]
        constructor
        · intro hiM
          by_cases his' : i = s'
          · exact Or.inl his'
          · refine Or.inr ⟨F16.opp Q.cs ↑Mset i, ?_, hos_M.2.1 i hiM⟩
            have hoM : F16.opp Q.cs ↑Mset i ∈ Mset := (hos_M.1 i hiM).1
            have hoM_ins : F16.opp Q.cs ↑Mset i = s ∨ F16.opp Q.cs ↑Mset i ∈ L := by
              rw [← Finset.mem_insert, ← hMset_eq]
              exact hoM
            rcases hoM_ins with ho_s | ho_L
            · exfalso; apply his'
              have := congrArg (F16.opp Q.cs ↑Mset) ho_s
              rw [hos_M.2.1 i hiM] at this
              exact this
            · exact ho_L
        · rintro (rfl | ⟨a, haL, rfl⟩)
          · exact hs'M
          · exact (hos_M.1 a (hL_sub_M a haL)).1
      have hcol_s : Q.chi.colour s' = Q.chi.colour s := by
        have he := even_card_comp_erase Q δ hcol hinv hNF hfix hsL hsδ
        simpa [s', hMset_eq] using he
      have hinJ_eq : InJ Q F s' ↔ InJ Q F s := by
        cases F <;> simp [InJ, hcol_s]
      let P := fun i : Q.B => InJ Q F i ∧ δ i = i
      have hsplit_L : (Finset.univ.filter (fun i => P i ∧ i ∈ Mset)).card =
          (Finset.univ.filter (fun i => P i ∧ i ∈ L)).card + (if P s then 1 else 0) := by
        rw [hMset_eq]
        by_cases hPs : P s
        · have hfeq : Finset.univ.filter (fun i => P i ∧ i ∈ insert s L) =
              insert s (Finset.univ.filter (fun i => P i ∧ i ∈ L)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hPi, rfl | hiL⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hPi, hiL⟩
            · rintro (rfl | ⟨hPi, hiL⟩)
              · exact ⟨hPs, Or.inl rfl⟩
              · exact ⟨hPi, Or.inr hiL⟩
          rw [hfeq, ite_eq_left hPs, Finset.card_insert_of_notMem (fun h => hsL (Finset.mem_filter.mp h).2.2)]
        · have hfeq : Finset.univ.filter (fun i => P i ∧ i ∈ insert s L) =
              Finset.univ.filter (fun i => P i ∧ i ∈ L) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hPi, rfl | hiL⟩
              · exact absurd hPi hPs
              · exact ⟨hPi, hiL⟩
            · rintro ⟨hPi, hiL⟩
              exact ⟨hPi, Or.inr hiL⟩
          rw [hfeq, ite_eq_right hPs, add_zero]
      have hsplit_L₁ : (Finset.univ.filter (fun i => P i ∧ i ∈ Mset)).card =
          (Finset.univ.filter (fun i => P i ∧ i ∈ L₁)).card + (if P s' then 1 else 0) := by
        rw [hM_eq_L₁]
        by_cases hPs' : P s'
        · have hfeq : Finset.univ.filter (fun i => P i ∧ i ∈ insert s' L₁) =
              insert s' (Finset.univ.filter (fun i => P i ∧ i ∈ L₁)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hPi, rfl | hiL⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hPi, hiL⟩
            · rintro (rfl | ⟨hPi, hiL⟩)
              · exact ⟨hPs', Or.inl rfl⟩
              · exact ⟨hPi, Or.inr hiL⟩
          rw [hfeq, ite_eq_left hPs', Finset.card_insert_of_notMem (fun h => hs'L₁ (Finset.mem_filter.mp h).2.2)]
        · have hfeq : Finset.univ.filter (fun i => P i ∧ i ∈ insert s' L₁) =
              Finset.univ.filter (fun i => P i ∧ i ∈ L₁) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hPi, rfl | hiL⟩
              · exact absurd hPi hPs'
              · exact ⟨hPi, hiL⟩
            · rintro ⟨hPi, hiL⟩
              exact ⟨hPi, Or.inr hiL⟩
          rw [hfeq, ite_eq_right hPs', add_zero]
      have hPs_iff : P s' ↔ P s := by
        simp [P, hs'δ, hsδ, hinJ_eq]
      have hite_eq : (if P s' then 1 else 0) = (if P s then 1 else 0) := by
        simp [hPs_iff]
      have hL_eq : (Finset.univ.filter (fun i => P i ∧ i ∈ L)).card =
          (Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ L)).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, and_assoc]
      have hL₁_eq : (Finset.univ.filter (fun i => P i ∧ i ∈ L₁)).card =
          (Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ L₁)).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, and_assoc]
      omega
    · have hfeq : Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ L) =
          Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ L₁) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, L₁, Finset.mem_image]
        have hδ2 : ∀ a, δ (δ a) = a := fun a => congrArg (fun p : Equiv.Perm Q.B => p a) hinv
        have hM_iff : ∀ a, δ a = a → (a ∈ Mset ↔ a ∈ L) := by
          intro a hda
          simp only [Mset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (haL | rfl | heq)
            · exact haL
            · exact absurd hda hsδ
            · exact absurd (heq.symm.trans (hda.symm.trans (by rw [heq, hδ2 s]))) hsδ
          · exact Or.inl
        constructor
        · rintro ⟨hin, hdi, hiL⟩
          have hiM : i ∈ Mset := hL_sub_M i hiL
          have hoiM : F16.opp Q.cs ↑Mset i ∈ Mset := (hos_M.1 i hiM).1
          have ho_δ : δ (F16.opp Q.cs ↑Mset i) = F16.opp Q.cs ↑Mset i := by
            rw [← opp_comm_delta Q δ hcol.1 hinv hMset_δ hiM, hdi]
          exact ⟨hin, hdi, F16.opp Q.cs ↑Mset i, (hM_iff _ ho_δ).mp hoiM, hos_M.2.1 i hiM⟩
        · rintro ⟨hin, hdi, a, haL, rfl⟩
          have haM : a ∈ Mset := hL_sub_M a haL
          have hoM : F16.opp Q.cs ↑Mset a ∈ Mset := (hos_M.1 a haM).1
          exact ⟨hin, hdi, (hM_iff _ hdi).mp hoM⟩
      rw [hfeq]

/-! ## Part 6: Uniform Shelling for `Fix(-u) = 0` and Completion of `R_Ext` -/

noncomputable def omega (Q : CoxFactor) : Q.B → (Q.B →₀ ℝ) :=
  (F44.Bridge.exists_fundamentalWeights Q.cs).choose

lemma form_omega (Q : CoxFactor) (i j : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (omega Q i) = if j = i then 1 else 0 :=
  (F44.Bridge.exists_fundamentalWeights Q.cs).choose_spec i j

lemma form_vec_omega (Q : CoxFactor) (v : Q.B →₀ ℝ) (k : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M v (omega Q k) = v k := by
  rw [form_eq_sum16]
  rw [Finset.sum_eq_single k]
  · simp [form_omega]
  · intro b _ hbk
    rw [form_omega, ite_eq_right hbk, mul_zero]
  · intro hk
    rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

lemma eq_of_form_simpleRoot_eq (Q : CoxFactor) {x y : Q.B →₀ ℝ}
    (h : ∀ j : Q.B, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) x =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) y) : x = y := by
  have hsymm : ∀ a b : Q.B →₀ ℝ,
      F16.CoxeterMatrix.geometricForm Q.M a b = F16.CoxeterMatrix.geometricForm Q.M b a := by
    intro a b
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | single i r =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv]
      | single j s =>
        rw [← Finsupp.smul_single_one (a := i) (b := r), ← Finsupp.smul_single_one (a := j) (b := s)]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
          F16.Glue.geometricForm_single_single, Q.M.symmetric i j]
        ring
  have hdiff : ∀ z : Q.B →₀ ℝ,
      (∀ j : Q.B, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) z = 0) → z = 0 := by
    intro z hz
    ext m
    rw [← form_vec_omega Q z m, Finsupp.zero_apply]
    conv_lhs => rw [← Finsupp.sum_single (omega Q m)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul, hsymm z (Finsupp.single j (1 : ℝ))]
    change omega Q m j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) z = 0
    rw [hz j, mul_zero]
  have h0 : x - y = 0 := hdiff (x - y) fun j => by
    rw [map_sub, sub_eq_zero]
    exact h j
  ext k
  have hk0 := congrArg (fun f : Q.B →₀ ℝ => f k) h0
  exact sub_eq_zero.mp hk0

lemma dlin_omega (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j)
    (i : Q.B) : dlin Q δ (omega Q i) = omega Q (δ i) := by
  apply eq_of_form_simpleRoot_eq Q
  intro j
  rw [← Equiv.apply_symm_apply δ j]
  rw [show dlin Q δ (omega Q i) = Finsupp.mapDomain δ (omega Q i) from rfl]
  rw [F49.BaseApi.form_mapDomain δ (fun k l => (hM k l).symm) (δ.symm j) (omega Q i)]
  rw [form_omega, form_omega]
  simp [Equiv.symm_apply_eq]

lemma grp_simple_omega (Q : CoxFactor) (i j : Q.B) :
    grp Q (Q.cs.simple j) (omega Q i) =
      if j = i then omega Q i - (2 : ℝ) • simpleRoot i else omega Q i := by
  rw [grp, F16.Glue.geometricRepresentation_simple_apply, form_omega]
  split_ifs with hji
  · subst hji; simp
  · simp

lemma grp_mem_parabolic_omega (Q : CoxFactor) {K : Set Q.B} {w : Q.G}
    (hw : w ∈ parabolic Q.cs K) {i : Q.B} (hi : i ∉ K) : grp Q w (omega Q i) = omega Q i := by
  rw [F16.Glue.parabolic_eq_F9] at hw
  obtain ⟨ω, hωK, rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hw
  clear hw
  induction ω with
  | nil => simp [grp]
  | cons j ω ih =>
    simp only [CoxeterSystem.wordProd_cons, grp_mul]
    rw [ih (fun a ha => hωK a (List.mem_cons_of_mem j ha))]
    have hji : j ≠ i := fun h => hi (h ▸ hωK j List.mem_cons_self)
    rw [grp_simple_omega, ite_eq_right hji]

lemma fixTrivNeg_of_fixTrivPos_of_odd (Q : CoxFactor) (hodd : Odd Q.chi.order) (u : Q.G)
    (hfix : FixTriv Q u 1 1) : FixTriv Q u 1 (-1) := by
  intro x hx
  have hux : grp Q u x = -x := by simpa [pLin, dlin, neg_one_smul] using hx
  exact F9.lemmaEO Q.cs Q.irr (F16.Glue.toF9 Q.chi) hodd u
    (fun v hv => hfix v (by have hv' : grp Q u v = v := hv; simpa [pLin, dlin] using hv'))
    x (by change grp Q u x = -x; exact hux)

noncomputable def qShift (Q : CoxFactor) : F16.Refl → Q.G
  | F16.Refl.S => Q.chi.prod false
  | F16.Refl.SR => 1

noncomputable def signF : F16.Refl → ℝ
  | F16.Refl.S => 1 / 2
  | F16.Refl.SR => -(1 / 2)

lemma signF_ne_zero (F : F16.Refl) : signF F ≠ 0 := by
  cases F <;> norm_num [signF]

lemma qShift_mul_self (Q : CoxFactor) (F : F16.Refl) : qShift Q F * qShift Q F = 1 := by
  cases F
  · exact F44.Bridge.prod_mul_self Q.cs Q.chi false
  · simp [qShift]

lemma qShift_mem_Qdelta (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) : qShift Q F ∈ Qdelta Q δ := by
  rw [mem_Qdelta_iff_diagAut Q δ hcol.1]
  cases F
  · apply F16.Glue.geometricRepresentation_injective Q.cs
    refine LinearMap.ext fun v => ?_
    have h1 := dlin_grp_eq_grp_diagAut Q δ hcol.1 (Q.chi.prod false) ((dlin Q δ⁻¹) v)
    have hinv_dl : dlin Q δ (dlin Q δ⁻¹ v) = v := by
      ext k; rw [dlin_apply, dlin_apply]; change v (δ (δ.symm k)) = v k; rw [Equiv.apply_symm_apply]
    rw [hinv_dl] at h1
    change grp Q (diagAut Q δ hcol.1 (Q.chi.prod false)) v = grp Q (Q.chi.prod false) v
    rw [← h1]
    dsimp only [grp]
    rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply, map_sub, hinv_dl]
    congr 1
    rw [map_sum]
    refine Finset.sum_equiv δ ?_ ?_
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol.2 i]
    · intro i _
      have hfm : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (dlin Q δ⁻¹ v) =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) v := by
        have h := F49.BaseApi.form_mapDomain δ.symm (fun a b => by
          have := hcol.1 (δ.symm a) (δ.symm b)
          simp only [Equiv.apply_symm_apply] at this
          exact this) (δ i) v
        change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ.symm (δ i))) (dlin Q δ⁻¹ v) =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) v at h
        simpa [Equiv.symm_apply_apply] using h
      rw [map_smul, dlin_simpleRoot, hfm]
  · simp [qShift]

lemma form_simpleRoot_self (Q : CoxFactor) (j : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot j) = 1 := by
  unfold simpleRoot
  rw [F16.Glue.geometricForm_single_single, Q.M.diagonal j]
  simp

lemma form_simpleRoot_same_colour (Q : CoxFactor) {i j : Q.B}
    (hc : Q.chi.colour i = Q.chi.colour j) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) = 0 := by
  have hcomm := (Q.chi.comm i j hc).eq
  have hgrp := congrArg (fun g => grp Q g (simpleRoot j)) hcomm
  rw [grp_mul, grp_mul] at hgrp
  have hsi_j : grp Q (Q.cs.simple i) (simpleRoot j) =
      simpleRoot j - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)) • simpleRoot i := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply]
  have hsj_j : grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply, form_simpleRoot_self Q j]
    simp [two_smul]
  have hsj_i : grp Q (Q.cs.simple j) (simpleRoot i) =
      simpleRoot i - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i)) • simpleRoot j := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply]
  rw [hsj_j, map_neg] at hgrp
  nth_rw 2 [hsi_j] at hgrp
  rw [hsi_j, map_sub, map_smul, hsj_j, hsj_i] at hgrp
  have hc_i := congrArg (fun f : Q.B →₀ ℝ => f i) hgrp
  simp only [Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hc_i
  have hsi : simpleRoot i i = 1 := by simp [simpleRoot]
  have hsj : simpleRoot j i = 0 := by simp [simpleRoot, Ne.symm hij]
  rw [hsi, hsj] at hc_i
  ring_nf at hc_i
  linarith

lemma grp_prod_simpleRoot_same_colour (Q : CoxFactor) (b : Bool) {j : Q.B}
    (hj : Q.chi.colour j = b) : grp Q (Q.chi.prod b) (simpleRoot j) = -simpleRoot j := by
  rw [grp, F44.Bridge.prod_apply]
  rw [Finset.sum_eq_single j]
  · rw [form_simpleRoot_self Q j]; simp [two_smul]
  · intro i hi hij
    have hi_col : Q.chi.colour i = b := (Finset.mem_filter.mp hi).2
    rw [form_simpleRoot_same_colour Q (hi_col.trans hj.symm) hij, mul_zero, zero_smul]
  · intro hnj
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnj

lemma xv_neg_simpleRoot_inJ (Q : CoxFactor) (F : F16.Refl) {i : Q.B} (hi : InJ Q F i) :
    xv Q.chi (-simpleRoot i) = signF F • grp Q (qShift Q F) (omega Q i) := by
  have hxv := F44.form_xv Q.cs Q.chi (-simpleRoot i)
  have hform_inv : ∀ (w : Q.G) (a b : Q.B →₀ ℝ), w * w = 1 →
      F16.CoxeterMatrix.geometricForm Q.M a (grp Q w b) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q w a) b := by
    intro w a b hww
    have h1 := F16.Glue.geometricForm_geometricRepresentation Q.cs w (grp Q w a) b
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q w (grp Q w a)) (grp Q w b) =
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w a) b at h1
    have hwa : grp Q w (grp Q w a) = a := by rw [← grp_mul, hww]; simp [grp]
    rw [hwa] at h1
    exact h1
  cases F
  · have hi_w : Q.chi.colour i = false := hi
    change xv Q.chi (-simpleRoot i) = (1 / 2 : ℝ) • grp Q (Q.chi.prod false) (omega Q i)
    have hcw_sq : Q.chi.prod false * Q.chi.prod false = 1 :=
      F44.Bridge.prod_mul_self Q.cs Q.chi false
    suffices h : grp Q (Q.chi.prod false) (xv Q.chi (-simpleRoot i)) = (1 / 2 : ℝ) • omega Q i by
      have h2 := congrArg (grp Q (Q.chi.prod false)) h
      simp only [← grp_mul, hcw_sq, map_smul] at h2
      simpa [grp] using h2
    apply eq_of_form_simpleRoot_eq Q
    intro j
    rw [map_smul, form_omega]
    by_cases hj : Q.chi.colour j = false
    · rw [hform_inv (Q.chi.prod false) (simpleRoot j) (xv Q.chi (-simpleRoot i)) hcw_sq,
        grp_prod_simpleRoot_same_colour Q false hj, map_neg, LinearMap.neg_apply, hxv.1 j hj]
      simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · have hj_t : Q.chi.colour j = true := by cases h : Q.chi.colour j <;> simp_all
      rw [hform_inv (Q.chi.prod false) (simpleRoot j) (xv Q.chi (-simpleRoot i)) hcw_sq]
      change F16.CoxeterMatrix.geometricForm Q.M
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (simpleRoot j))
          (xv Q.chi (-simpleRoot i)) = _
      rw [hxv.2 j hj_t]
      have hji : j ≠ i := fun h => by rw [h, hi_w] at hj_t; cases hj_t
      have hij : i ≠ j := hji.symm
      simp [simpleRoot, hji]
  · have hi_b : Q.chi.colour i = true := hi
    change xv Q.chi (-simpleRoot i) = (-(1 / 2 : ℝ)) • grp Q 1 (omega Q i)
    simp only [grp, map_one, Module.End.one_apply]
    apply eq_of_form_simpleRoot_eq Q
    intro j
    rw [map_smul, form_omega]
    by_cases hj : Q.chi.colour j = false
    · rw [hxv.1 j hj]
      have hji : j ≠ i := fun h => by rw [h, hi_b] at hj; cases hj
      have hij : i ≠ j := hji.symm
      simp [simpleRoot, hji]
    · have hj_t : Q.chi.colour j = true := by cases h : Q.chi.colour j <;> simp_all
      have hcw := F44.Bridge.prod_apply Q.cs Q.chi false (simpleRoot j)
      have hsum : F16.CoxeterMatrix.geometricForm Q.M
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (simpleRoot j))
          (xv Q.chi (-simpleRoot i)) =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (xv Q.chi (-simpleRoot i)) := by
        rw [hcw, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_self]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_w : Q.chi.colour k = false := (Finset.mem_filter.mp hk).2
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hxv.1 k hk_w]
        have hki : k ≠ i := fun h => by rw [h, hi_b] at hk_w; cases hk_w
        simp [simpleRoot, Ne.symm hki]
      rw [← hsum, hxv.2 j hj_t]
      simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]

open Classical in
noncomputable def Jfix (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) : Finset Q.B :=
  Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i)

noncomputable def FxRoot (Q : CoxFactor) : F16.Refl → (Q.B →₀ ℝ) → (Q.B →₀ ℝ)
  | F16.Refl.S => Sphi Q.chi
  | F16.Refl.SR => fun a => Sphi Q.chi (Rphi Q.chi a)

lemma FxRoot_mem_aPos (Q : CoxFactor) (F : F16.Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    FxRoot Q F a ∈ aPos Q.cs := by
  cases F
  · exact F44.Bridge.sphi_mem_aPos Q.cs Q.chi ha
  · exact F44.Bridge.srphi_mem_aPos Q.cs Q.chi ha

lemma FxRoot_invol (Q : CoxFactor) (F : F16.Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    FxRoot Q F (FxRoot Q F a) = a := by
  cases F
  · exact F44.Bridge.sphi_sphi Q.cs Q.chi ha
  · exact F44.Bridge.srphi_srphi Q.cs Q.chi ha

lemma FxRoot_comm_dlin (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (a : Q.B →₀ ℝ) :
    dlin Q δ (FxRoot Q F a) = FxRoot Q F (dlin Q δ a) := by
  have hstab := (F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) δ hcol.1 hcol.2).2.2.2
  cases F
  · have h1 := (hstab a).1
    change F20.thetaV δ (Sphi Q.chi a) = Sphi Q.chi (F20.thetaV δ a) at h1
    rwa [thetaV_eq_dlin, thetaV_eq_dlin] at h1
  · have h1 := (hstab a).2.1
    have h2 := (hstab (Rphi Q.chi a)).1
    change F20.thetaV δ (Rphi Q.chi a) = Rphi Q.chi (F20.thetaV δ a) at h1
    change F20.thetaV δ (Sphi Q.chi (Rphi Q.chi a)) = Sphi Q.chi (F20.thetaV δ (Rphi Q.chi a)) at h2
    rw [thetaV_eq_dlin, thetaV_eq_dlin] at h1 h2
    exact h2.trans (congrArg (Sphi Q.chi) h1)

lemma FxRoot_neg_simpleRoot (Q : CoxFactor) (F : F16.Refl) {i : Q.B} (hi : InJ Q F i) :
    FxRoot Q F (-simpleRoot i) = -simpleRoot i := by
  cases F
  · exact F44.Vert.sphi_white Q.chi hi
  · exact F44.Vert.srphi_neg_black Q.chi hi

open Classical in
lemma pieceT_verts (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u δ v =
      ⟨FxRoot Q F (dlin Q δ v.root),
        if ∃ i, InJ Q F i ∧ dlin Q δ v.root = -simpleRoot i
        then pLin Q u δ v.pt else -(pLin Q u δ v.pt)⟩ := by
  let w := act Q.cs u (dact δ v)
  have hw : w ∈ verts (cpf Q.cs Q.chi) :=
    act_mem_verts_cpf Q u (dact_mem_verts_cpf Q δ hcol hv)
  have hw_root : w.root = dlin Q δ v.root := rfl
  have hw_pt : w.pt = pLin Q u δ v.pt := rfl
  cases F
  · simp only [pieceT, Function.comp_apply, FxO, Fx_S]
    rw [F44.sx_eq Q.cs Q.chi w hw, hw_root, hw_pt]
    congr 1
    simp only [InJ]
    by_cases h : ∃ i, Q.chi.colour i = false ∧ dlin Q δ v.root = -simpleRoot i <;> simp [h]
  · simp only [pieceT, Function.comp_apply, FxO, Fx_SR]
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) w hw).2, hw_root, hw_pt]
    congr 1
    simp only [InJ]
    by_cases h : ∃ i, Q.chi.colour i = true ∧ dlin Q δ v.root = -simpleRoot i <;> simp [h]

/-! ### Part 6b: Atoms and Faces under `IsNF Q L u δ` + `FixTriv Q u δ (-1)` -/

noncomputable def vtx (Q : CoxFactor) (F : F16.Refl) (x : Q.G) (i : Q.B) : CPFVtx Q.B :=
  ⟨-simpleRoot i, signF F • grp Q x (omega Q i)⟩

noncomputable def atomOfVtx (Q : CoxFactor) (F : F16.Refl) (x : Q.G) (i : Q.B) :
    AtomOf (CPFVtx Q.B) :=
  ⟨{vtx Q F x i}⟩

open Classical in
noncomputable def Iset (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) (L : Finset Q.B)
    (x : Q.G) : Finset Q.B :=
  (Jfix Q F δ).filter (fun i =>
    ∀ k ∈ L, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (grp Q x (omega Q i)) = 0)

open Classical in
noncomputable def sheetFace (Q : CoxFactor) (F : F16.Refl) (x : Q.G) (S : Finset Q.B) :
    Finset (AtomOf (CPFVtx Q.B)) :=
  S.image (atomOfVtx Q F x)

lemma simpleRoot_inj (Q : CoxFactor) {i j : Q.B}
    (h : simpleRoot i = simpleRoot j) : i = j := by
  have h1 := congrArg (fun f : Q.B →₀ ℝ => f i) h
  simp only [simpleRoot, Finsupp.single_apply, ite_true] at h1
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h1
  linarith

lemma atomOfVtx_inj (Q : CoxFactor) (F : F16.Refl) (x : Q.G) {i j : Q.B}
    (h : atomOfVtx Q F x i = atomOfVtx Q F x j) : i = j := by
  have h1 : vtx Q F x i = vtx Q F x j := by
    have hset : ({vtx Q F x i} : Finset (CPFVtx Q.B)) = {vtx Q F x j} := congrArg AtomOf.val h
    exact Finset.singleton_injective hset
  have hr : -simpleRoot i = -simpleRoot j := congrArg CPFVtx.root h1
  exact simpleRoot_inj Q (neg_inj.mp hr)

lemma card_sheetFace (Q : CoxFactor) (F : F16.Refl) (x : Q.G) (S : Finset Q.B) :
    (sheetFace Q F x S).card = S.card :=
  Finset.card_image_of_injOn fun _ _ _ _ h => atomOfVtx_inj Q F x h

lemma xv_eq_xv_iff (Q : CoxFactor) (a b : Q.B →₀ ℝ) :
    xv Q.chi a = xv Q.chi b ↔ a = b := by
  constructor
  · intro h
    rw [← F44.Bridge.xv_sub Q.cs Q.chi a, ← F44.Bridge.xv_sub Q.cs Q.chi b, h]
  · intro h; rw [h]

lemma xv_eq_neg_xv_iff (Q : CoxFactor) (a b : Q.B →₀ ℝ) :
    xv Q.chi a = -xv Q.chi b ↔ a = -b := by
  constructor
  · intro h
    rw [← F44.Bridge.xv_sub Q.cs Q.chi a, ← F44.Bridge.xv_sub Q.cs Q.chi b, h,
      map_neg, sub_neg_eq_add, neg_sub]
    abel
  · intro h
    rw [h, (F44.Bridge.xv_eq_iff Q.cs Q.chi (-b) (-xv Q.chi b)).mpr]
    rw [map_neg]
    calc -xv Q.chi b - -((CoxeterSystem.geometricRepresentation Q.cs) (Q.chi.prod true * Q.chi.prod false)) (xv Q.chi b)
        = -(xv Q.chi b - ((CoxeterSystem.geometricRepresentation Q.cs) (Q.chi.prod true * Q.chi.prod false)) (xv Q.chi b)) := by abel
      _ = -b := by rw [F44.Bridge.xv_sub Q.cs Q.chi b]

lemma aPos_ne_zero (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : a ≠ 0 := by
  rw [F44.Bridge.mem_aPos] at ha
  rcases ha with ha_pos | ⟨i, rfl⟩
  · obtain ⟨w, i, hw⟩ := ha_pos.1
    intro h0
    have h1 : grp Q w (simpleRoot i) = 0 := hw.trans h0
    have h2 := F16.Glue.geometricRepresentation_apply_injective Q.cs w (h1.trans (map_zero _).symm)
    have h3 := congrArg (fun f : Q.B →₀ ℝ => f i) h2
    simp [simpleRoot] at h3
  · intro h0
    have h3 := congrArg (fun f : Q.B →₀ ℝ => f i) h0
    simp [simpleRoot] at h3

lemma xv_ne_zero_of_mem_aPos (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    xv Q.chi a ≠ 0 := by
  intro h0
  have h1 := F44.Bridge.xv_sub Q.cs Q.chi a
  rw [h0, map_zero, sub_zero] at h1
  exact aPos_ne_zero Q ha h1.symm

lemma aPos_not_compat_neg (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    (hna : -a ∈ aPos Q.cs) : ¬ Compat Q.chi a (-a) := by
  intro hcompat
  rw [F44.Bridge.mem_aPos] at ha hna
  rcases ha with ⟨⟨w, k, hwk⟩, hnn⟩ | ⟨i, rfl⟩
  · rcases hna with ⟨⟨w', k', hwk'⟩, hnn'⟩ | ⟨i, hi_neg⟩
    · have h0 : a = 0 := by
        ext m
        have ha_m := hnn m
        have hna_ge : 0 ≤ (-a) m := hnn' m
        rw [Finsupp.neg_apply] at hna_ge
        rw [Finsupp.zero_apply]
        linarith
      exact aPos_ne_zero Q ((F44.Bridge.mem_aPos Q.cs a).mpr (Or.inl ⟨⟨w, k, hwk⟩, hnn⟩)) h0
    · have ha_eq : a = simpleRoot i := by
        have := congrArg Neg.neg hi_neg
        simpa using this
      have hpos_i : simpleRoot i ∈ positiveRoots Q.cs :=
        ⟨⟨1, i, by simp⟩,
          fun m => by simp [simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num⟩
      have hne : simpleRoot i ≠ -simpleRoot i := by
        intro heq
        have h1 := congrArg (fun f : Q.B →₀ ℝ => f i) heq
        simp [simpleRoot] at h1
        linarith
      have hcsym : Compat Q.chi (-simpleRoot i) (simpleRoot i) :=
        (F44.Bridge.compat_symm Q.cs Q.irr Q.chi
          ((F44.Bridge.mem_aPos Q.cs _).mpr (Or.inl hpos_i))
          ((F44.Bridge.mem_aPos Q.cs _).mpr (Or.inr ⟨i, rfl⟩)) hne).mp (ha_eq ▸ hi_neg ▸ hcompat)
      have h0 := (F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi i hpos_i).mp hcsym
      simp [simpleRoot] at h0
  · rw [neg_neg] at hcompat hna
    rcases hna with ⟨⟨w', k', hwk'⟩, hnn'⟩ | ⟨j, hj⟩
    · have hpos_i : simpleRoot i ∈ positiveRoots Q.cs := ⟨⟨w', k', hwk'⟩, hnn'⟩
      have h0 := (F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi i hpos_i).mp hcompat
      simp [simpleRoot] at h0
    · have h1 := congrArg (fun f : Q.B →₀ ℝ => f i) hj
      simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, ite_true] at h1
      split_ifs at h1 <;> linarith

open Classical in
lemma atoms_of_NF_fixTrivNeg (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (hNF : IsNF Q L u δ) (hfix : FixTriv Q u δ (-1)) :
    (∀ A ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ),
      ∃ (i : Q.B) (v : CPFVtx Q.B), i ∈ Jfix Q F δ ∧ v.root = -simpleRoot i ∧ A = {v} ∧
        (∀ k ∈ L, grp Q (Q.cs.simple k) v.pt = v.pt) ∧ dlin Q δ v.pt = v.pt) ∧
    (∀ x ∈ Qdelta Q δ, ∀ i ∈ Iset Q F δ L x,
      {vtx Q F x i} ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)) := by
  let T := pieceT Q (some F) u δ
  have hδ2 : ∀ a, δ (δ a) = a := fun a => congrArg (fun p : Equiv.Perm Q.B => p a) hinv
  have hcpf_ext : ∀ p q : CPFVtx Q.B, p.root = q.root → p.pt = q.pt → p = q :=
    fun ⟨_, _⟩ ⟨_, _⟩ hr hp => by cases hr; cases hp; rfl
  have hdlin2 : ∀ v : Q.B →₀ ℝ, dlin Q δ (dlin Q δ v) = v := by
    intro v
    ext k
    rw [dlin_apply, dlin_apply]
    have hs : δ.symm (δ.symm k) = k := by
      have := congrArg (fun p : Equiv.Perm Q.B => p (δ.symm (δ.symm k))) hinv
      simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.Perm.one_apply] at this
      exact this.symm
    rw [hs]
  have hdlin_aPos : ∀ a, dlin Q δ a ∈ aPos Q.cs ↔ a ∈ aPos Q.cs := by
    have hstab := (F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) δ hcol.1 hcol.2).1
    intro a
    constructor
    · intro ha
      have hmem : F20.thetaV δ (dlin Q δ a) ∈ F20.thetaV δ '' (F20.aPos Q.cs : Set (Q.B →₀ ℝ)) :=
        Set.mem_image_of_mem _ ha
      rw [hstab, thetaV_eq_dlin, hdlin2] at hmem
      exact hmem
    · intro ha
      have hmem : F20.thetaV δ a ∈ F20.thetaV δ '' (F20.aPos Q.cs : Set (Q.B →₀ ℝ)) :=
        Set.mem_image_of_mem _ ha
      rw [hstab, thetaV_eq_dlin] at hmem
      exact hmem
  have hdlin_neg_simple : ∀ i a, dlin Q δ a = -simpleRoot i ↔ a = -simpleRoot (δ i) := by
    intro i a
    constructor
    · intro h
      have := congrArg (dlin Q δ) h
      rw [hdlin2, map_neg, dlin_simpleRoot] at this
      exact this
    · intro h
      rw [h, map_neg, dlin_simpleRoot, hδ2 i]
  constructor
  · intro A hA
    rw [F16.OrbitApi.mem_atoms_iff] at hA
    obtain ⟨hA_cpf, hA_ne, hA_img, hA_min⟩ := hA
    obtain ⟨f, hf_gam, w, hw_cpf⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi A).mp hA_cpf
    have h_v_verts : ∀ v ∈ A, v ∈ verts (cpf Q.cs Q.chi) := by
      intro v hv
      have hs : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi :=
        (cpf_isComplex Q.cs Q.chi).2 A hA_cpf {v} (Finset.singleton_subset_iff.mpr hv)
      rw [verts, Finset.mem_filter]
      exact ⟨Finset.mem_biUnion.mpr ⟨{v}, hs, Finset.mem_singleton_self _⟩, hs⟩
    have h_root_inj : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁.root = v₂.root → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ hreq
      obtain ⟨a₁, _, rfl⟩ := (hw_cpf v₁).mp hv₁
      obtain ⟨a₂, _, rfl⟩ := (hw_cpf v₂).mp hv₂
      dsimp only at hreq
      rw [hreq]
    have hT_mem : ∀ v ∈ A, T v ∈ A := by
      intro v hv
      rw [← hA_img]
      exact Finset.mem_image_of_mem T hv
    have hTT_eq : ∀ v ∈ A, T (T v) = v := by
      intro v hv
      have hv_v := h_v_verts v hv
      have hTv_v := h_v_verts (T v) (hT_mem v hv)
      have hv_aPos : v.root ∈ aPos Q.cs := ((F16.singleton_mem_cpf Q.cs Q.chi v).mp (Finset.mem_filter.mp hv_v).2).1
      apply h_root_inj (T (T v)) (hT_mem (T v) (hT_mem v hv)) v hv
      have h1 := pieceT_verts Q F u δ hcol hv_v
      have h2 := pieceT_verts Q F u δ hcol hTv_v
      change (pieceT Q (some F) u δ (T v)).root = v.root
      rw [h2]
      dsimp only
      change FxRoot Q F (dlin Q δ (pieceT Q (some F) u δ v).root) = v.root
      rw [h1]
      dsimp only
      rw [← FxRoot_comm_dlin Q F δ hcol, FxRoot_invol Q F ((hdlin_aPos v.root).mpr hv_aPos), hdlin2]
    obtain ⟨v, hv⟩ := hA_ne
    have hA_pair : A = {v, T v} := by
      have hS_sub : ({v, T v} : Finset (CPFVtx Q.B)) ⊆ A := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv
        · rw [Finset.mem_singleton.mp hz']; exact hT_mem v hv
      have hS_cpf : ({v, T v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi :=
        (cpf_isComplex Q.cs Q.chi).2 A hA_cpf _ hS_sub
      have hS_img : ({v, T v} : Finset (CPFVtx Q.B)).image T = {v, T v} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨w', hw' | hw', rfl⟩
          · rw [hw']; exact Or.inr rfl
          · rw [hw', hTT_eq v hv]; exact Or.inl rfl
        · rintro (hz | hz)
          · exact ⟨T v, Or.inr rfl, (hz.trans (hTT_eq v hv).symm).symm⟩
          · exact ⟨v, Or.inl rfl, hz.symm⟩
      exact (hA_min {v, T v} hS_cpf hS_sub (Finset.insert_nonempty v _) hS_img).symm
    by_cases hvN : ∃ i, InJ Q F i ∧ v.root = -simpleRoot i
    · obtain ⟨i, hiJ, hvr⟩ := hvN
      have hv_v := h_v_verts v hv
      have hTv_v := h_v_verts (T v) (hT_mem v hv)
      have hTv_eq : T v = ⟨-simpleRoot (δ i), pLin Q u δ v.pt⟩ := by
        dsimp only [T]
        rw [pieceT_verts Q F u δ hcol hv_v]
        have hdv : dlin Q δ v.root = -simpleRoot (δ i) := by
          rw [hvr, map_neg, dlin_simpleRoot]
        have hdj : InJ Q F (δ i) := by cases F <;> simpa [InJ, hcol.2 i] using hiJ
        have hcond : ∃ j, InJ Q F j ∧ dlin Q δ v.root = -simpleRoot j := ⟨δ i, hdj, hdv⟩
        rw [ite_eq_left hcond, hdv, FxRoot_neg_simpleRoot Q F hdj]
      have hTTv_eq : T (T v) = ⟨-simpleRoot i, pLin Q u δ (pLin Q u δ v.pt)⟩ := by
        dsimp only [T]
        rw [pieceT_verts Q F u δ hcol hTv_v, hTv_eq]
        dsimp only
        have hdTv : dlin Q δ (-simpleRoot (δ i)) = -simpleRoot i := by
          rw [map_neg, dlin_simpleRoot, hδ2 i]
        have hcond : ∃ j, InJ Q F j ∧ dlin Q δ (-simpleRoot (δ i)) = -simpleRoot j :=
          ⟨i, hiJ, hdTv⟩
        rw [ite_eq_left hcond, hdTv, FxRoot_neg_simpleRoot Q F hiJ]
      have hpt2 : pLin Q u δ (pLin Q u δ v.pt) = v.pt := by
        have := congrArg CPFVtx.pt ((hTT_eq v hv).symm.trans hTTv_eq)
        exact this.symm
      have hpv : pLin Q u δ v.pt = v.pt := by
        have hneg : pLin Q u δ (v.pt - pLin Q u δ v.pt) = (-1 : ℝ) • (v.pt - pLin Q u δ v.pt) := by
          rw [map_sub, hpt2, neg_one_smul]; abel
        exact (sub_eq_zero.mp (hfix _ hneg)).symm
      have hδi : δ i = i := by
        obtain ⟨a₁, _, ha₁⟩ := (hw_cpf v).mp hv
        obtain ⟨a₂, _, ha₂⟩ := (hw_cpf (T v)).mp (hT_mem v hv)
        have ha₁r : a₁ = -simpleRoot i := (congrArg CPFVtx.root ha₁).trans hvr
        have ha₂r : a₂ = -simpleRoot (δ i) := (congrArg CPFVtx.root ha₂).trans (congrArg CPFVtx.root hTv_eq)
        have ha₁pt : grp Q w (xv Q.chi a₁) = v.pt := congrArg CPFVtx.pt ha₁
        have ha₂pt : grp Q w (xv Q.chi a₂) = (T v).pt := congrArg CPFVtx.pt ha₂
        have hpt_eq : grp Q w (xv Q.chi (-simpleRoot (δ i))) = grp Q w (xv Q.chi (-simpleRoot i)) := by
          rw [← ha₂r, ha₂pt, hTv_eq]
          dsimp only
          rw [hpv, ← ha₁pt, ha₁r]
        have hxv_eq := F16.Glue.geometricRepresentation_apply_injective Q.cs w hpt_eq
        have hr_eq := (xv_eq_xv_iff Q _ _).mp hxv_eq
        exact simpleRoot_inj Q (neg_inj.mp hr_eq)
      have hTv_v_eq : T v = v := by
        apply hcpf_ext
        · rw [hTv_eq]; dsimp only; rw [hδi, hvr]
        · rw [hTv_eq]; dsimp only; exact hpv
      have hA_sing : A = {v} := by
        rw [hA_pair, hTv_v_eq]; simp
      have hp_NF := (hNF.2.2 v.pt).mp hpv
      refine ⟨i, v, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ, hδi⟩, hvr, hA_sing, hp_NF.1, hp_NF.2⟩
    · exfalso
      have hv_v := h_v_verts v hv
      have hTv_v := h_v_verts (T v) (hT_mem v hv)
      have hv_aPos : v.root ∈ aPos Q.cs := ((F16.singleton_mem_cpf Q.cs Q.chi v).mp (Finset.mem_filter.mp hv_v).2).1
      have hnot_dv : ¬ ∃ i, InJ Q F i ∧ dlin Q δ v.root = -simpleRoot i := by
        rintro ⟨i, hiJ, hdv⟩
        apply hvN
        refine ⟨δ i, (by cases F <;> simpa [InJ, hcol.2 i] using hiJ), ?_⟩
        exact (hdlin_neg_simple i v.root).mp hdv
      have hTv_pt : (T v).pt = -pLin Q u δ v.pt := by
        dsimp only [T]
        rw [pieceT_verts Q F u δ hcol hv_v, ite_eq_right hnot_dv]
      have hnot_Tv : ¬ ∃ i, InJ Q F i ∧ (T v).root = -simpleRoot i := by
        rintro ⟨i, hiJ, hTvr⟩
        dsimp only [T] at hTvr
        rw [pieceT_verts Q F u δ hcol hv_v] at hTvr
        dsimp only at hTvr
        have hfx := congrArg (FxRoot Q F) hTvr
        rw [FxRoot_invol Q F ((hdlin_aPos v.root).mpr hv_aPos), FxRoot_neg_simpleRoot Q F hiJ] at hfx
        exact hnot_dv ⟨i, hiJ, hfx⟩
      have hnot_dTv : ¬ ∃ i, InJ Q F i ∧ dlin Q δ (T v).root = -simpleRoot i := by
        rintro ⟨i, hiJ, hdv⟩
        exact hnot_Tv ⟨δ i, (by cases F <;> simpa [InJ, hcol.2 i] using hiJ),
          (hdlin_neg_simple i (T v).root).mp hdv⟩
      have hTTv_pt : (T (T v)).pt = pLin Q u δ (pLin Q u δ v.pt) := by
        dsimp only [T]
        rw [pieceT_verts Q F u δ hcol hTv_v, ite_eq_right hnot_dTv]
        dsimp only
        rw [hTv_pt, map_neg, neg_neg]
      have hpt2 : pLin Q u δ (pLin Q u δ v.pt) = v.pt := by
        have := congrArg CPFVtx.pt (hTT_eq v hv)
        rw [hTTv_pt] at this
        exact this
      have hsum0 : v.pt + (T v).pt = 0 := by
        apply hfix
        rw [hTv_pt, neg_one_smul, map_add, map_neg, hpt2]
        abel
      have hTv_neg_pt : (T v).pt = -v.pt := eq_neg_of_add_eq_zero_right hsum0
      by_cases hTv_eq : T v = v
      · have hv_pt0 : v.pt = 0 := by
          have : v.pt = -v.pt := (congrArg CPFVtx.pt hTv_eq).symm.trans hTv_neg_pt
          have hadd : v.pt + v.pt = 0 := by
            conv_lhs => rhs; rw [this]
            abel
          have h2 : (2 : ℝ) • v.pt = 0 := by rw [two_smul]; exact hadd
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        obtain ⟨a, _, ha⟩ := (hw_cpf v).mp hv
        have har : a = v.root := congrArg CPFVtx.root ha
        have hapt0 : grp Q w (xv Q.chi a) = v.pt := congrArg CPFVtx.pt ha
        have hapt : grp Q w (xv Q.chi v.root) = 0 := by
          rw [← har, hapt0, hv_pt0]
        have hxv0 := F16.Glue.geometricRepresentation_apply_injective Q.cs w (hapt.trans (map_zero _).symm)
        exact xv_ne_zero_of_mem_aPos Q hv_aPos hxv0
      · obtain ⟨a₁, ha₁f, ha₁⟩ := (hw_cpf v).mp hv
        obtain ⟨a₂, ha₂f, ha₂⟩ := (hw_cpf (T v)).mp (hT_mem v hv)
        have ha₁r : a₁ = v.root := congrArg CPFVtx.root ha₁
        have ha₂r : a₂ = (T v).root := congrArg CPFVtx.root ha₂
        have hpt1 : grp Q w (xv Q.chi a₁) = v.pt := congrArg CPFVtx.pt ha₁
        have hpt2' : grp Q w (xv Q.chi a₂) = (T v).pt := congrArg CPFVtx.pt ha₂
        have hpt_eq : grp Q w (xv Q.chi a₂) = -grp Q w (xv Q.chi a₁) := by
          rw [hpt2', hpt1, hTv_neg_pt]
        have hxv_eq := F16.Glue.geometricRepresentation_apply_injective Q.cs w
          (hpt_eq.trans (map_neg (grp Q w) (xv Q.chi a₁)).symm)
        have ha_neg : a₂ = -a₁ := (xv_eq_neg_xv_iff Q a₂ a₁).mp hxv_eq
        have ha_ne : a₁ ≠ a₂ := fun h => hTv_eq (ha₂.symm.trans (h ▸ ha₁))
        have hgam := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf_gam
        have hcompat : Compat Q.chi a₁ (-a₁) := ha_neg ▸ hgam.2 a₁ ha₁f a₂ ha₂f ha_ne
        exact aPos_not_compat_neg Q (hgam.1 ha₁f) (ha_neg ▸ hgam.1 ha₂f) hcompat
  · intro x hxQd i hiI
    have hiJ : i ∈ Jfix Q F δ := (Finset.mem_filter.mp hiI).1
    obtain ⟨hi_inJ, hδi⟩ := (Finset.mem_filter.mp hiJ).2
    have hi_fixL : ∀ k ∈ L, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (grp Q x (omega Q i)) = 0 :=
      (Finset.mem_filter.mp hiI).2
    let v := vtx Q F x i
    have hv_pt : v.pt = grp Q (x * qShift Q F) (xv Q.chi (-simpleRoot i)) := by
      dsimp only [v, vtx]
      rw [xv_neg_simpleRoot_inJ Q F hi_inJ, map_smul, ← grp_mul, mul_assoc,
        qShift_mul_self Q F, mul_one]
    have hv_cpf : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := by
      rw [F16.singleton_mem_cpf]
      exact ⟨F44.Vert.neg_simpleRoot_mem_aPos Q.cs i, x * qShift Q F, hv_pt⟩
    have hv_verts : v ∈ verts (cpf Q.cs Q.chi) := by
      rw [verts, Finset.mem_filter]
      exact ⟨Finset.mem_biUnion.mpr ⟨{v}, hv_cpf, Finset.mem_singleton_self _⟩, hv_cpf⟩
    have hv_dlin : dlin Q δ v.pt = v.pt := by
      dsimp only [v, vtx]
      rw [map_smul, hxQd (omega Q i), dlin_omega Q δ hcol.1, hδi]
    have hv_L : ∀ k ∈ L, grp Q (Q.cs.simple k) v.pt = v.pt := by
      intro k hk
      dsimp only [v, vtx]
      rw [map_smul, grp, F16.Glue.geometricRepresentation_simple_apply, hi_fixL k hk, mul_zero,
        zero_smul, sub_zero]
    have hv_pLin : pLin Q u δ v.pt = v.pt := (hNF.2.2 v.pt).mpr ⟨hv_L, hv_dlin⟩
    have hTv : pieceT Q (some F) u δ v = v := by
      rw [pieceT_verts Q F u δ hcol hv_verts]
      have hdv : dlin Q δ v.root = -simpleRoot i := by
        dsimp only [v, vtx]; rw [map_neg, dlin_simpleRoot, hδi]
      have hcond : ∃ j, InJ Q F j ∧ dlin Q δ v.root = -simpleRoot j := ⟨i, hi_inJ, hdv⟩
      rw [ite_eq_left hcond, hdv, FxRoot_neg_simpleRoot Q F hi_inJ, hv_pLin]
      rfl
    rw [F16.OrbitApi.mem_atoms_iff]
    refine ⟨hv_cpf, Finset.singleton_nonempty v, ?_, ?_⟩
    · change ({v} : Finset (CPFVtx Q.B)).image (pieceT Q (some F) u δ) = {v}
      rw [Finset.image_singleton, hTv]
    · intro t _ ht_sub ht_ne _
      rcases Finset.subset_singleton_iff.mp ht_sub with rfl | rfl
      · exact absurd ht_ne Finset.not_nonempty_empty
      · rfl

open Classical in
lemma mem_piece_iff_exists_Qdelta (Q : CoxFactor) (F : F16.Refl) (u : Q.G)
    (δ : Equiv.Perm Q.B) (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (hNF : IsNF Q L u δ) (hfix : FixTriv Q u δ (-1))
    (σ : Finset (AtomOf (CPFVtx Q.B))) :
    σ ∈ piece Q (some F) u δ ↔
      ∃ x ∈ Qdelta Q δ, ∃ S ⊆ Iset Q F δ L x, σ = sheetFace Q F x S := by
  have hatoms := atoms_of_NF_fixTrivNeg Q F u δ L hcol hinv hNF hfix
  constructor
  · intro hσ
    rw [piece, F16.OrbitApi.mem_orbitC_iff] at hσ
    obtain ⟨hσ_sub, hσ_cpf⟩ := hσ
    obtain ⟨f, _, w, hw_cpf⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi (σ.biUnion AtomOf.val)).mp hσ_cpf
    let x₀ := w * qShift Q F
    have hatom_prop : ∀ A ∈ σ, ∃ i ∈ Jfix Q F δ,
        A = atomOfVtx Q F x₀ i ∧
        (∀ k ∈ L, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (grp Q x₀ (omega Q i)) = 0) ∧
        dlin Q δ (grp Q x₀ (omega Q i)) = grp Q x₀ (omega Q i) := by
      intro A hA
      have hA_atom : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
        obtain ⟨A', hA', hA_eq⟩ := Finset.mem_map.mp (hσ_sub hA)
        have hval : AtomOf.val A = A' := congrArg AtomOf.val hA_eq.symm
        exact hval ▸ hA'
      obtain ⟨i, v, hiJ, hvr, hAval, hvL, hvδ⟩ := hatoms.1 A.val hA_atom
      have hv_in_σ : v ∈ σ.biUnion AtomOf.val :=
        Finset.mem_biUnion.mpr ⟨A, hA, by rw [hAval, Finset.mem_singleton]⟩
      obtain ⟨a, _, ha⟩ := (hw_cpf v).mp hv_in_σ
      have har : a = -simpleRoot i := (congrArg CPFVtx.root ha).trans hvr
      have hi_inJ : InJ Q F i := (Finset.mem_filter.mp hiJ).2.1
      have hvpt : v.pt = signF F • grp Q x₀ (omega Q i) := by
        have ha_pt : grp Q w (xv Q.chi a) = v.pt := congrArg CPFVtx.pt ha
        rw [← ha_pt, har, xv_neg_simpleRoot_inJ Q F hi_inJ, map_smul, ← grp_mul]
      have hA_eq_atom : A = atomOfVtx Q F x₀ i := by
        have hv_eq : v = vtx Q F x₀ i := by
          cases v
          dsimp only at hvr hvpt
          simp only [vtx, hvr, hvpt]
        cases A
        congr 1
        dsimp only at hAval
        rw [hAval, hv_eq]
      have hx₀_L : ∀ k ∈ L,
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (grp Q x₀ (omega Q i)) = 0 := by
        intro k hk
        have h1 := hvL k hk
        rw [hvpt, map_smul, grp, F16.Glue.geometricRepresentation_simple_apply, smul_sub, sub_eq_self] at h1
        have h2 := congrArg (fun f : Q.B →₀ ℝ => f k) h1
        simp only [Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot,
          Finsupp.single_apply, ite_true, mul_one] at h2
        have hsF : signF F ≠ 0 := signF_ne_zero F
        rcases mul_eq_zero.mp h2 with h2' | h2'
        · exact absurd h2' hsF
        · change 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (grp Q x₀ (omega Q i)) = 0 at h2'
          linarith
      have hx₀_δ : dlin Q δ (grp Q x₀ (omega Q i)) = grp Q x₀ (omega Q i) := by
        have h1 := hvδ
        rw [hvpt, map_smul] at h1
        have hsF : signF F ≠ 0 := signF_ne_zero F
        exact smul_right_injective (Q.B →₀ ℝ) hsF h1
      exact ⟨i, hiJ, hA_eq_atom, hx₀_L, hx₀_δ⟩
    let S : Finset Q.B := (Jfix Q F δ).filter (fun i => atomOfVtx Q F x₀ i ∈ σ)
    by_cases hS : S.Nonempty
    · let p : Q.B →₀ ℝ := ∑ i ∈ S, omega Q i
      have hp_ch : p ∈ F9.closedChamber Q.M := by
        intro j
        change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (∑ i ∈ S, omega Q i)
        rw [map_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [form_omega]
        split_ifs <;> norm_num
      have hp_form : ∀ j : Q.B,
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) p = if j ∈ S then 1 else 0 := by
        intro j
        change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (∑ i ∈ S, omega Q i) = _
        rw [map_sum]
        by_cases hjS : j ∈ S
        · rw [ite_eq_left hjS, Finset.sum_eq_single j]
          · simp [form_omega]
          · intro i _ hij; rw [form_omega, ite_eq_right hij.symm]
          · intro hnj; exact absurd hjS hnj
        · rw [ite_eq_right hjS]
          refine Finset.sum_eq_zero fun i hiS => ?_
          have hij : j ≠ i := fun h => hjS (h ▸ hiS)
          rw [form_omega, ite_eq_right hij]
      have hq_δ : dlin Q δ (grp Q x₀ p) = grp Q x₀ p := by
        simp only [p, map_sum]
        refine Finset.sum_congr rfl fun i hiS => ?_
        have hi_mem : atomOfVtx Q F x₀ i ∈ σ := (Finset.mem_filter.mp hiS).2
        obtain ⟨j, _, hA_eq, _, hδj⟩ := hatom_prop _ hi_mem
        have hij : i = j := atomOfVtx_inj Q F x₀ hA_eq
        exact hij ▸ hδj
      obtain ⟨x₁, hx₁Qd, hx₁_ch⟩ := exists_mem_closedChamber_Qdelta Q δ hcol hinv hq_δ
      have hx₁x₀_ch : grp Q (x₁ * x₀) p ∈ F9.closedChamber Q.M := by
        rwa [grp_mul]
      have hx₁x₀_eq : grp Q (x₁ * x₀) p = p :=
        F9.Glue.eq_of_mem_closedChamber Q.cs hp_ch hx₁x₀_ch
      have hx₁x₀_par : x₁ * x₀ ∈ parabolic Q.cs (↑S)ᶜ := by
        have hpar_iff := parabolic_fix_eq_of_chamber Q Set.univ p
          (fun j _ => hp_ch j) (g := x₁ * x₀)
          (by rw [F16.Glue.parabolic_eq_F9, F9.Glue.parabolic_univ]; exact Subgroup.mem_top _)
        have hset : {i ∈ (Set.univ : Set Q.B) |
            F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p = 0} = (↑S)ᶜ := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_compl_iff, Finset.mem_coe,
            hp_form j]
          split_ifs with hj <;> simp [hj]
        rw [hset] at hpar_iff
        exact hpar_iff.mp hx₁x₀_eq
      let x := x₁⁻¹
      have hxQd : x ∈ Qdelta Q δ := (Qdelta Q δ).inv_mem hx₁Qd
      have hx_agree : ∀ i ∈ S, grp Q x (omega Q i) = grp Q x₀ (omega Q i) := by
        intro i hiS
        have h1 : grp Q (x₁ * x₀) (omega Q i) = omega Q i :=
          grp_mem_parabolic_omega Q hx₁x₀_par (fun h => h hiS)
        have h2 := congrArg (grp Q x₁⁻¹) h1
        rw [← grp_mul, show x₁⁻¹ * (x₁ * x₀) = x₀ by group] at h2
        exact h2.symm
      have hSI : S ⊆ Iset Q F δ L x := by
        intro i hiS
        have hiJ : i ∈ Jfix Q F δ := (Finset.mem_filter.mp hiS).1
        have hi_mem : atomOfVtx Q F x₀ i ∈ σ := (Finset.mem_filter.mp hiS).2
        obtain ⟨j, _, hA_eq, hjL, _⟩ := hatom_prop _ hi_mem
        have hij : i = j := atomOfVtx_inj Q F x₀ hA_eq
        refine Finset.mem_filter.mpr ⟨hiJ, fun k hk => ?_⟩
        rw [hx_agree i hiS, hij]
        exact hjL k hk
      have hσ_eq : σ = sheetFace Q F x S := by
        ext A
        simp only [sheetFace, Finset.mem_image]
        constructor
        · intro hA
          obtain ⟨i, hiJ, hA_eq, _, _⟩ := hatom_prop A hA
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiJ, hA_eq ▸ hA⟩
          refine ⟨i, hiS, ?_⟩
          rw [hA_eq]
          simp only [atomOfVtx, AtomOf.mk.injEq, Finset.singleton_inj, vtx, CPFVtx.mk.injEq]
          exact ⟨trivial, congrArg (signF F • ·) (hx_agree i hiS)⟩
        · rintro ⟨i, hiS, rfl⟩
          have hi_mem : atomOfVtx Q F x₀ i ∈ σ := (Finset.mem_filter.mp hiS).2
          have heq : atomOfVtx Q F x i = atomOfVtx Q F x₀ i := by
            simp only [atomOfVtx, AtomOf.mk.injEq, Finset.singleton_inj, vtx, CPFVtx.mk.injEq]
            exact ⟨trivial, congrArg (signF F • ·) (hx_agree i hiS)⟩
          rwa [heq]
      exact ⟨x, hxQd, S, hSI, hσ_eq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hσ_empty : σ = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro A hA
        obtain ⟨i, hiJ, hA_eq, _, _⟩ := hatom_prop A hA
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiJ, hA_eq ▸ hA⟩
        rw [hS] at hiS
        exact Finset.notMem_empty i hiS
      exact ⟨1, (Qdelta Q δ).one_mem, ∅, Finset.empty_subset _, by simp [hσ_empty, sheetFace]⟩
  · rintro ⟨x, hxQd, S, hSI, rfl⟩
    rw [piece, F16.OrbitApi.mem_orbitC_iff]
    refine ⟨?_, ?_⟩
    · intro A hA
      rw [sheetFace, Finset.mem_image] at hA
      obtain ⟨i, hiS, rfl⟩ := hA
      exact Finset.mem_map.mpr ⟨{vtx Q F x i}, hatoms.2 x hxQd i (hSI hiS), rfl⟩
    · rw [F44.Bridge.mem_cpf_iff]
      refine ⟨S.image (fun i => -simpleRoot i), ?_, x * qShift Q F, fun v => ?_⟩
      · rw [F44.Bridge.mem_gammaC_iff]
        refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact F44.Vert.neg_simpleRoot_mem_aPos Q.cs i
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          exact F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi (fun h => hab (by rw [h]))
      · simp only [Finset.mem_biUnion, sheetFace, Finset.mem_image]
        constructor
        · rintro ⟨A, ⟨i, hiS, rfl⟩, hvA⟩
          have hv : v = vtx Q F x i := Finset.mem_singleton.mp hvA
          refine ⟨-simpleRoot i, ⟨i, hiS, rfl⟩, ?_⟩
          have hiJ : i ∈ Jfix Q F δ := (Finset.mem_filter.mp (hSI hiS)).1
          have hi_inJ : InJ Q F i := (Finset.mem_filter.mp hiJ).2.1
          rw [hv]; dsimp only [vtx]
          congr 1
          rw [xv_neg_simpleRoot_inJ Q F hi_inJ, map_smul]
          change signF F • grp Q (x * qShift Q F) (grp Q (qShift Q F) (omega Q i)) =
            signF F • grp Q x (omega Q i)
          rw [← grp_mul, mul_assoc, qShift_mul_self Q F, mul_one]
        · rintro ⟨_, ⟨i, hiS, rfl⟩, rfl⟩
          refine ⟨atomOfVtx Q F x i, ⟨i, hiS, rfl⟩, ?_⟩
          have hiJ : i ∈ Jfix Q F δ := (Finset.mem_filter.mp (hSI hiS)).1
          have hi_inJ : InJ Q F i := (Finset.mem_filter.mp hiJ).2.1
          simp only [atomOfVtx, vtx, Finset.mem_singleton, CPFVtx.mk.injEq]
          refine ⟨trivial, ?_⟩
          rw [xv_neg_simpleRoot_inJ Q F hi_inJ, map_smul]
          change signF F • grp Q (x * qShift Q F) (grp Q (qShift Q F) (omega Q i)) =
            signF F • grp Q x (omega Q i)
          rw [← grp_mul, mul_assoc, qShift_mul_self Q F, mul_one]

lemma exists_mem_parabolic_closedChamber_Qdelta (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (K : Finset Q.B) (hKδ : ∀ i, i ∈ K ↔ δ i ∈ K)
    {v : Q.B →₀ ℝ} (hv : dlin Q δ v = v) :
    ∃ h ∈ parabolic Q.cs ↑K, h ∈ Qdelta Q δ ∧
      ∀ i ∈ K, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q h v) := by
  classical
  have : Fintype Q.G := Fintype.ofFinite Q.G
  let ρ : Q.B →₀ ℝ := ∑ k ∈ K, omega Q k
  have hBρ : ∀ i ∈ K, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) ρ = 1 := by
    intro i hi
    simp only [ρ, map_sum]
    rw [Finset.sum_eq_single i]
    · simp [form_omega]
    · intro k _ hki; rw [form_omega, ite_eq_right hki.symm]
    · intro hni; exact absurd hi hni
  let S : Finset Q.G := Finset.univ.filter (fun g : Q.G => g ∈ parabolic Q.cs ↑K ∧ g ∈ Qdelta Q δ)
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Subgroup.one_mem _, (Qdelta Q δ).one_mem⟩⟩
  obtain ⟨h, hhS, hhmax⟩ := Finset.exists_max_image S
    (fun g => F16.CoxeterMatrix.geometricForm Q.M (grp Q g v) ρ) hS_ne
  have hh_par : h ∈ parabolic Q.cs ↑K := (Finset.mem_filter.mp hhS).2.1
  have hhQd : h ∈ Qdelta Q δ := (Finset.mem_filter.mp hhS).2.2
  refine ⟨h, hh_par, hhQd, fun i hiK => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  let w := grp Q h v
  have hwδ : dlin Q δ w = w := by simp only [w, hhQd v, hv]
  have hB_di : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) w =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w := by
    conv_lhs => rw [← hwδ]
    exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) i w
  let h' := sOrb Q δ i * h
  have hh'S : h' ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h', ?_, ?_⟩
    · exact Subgroup.mul_mem _ (sOrb_mem_parabolic Q δ (fun j => hKδ j) hiK) hh_par
    · exact (Qdelta Q δ).mul_mem (sOrb_mem_Qdelta Q δ hcol hinv i) hhQd
  have hmax := hhmax h' hh'S
  have hdi_K : δ i ∈ K := (hKδ i).mp hiK
  have hval : F16.CoxeterMatrix.geometricForm Q.M (grp Q h' v) ρ =
      if δ i = i then
        F16.CoxeterMatrix.geometricForm Q.M w ρ -
          2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w
      else
        F16.CoxeterMatrix.geometricForm Q.M w ρ -
          4 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w := by
    have hhw : grp Q h' v = grp Q (sOrb Q δ i) w := by simp only [h', w, grp_mul]
    rw [hhw]
    unfold sOrb
    split_ifs with hdi
    · rw [grp, F16.Glue.geometricRepresentation_simple_apply, map_sub, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, hBρ i hiK, mul_one]
    · have hcomm_form : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot (δ i)) = 0 :=
        form_simpleRoot_same_colour Q (hcol.2 i).symm (fun h => hdi h.symm)
      rw [grp_mul]
      have hs1 : grp Q (Q.cs.simple (δ i)) w =
          w - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) w) • simpleRoot (δ i) := by
        rw [grp, F16.Glue.geometricRepresentation_simple_apply]
      have hs2 : grp Q (Q.cs.simple i) (grp Q (Q.cs.simple (δ i)) w) =
          grp Q (Q.cs.simple (δ i)) w -
            (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q (Q.cs.simple (δ i)) w)) • simpleRoot i := by
        rw [grp, F16.Glue.geometricRepresentation_simple_apply]
      rw [hs2, hs1, hB_di]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hcomm_form, mul_zero, sub_zero, hBρ i hiK, hBρ (δ i) hdi_K, mul_one]
      ring
  rw [hval] at hmax
  split_ifs at hmax <;> linarith

/-! ### Part 6c: `IsStdRep`, `extend_to_stdRep`, `deodhar_step_Qdelta`, Shelling, and `unitProof_R_Ext` -/

def IsStdRep (Q : CoxFactor) (δ : Equiv.Perm Q.B) (L : Finset Q.B) (y : Q.G)
    (L' : Finset Q.B) : Prop :=
  y ∈ Qdelta Q δ ∧ (∀ i, i ∈ L' ↔ δ i ∈ L') ∧
    (∀ i ∈ L, ∃ j ∈ L', grp Q y⁻¹ (simpleRoot i) = simpleRoot j) ∧
    (∀ j ∈ L', ∃ i ∈ L, grp Q y (simpleRoot j) = simpleRoot i)

lemma Iset_eq_sdiff_of_IsStdRep (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (L L' : Finset Q.B) (y : Q.G) (hstd : IsStdRep Q δ L y L') :
    Iset Q F δ L y = Jfix Q F δ \ L' := by
  ext i
  simp only [Iset, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hiJ, hi_orth⟩
    refine ⟨hiJ, fun hiL' => ?_⟩
    obtain ⟨l, hlL, hl_eq⟩ := hstd.2.2.2 i hiL'
    have h1 := hi_orth l hlL
    have h2 := F16.Glue.geometricForm_geometricRepresentation Q.cs y (simpleRoot i) (omega Q i)
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q y (simpleRoot i)) (grp Q y (omega Q i)) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (omega Q i) at h2
    rw [hl_eq] at h2
    simp [form_omega] at h2
    linarith
  · rintro ⟨hiJ, hiL'⟩
    refine ⟨hiJ, fun l hlL => ?_⟩
    obtain ⟨j, hjL', hj_eq⟩ := hstd.2.2.1 l hlL
    have h1 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot l) (grp Q y (omega Q i)) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q y⁻¹ (simpleRoot l)) (omega Q i) := by
      have hsym := F16.Glue.geometricForm_geometricRepresentation Q.cs y⁻¹ (simpleRoot l) (grp Q y (omega Q i))
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q y⁻¹ (simpleRoot l))
          (grp Q y⁻¹ (grp Q y (omega Q i))) =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot l) (grp Q y (omega Q i)) at hsym
      rw [← grp_mul, inv_mul_cancel] at hsym
      simpa [grp] using hsym.symm
    rw [h1, hj_eq, form_omega]
    have hji : j ≠ i := fun h => hiL' (h ▸ hjL')
    exact ite_eq_right hji

open Classical in
lemma card_Iset_of_IsStdRep (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (L : Finset Q.B) (u : Q.G)
    (hNF : IsNF Q L u δ) (hfix : FixTriv Q u δ (-1))
    (L' : Finset Q.B) (y : Q.G) (hstd : IsStdRep Q δ L y L') :
    (Iset Q F δ L y).card = (Jfix Q F δ \ L).card := by
  rw [Iset_eq_sdiff_of_IsStdRep Q F δ L L' y hstd]
  have hcc := colour_count_of_conj_Qdelta Q F δ hcol hinv L u hNF hfix L' hstd.2.1
    y⁻¹ ((Qdelta Q δ).inv_mem hstd.1) hstd.2.2.1 (by simpa using hstd.2.2.2)
  have hsdiff_eq : ∀ A : Finset Q.B,
      (Jfix Q F δ \ A).card = (Jfix Q F δ).card -
        (Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ A)).card := by
    intro A
    have hinter : Jfix Q F δ ∩ A = Finset.univ.filter (fun i => InJ Q F i ∧ δ i = i ∧ i ∈ A) := by
      ext i
      simp only [Finset.mem_inter, Jfix, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    have hsum := Finset.card_sdiff_add_card_inter (Jfix Q F δ) A
    rw [hinter] at hsum
    omega
  rw [hsdiff_eq L', hsdiff_eq L, hcc]

open Classical in
lemma extend_to_stdRep (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (L : Finset Q.B) (hLd : ∀ i, i ∈ L ↔ δ i ∈ L)
    (x : Q.G) (hxQd : x ∈ Qdelta Q δ) :
    ∃ (y : Q.G) (L' : Finset Q.B), IsStdRep Q δ L y L' ∧
      ∀ i ∈ Iset Q F δ L x, grp Q y (omega Q i) = grp Q x (omega Q i) := by
  let S := Iset Q F δ L x
  let K := Finset.univ \ S
  have hKδ : ∀ i, i ∈ K ↔ δ i ∈ K := by
    intro i
    simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not]
    have hδ2 : ∀ a, δ (δ a) = a := fun a => congrArg (fun p : Equiv.Perm Q.B => p a) hinv
    have hS_fix : ∀ a ∈ S, δ a = a := fun a ha =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
    constructor
    · intro hi; rw [hS_fix i hi]; exact hi
    · intro hdi; rw [← hδ2 i, hS_fix (δ i) hdi]; exact hdi
  let eL : Q.B →₀ ℝ := ∑ k ∈ Finset.univ \ L, omega Q k
  have heL_δ : dlin Q δ eL = eL := by
    simp only [eL, map_sum]
    refine Finset.sum_equiv δ (fun k => ?_) (fun k _ => dlin_omega Q δ hcol.1 k)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hLd k]
  have heL_ch : eL ∈ F9.closedChamber Q.M := by
    intro j
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (∑ k ∈ Finset.univ \ L, omega Q k)
    rw [map_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [form_omega]; split_ifs <;> norm_num
  have heL_form : ∀ j : Q.B,
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) eL = if j ∈ L then 0 else 1 := by
    intro j
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (∑ k ∈ Finset.univ \ L, omega Q k) = _
    rw [map_sum]
    by_cases hjL : j ∈ L
    · rw [ite_eq_left hjL]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hjk : j ≠ k := fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ hjL)
      rw [form_omega, ite_eq_right hjk]
    · rw [ite_eq_right hjL, Finset.sum_eq_single j]
      · simp [form_omega]
      · intro k _ hkj; rw [form_omega, ite_eq_right hkj.symm]
      · intro hnj; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjL⟩) hnj
  have heL_stab : ∀ g : Q.G, grp Q g eL = eL ↔ g ∈ parabolic Q.cs ↑L := by
    intro g
    have hpar := parabolic_fix_eq_of_chamber Q Set.univ eL (fun j _ => heL_ch j)
      (g := g) (by rw [F16.Glue.parabolic_eq_F9, F9.Glue.parabolic_univ]; exact Subgroup.mem_top _)
    have hset : {i ∈ (Set.univ : Set Q.B) |
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) eL = 0} = ↑L := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Finset.mem_coe, heL_form j]
      split_ifs with hj <;> simp [hj]
    rw [hset] at hpar
    exact hpar
  let eS : Q.B →₀ ℝ := ∑ i ∈ S, omega Q i
  have heS_ch : eS ∈ F9.closedChamber Q.M := by
    intro j
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (∑ i ∈ S, omega Q i)
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [form_omega]; split_ifs <;> norm_num
  have heS_form : ∀ j : Q.B,
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) eS = if j ∈ S then 1 else 0 := by
    intro j
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (∑ i ∈ S, omega Q i) = _
    rw [map_sum]
    by_cases hjS : j ∈ S
    · rw [ite_eq_left hjS, Finset.sum_eq_single j]
      · simp [form_omega]
      · intro i _ hij; rw [form_omega, ite_eq_right hij.symm]
      · intro hnj; exact absurd hjS hnj
    · rw [ite_eq_right hjS]
      refine Finset.sum_eq_zero fun i hiS => ?_
      have hij : j ≠ i := fun h => hjS (h ▸ hiS)
      rw [form_omega, ite_eq_right hij]
  have heS_stab : ∀ g : Q.G, grp Q g eS = eS ↔ g ∈ parabolic Q.cs ↑K := by
    intro g
    have hpar := parabolic_fix_eq_of_chamber Q Set.univ eS (fun j _ => heS_ch j)
      (g := g) (by rw [F16.Glue.parabolic_eq_F9, F9.Glue.parabolic_univ]; exact Subgroup.mem_top _)
    have hset : {i ∈ (Set.univ : Set Q.B) |
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) eS = 0} = ↑K := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Finset.mem_coe, K, Finset.mem_sdiff,
        heS_form j]
      split_ifs with hj <;> simp [hj]
    rw [hset] at hpar
    exact hpar
  have hx_conj_K : ∀ w ∈ parabolic Q.cs ↑L, x⁻¹ * w * x ∈ parabolic Q.cs ↑K := by
    intro w hw
    rw [← heS_stab]
    have hfix_eS : grp Q w (grp Q x eS) = grp Q x eS := by
      apply grp_mem_parabolic_fix hw
      intro k hk
      simp only [eS, map_sum]
      refine Finset.sum_congr rfl fun i hiS => ?_
      have hik := (Finset.mem_filter.mp hiS).2 k hk
      rw [grp, F16.Glue.geometricRepresentation_simple_apply, hik, mul_zero, zero_smul, sub_zero]
    have h1 := congrArg (grp Q x⁻¹) hfix_eS
    simpa [← grp_mul, mul_assoc, grp] using h1
  have hqx_δ : dlin Q δ (grp Q x⁻¹ eL) = grp Q x⁻¹ eL := by
    rw [((Qdelta Q δ).inv_mem hxQd) eL, heL_δ]
  obtain ⟨w₁, hw₁_K, hw₁_Qd, hw₁_ch⟩ :=
    exists_mem_parabolic_closedChamber_Qdelta Q δ hcol hinv K hKδ hqx_δ
  let y₁ := x * w₁⁻¹
  have hy₁Qd : y₁ ∈ Qdelta Q δ := (Qdelta Q δ).mul_mem hxQd ((Qdelta Q δ).inv_mem hw₁_Qd)
  have hy₁_ch : ∀ j ∈ K, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y₁⁻¹ eL) := by
    intro j hj
    have heq : grp Q y₁⁻¹ eL = grp Q w₁ (grp Q x⁻¹ eL) := by
      rw [← grp_mul, show y₁⁻¹ = w₁ * x⁻¹ by simp [y₁, mul_inv_rev]]
    rw [heq]
    exact hw₁_ch j hj
  let L' : Finset Q.B :=
    K.filter (fun j => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y₁⁻¹ eL) = 0)
  have hL'K : L' ⊆ K := Finset.filter_subset _ _
  have hL'δ : ∀ j, j ∈ L' ↔ δ j ∈ L' := by
    have hy₁eL_δ : dlin Q δ (grp Q y₁⁻¹ eL) = grp Q y₁⁻¹ eL := by
      rw [((Qdelta Q δ).inv_mem hy₁Qd) eL, heL_δ]
    intro j
    simp only [L', Finset.mem_filter, hKδ j]
    constructor
    · rintro ⟨hjK, hj0⟩
      refine ⟨hjK, ?_⟩
      conv_lhs => rw [← hy₁eL_δ]
      rw [show dlin Q δ (grp Q y₁⁻¹ eL) = Finsupp.mapDomain δ (grp Q y₁⁻¹ eL) from rfl,
        F49.BaseApi.form_mapDomain δ (fun a b => (hcol.1 a b).symm) j]
      exact hj0
    · rintro ⟨hjK, hdj0⟩
      refine ⟨hjK, ?_⟩
      rw [← hdj0]
      conv_rhs => rw [← hy₁eL_δ]
      rw [show dlin Q δ (grp Q y₁⁻¹ eL) = Finsupp.mapDomain δ (grp Q y₁⁻¹ eL) from rfl,
        F49.BaseApi.form_mapDomain δ (fun a b => (hcol.1 a b).symm) j]
  have hy₁_conj_L' : ∀ l ∈ L, y₁⁻¹ * Q.cs.simple l * y₁ ∈ parabolic Q.cs ↑L' := by
    intro l hlL
    have hconjK : y₁⁻¹ * Q.cs.simple l * y₁ ∈ parabolic Q.cs ↑K := by
      have h1 : y₁⁻¹ * Q.cs.simple l * y₁ = w₁ * (x⁻¹ * Q.cs.simple l * x) * w₁⁻¹ := by
        simp [y₁, mul_assoc]
      rw [h1]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw₁_K (hx_conj_K _ (F16.Glue.simple_mem_parabolic Q.cs hlL)))
        (Subgroup.inv_mem _ hw₁_K)
    have hpar := parabolic_fix_eq_of_chamber Q ↑K (grp Q y₁⁻¹ eL) (fun j hj => hy₁_ch j hj) hconjK
    have hset : {i ∈ (↑K : Set Q.B) |
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q y₁⁻¹ eL) = 0} = ↑L' := by
      ext j; simp [L']
    rw [hset] at hpar
    apply hpar.mp
    have hsl : grp Q (Q.cs.simple l) eL = eL := (heL_stab _).mpr (F16.Glue.simple_mem_parabolic Q.cs hlL)
    rw [grp_mul, grp_mul, ← grp_mul (a := y₁), mul_inv_cancel, show grp Q 1 eL = eL by simp [grp], hsl]
  have hy₁_conj_L : ∀ j ∈ L', y₁ * Q.cs.simple j * y₁⁻¹ ∈ parabolic Q.cs ↑L := by
    intro j hjL'
    rw [← heL_stab]
    have hj0 := (Finset.mem_filter.mp hjL').2
    have hsj : grp Q (Q.cs.simple j) (grp Q y₁⁻¹ eL) = grp Q y₁⁻¹ eL := by
      rw [grp, F16.Glue.geometricRepresentation_simple_apply, hj0, mul_zero, zero_smul, sub_zero]
    have h1 := congrArg (grp Q y₁) hsj
    have hrhs : grp Q y₁ (grp Q y₁⁻¹ eL) = eL := by
      rw [← grp_mul, mul_inv_cancel]; simp [grp]
    rw [hrhs, ← grp_mul, ← grp_mul] at h1
    exact h1
  let fL : Q.B →₀ ℝ := ∑ k ∈ L, omega Q k
  have hfL_δ : dlin Q δ fL = fL := by
    simp only [fL, map_sum]
    exact Finset.sum_equiv δ hLd fun k _ => dlin_omega Q δ hcol.1 k
  have hqy₁_δ : dlin Q δ (grp Q y₁⁻¹ fL) = grp Q y₁⁻¹ fL := by
    rw [((Qdelta Q δ).inv_mem hy₁Qd) fL, hfL_δ]
  obtain ⟨w₂, hw₂_L', hw₂_Qd, hw₂_ch⟩ :=
    exists_mem_parabolic_closedChamber_Qdelta Q δ hcol hinv L' hL'δ hqy₁_δ
  let y := y₁ * w₂⁻¹
  have hyQd : y ∈ Qdelta Q δ := (Qdelta Q δ).mul_mem hy₁Qd ((Qdelta Q δ).inv_mem hw₂_Qd)
  have hy_agree : ∀ i ∈ S, grp Q y (omega Q i) = grp Q x (omega Q i) := by
    intro i hiS
    have hiK : i ∉ (↑K : Set Q.B) := fun h => (Finset.mem_sdiff.mp h).2 hiS
    have hiL' : i ∉ (↑L' : Set Q.B) := fun h => hiK (hL'K h)
    have hw₂_inv : grp Q w₂⁻¹ (omega Q i) = omega Q i :=
      grp_mem_parabolic_omega Q (Subgroup.inv_mem _ hw₂_L') hiL'
    have hw₁_inv : grp Q w₁⁻¹ (omega Q i) = omega Q i :=
      grp_mem_parabolic_omega Q (Subgroup.inv_mem _ hw₁_K) hiK
    simp only [y, y₁, grp_mul, hw₂_inv, hw₁_inv]
  have hy_conj_L' : ∀ l ∈ L, y⁻¹ * Q.cs.simple l * y ∈ parabolic Q.cs ↑L' := by
    intro l hlL
    have heq : y⁻¹ * Q.cs.simple l * y = w₂ * (y₁⁻¹ * Q.cs.simple l * y₁) * w₂⁻¹ := by
      simp [y, mul_assoc]
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw₂_L' (hy₁_conj_L' l hlL)) (Subgroup.inv_mem _ hw₂_L')
  have hy_conj_L : ∀ j ∈ L', y * Q.cs.simple j * y⁻¹ ∈ parabolic Q.cs ↑L := by
    intro j hjL'
    have hw_par : w₂⁻¹ * Q.cs.simple j * w₂ ∈ parabolic Q.cs ↑L' :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₂_L')
        (F16.Glue.simple_mem_parabolic Q.cs hjL')) hw₂_L'
    have hconj_step : ∀ g ∈ parabolic Q.cs ↑L', y₁ * g * y₁⁻¹ ∈ parabolic Q.cs ↑L := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem _ hm =>
        obtain ⟨a, haL', rfl⟩ := hm
        exact hy₁_conj_L a haL'
      | one => simp
      | mul a b _ _ iha ihb =>
        have hmul : y₁ * (a * b) * y₁⁻¹ = (y₁ * a * y₁⁻¹) * (y₁ * b * y₁⁻¹) := by group
        rw [hmul]; exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha =>
        have hinv_e : y₁ * a⁻¹ * y₁⁻¹ = (y₁ * a * y₁⁻¹)⁻¹ := by group
        rw [hinv_e]; exact Subgroup.inv_mem _ iha
    simpa [y, mul_assoc] using hconj_step _ hw_par
  have hy_pos : ∀ j ∈ L', F9.IsNonneg (grp Q y (simpleRoot j)) := by
    intro j hjL'
    let r := grp Q y (simpleRoot j)
    have hr_root : r ∈ F9.roots Q.cs := ⟨y, j, rfl⟩
    have hr_ne0 : r ≠ 0 := by
      intro h0
      have h1 := F16.Glue.geometricRepresentation_apply_injective Q.cs y (h0.trans (map_zero _).symm)
      have h2 := congrArg (fun f : Q.B →₀ ℝ => f j) h1
      simp [simpleRoot] at h2
    have hr_offL : ∀ k, k ∉ L → r k = 0 := by
      intro k hkL
      have hconj : y * Q.cs.simple j * y⁻¹ ∈ parabolic Q.cs ↑L := hy_conj_L j hjL'
      have hfix_ok : grp Q (y * Q.cs.simple j * y⁻¹) (omega Q k) = omega Q k :=
        grp_mem_parabolic_omega Q hconj hkL
      have hsj : grp Q (Q.cs.simple j) (grp Q y⁻¹ (omega Q k)) = grp Q y⁻¹ (omega Q k) := by
        have h1 := congrArg (grp Q y⁻¹) hfix_ok
        simpa [← grp_mul, mul_assoc] using h1
      have hBj : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y⁻¹ (omega Q k)) = 0 := by
        rw [grp, F16.Glue.geometricRepresentation_simple_apply, sub_eq_self] at hsj
        have h2 := congrArg (fun f : Q.B →₀ ℝ => f j) hsj
        simp only [Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot,
          Finsupp.single_apply, ite_true, mul_one] at h2
        change 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y⁻¹ (omega Q k)) = 0 at h2
        linarith
      have hsym := F16.Glue.geometricForm_geometricRepresentation Q.cs y (simpleRoot j) (grp Q y⁻¹ (omega Q k))
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q y (simpleRoot j))
          (grp Q y (grp Q y⁻¹ (omega Q k))) =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y⁻¹ (omega Q k)) at hsym
      rw [← grp_mul, mul_inv_cancel] at hsym
      simp only [grp, map_one, Module.End.one_apply] at hsym
      rw [← form_vec_omega Q r k]
      exact hsym.trans hBj
    have hr_sum_nn : 0 ≤ ∑ k ∈ L, r k := by
      have heq_fL : ∑ k ∈ L, r k = F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y⁻¹ fL) := by
        have hsum_ω : ∑ k ∈ L, r k = F16.CoxeterMatrix.geometricForm Q.M r fL := by
          simp only [fL, map_sum]
          refine Finset.sum_congr rfl fun k _ => (form_vec_omega Q r k).symm
        rw [hsum_ω]
        have hsym := F16.Glue.geometricForm_geometricRepresentation Q.cs y (simpleRoot j) (grp Q y⁻¹ fL)
        change F16.CoxeterMatrix.geometricForm Q.M r (grp Q y (grp Q y⁻¹ fL)) =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (grp Q y⁻¹ fL) at hsym
        rw [← grp_mul, mul_inv_cancel] at hsym
        simpa [grp] using hsym
      rw [heq_fL, show grp Q y⁻¹ fL = grp Q w₂ (grp Q y₁⁻¹ fL) by
        rw [← grp_mul, show y⁻¹ = w₂ * y₁⁻¹ by simp [y, mul_inv_rev]]]
      exact hw₂_ch j hjL'
    rcases (F9.Glue.root_nonneg_or_nonpos Q.cs r hr_root).1 with hnn | hnp
    · exact hnn
    · exfalso
      apply hr_ne0
      have hsum0 : ∑ k ∈ L, r k = 0 :=
        le_antisymm (Finset.sum_nonpos fun k _ => hnp k) hr_sum_nn
      have hpos_L : ∀ k ∈ L, r k = 0 := by
        intro k hkL
        by_contra hk0
        have hk_lt : r k < 0 := lt_of_le_of_ne (hnp k) hk0
        have hle : ∑ a ∈ L, r a ≤ r k := by
          rw [← Finset.add_sum_erase L r hkL]
          have hrest : ∑ a ∈ L.erase k, r a ≤ 0 := Finset.sum_nonpos fun a _ => hnp a
          linarith
        linarith
      ext k
      by_cases hkL : k ∈ L
      · exact hpos_L k hkL
      · exact hr_offL k hkL
  have hmaps := conj_simpleRoots_of_parabolic_conj Q L L' y hy_conj_L hy_conj_L' hy_pos
  exact ⟨y, L', ⟨hyQd, hL'δ, hmaps.1, hmaps.2⟩, hy_agree⟩

open Classical in
lemma deodhar_step_Qdelta (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (L L' : Finset Q.B) (y : Q.G) (hstd : IsStdRep Q δ L y L')
    {s : Q.B} (hsL' : s ∉ L') (hs_desc : Q.cs.length (y * Q.cs.simple s) < Q.cs.length y) :
    ∃ (y₁ : Q.G) (L₁ : Finset Q.B), IsStdRep Q δ L y₁ L₁ ∧
      Q.cs.length y₁ < Q.cs.length y ∧
      ∀ i, i ∉ L' ∪ {s, δ s} → grp Q y₁ (omega Q i) = grp Q y (omega Q i) := by
  have : Fintype Q.G := Fintype.ofFinite Q.G
  let hyQd := hstd.1
  let hL'd := hstd.2.1
  let hmap' := hstd.2.2.1
  let hmap := hstd.2.2.2
  let Mset : Finset Q.B := L' ∪ {s, δ s}
  have hL'_sub_M : L' ⊆ Mset := Finset.subset_union_left
  have hMset_δ : ∀ i, i ∈ Mset ↔ δ i ∈ Mset := by
    have hδ2 : ∀ a, δ (δ a) = a := fun a => congrArg (fun p : Equiv.Perm Q.B => p a) hinv
    intro i
    simp only [Mset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hL'd i]
    constructor
    · rintro (h | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
      · rw [hδ2 s]; exact Or.inr (Or.inl rfl)
    · rintro (h | h | h)
      · exact Or.inl h
      · rw [← hδ2 i, h]; exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (δ.injective h))
  have hls_L' := parabolic_longest_spec Q L'
  have hls_M := parabolic_longest_spec Q Mset
  have hos_L' := parabolic_opp_spec Q L'
  have hos_M := parabolic_opp_spec Q Mset
  let wL := longest Q.cs ↑L'
  let wM := longest Q.cs ↑Mset
  have hsq_of_opp : ∀ (K : Finset Q.B),
      (longest Q.cs ↑K ∈ parabolic Q.cs ↑K) →
      (∀ i ∈ K, F16.opp Q.cs ↑K i ∈ K ∧ F16.opp Q.cs ↑K (F16.opp Q.cs ↑K i) = i) →
      longest Q.cs ↑K * longest Q.cs ↑K = 1 := by
    intro K hK_par hK_opp
    by_contra hne
    obtain ⟨j, hjK, hj_desc⟩ := F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one
      Q.cs (Subgroup.mul_mem _ hK_par hK_par) hne
    have hnp := F9.Glue.nonpos_of_length_gt Q.cs _ j hj_desc
    have hpos : grp Q (longest Q.cs ↑K * longest Q.cs ↑K) (simpleRoot j) = simpleRoot j := by
      rw [grp_mul, grp_longest_parabolic_simpleRoot Q hjK, map_neg,
        grp_longest_parabolic_simpleRoot Q (hK_opp j hjK).1, neg_neg, (hK_opp j hjK).2]
    have h0 : (grp Q (longest Q.cs ↑K * longest Q.cs ↑K) (simpleRoot j)) j ≤ 0 := hnp j
    rw [hpos] at h0
    simp [simpleRoot] at h0
    linarith
  have hwL_sq : wL * wL = 1 :=
    hsq_of_opp L' hls_L'.1 (fun i hi => ⟨(hos_L'.1 i hi).1, hos_L'.2.1 i hi⟩)
  have hwM_sq : wM * wM = 1 :=
    hsq_of_opp Mset hls_M.1 (fun i hi => ⟨(hos_M.1 i hi).1, hos_M.2.1 i hi⟩)
  have hlongest_Qdelta : ∀ (K : Finset Q.B) (hKδ : ∀ i, i ∈ K ↔ δ i ∈ K),
      longest Q.cs ↑K ∈ parabolic Q.cs ↑K →
      (∀ i ∈ K, F16.opp Q.cs ↑K i ∈ K ∧ F16.opp Q.cs ↑K (F16.opp Q.cs ↑K i) = i) →
      longest Q.cs ↑K ∈ Qdelta Q δ := by
    intro K hKδ hK_par hK_opp
    rw [mem_Qdelta_iff_diagAut Q δ hcol.1]
    have hdiag_par : diagAut Q δ hcol.1 (longest Q.cs ↑K) ∈ parabolic Q.cs ↑K := by
      clear hK_opp
      rw [F16.Glue.parabolic_eq_F9] at hK_par ⊢
      obtain ⟨ω, hωK, hωeq⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hK_par
      rw [← hωeq]
      clear hωeq hK_par
      induction ω with
      | nil => simp
      | cons a ω ih =>
        simp only [CoxeterSystem.wordProd_cons, map_mul, diagAut_simple]
        exact Subgroup.mul_mem _
          (F9.Glue.simple_mem_parabolic Q.cs ((hKδ a).mp (hωK a List.mem_cons_self)))
          (ih (fun b hb => hωK b (List.mem_cons_of_mem a hb)))
    have hprod_ne : (longest Q.cs ↑K)⁻¹ * diagAut Q δ hcol.1 (longest Q.cs ↑K) = 1 := by
      by_contra hne
      obtain ⟨j, hjK, hj_desc⟩ := F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one
        Q.cs (Subgroup.mul_mem _ (Subgroup.inv_mem _ hK_par) hdiag_par) hne
      have hnp := F9.Glue.nonpos_of_length_gt Q.cs _ j hj_desc
      have hfix_j : grp Q ((longest Q.cs ↑K)⁻¹ * diagAut Q δ hcol.1 (longest Q.cs ↑K)) (simpleRoot j) =
          simpleRoot j := by
        have hsq := hsq_of_opp K hK_par hK_opp
        have hinv_eq : (longest Q.cs ↑K)⁻¹ = longest Q.cs ↑K := (eq_inv_of_mul_eq_one_left hsq).symm
        rw [hinv_eq, grp_mul]
        have hdj_K : δ j ∈ K := (hKδ j).mp hjK
        have hd : grp Q (diagAut Q δ hcol.1 (longest Q.cs ↑K)) (simpleRoot j) =
            -simpleRoot (F16.opp Q.cs ↑K j) := by
          have h1 := dlin_grp_eq_grp_diagAut Q δ hcol.1 (longest Q.cs ↑K) (simpleRoot (δ j))
          have hδ2 : ∀ a, δ (δ a) = a := fun a => congrArg (fun p : Equiv.Perm Q.B => p a) hinv
          rw [dlin_simpleRoot, hδ2] at h1
          rw [← h1, grp_longest_parabolic_simpleRoot Q hdj_K, map_neg, dlin_simpleRoot,
            opp_comm_delta Q δ hcol.1 hinv hKδ hjK, hδ2]
        rw [hd, map_neg, grp_longest_parabolic_simpleRoot Q (hK_opp j hjK).1, neg_neg, (hK_opp j hjK).2]
      have h0 : (grp Q ((longest Q.cs ↑K)⁻¹ * diagAut Q δ hcol.1 (longest Q.cs ↑K)) (simpleRoot j)) j ≤ 0 :=
        hnp j
      rw [hfix_j] at h0
      simp [simpleRoot] at h0
      linarith
    exact (inv_mul_eq_one.mp hprod_ne).symm
  have hwL_Qd : wL ∈ Qdelta Q δ :=
    hlongest_Qdelta L' hL'd hls_L'.1 (fun i hi => ⟨(hos_L'.1 i hi).1, hos_L'.2.1 i hi⟩)
  have hwM_Qd : wM ∈ Qdelta Q δ :=
    hlongest_Qdelta Mset hMset_δ hls_M.1 (fun i hi => ⟨(hos_M.1 i hi).1, hos_M.2.1 i hi⟩)
  let parM : Finset Q.G := Finset.univ.filter (fun g : Q.G => g ∈ parabolic Q.cs ↑Mset)
  have hparM_ne : parM.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Subgroup.one_mem _⟩⟩
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
    Finset.exists_min_image parM (fun u => Q.cs.length (y * u)) hparM_ne
  have hu_min_par : u_min ∈ parabolic Q.cs ↑Mset := (Finset.mem_filter.mp hu_min_mem).2
  let ymin := y * u_min
  let v := u_min⁻¹
  have hv_par : v ∈ parabolic Q.cs ↑Mset := Subgroup.inv_mem _ hu_min_par
  have hy_eq : y = ymin * v := by simp [ymin, v, mul_assoc]
  have hymin_min : ∀ m ∈ Mset, Q.cs.length ymin < Q.cs.length (ymin * Q.cs.simple m) := by
    intro m hmM
    rcases Q.cs.length_mul_simple ymin m with hlt | hgt
    · omega
    · exfalso
      have hm_mem : u_min * Q.cs.simple m ∈ parM := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subgroup.mul_mem _ hu_min_par (F16.Glue.simple_mem_parabolic Q.cs hmM)⟩
      have hle := hu_min_le (u_min * Q.cs.simple m) hm_mem
      rw [← mul_assoc] at hle
      change Q.cs.length ymin ≤ Q.cs.length (ymin * Q.cs.simple m) at hle
      omega
  have hymin_lt : Q.cs.length ymin < Q.cs.length y := by
    have hs_M : s ∈ Mset := Finset.mem_union_right _ (Finset.mem_insert_self s _)
    have hs_mem : Q.cs.simple s ∈ parM := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      F16.Glue.simple_mem_parabolic Q.cs hs_M⟩
    have hle := hu_min_le (Q.cs.simple s) hs_mem
    exact lt_of_le_of_lt hle hs_desc
  have hywL_np : ∀ k ∈ Mset, F9.IsNonpos (grp Q (y * wL) (simpleRoot k)) := by
    intro k hkM
    rcases (F9.Glue.root_nonneg_or_nonpos Q.cs _ ⟨y * wL, k, rfl⟩).1 with hywL_nn | hywL_np
    · exfalso
      change F9.IsNonneg (grp Q (y * wL) (simpleRoot k)) at hywL_nn
      by_cases hkL' : k ∈ L'
      · rw [grp_mul, grp_longest_parabolic_simpleRoot Q hkL', map_neg] at hywL_nn
        obtain ⟨j, _, hj_eq⟩ := hmap (F16.opp Q.cs ↑L' k) (hos_L'.1 k hkL').1
        rw [hj_eq] at hywL_nn
        have h0 := hywL_nn j
        simp [simpleRoot] at h0
        linarith
      · have hkO : k = s ∨ k = δ s := by
          rcases Finset.mem_union.mp hkM with h | h
          · exact absurd h hkL'
          · simpa using h
        have hyk_desc : Q.cs.length (y * Q.cs.simple k) < Q.cs.length y := by
          rcases hkO with rfl | rfl
          · exact hs_desc
          · have h1 : diagAut Q δ hcol.1 (y * Q.cs.simple s) = y * Q.cs.simple (δ s) := by
              rw [map_mul, (mem_Qdelta_iff_diagAut Q δ hcol.1 y).mp hyQd, diagAut_simple]
            have h2 := length_diagAut Q δ hcol.1 hinv (y * Q.cs.simple s)
            rw [h1] at h2
            rw [h2]
            exact hs_desc
        have hyk_np : F9.IsNonpos (grp Q y (simpleRoot k)) :=
          F9.Glue.nonpos_of_length_gt Q.cs y k hyk_desc
        have hdiff_sup : ∀ m, m ∉ (L' : Set Q.B) →
            (grp Q wL (simpleRoot k) - simpleRoot k) m = 0 := by
          intro m hm
          rw [Finsupp.sub_apply, grp_mem_parabolic_diff_support Q hls_L'.1 (simpleRoot k) m hm, sub_self]
        let γ := grp Q wL (simpleRoot k) - simpleRoot k
        have hγ_eq : γ = ∑ l ∈ L', γ l • simpleRoot l := by
          ext m
          rw [sum_simpleRoot_apply]
          split_ifs with hm
          · rfl
          · exact hdiff_sup m hm
        have hyγ_off : ∀ m, m ∉ L → (grp Q y γ) m = 0 := by
          intro m hm
          rw [hγ_eq, map_sum, finsupp_sum_apply]
          apply Finset.sum_eq_zero
          intro l hl
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          obtain ⟨j, hjL, hj_eq⟩ := hmap l hl
          have hjm : j ≠ m := fun h => hm (h ▸ hjL)
          rw [hj_eq, simpleRoot, Finsupp.single_apply, ite_eq_right hjm, mul_zero]
        have hex_m0 : ∃ m₀ ∉ L, (grp Q y (simpleRoot k)) m₀ ≠ 0 := by
          by_contra hnot
          push Not at hnot
          let r := grp Q y (simpleRoot k)
          have hr_eq : r = ∑ j ∈ L, r j • simpleRoot j := by
            ext m
            rw [sum_simpleRoot_apply]
            split_ifs with hm
            · rfl
            · exact hnot m hm
          have hr_inv := congrArg (grp Q y⁻¹) hr_eq
          simp only [map_sum, map_smul] at hr_inv
          have hr_k : simpleRoot k = ∑ j ∈ L, r j • grp Q y⁻¹ (simpleRoot j) := by
            have hr_y : grp Q y⁻¹ r = simpleRoot k := by
              simp only [r, ← grp_mul, inv_mul_cancel]; simp [grp]
            exact hr_y.symm.trans hr_inv
          have hk_val := congrArg (fun f : Q.B →₀ ℝ => f k) hr_k
          rw [finsupp_sum_apply, simpleRoot, Finsupp.single_apply, ite_eq_left rfl] at hk_val
          have hsum_eq : ∑ j ∈ L, (r j • grp Q y⁻¹ (simpleRoot j)) k =
              ∑ j ∈ L, r j * (grp Q y⁻¹ (simpleRoot j)) k :=
            Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul]
          rw [hsum_eq] at hk_val
          have hsum0 : ∑ j ∈ L, r j * (grp Q y⁻¹ (simpleRoot j)) k = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            obtain ⟨i, hiL', hi_eq⟩ := hmap' j hj
            have hik : i ≠ k := fun h => hkL' (h ▸ hiL')
            rw [hi_eq, simpleRoot, Finsupp.single_apply, ite_eq_right hik, mul_zero]
          linarith
        obtain ⟨m₀, hm₀L, hm₀_ne⟩ := hex_m0
        have hm₀_lt : (grp Q y (simpleRoot k)) m₀ < 0 := lt_of_le_of_ne (hyk_np m₀) hm₀_ne
        have hywL_eq : grp Q (y * wL) (simpleRoot k) = grp Q y (simpleRoot k) + grp Q y γ := by
          rw [grp_mul, ← map_add, show simpleRoot k + γ = grp Q wL (simpleRoot k) by simp [γ]]
        have hbad := hywL_nn m₀
        rw [hywL_eq, Finsupp.add_apply, hyγ_off m₀ hm₀L, add_zero] at hbad
        linarith
    · exact hywL_np
  have hwL_parM : wL ∈ parabolic Q.cs ↑Mset :=
    Subgroup.closure_mono (Set.image_mono hL'_sub_M) hls_L'.1
  have hvwL_parM : v * wL ∈ parabolic Q.cs ↑Mset := Subgroup.mul_mem _ hv_par hwL_parM
  have hvwL_desc : ∀ k ∈ Mset, Q.cs.length ((v * wL) * Q.cs.simple k) < Q.cs.length (v * wL) := by
    intro k hkM
    have hdesc_ywL : Q.cs.length ((y * wL) * Q.cs.simple k) < Q.cs.length (y * wL) :=
      length_lt_of_nonpos (hywL_np k hkM)
    rw [show y * wL = ymin * (v * wL) by rw [hy_eq, mul_assoc],
      show ymin * (v * wL) * Q.cs.simple k = ymin * ((v * wL) * Q.cs.simple k) by rw [mul_assoc],
      length_mul_eq_add_of_min Q (Subgroup.mul_mem _ hvwL_parM (F16.Glue.simple_mem_parabolic Q.cs hkM)) hymin_min,
      length_mul_eq_add_of_min Q hvwL_parM hymin_min] at hdesc_ywL
    omega
  have hvwL_eq : v * wL = wM := eq_longest_of_all_descents Q hvwL_parM hvwL_desc
  let y₁ := y * wL * wM
  have hy₁_eq : y₁ = ymin := by
    calc y₁ = y * wL * wM := rfl
      _ = (ymin * v) * wL * wM := by rw [hy_eq]
      _ = ymin * (v * wL) * wM := by simp [mul_assoc]
      _ = ymin * wM * wM := by rw [hvwL_eq]
      _ = ymin := by simp [mul_assoc, hwM_sq]
  have hy₁_Qd : y₁ ∈ Qdelta Q δ :=
    (Qdelta Q δ).mul_mem ((Qdelta Q δ).mul_mem hyQd hwL_Qd) hwM_Qd
  let L₁ : Finset Q.B := L'.image (F16.opp Q.cs ↑Mset)
  have hL₁_d : ∀ i, i ∈ L₁ ↔ δ i ∈ L₁ := by
    have hδ2 : ∀ a, δ (δ a) = a := fun a => congrArg (fun p : Equiv.Perm Q.B => p a) hinv
    intro i
    simp only [L₁, Finset.mem_image]
    constructor
    · rintro ⟨a, haL', rfl⟩
      have haM : a ∈ Mset := hL'_sub_M haL'
      exact ⟨δ a, (hL'd a).mp haL', opp_comm_delta Q δ hcol.1 hinv hMset_δ haM⟩
    · rintro ⟨a, haL', ha_eq⟩
      have haM : a ∈ Mset := hL'_sub_M haL'
      have hcomm : F16.opp Q.cs ↑Mset (δ a) = δ (F16.opp Q.cs ↑Mset a) :=
        opp_comm_delta Q δ hcol.1 hinv hMset_δ haM
      refine ⟨δ a, (hL'd a).mp haL', ?_⟩
      rw [hcomm, ha_eq, hδ2 i]
  have hmap₁ : ∀ j ∈ L₁, ∃ l ∈ L, grp Q y₁ (simpleRoot j) = simpleRoot l := by
    intro j hj
    obtain ⟨a, haL', rfl⟩ := Finset.mem_image.mp hj
    have haM : a ∈ Mset := hL'_sub_M haL'
    have h1 : grp Q y₁ (simpleRoot (F16.opp Q.cs ↑Mset a)) =
        grp Q y (simpleRoot (F16.opp Q.cs ↑L' a)) := by
      simp only [y₁, mul_assoc, grp_mul]
      rw [grp_longest_parabolic_simpleRoot Q (hos_M.1 a haM).1, hos_M.2.1 a haM,
        map_neg, grp_longest_parabolic_simpleRoot Q haL', neg_neg]
    obtain ⟨l, hlL, hl_eq⟩ := hmap (F16.opp Q.cs ↑L' a) (hos_L'.1 a haL').1
    exact ⟨l, hlL, h1.trans hl_eq⟩
  have hmap₁' : ∀ l ∈ L, ∃ j ∈ L₁, grp Q y₁⁻¹ (simpleRoot l) = simpleRoot j := by
    intro l hlL
    obtain ⟨a, haL', ha_eq⟩ := hmap' l hlL
    have ha'L' : F16.opp Q.cs ↑L' a ∈ L' := (hos_L'.1 a haL').1
    have ha'M : F16.opp Q.cs ↑L' a ∈ Mset := hL'_sub_M ha'L'
    have hwL_inv : wL⁻¹ = wL := (eq_inv_of_mul_eq_one_left hwL_sq).symm
    have hwM_inv : wM⁻¹ = wM := (eq_inv_of_mul_eq_one_left hwM_sq).symm
    refine ⟨F16.opp Q.cs ↑Mset (F16.opp Q.cs ↑L' a), Finset.mem_image_of_mem _ ha'L', ?_⟩
    have hy₁_inv : y₁⁻¹ = wM * wL * y⁻¹ := by
      simp only [y₁, mul_inv_rev, hwL_inv, hwM_inv, mul_assoc]
    rw [hy₁_inv, grp_mul, grp_mul, ha_eq, grp_longest_parabolic_simpleRoot Q haL',
      map_neg, grp_longest_parabolic_simpleRoot Q ha'M, neg_neg]
  refine ⟨y₁, L₁, ⟨hy₁_Qd, hL₁_d, hmap₁', hmap₁⟩, hy₁_eq ▸ hymin_lt, fun i hiM => ?_⟩
  have hw_parM : wL * wM ∈ parabolic Q.cs ↑Mset := Subgroup.mul_mem _ hwL_parM hls_M.1
  have hfix_i : grp Q (wL * wM) (omega Q i) = omega Q i :=
    grp_mem_parabolic_omega Q hw_parM hiM
  rw [show y₁ = y * (wL * wM) by simp [y₁, mul_assoc], grp_mul, hfix_i]

open Classical in
lemma lowerVanishing_of_NF_fixTrivNeg (Q : CoxFactor) (F : F16.Refl) (u : Q.G)
    (δ : Equiv.Perm Q.B) (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (hNF : IsNF Q L u δ) (hfix : FixTriv Q u δ (-1)) :
    LowerVanishing (piece Q (some F) u δ) := by
  have : Fintype Q.G := Fintype.ofFinite Q.G
  have hLd : ∀ i, i ∈ L ↔ δ i ∈ L := hNF.1
  by_cases hJ_ne : (Jfix Q F δ \ L).Nonempty
  · let allY : Finset Q.G := Finset.univ.filter (fun y : Q.G => ∃ L', IsStdRep Q δ L y L')
    let Facets : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
      allY.image (fun y => sheetFace Q F y (Iset Q F δ L y))
    have h1_std : IsStdRep Q δ L 1 L :=
      ⟨(Qdelta Q δ).one_mem, hLd, fun i hi => ⟨i, hi, by simp [grp]⟩,
        fun j hj => ⟨j, hj, by simp [grp]⟩⟩
    have hFacets_ne : Facets.Nonempty := by
      refine ⟨sheetFace Q F 1 (Iset Q F δ L 1), Finset.mem_image.mpr ⟨1, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ 1, L, h1_std⟩
    let d1 : ℕ := (Jfix Q F δ \ L).card
    have hd1_pos : 0 < d1 := Finset.card_pos.mpr hJ_ne
    have hcard_F : ∀ F0 ∈ Facets, F0.card = d1 := by
      intro F0 hF0
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF0
      obtain ⟨L', hstd⟩ := (Finset.mem_filter.mp hy).2
      rw [card_sheetFace, card_Iset_of_IsStdRep Q F δ hcol hinv L u hNF hfix L' y hstd]
    have hpiece_eq : piece Q (some F) u δ = Facets.biUnion Finset.powerset := by
      ext σ
      rw [mem_piece_iff_exists_Qdelta Q F u δ L hcol hinv hNF hfix, Finset.mem_biUnion]
      constructor
      · rintro ⟨x, hxQd, S, hSI, rfl⟩
        obtain ⟨y, L', hstd, hy_agree⟩ := extend_to_stdRep Q F δ hcol hinv L hLd x hxQd
        have hSy_sub : sheetFace Q F x S ⊆ sheetFace Q F y (Iset Q F δ L y) := by
          intro A hA
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hA
          have hiI : i ∈ Iset Q F δ L x := hSI hiS
          have hi_orth : ∀ k ∈ L, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k)
              (grp Q y (omega Q i)) = 0 := by
            intro k hkL
            rw [hy_agree i hiI]
            exact (Finset.mem_filter.mp hiI).2 k hkL
          have hiIy : i ∈ Iset Q F δ L y :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiI).1, hi_orth⟩
          have hA_eq : atomOfVtx Q F x i = atomOfVtx Q F y i := by
            unfold atomOfVtx vtx
            rw [hy_agree i hiI]
          rw [hA_eq]
          exact Finset.mem_image_of_mem _ hiIy
        refine ⟨sheetFace Q F y (Iset Q F δ L y), ?_, Finset.mem_powerset.mpr hSy_sub⟩
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, L', hstd⟩, rfl⟩
      · rintro ⟨F0, hF0, hσF0⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF0
        obtain ⟨L', hstd⟩ := (Finset.mem_filter.mp hy).2
        have hsub : σ ⊆ sheetFace Q F y (Iset Q F δ L y) := Finset.mem_powerset.mp hσF0
        let S : Finset Q.B := (Iset Q F δ L y).filter (fun i => atomOfVtx Q F y i ∈ σ)
        refine ⟨y, hstd.1, S, Finset.filter_subset _ _, ?_⟩
        ext A
        simp only [sheetFace, Finset.mem_image, S, Finset.mem_filter]
        constructor
        · intro hA
          obtain ⟨i, hiI, hi_eq⟩ := Finset.mem_image.mp (hsub hA)
          exact ⟨i, ⟨hiI, hi_eq ▸ hA⟩, hi_eq⟩
        · rintro ⟨i, ⟨_, hiσ⟩, rfl⟩
          exact hiσ
    let minLen : Finset (AtomOf (CPFVtx Q.B)) → ℕ := fun F0 =>
      if hF0 : F0 ∈ Facets then
        ((Finset.univ.filter (fun y : Q.G =>
          (∃ L', IsStdRep Q δ L y L') ∧ sheetFace Q F y (Iset Q F δ L y) = F0)).image
            Q.cs.length).min' (by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF0
          exact ⟨Q.cs.length y, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2, rfl⟩)⟩)
      else 0
    have hminLen_spec : ∀ F0 ∈ Facets, ∃ y L',
        IsStdRep Q δ L y L' ∧ sheetFace Q F y (Iset Q F δ L y) = F0 ∧ Q.cs.length y = minLen F0 := by
      intro F0 hF0
      let S_y := Finset.univ.filter (fun y : Q.G =>
        (∃ L', IsStdRep Q δ L y L') ∧ sheetFace Q F y (Iset Q F δ L y) = F0)
      have hne : (S_y.image Q.cs.length).Nonempty := by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF0
        exact ⟨Q.cs.length y, Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2, rfl⟩)⟩
      have hmin_mem : (S_y.image Q.cs.length).min' hne ∈ S_y.image Q.cs.length := Finset.min'_mem _ _
      obtain ⟨y, hyS, hy_len⟩ := Finset.mem_image.mp hmin_mem
      obtain ⟨⟨L', hstd⟩, hy_face⟩ := (Finset.mem_filter.mp hyS).2
      refine ⟨y, L', hstd, hy_face, ?_⟩
      simp only [minLen, dite_eq_left hF0]
      exact hy_len
    have hminLen_le : ∀ F0 ∈ Facets, ∀ z L1,
        IsStdRep Q δ L z L1 → sheetFace Q F z (Iset Q F δ L z) = F0 → minLen F0 ≤ Q.cs.length z := by
      intro F0 hF0 z L1 hstd hz_face
      simp only [minLen, dite_eq_left hF0]
      apply Finset.min'_le
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨L1, hstd⟩, hz_face⟩)
    have h_isComplex : ∀ T : Finset (Finset (AtomOf (CPFVtx Q.B))),
        T.Nonempty → IsComplex (T.biUnion Finset.powerset) := by
      intro T hTne
      refine ⟨?_, ?_⟩
      · obtain ⟨F0, hF0⟩ := hTne
        exact Finset.mem_biUnion.mpr ⟨F0, hF0, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
      · intro s hs t hts
        obtain ⟨F0, hF0, hsF0⟩ := Finset.mem_biUnion.mp hs
        exact Finset.mem_biUnion.mpr ⟨F0, hF0, Finset.mem_powerset.mpr
          (hts.trans (Finset.mem_powerset.mp hsF0))⟩
    have h_dim : ∀ T : Finset (Finset (AtomOf (CPFVtx Q.B))),
        T ⊆ Facets → T.Nonempty → dim (T.biUnion Finset.powerset) = (d1 : ℤ) - 1 := by
      intro T hTF hTne
      unfold dim
      have hsup : (T.biUnion Finset.powerset).sup Finset.card = d1 := by
        apply le_antisymm
        · apply Finset.sup_le
          intro s hs
          obtain ⟨F0, hF0, hsF0⟩ := Finset.mem_biUnion.mp hs
          exact (Finset.card_le_card (Finset.mem_powerset.mp hsF0)).trans (hcard_F F0 (hTF hF0)).le
        · obtain ⟨F0, hF0⟩ := hTne
          have hmem : F0 ∈ T.biUnion Finset.powerset :=
            Finset.mem_biUnion.mpr ⟨F0, hF0, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
          exact (hcard_F F0 (hTF hF0)).symm.le.trans (Finset.le_sup hmem)
      rw [hsup]
    have hshell : ∀ (n : ℕ) (S : Finset (Finset (AtomOf (CPFVtx Q.B)))),
        S.card = n → S.Nonempty → S ⊆ Facets →
        (∀ F1 ∈ Facets, ∀ F2 ∈ S, minLen F1 < minLen F2 → F1 ∈ S) →
        LowerVanishing (S.biUnion Finset.powerset) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro S hn hSne hSF hdown
      by_cases hn1 : S.card ≤ 1
      · have hcard1 : S.card = 1 := le_antisymm hn1 (Finset.card_pos.mpr hSne)
        obtain ⟨F0, hS_eq⟩ := Finset.card_eq_one.mp hcard1
        rw [hS_eq, Finset.singleton_biUnion]
        exact lowerVanishing_powerset F0 (by
          rw [← Finset.card_pos, hcard_F F0 (hSF (hS_eq ▸ Finset.mem_singleton_self F0))]
          exact hd1_pos)
      · obtain ⟨F0, hF0S, hF0max⟩ := Finset.exists_max_image S minLen hSne
        have hF0_Fac : F0 ∈ Facets := hSF hF0S
        let S' := S.erase F0
        have hS'ne : S'.Nonempty := by
          have : 2 ≤ S.card := by omega
          have : 1 ≤ S'.card := by
            rw [Finset.card_erase_of_mem hF0S]
            omega
          exact Finset.card_pos.mp (by omega)
        have hS'F : S' ⊆ Facets := (Finset.erase_subset F0 S).trans hSF
        have hS'down : ∀ F1 ∈ Facets, ∀ F2 ∈ S', minLen F1 < minLen F2 → F1 ∈ S' := by
          intro F1 hF1 F2 hF2 hlt
          have hF2S : F2 ∈ S := Finset.erase_subset F0 S hF2
          have hle : minLen F2 ≤ minLen F0 := hF0max F2 hF2S
          have hlt0 : minLen F1 < minLen F0 := lt_of_lt_of_le hlt hle
          have hne0 : F1 ≠ F0 := fun h => by rw [h] at hlt0; exact lt_irrefl _ hlt0
          exact Finset.mem_erase.mpr ⟨hne0, hdown F1 hF1 F2 hF2S hlt⟩
        let A := S'.biUnion Finset.powerset
        let B := S.biUnion Finset.powerset
        have hAv : LowerVanishing A :=
          ih S'.card (lt_of_lt_of_eq (Finset.card_erase_lt_of_mem hF0S) hn) S' rfl hS'ne hS'F hS'down
        have hAcpx : IsComplex A := h_isComplex S' hS'ne
        have hBcpx : IsComplex B := h_isComplex S hSne
        have hAB : A ⊆ B := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset F0 S)
        have hdAB : dim A = dim B := by
          rw [h_dim S' hS'F hS'ne, h_dim S hSF hSne]
        obtain ⟨y, L', hy_std, hy_face, hy_len⟩ := hminLen_spec F0 hF0_Fac
        have hy_Iset : Iset Q F δ L y = Jfix Q F δ \ L' :=
          Iset_eq_sdiff_of_IsStdRep Q F δ L L' y hy_std
        have hy_desc_mem : ∀ k : Q.B, Q.cs.length (y * Q.cs.simple k) < Q.cs.length y →
            k ∈ Jfix Q F δ \ L' := by
          intro k hk_desc
          have hkL' : k ∉ L' := by
            intro hkL'
            obtain ⟨l, _, hl_eq⟩ := hy_std.2.2.2 k hkL'
            have hnn : F9.IsNonneg (grp Q y (simpleRoot k)) := by
              rw [hl_eq]
              intro m
              simp [simpleRoot, Finsupp.single_apply]
              split_ifs <;> norm_num
            have hgt := length_gt_of_nonneg hnn
            omega
          refine Finset.mem_sdiff.mpr ⟨?_, hkL'⟩
          by_contra hkJ
          have hδkJ : δ k ∉ Jfix Q F δ := by
            intro hmem
            have hfix_dk : δ (δ k) = δ k := (Finset.mem_filter.mp hmem).2.2
            have hδ2 : δ (δ k) = k := congrArg (fun p : Equiv.Perm Q.B => p k) hinv
            rw [hδ2] at hfix_dk
            rw [hfix_dk] at hkJ
            exact hkJ hmem
          obtain ⟨y₁, L₁, hy₁_std, hy₁_lt, hy₁_agree⟩ :=
            deodhar_step_Qdelta Q δ hcol hinv L L' y hy_std hkL' hk_desc
          have hsub : Jfix Q F δ \ L' ⊆ Jfix Q F δ \ L₁ := by
            intro i hi
            rw [← hy_Iset] at hi
            have hi_notM : i ∉ L' ∪ {k, δ k} := by
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
              have hi_J := (Finset.mem_filter.mp hi).1
              have hi_L' : i ∉ L' := by
                have := hy_Iset ▸ hi
                exact (Finset.mem_sdiff.mp this).2
              exact ⟨hi_L', fun h => hkJ (h ▸ hi_J), fun h => hδkJ (h ▸ hi_J)⟩
            have hi_I1 : i ∈ Iset Q F δ L y₁ := by
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, fun l hlL => ?_⟩
              rw [hy₁_agree i hi_notM]
              exact (Finset.mem_filter.mp hi).2 l hlL
            rwa [Iset_eq_sdiff_of_IsStdRep Q F δ L L₁ y₁ hy₁_std] at hi_I1
          have hcard_eq1 : (Jfix Q F δ \ L₁).card = (Jfix Q F δ \ L').card := by
            rw [← Iset_eq_sdiff_of_IsStdRep Q F δ L L₁ y₁ hy₁_std, ← hy_Iset,
              card_Iset_of_IsStdRep Q F δ hcol hinv L u hNF hfix L₁ y₁ hy₁_std,
              card_Iset_of_IsStdRep Q F δ hcol hinv L u hNF hfix L' y hy_std]
          have hJL_eq : Jfix Q F δ \ L' = Jfix Q F δ \ L₁ :=
            Finset.eq_of_subset_of_card_le hsub hcard_eq1.le
          have hy₁_face : sheetFace Q F y₁ (Iset Q F δ L y₁) = F0 := by
            rw [Iset_eq_sdiff_of_IsStdRep Q F δ L L₁ y₁ hy₁_std, ← hJL_eq, ← hy_face, hy_Iset]
            refine Finset.image_congr fun i hi => ?_
            have hi_notM : i ∉ L' ∪ {k, δ k} := by
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
              have hi_J := (Finset.mem_sdiff.mp hi).1
              exact ⟨(Finset.mem_sdiff.mp hi).2, fun h => hkJ (h ▸ hi_J), fun h => hδkJ (h ▸ hi_J)⟩
            unfold atomOfVtx vtx
            rw [hy₁_agree i hi_notM]
          have hle := hminLen_le F0 hF0_Fac y₁ L₁ hy₁_std hy₁_face
          omega
        have hy_ne1 : y ≠ 1 := by
          intro hy1
          have hml0 : minLen F0 = 0 := by rw [← hy_len, hy1]; simp
          obtain ⟨F1, hF1S'⟩ := hS'ne
          have hF1S : F1 ∈ S := Finset.erase_subset F0 S hF1S'
          have hF1_ml0 : minLen F1 = 0 := Nat.eq_zero_of_le_zero (hml0 ▸ hF0max F1 hF1S)
          obtain ⟨z, _, _, hz_face, hz_len⟩ := hminLen_spec F1 (hSF hF1S)
          have hz0 : Q.cs.length z = 0 := hz_len.trans hF1_ml0
          have hz1 : z = 1 := by
            by_contra hz_ne1
            obtain ⟨k, hk⟩ := Q.cs.exists_rightDescent_of_ne_one hz_ne1
            change Q.cs.length (z * Q.cs.simple k) < Q.cs.length z at hk
            omega
          have hF1_eq : F1 = F0 := by
            rw [← hz_face, ← hy_face, hz1, hy1]
          exact (Finset.mem_erase.mp hF1S').1 hF1_eq
        let Ry : Finset Q.B := (Jfix Q F δ \ L').filter (fun j => Q.cs.length (y * Q.cs.simple j) < Q.cs.length y)
        have hRy_ne : Ry.Nonempty := by
          obtain ⟨k, hk⟩ := Q.cs.exists_rightDescent_of_ne_one hy_ne1
          exact ⟨k, Finset.mem_filter.mpr ⟨hy_desc_mem k hk, hk⟩⟩
        let R_atoms : Finset (AtomOf (CPFVtx Q.B)) := sheetFace Q F y Ry
        have hB_diff_A : ∀ τ ∈ F0.powerset, τ ∈ A ↔ ¬ (R_atoms ⊆ τ) := by
          intro τ hτF0
          have hτ_sub : τ ⊆ F0 := Finset.mem_powerset.mp hτF0
          constructor
          · intro hτA hRτ
            obtain ⟨F1, hF1S', hτF1⟩ := Finset.mem_biUnion.mp hτA
            have hRF1 : R_atoms ⊆ F1 := hRτ.trans (Finset.mem_powerset.mp hτF1)
            have hF1S : F1 ∈ S := Finset.erase_subset F0 S hF1S'
            have hF1_Fac : F1 ∈ Facets := hSF hF1S
            obtain ⟨z, L1, hz_std, hz_face, hz_len⟩ := hminLen_spec F1 hF1_Fac
            have hz_agree : ∀ j ∈ Ry, grp Q z (omega Q j) = grp Q y (omega Q j) := by
              intro j hjRy
              have hj_atom : atomOfVtx Q F y j ∈ F1 := hRF1 (Finset.mem_image_of_mem _ hjRy)
              rw [← hz_face] at hj_atom
              obtain ⟨j', _, hj'_eq⟩ := Finset.mem_image.mp hj_atom
              have h1 := congrArg AtomOf.val hj'_eq
              have h2 : vtx Q F z j' = vtx Q F y j := Finset.singleton_injective h1
              have hjj' : j' = j := simpleRoot_inj Q (neg_inj.mp (congrArg CPFVtx.root h2))
              have hpt : (vtx Q F z j').pt = (vtx Q F y j).pt := congrArg CPFVtx.pt h2
              dsimp only [vtx] at hpt
              rw [hjj'] at hpt
              exact smul_right_injective (Q.B →₀ ℝ) (signF_ne_zero F) hpt
            let eR : Q.B →₀ ℝ := ∑ j ∈ Ry, omega Q j
            have heR_ch : eR ∈ F9.closedChamber Q.M := by
              intro m
              change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot m) (∑ j ∈ Ry, omega Q j)
              rw [map_sum]
              refine Finset.sum_nonneg fun j _ => ?_
              rw [form_omega]; split_ifs <;> norm_num
            have heR_form : ∀ m : Q.B,
                F16.CoxeterMatrix.geometricForm Q.M (simpleRoot m) eR = if m ∈ Ry then 1 else 0 := by
              intro m
              change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot m) (∑ j ∈ Ry, omega Q j) = _
              rw [map_sum]
              by_cases hm : m ∈ Ry
              · rw [ite_eq_left hm, Finset.sum_eq_single m]
                · simp [form_omega]
                · intro j _ hjm; rw [form_omega, ite_eq_right hjm.symm]
                · intro hnm; exact absurd hm hnm
              · rw [ite_eq_right hm]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hmj : m ≠ j := fun h => hm (h ▸ hj)
                rw [form_omega, ite_eq_right hmj]
            have hw_fix : grp Q (y⁻¹ * z) eR = eR := by
              simp only [eR, map_sum, grp_mul]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hz_agree j hj, ← grp_mul, inv_mul_cancel]
              simp [grp]
            have hw_par : y⁻¹ * z ∈ parabolic Q.cs (↑Ry)ᶜ := by
              have hpar := parabolic_fix_eq_of_chamber Q Set.univ eR (fun m _ => heR_ch m)
                (g := y⁻¹ * z)
                (by rw [F16.Glue.parabolic_eq_F9, F9.Glue.parabolic_univ]; exact Subgroup.mem_top _)
              have hset : {i ∈ (Set.univ : Set Q.B) |
                  F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) eR = 0} = (↑Ry)ᶜ := by
                ext m
                simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_compl_iff,
                  Finset.mem_coe, heR_form m]
                split_ifs with hm <;> simp [hm]
              rw [hset] at hpar
              exact hpar.mp hw_fix
            have hy_min_compl : ∀ k ∈ (↑Ry : Set Q.B)ᶜ,
                Q.cs.length y < Q.cs.length (y * Q.cs.simple k) := by
              intro k hk
              rcases Q.cs.length_mul_simple y k with hgt | hlt
              · omega
              · exfalso
                apply hk
                have hlt' : Q.cs.length (y * Q.cs.simple k) < Q.cs.length y := by omega
                exact Finset.mem_filter.mpr ⟨hy_desc_mem k hlt', hlt'⟩
            have hlen_z : Q.cs.length z = Q.cs.length y + Q.cs.length (y⁻¹ * z) := by
              have hlw := length_mul_eq_add_of_min Q hw_par hy_min_compl
              rwa [show y * (y⁻¹ * z) = z by group] at hlw
            have hle_ml : Q.cs.length z ≤ Q.cs.length y := by
              have hle_m : minLen F1 ≤ minLen F0 := hF0max F1 hF1S
              omega
            have hlen_w0 : Q.cs.length (y⁻¹ * z) = 0 := by omega
            have hw1 : y⁻¹ * z = 1 := by
              by_contra hw_ne
              obtain ⟨k, hk⟩ := Q.cs.exists_rightDescent_of_ne_one hw_ne
              change Q.cs.length ((y⁻¹ * z) * Q.cs.simple k) < Q.cs.length (y⁻¹ * z) at hk
              omega
            have hzy : z = y := by
              have := congrArg (y * ·) hw1
              simpa [mul_assoc] using this
            have hF1_eq : F1 = F0 := by rw [← hz_face, ← hy_face, hzy]
            exact (Finset.mem_erase.mp hF1S').1 hF1_eq
          · intro hnRτ
            have hex : ∃ a ∈ R_atoms, a ∉ τ := by
              by_contra hnot
              push Not at hnot
              exact hnRτ hnot
            obtain ⟨a, haR, haτ⟩ := hex
            obtain ⟨j, hjRy, rfl⟩ := Finset.mem_image.mp haR
            have hj_sdiff : j ∈ Jfix Q F δ \ L' := (Finset.mem_filter.mp hjRy).1
            have hjL' : j ∉ L' := (Finset.mem_sdiff.mp hj_sdiff).2
            have hj_desc : Q.cs.length (y * Q.cs.simple j) < Q.cs.length y :=
              (Finset.mem_filter.mp hjRy).2
            have hδj : δ j = j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj_sdiff).1).2.2
            obtain ⟨y₁, L₁, hy₁_std, hy₁_lt, hy₁_agree⟩ :=
              deodhar_step_Qdelta Q δ hcol hinv L L' y hy_std hjL' hj_desc
            have hτ_sub_erase : τ ⊆ sheetFace Q F y ((Jfix Q F δ \ L').erase j) := by
              intro b hb
              have hbF0 : b ∈ F0 := hτ_sub hb
              rw [← hy_face, hy_Iset] at hbF0
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hbF0
              refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨?_, hi⟩)
              intro hij
              rw [hij] at hb
              exact haτ hb
            have herase_sub_y₁ : sheetFace Q F y ((Jfix Q F δ \ L').erase j) ⊆
                sheetFace Q F y₁ (Iset Q F δ L y₁) := by
              intro b hb
              obtain ⟨i, hi_er, rfl⟩ := Finset.mem_image.mp hb
              obtain ⟨hij, hi_sd⟩ := Finset.mem_erase.mp hi_er
              have hi_notM : i ∉ L' ∪ {j, δ j} := by
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hδj, not_or]
                exact ⟨(Finset.mem_sdiff.mp hi_sd).2, hij, hij⟩
              have hi_I1 : i ∈ Iset Q F δ L y₁ := by
                refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi_sd).1, fun l hlL => ?_⟩
                rw [hy₁_agree i hi_notM]
                have hi_Iy : i ∈ Iset Q F δ L y := by rw [hy_Iset]; exact hi_sd
                exact (Finset.mem_filter.mp hi_Iy).2 l hlL
              have heq : atomOfVtx Q F y i = atomOfVtx Q F y₁ i := by
                unfold atomOfVtx vtx
                rw [hy₁_agree i hi_notM]
              rw [heq]
              exact Finset.mem_image_of_mem _ hi_I1
            let F1 := sheetFace Q F y₁ (Iset Q F δ L y₁)
            have hF1_Fac : F1 ∈ Facets :=
              Finset.mem_image.mpr ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, L₁, hy₁_std⟩, rfl⟩
            have hF1_lt : minLen F1 < minLen F0 := by
              have hle := hminLen_le F1 hF1_Fac y₁ L₁ hy₁_std rfl
              omega
            have hF1S : F1 ∈ S := hdown F1 hF1_Fac F0 hF0S hF1_lt
            have hF1S' : F1 ∈ S' := Finset.mem_erase.mpr
              ⟨fun h => by rw [h] at hF1_lt; exact lt_irrefl _ hF1_lt, hF1S⟩
            exact Finset.mem_biUnion.mpr ⟨F1, hF1S',
              Finset.mem_powerset.mpr (hτ_sub_erase.trans herase_sub_y₁)⟩
        have hBdiff_eq : B \ A = F0.powerset.filter (fun τ => R_atoms ⊆ τ) := by
          ext τ
          simp only [Finset.mem_sdiff, B, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨⟨F1, hF1S, hτF1⟩, hτA⟩
            by_cases hF10 : F1 = F0
            · subst hF10
              refine ⟨hτF1, ?_⟩
              by_contra hnot
              exact hτA ((hB_diff_A τ hτF1).mpr hnot)
            · exfalso; apply hτA
              exact Finset.mem_biUnion.mpr ⟨F1, Finset.mem_erase.mpr ⟨hF10, hF1S⟩, hτF1⟩
          · rintro ⟨hτF0, hRτ⟩
            refine ⟨⟨F0, hF0S, hτF0⟩, ?_⟩
            intro hτA
            exact (hB_diff_A τ hτF0).mp hτA hRτ
        apply (F40.pair_lemma_top A B hAcpx hBcpx hAB hAv hdAB).mpr
        intro i hi
        have hi_lt : i < (d1 : ℤ) - 1 := by rw [← h_dim S hSF hSne]; exact hi
        by_cases hRF0 : R_atoms = F0
        · have hBdiff_sing : B \ A = {F0} := by
            rw [hBdiff_eq]
            ext τ
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, hRF0]
            exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
          have hfaces_empty : faces (B \ A) i = ∅ := by
            rw [hBdiff_sing]
            apply Finset.eq_empty_of_forall_notMem
            intro τ hτ
            rw [faces, Finset.mem_filter, Finset.mem_singleton] at hτ
            have hcard0 : τ.card = d1 := hτ.1 ▸ hcard_F F0 hF0_Fac
            omega
          have hsub_ch : Subsingleton (Chains (B \ A) i) :=
            ⟨fun f g => funext fun ⟨x, hx⟩ => by rw [hfaces_empty] at hx; exact absurd hx (Finset.notMem_empty _)⟩
          have hsub_ker : Subsingleton (LinearMap.ker (relBd B A i (i - 1))) :=
            ⟨fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (hsub_ch.elim a b)⟩
          exact ⟨fun q1 q2 => by
            obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
            exact congrArg Submodule.Quotient.mk (hsub_ker.elim a b)⟩
        · have hR_sub_F0 : R_atoms ⊆ F0 := by
            rw [← hy_face, hy_Iset]
            exact Finset.image_subset_image (Finset.filter_subset _ _)
          have hex_v0 : ∃ v₀ ∈ F0, v₀ ∉ R_atoms := by
            by_contra hnot
            push Not at hnot
            exact hRF0 (le_antisymm hR_sub_F0 hnot)
          obtain ⟨v₀, hv₀F0, hv₀R⟩ := hex_v0
          have hins : ∀ s ∈ B \ A, insert v₀ s ∈ B \ A := by
            intro s hs
            rw [hBdiff_eq, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
            exact ⟨Finset.insert_subset hv₀F0 hs.1, hs.2.trans (Finset.subset_insert v₀ s)⟩
          have hera : ∀ s ∈ B \ A, s.erase v₀ ∈ B \ A := by
            intro s hs
            rw [hBdiff_eq, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
            refine ⟨(Finset.erase_subset v₀ s).trans hs.1, fun a ha => ?_⟩
            exact Finset.mem_erase.mpr ⟨fun h => hv₀R (h ▸ ha), hs.2 ha⟩
          exact homology_subsingleton_of_cone (B \ A) v₀ hins hera i
    rw [hpiece_eq]
    exact hshell Facets.card Facets rfl hFacets_ne Finset.Subset.rfl (fun F1 hF1 _ _ _ => hF1)
  · have hJ_empty : ∀ x ∈ Qdelta Q δ, Iset Q F δ L x = ∅ := by
      intro x hxQd
      obtain ⟨y, L', hstd, hy_agree⟩ := extend_to_stdRep Q F δ hcol hinv L hLd x hxQd
      have hcard0 : (Iset Q F δ L y).card = 0 := by
        rw [card_Iset_of_IsStdRep Q F δ hcol hinv L u hNF hfix L' y hstd]
        rw [Finset.not_nonempty_iff_eq_empty] at hJ_ne
        rw [hJ_ne, Finset.card_empty]
      have hy_empty : Iset Q F δ L y = ∅ := Finset.card_eq_zero.mp hcard0
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have hi_y : i ∈ Iset Q F δ L y := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, fun k hkL => ?_⟩
        rw [hy_agree i hi]
        exact (Finset.mem_filter.mp hi).2 k hkL
      rw [hy_empty] at hi_y
      exact Finset.notMem_empty i hi_y
    have hpiece_empty : piece Q (some F) u δ = {∅} := by
      ext σ
      rw [mem_piece_iff_exists_Qdelta Q F u δ L hcol hinv hNF hfix, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxQd, S, hSI, rfl⟩
        rw [hJ_empty x hxQd, Finset.subset_empty] at hSI
        subst hSI; simp [sheetFace]
      · rintro rfl
        exact ⟨1, (Qdelta Q δ).one_mem, ∅, Finset.empty_subset _, by simp [sheetFace]⟩
    rw [hpiece_empty]
    intro i hi
    have hdim_e : dim ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B)))) = -1 := by
      unfold dim
      have hsup : ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B)))).sup Finset.card = 0 := by
        simp
      rw [hsup]; norm_num
    rw [hdim_e] at hi
    have hfaces_e : faces ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B)))) i = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro τ hτ
      rw [faces, Finset.mem_filter, Finset.mem_singleton] at hτ
      have h0 : τ.card = 0 := hτ.1 ▸ Finset.card_empty
      omega
    have hsub_ch : Subsingleton (Chains ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B)))) i) :=
      ⟨fun f g => funext fun ⟨x, hx⟩ => by rw [hfaces_e] at hx; exact absurd hx (Finset.notMem_empty _)⟩
    have hsub_ker : Subsingleton (LinearMap.ker (bd ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B)))) i (i - 1))) :=
      ⟨fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (hsub_ch.elim a b)⟩
    exact ⟨fun q1 q2 => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
      exact congrArg Submodule.Quotient.mk (hsub_ker.elim a b)⟩

lemma simpIso_symm {V W : Type*} [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (h : SimpIso X Y) : SimpIso Y X := by
  obtain ⟨e, hX, hY, hiff⟩ := h
  refine ⟨e.symm, hY, hX, fun s => ?_⟩
  let s' : Finset (verts X) := s.map e.symm.toEmbedding
  have hback : s'.map e.toEmbedding = s := by
    ext x
    simp [s']
  have := (hiff s').symm
  simpa [s', hback] using this

lemma goodG_of_fixTrivNeg (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (hfix : FixTriv Q u 1 (-1)) :
    GoodG (piece Q (some F) u 1) := by
  obtain ⟨u', L, hNF, hfix', hiso⟩ := exists_isNF_one_of_fixTrivNeg Q F u hfix
  have hcol1 : IsColDiag Q 1 := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hlv := lowerVanishing_of_NF_fixTrivNeg Q F u' 1 L hcol1 rfl hNF hfix'
  exact goodG_of_simpIso hiso (goodG_of_lowerVanishing hlv)

end U01Aux

theorem unitProof_R_Ext : R_Ext := by
  intro Q F u hfix
  rcases hfix with hpos | hneg
  · by_cases heven : Even Q.chi.order
    · obtain ⟨u', L, t, hNF, hfix', hu'⟩ :=
        U01Aux.exists_isNF_opp_of_fixTrivPos Q heven u hpos
      let u₁ := t * u * t⁻¹
      have hiso1 : SimpIso (piece Q (some F) u₁ 1) (piece Q (some F) u 1) :=
        U01Aux.piece_simpIso_conj Q F u t
      obtain ⟨F', hiso2⟩ := U01Aux.exists_refl_simpIso_halfRot Q heven F u₁
      have hcol_opp := U01Aux.isColDiag_oppPerm Q heven
      have hlv : LowerVanishing (piece Q (some F') u' (U01Aux.oppPerm Q)) :=
        U01Aux.lowerVanishing_of_NF_fixTrivNeg Q F' u' (U01Aux.oppPerm Q) L
          hcol_opp.1 hcol_opp.2 hNF hfix'
      have hG' : GoodG (piece Q (some F') u' (U01Aux.oppPerm Q)) :=
        U01Aux.goodG_of_lowerVanishing hlv
      have hiso2' : SimpIso (piece Q (some F') u' (U01Aux.oppPerm Q)) (piece Q (some F) u₁ 1) := by
        rw [hu']
        exact U01Aux.simpIso_symm hiso2
      exact U01Aux.goodG_of_simpIso hiso1 (U01Aux.goodG_of_simpIso hiso2' hG')
    · have hodd : Odd Q.chi.order := Nat.not_even_iff_odd.mp heven
      exact U01Aux.goodG_of_fixTrivNeg Q F u (U01Aux.fixTrivNeg_of_fixTrivPos_of_odd Q hodd u hpos)
  · exact U01Aux.goodG_of_fixTrivNeg Q F u hneg

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U02Aux

variable (Q : CoxFactor)

@[simp] theorem dlin_one (x : Q.B →₀ ℝ) : dlin Q 1 x = x := by
  change Finsupp.mapDomain id x = x
  simp

@[simp] theorem pLin_one (u : Q.G) (x : Q.B →₀ ℝ) : pLin Q u 1 x = grp Q u x := by
  simp [pLin]

@[simp] theorem grp_one (x : Q.B →₀ ℝ) : grp Q 1 x = x := by simp [grp]

theorem grp_mul (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a*b) x = grp Q a (grp Q b x) := by simp [grp, Module.End.mul_apply]

theorem fixTriv_conj (t u : Q.G) (s : ℝ) : FixTriv Q (t*u*t⁻¹) 1 s ↔ FixTriv Q u 1 s := by
  have forward (a b : Q.G) : FixTriv Q (a*b*a⁻¹) 1 s → FixTriv Q b 1 s := by
    intro hc x hx
    rw [pLin_one] at hx
    have hx' : pLin Q (a*b*a⁻¹) 1 (grp Q a x) = s • grp Q a x := by
      rw [pLin_one, ← grp_mul]
      have he : a*b*a⁻¹*a = a*b := by group
      rw [he, grp_mul, hx, map_smul]
    have hz := congrArg (grp Q a⁻¹) (hc _ hx')
    simpa [← grp_mul] using hz
  refine ⟨forward t u, ?_⟩
  intro h
  apply forward t⁻¹ (t*u*t⁻¹)
  simpa [mul_assoc] using h

theorem mixed_conj (t u : Q.G) : Mixed Q (t*u*t⁻¹) 1 ↔ Mixed Q u 1 := by
  simp only [Mixed, fixTriv_conj]

def pointStab (U : Submodule ℝ (Q.B →₀ ℝ)) : Subgroup Q.G where
  carrier := {g | ∀ x ∈ U, grp Q g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x hx
    rw [grp_mul, hb x hx, ha x hx]
  inv_mem' := by
    intro a ha x hx
    have h := congrArg (grp Q a⁻¹) (ha x hx)
    simpa [← grp_mul] using h.symm

noncomputable abbrev fixed (u : Q.G) : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (grp Q u - LinearMap.id)

@[simp] theorem mem_fixed (u : Q.G) (x : Q.B →₀ ℝ) : x ∈ fixed Q u ↔ grp Q u x = x := by
  simp [fixed, sub_eq_zero]

theorem isNF_of_pointStab (v : Q.G) (L : Finset Q.B)
    (hL : pointStab Q (fixed Q v) = parabolic Q.cs ↑L) : IsNF Q L v 1 := by
  have hv : v ∈ pointStab Q (fixed Q v) := by
    intro x hx
    exact (mem_fixed Q v x).mp hx
  refine ⟨fun _ => Iff.rfl, hL ▸ hv, ?_⟩
  intro x
  rw [pLin_one, dlin_one]
  constructor
  · intro hx
    refine ⟨?_, rfl⟩
    intro i hi
    have hs : Q.cs.simple i ∈ parabolic Q.cs ↑L :=
      Subgroup.subset_closure ⟨i, hi, rfl⟩
    rw [← hL] at hs
    exact hs x ((mem_fixed Q v x).mpr hx)
  · rintro ⟨hs, _⟩
    let P := pointStab Q (Submodule.span ℝ ({x} : Set (Q.B →₀ ℝ)))
    have hP (a : Q.G) (ha : grp Q a x = x) : a ∈ P := by
      intro y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp [ha]
    have hsub : parabolic Q.cs ↑L ≤ P := by
      apply (Subgroup.closure_le P).mpr
      rintro _ ⟨i, hi, rfl⟩
      exact hP _ (hs i hi)
    exact hsub (hL ▸ hv) x (Submodule.subset_span (Set.mem_singleton _))

theorem generic_point (U : Submodule ℝ (Q.B →₀ ℝ)) :
    ∃ x ∈ U, ∀ g : Q.G, grp Q g x = x ↔ g ∈ pointStab Q U := by
  obtain ⟨x, hx, href⟩ := F49.OptStab.exists_generic Q.cs U
  refine ⟨x, hx, fun g => ⟨?_, fun hg => hg x hx⟩⟩
  intro h
  apply (F49.stab_subspace Q.cs U g).mpr
  have hincl : {t : Q.G | Q.cs.IsReflection t ∧ grp Q t x = x} ⊆
      {t : Q.G | Q.cs.IsReflection t ∧ ∀ y ∈ U, grp Q t y = y} :=
    fun _ ht => ⟨ht.1, href _ ht.1 ht.2⟩
  exact Subgroup.closure_mono hincl (F49.OptStab.fix_point Q.cs x g h)

theorem grp_cancel (t : Q.G) {x y : Q.B →₀ ℝ} (h : grp Q t x = grp Q t y) : x = y := by
  have he := congrArg (grp Q t⁻¹) h
  simpa [← grp_mul] using he

theorem fix_conj_at (t g : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (t*g*t⁻¹) (grp Q t x) = grp Q t x ↔ grp Q g x = x := by
  have h : grp Q (t*g*t⁻¹) (grp Q t x) = grp Q t (grp Q g x) := by
    rw [← grp_mul, ← grp_mul]
    simp [mul_assoc]
  rw [h]
  exact ⟨grp_cancel Q t, congrArg (grp Q t)⟩

theorem nf_of_vector_stabilizers (u : Q.G)
    (hpar : ∀ x : Q.B →₀ ℝ, ∃ (t : Q.G) (L : Finset Q.B),
      ∀ g : Q.G, grp Q g (grp Q t x) = grp Q t x ↔ g ∈ parabolic Q.cs ↑L) :
    ∃ (t : Q.G) (L : Finset Q.B), IsNF Q L (t*u*t⁻¹) 1 := by
  classical
  obtain ⟨x, hx, hgen⟩ := generic_point Q (fixed Q u)
  obtain ⟨t, L, hL⟩ := hpar x
  refine ⟨t, L, isNF_of_pointStab Q _ _ ?_⟩
  ext g
  rw [← hL]
  change (∀ y ∈ fixed Q (t*u*t⁻¹), grp Q g y = y) ↔ _
  constructor
  · intro h
    exact h _ ((mem_fixed ..).mpr ((fix_conj_at Q t u x).mpr ((mem_fixed ..).mp hx)))
  · intro hg y hy
    let a := t⁻¹*g*t
    have hg' : t*a*t⁻¹ = g := by simp [a, mul_assoc]
    have ha := (hgen a).mp ((fix_conj_at Q t a x).mp (hg' ▸ hg))
    let z := grp Q t⁻¹ y
    have htz : grp Q t z = y := by simp [z, ← grp_mul]
    have hz : z ∈ fixed Q u := (mem_fixed ..).mpr ((fix_conj_at Q t u z).mp
      (htz ▸ (mem_fixed ..).mp hy))
    have he := (fix_conj_at Q t a z).mpr (ha z hz)
    simpa only [hg', htz] using he

theorem normal_form (u : Q.G) : ∃ (t : Q.G) (L : Finset Q.B), IsNF Q L (t*u*t⁻¹) 1 := by
  classical
  apply nf_of_vector_stabilizers
  intro x
  obtain ⟨t, ht⟩ := F9.Glue.exists_mem_closedChamber Q.cs x
  let J := F9.wallIndices Q.M (grp Q t x)
  refine ⟨t, J.toFinset, ?_⟩
  intro g
  rw [Set.coe_toFinset]
  exact F9.Glue.fix_iff_mem_parabolic Q.cs ht g

section Transport
variable {V W : Type} [LinearOrder V] [LinearOrder W]

theorem image_symm_image (e : V ≃ W) (s : Finset W) : (s.image e.symm).image e = s := by
  simp [Finset.image_image, Function.comp_def]

theorem mem_atoms_image (X : Finset (Finset V)) (Y : Finset (Finset W))
    (T : V → V) (S : W → W) (e : V ≃ W)
    (faces : ∀ s, s ∈ X ↔ s.image e ∈ Y)
    (comm : ∀ s ∈ X, ∀ v ∈ s, S (e v) = e (T v)) (a : Finset V) :
    a ∈ atoms X T ↔ a.image e ∈ atoms Y S := by
  classical
  have invf (s : Finset V) (hs : s ∈ X) :
      (s.image e).image S = s.image e ↔ s.image T = s := by
    have h : (s.image e).image S = (s.image T).image e := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      exact comm s hs
    rw [h]
    exact (Finset.image_injective e.injective).eq_iff
  simp only [atoms, Finset.mem_filter]
  constructor
  · rintro ⟨ha, hne, hinv, hmin⟩
    refine ⟨(faces _).mp ha, hne.image _, (invf a ha).mpr hinv, ?_⟩
    intro t ht hta hne' hinv'
    let r := t.image e.symm
    have hr : r.image e = t := image_symm_image e t
    have hrf : r ∈ X := (faces _).mpr (hr ▸ ht)
    have hra : r ⊆ a := by
      intro x hx
      have hmem : e x ∈ t := hr ▸ Finset.mem_image_of_mem (e : V → W) hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hta hmem)
      exact e.injective hyx ▸ hy
    rw [← hr] at hinv'
    have hr' := hmin r hrf hra (hne'.image _) ((invf r hrf).mp hinv')
    rw [← hr, hr']
  · rintro ⟨ha, hne, hinv, hmin⟩
    have hax := (faces _).mpr ha
    refine ⟨hax, Finset.image_nonempty.mp hne, (invf _ hax).mp hinv, ?_⟩
    intro t ht hta hne' hinv'
    exact (Finset.image_injective e.injective)
      (hmin _ ((faces _).mp ht) (Finset.image_subset_image hta) (hne'.image _)
        ((invf t ht).mpr hinv'))

def atomEquiv (e : V ≃ W) : AtomOf V ≃ AtomOf W where
  toFun a := ⟨a.val.image e⟩
  invFun a := ⟨a.val.image e.symm⟩
  left_inv := by rintro ⟨a⟩; exact congrArg AtomOf.mk (image_symm_image e.symm a)
  right_inv := by rintro ⟨a⟩; exact congrArg AtomOf.mk (image_symm_image e a)

theorem mem_orbitC_iff (X : Finset (Finset V)) (T : V → V) (s : Finset (AtomOf V)) :
    s ∈ orbitC X T ↔ (∀ a ∈ s, a.val ∈ atoms X T) ∧ s.biUnion AtomOf.val ∈ X := by
  classical
  simp only [orbitC, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left' ⟨?_, ?_⟩
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (h ha)
    exact hb
  · intro h a ha
    exact Finset.mem_map.mpr ⟨a.val, h a ha, by cases a; rfl⟩

theorem mem_orbitC_image (X : Finset (Finset V)) (Y : Finset (Finset W))
    (T : V → V) (S : W → W) (e : V ≃ W)
    (faces : ∀ s, s ∈ X ↔ s.image e ∈ Y)
    (comm : ∀ s ∈ X, ∀ v ∈ s, S (e v) = e (T v)) (s : Finset (AtomOf V)) :
    s ∈ orbitC X T ↔ s.image (atomEquiv e) ∈ orbitC Y S := by
  classical
  have hu : (s.image (atomEquiv e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
    ext w
    constructor
    · intro hw
      obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a, ha, hv⟩)
    · intro hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem (atomEquiv e) ha,
        Finset.mem_image_of_mem (e : V → W) hv⟩
  rw [mem_orbitC_iff, mem_orbitC_iff, hu, ← faces]
  apply and_congr_left'
  simp only [Finset.forall_mem_image]
  exact forall_congr' fun a => forall_congr' fun _ => mem_atoms_image X Y T S e faces comm a.val

theorem mem_verts_singleton (X : Finset (Finset V)) (v : V) : v ∈ verts X ↔ {v} ∈ X := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{v}, h, Finset.mem_singleton_self _⟩, h⟩⟩

theorem simpIso_of_ambient (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hX : IsComplex X) (hY : IsComplex Y) (e : V ≃ W) (faces : ∀ s, s ∈ X ↔ s.image e ∈ Y) :
    SimpIso X Y := by
  classical
  have hv (v : V) : v ∈ verts X ↔ e v ∈ verts Y := by
    simpa only [mem_verts_singleton, Finset.image_singleton] using faces {v}
  let ev : verts X ≃ verts Y := e.subtypeEquiv hv
  refine ⟨ev, ?_, ?_, ?_⟩
  · intro s hs v hv
    exact (mem_verts_singleton _ _).mpr (hX.2 _ hs _ (Finset.singleton_subset_iff.mpr hv))
  · intro s hs v hv
    exact (mem_verts_singleton _ _).mpr (hY.2 _ hs _ (Finset.singleton_subset_iff.mpr hv))
  · intro s
    let ιX := Function.Embedding.subtype (· ∈ verts X)
    let ιY := Function.Embedding.subtype (· ∈ verts Y)
    have himg : (s.map ev.toEmbedding).map ιY = (s.map ιX).image e := by
      ext w
      constructor
      · intro hw
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
        exact Finset.mem_image.mpr ⟨a.val, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
      · intro hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_map.mpr ⟨ev a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
    change s.map ιX ∈ X ↔ (s.map ev.toEmbedding).map ιY ∈ Y
    rw [himg]
    exact faces _

end Transport

theorem act_mul (a b : Q.G) (v : CPFVtx Q.B) :
    act Q.cs (a*b) v = act Q.cs a (act Q.cs b v) := by
  cases v
  simp [act, map_mul, Module.End.mul_apply]

@[simp] theorem act_one (v : CPFVtx Q.B) : act Q.cs 1 v = v := by
  cases v
  simp [act]

noncomputable def actEquiv (a : Q.G) : CPFVtx Q.B ≃ CPFVtx Q.B where
  toFun := act Q.cs a
  invFun := act Q.cs a⁻¹
  left_inv v := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv v := by rw [← act_mul, mul_inv_cancel, act_one]

theorem act_mem_cpf (a : Q.G) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (act Q.cs a) ∈ cpf Q.cs Q.chi := by
  classical
  letI := Fintype.ofFinite Q.G
  obtain ⟨⟨f, b⟩, hfb, rfl⟩ := Finset.mem_image.mp hs
  refine Finset.mem_image.mpr ⟨(f, a*b), Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hfb).1, Finset.mem_univ _⟩, ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp [act, map_mul, Module.End.mul_apply]

theorem act_mem_cpf_iff (a : Q.G) (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ s.image (actEquiv Q a) ∈ cpf Q.cs Q.chi := by
  refine ⟨act_mem_cpf Q a, fun h => ?_⟩
  have hh := act_mem_cpf Q a⁻¹ h
  convert hh using 1
  rw [Finset.image_image]
  simp [actEquiv, Function.comp_def, ← act_mul]

@[simp] theorem dact_one (v : CPFVtx Q.B) : dact 1 v = v := by
  cases v with
  | mk r p =>
    change CPFVtx.mk (Finsupp.mapDomain id r) (Finsupp.mapDomain id p) = _
    simp

theorem cpf_complex : IsComplex (cpf Q.cs Q.chi) := F16.cpf_isComplex Q.cs Q.chi

theorem piece_complex (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (cpf_complex Q)

theorem piece_transport (F : F16.Refl) (t u : Q.G)
    (hc : IsComplex (cpf Q.cs Q.chi))
    (hsrc : IsComplex (piece Q (some F) u 1))
    (hdst : IsComplex (piece Q (some F) (t*u*t⁻¹) 1))
    (hFx : ∀ x ∈ verts (cpf Q.cs Q.chi),
      Fx Q.chi F (act Q.cs t x) = act Q.cs t (Fx Q.chi F x)) :
    SimpIso (piece Q (some F) u 1) (piece Q (some F) (t*u*t⁻¹) 1) := by
  apply simpIso_of_ambient _ _ hsrc hdst (atomEquiv (actEquiv Q t))
  intro σ
  apply mem_orbitC_image
  · exact act_mem_cpf_iff Q t
  · intro s hs v hv
    have hsingle := hc.2 _ (act_mem_cpf Q u hs) _ (Finset.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem (act Q.cs u) hv))
    have h := hFx _ ((mem_verts_singleton _ _).mpr hsingle)
    simpa [pieceT, FxO, actEquiv, ← act_mul, mul_assoc] using h

end U02Aux

theorem unitProof_NF_Untw : NF_Untw := by
  intro Q F u hu
  obtain ⟨t, L, hpar⟩ := U02Aux.normal_form Q u
  refine ⟨t*u*t⁻¹, L, hpar,
    (U02Aux.mixed_conj Q t u).mpr hu, ?_⟩
  apply F11.simpIso_symm
  apply U02Aux.piece_transport
  · exact U02Aux.cpf_complex Q
  · exact U02Aux.piece_complex ..
  · exact U02Aux.piece_complex ..
  · exact (F44.jvtgt Q F).2.1 t

end HXRF

