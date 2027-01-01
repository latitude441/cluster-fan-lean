/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.T490main.Dim
public import Library.Base002.Main
public import Library.Base072.Main
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. Boolean-interval partitions of a complex (abstract) -/

section Abstract

variable {V : Type*} [LinearOrder V]

/-- `(lo, hi, rk)` is a Boolean-interval partition of `Δ` with critical size `d + 1`:
(sub) every face lies in its own interval; (ivl) the whole interval of a face consists of faces with the same
`lo`, `hi`, `rk`; (down) deleting a vertex of `lo s` lowers the rank; (crit) a one-face interval has `d + 1`
vertices. -/
structure IsBoolPart (Δ : Finset (Finset V)) (lo hi : Finset V → Finset V) (rk : Finset V → ℕ) (d : ℤ) :
    Prop where
  sub : ∀ s ∈ Δ, lo s ⊆ s ∧ s ⊆ hi s
  ivl : ∀ s ∈ Δ, ∀ t : Finset V, lo s ⊆ t → t ⊆ hi s → t ∈ Δ ∧ lo t = lo s ∧ hi t = hi s ∧ rk t = rk s
  down : ∀ s ∈ Δ, ∀ v ∈ lo s, rk (s.erase v) < rk s
  crit : ∀ s ∈ Δ, lo s = hi s → (s.card : ℤ) = d + 1

open Classical in
/-- The Morse matching of a Boolean-interval partition: `(t, t ∪ {m})` for every face `t` with `lo t ≠ hi t` and
`m ∉ t`, where `m` is the largest vertex of `hi t \ lo t`. -/
noncomputable def bpMatch (Δ : Finset (Finset V)) (lo hi : Finset V → Finset V) : Finset (Finset V × Finset V) :=
  Δ.biUnion fun t =>
    if h : (hi t \ lo t).Nonempty then
      (if (hi t \ lo t).max' h ∈ t then ∅ else {(t, insert ((hi t \ lo t).max' h) t)})
    else ∅

end Abstract

/-! ## 2. The fan of `Q`: forms, clusters, walls, the selected cluster -/

/-- The geometric form `(a, b)` of the factor. -/
noncomputable def fm (Q : CoxFactor) (a b : Q.B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm Q.M a b

/-- `σ(w) y`: the geometric representation of the factor. -/
noncomputable def act' (Q : CoxFactor) (w : Q.G) (y : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation Q.cs w y

open Classical in
/-- The clusters: the faces of `Γ` with `|B|` roots (the maximal cones `σ_C = pos{x_a : a ∈ C}` of `Fan(Q)`). -/
noncomputable def clusters (Q : CoxFactor) : Finset (Finset (Q.B →₀ ℝ)) :=
  (gammaC Q.chi).filter fun C => C.card = Fintype.card Q.B

/-- `β` is the wall root of the cluster `C` opposite `a ∈ C`: a positive root orthogonal to `x_b` for every
`b ∈ C \ {a}` and not orthogonal to `x_a` (the facet of `σ_C` opposite `x_a` spans `β^⊥`). -/
def IsWall (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (a β : Q.B →₀ ℝ) : Prop :=
  β ∈ positiveRoots Q.cs ∧ (∀ b ∈ C, b ≠ a → fm Q β (xv Q.chi b) = 0) ∧ fm Q β (xv Q.chi a) ≠ 0

/-- The wall root opposite `a` (chosen; unique by linear independence of the cluster points). -/
noncomputable def wallRoot (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  Classical.epsilon (IsWall Q C a)

/-- `σ_C` lies on the positive side of it (`(x_a, β) > 0`), i.e. the reflection of the
wall lies in `Down(C)`. -/
def IsDown (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (a : Q.B →₀ ℝ) : Prop :=
  0 < fm Q (wallRoot Q C a) (xv Q.chi a)

/-- `C` is the cluster selected at the face `T` (`C = C_T`: `y_T + ε p_0 ∈ int σ_C` for a dominant `p_0`): -/
def IsSel (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) : Prop :=
  C ∈ clusters Q ∧ T ⊆ C ∧ ∀ a ∈ C, a ∉ T → IsDown Q C a

/-- The selected cluster `C_T` (chosen). -/
noncomputable def sel (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) : Finset (Q.B →₀ ℝ) :=
  Classical.epsilon (IsSel Q T)

/-- `ρ` ranks the clusters compatibly with the selection: whenever a face `T` lies in a cluster `C` other than its
selected cluster, `ρ(C_T) < ρ(C)` (the hand proof's order by decreasing `ψ(v_C) = (v_C, p_0)` on the associahedron; `T = {-α₂}`, `C = {-α₁, -α₂}`). -/
def IsClRank (Q : CoxFactor) (ρ : Finset (Q.B →₀ ℝ) → ℕ) : Prop :=
  ∀ T ∈ gammaC Q.chi, ∀ C ∈ clusters Q, T ⊆ C → C ≠ sel Q T → ρ (sel Q T) < ρ C

/-- A cluster rank (chosen). -/
noncomputable def clRank (Q : CoxFactor) : Finset (Q.B →₀ ℝ) → ℕ :=
  Classical.epsilon (IsClRank Q)

/-! ## 3. Faces of `CPF(Q)`: roots, the coset, the shortest element -/

open Classical in
/-- The roots of a face (`T` for the face `(T, w Q_T)`). -/
noncomputable def rts {B : Type} (s : Finset (CPFVtx B)) : Finset (B →₀ ℝ) :=
  s.image CPFVtx.root

/-- The coset of a face: the `w` with `σ(w) x_a = y` for every vertex `(a, y)` (`= w Q_T`). -/
def cosetOf (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) : Set Q.G :=
  {w | ∀ v ∈ s, act' Q w (xv Q.chi v.root) = v.pt}

/-- The shortest element `u` of the coset of `s` (unique: `u ∈ I_J` on `K(E)`). -/
noncomputable def umin (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) : Q.G :=
  Classical.epsilon fun u => u ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length u ≤ Q.cs.length w

/-- The vertex `(a, σ(u) x_a)`. -/
noncomputable def vmap (Q : CoxFactor) (u : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, act' Q u (xv Q.chi a)⟩

/-! ## 4. The Boolean blocks of `K(E)` -/

/-- The cluster of the block of `s`: `C_T`, `T = rts s`. -/
noncomputable def blkC (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) : Finset (Q.B →₀ ℝ) :=
  sel Q (rts s)

open Classical in
/-- `lo s = u·A`, `A = C \ Opp_C(Down(C) \ Inv_R(u))`: the `a ∈ C` whose wall is not down, or down with
`u(β_a) < 0`. -/
noncomputable def lo (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) : Finset (CPFVtx Q.B) :=
  ((blkC Q s).filter fun a =>
      ¬ (IsDown Q (blkC Q s) a ∧ IsNonneg (act' Q (umin Q s) (wallRoot Q (blkC Q s) a)))).image
    (vmap Q (umin Q s))

open Classical in
/-- `hi s = u·(C \ Opp_C(J_u))`: drop the `a ∈ C` whose wall is down with `u(β_a) = α_j`, `j ∈ J`. -/
noncomputable def hi (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) : Finset (CPFVtx Q.B) :=
  ((blkC Q s).filter fun a =>
      ¬ (IsDown Q (blkC Q s) a ∧ ∃ j ∈ J, act' Q (umin Q s) (wallRoot Q (blkC Q s) a) = simpleRoot j)).image
    (vmap Q (umin Q s))

/-- The rank of the block of `s`: `ℓ(u) · (M + 1) + ρ(C)`, `M` the largest cluster rank (length order on `I_J`,
then the order of the clusters). -/
noncomputable def rk (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) : ℕ :=
  Q.cs.length (umin Q s) * ((clusters Q).sup (clRank Q) + 1) + clRank Q (blkC Q s)

end HXBBVE
