/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Basic
public import Library.Base036.Glue
public import Library.Base036.Defs
public import Library.Base036.TVG
public import Library.Base036.FCSet
public import Library.Base036.Pairing
public import Library.Base036.BallGF
public import Library.Base036.LocBall
public import Library.Base036.PathMax
public import Library.Base036.BallChain
public import Library.Base036.PathBall
public import Library.Base036.Cryst

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

section TVG

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite irreducible `W`: (a) if a node has 3 neighbours, every edge has `M = 3`; (b) at
most one edge has `M ≠ 3`; (c) an edge `u - v` with `M u v ≠ 3` and a further neighbour at `u` and at `v` forces
`|B| = 4`; (d') an entry `M u v ≥ 6` (`u ≠ v`) forces `|B| = 2`. (For finite `W` an edge has `M ≥ 3`, so
`M u v ≠ 3` on an edge is the library's `m ≥ 4`.) -/
theorem tvGraph' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) :
    (∀ (j : B) (N : Finset B), (∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) → N.card = 3 →
        ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) ∧
      (∀ u v u' v', (coxeterGraph M).Adj u v → (coxeterGraph M).Adj u' v' → M u v ≠ 3 → M u' v' ≠ 3 →
        (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧
      (∀ u v x y, (coxeterGraph M).Adj u v → M u v ≠ 3 → (coxeterGraph M).Adj u x → x ≠ v →
        (coxeterGraph M).Adj v y → y ≠ u → Fintype.card B = 4) ∧
      (∀ u v, u ≠ v → 6 ≤ M u v → Fintype.card B = 2) := by
  exact F36.TVG.tvGraph' cs hirr

end TVG

section FCSET

variable {V : Type*} [DecidableEq V]

/-- purity and closure under
subsets are not used): -/
theorem tpNec_a (facets : Finset (Finset V)) (U D : Finset V) (hDU : D ⊆ U) (hM : (U \ D).Nonempty)
    (hcov : ∀ v ∈ U \ D, ∃ φ ∈ facets, v ∈ φ) (h1 : CountU1 facets U) (h2 : CountU2 facets U D) :
    IsTransversal facets U D := by
  exact F36.FCSet.tpNec_a facets U D hDU hM hcov h1 h2

theorem tpNec_b (facets : Finset (Finset V)) (U D : Finset V) (hDU : D ⊆ U) (h1 : CountU1 facets U)
    (ht : IsTransversal facets U D) :
    CountU2 facets U D ∧ ∀ φ ∈ facets, (φ ∩ D).card + 1 = (φ ∩ U).card := by
  exact F36.FCSet.tpNec_b facets U D hDU h1 ht

/--
for a nonempty finite family `KK` of finite sets and `T` with every `t ∈ T` outside some `K ∈ KK` (the library's
`T ⊆ P`, `P = {t : t not in K for some K in KK}`): `|T| ≤ 1` iff (`|T \ K| ≤ 1` for every `K ∈ KK`) and (some
`K ∈ KK` is disjoint from `T`). -/
theorem osI {S : Type*} [DecidableEq S] (KK : Finset (Finset S)) (hKK : KK.Nonempty) (T : Finset S)
    (hT : ∀ t ∈ T, ∃ K ∈ KK, t ∉ K) :
    T.card ≤ 1 ↔ (∀ K ∈ KK, (T \ K).card ≤ 1) ∧ ∃ K ∈ KK, Disjoint K T := by
  exact F36.FCSet.osI KK hKK T hT

theorem u2I (facets : Finset (Finset V)) (U D : Finset V) (hDU : D ⊆ U) (h2 : CountU2 facets U D) :
    CondI facets U D := by
  exact F36.FCSet.u2I facets U D hDU h2

theorem cmaxI (facets : Finset (Finset V)) (U D : Finset V) (hc : ∀ φ ∈ facets, (φ ∩ U).card ≤ 1) :
    CondI facets U D := by
  exact F36.FCSet.cmaxI facets U D hc

end FCSET

section PAIRING

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- every almost positive root; its proof never uses that `b` is a root).
For finite `W` (reducible allowed) and every bicolouring, with `x_b = xv χ b = (1 - c)⁻¹ b`: `B(x_b, α_k) =
ε_k [c_b b]_k / 2`, `ε_k = +1` for a white `k`, `-1` for a black `k`, and `[c_b b]_k = b_k - 2 B(b, α_k) [k black]`. -/
theorem pairing [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B →₀ ℝ) (k : B) :
    CoxeterMatrix.geometricForm M (xv χ b) (simpleRoot k) =
        (if χ.colour k then -1 else 1) * CoxeterSystem.geometricRepresentation cs (χ.prod true) b k / 2 ∧
      CoxeterSystem.geometricRepresentation cs (χ.prod true) b k =
        b k - (if χ.colour k then 2 * CoxeterMatrix.geometricForm M b (simpleRoot k) else 0) := by
  exact F36.Pairing.pairing cs χ b k

end PAIRING

section BALL

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite irreducible `W`, nodes `s, t`, `l ≥ 0` and the ball
`B = B_l([s, t]) = ballSet M s t l`: for every `l' ≤ l`, `ρ^S_{s,t}(l') = ρ^B_{s,t}(l')`, where `ρ^B` is `holeRho` of
the Coxeter matrix restricted to `B` (`restrictMatrix`), taken at the points `s', t'` of `B` over `s, t` (the library's
`rho^B_{s,t}(y) := P_{B-[s,t]}(y) / P_B(y)`). -/
theorem locBall [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (l : ℕ) (s' t' : (ballSet M s t l : Set B)) (hs : (s' : B) = s) (ht : (t' : B) = t)
    (l' : ℕ) (hl : l' ≤ l) :
    holeRho M s t (l' : ℤ) = holeRho (restrictMatrix M (ballSet M s t l : Set B)) s' t' (l' : ℤ) := by
  exact F36.LocBall.locBall cs hirr s t l s' t' hs ht l' hl (F36.BallGF.ballGF cs hirr)

open Classical in
/-- For
finite irreducible `W`, `l ≥ 1` and a ball `B = B_l([s, t]) ≠ S` that induces a path (`hpath`: every node of `B`
has at most 2 neighbours in `B`; `B` is a connected subtree of the forest) all of whose edges have `M = 3`
(`hsl`), with `i`, `j` the numbers of nodes of `B` beyond `s` and beyond `t` (`x ≠ s` with
`d(x, t) = d(x, s) + d(s, t)`, resp. with `s`, `t` exchanged): `max(i, j) = l`, and for `l' ≤ l`,
`ρ_{s,t}(l') = 1` if `l' ≤ min(i, j)` and `0` otherwise. -/
theorem pathBall [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (hst : s ≠ t) (l : ℕ) (hl : 1 ≤ l) (hne : ballSet M s t l ≠ Finset.univ)
    (hpath : ∀ x ∈ ballSet M s t l,
      ((ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y).card ≤ 2)
    (hsl : ∀ x ∈ ballSet M s t l, ∀ y ∈ ballSet M s t l, (coxeterGraph M).Adj x y → M x y = 3)
    (i j : ℕ)
    (hi : ((ballSet M s t l).filter fun x =>
      x ≠ s ∧ (coxeterGraph M).dist x t = (coxeterGraph M).dist x s + (coxeterGraph M).dist s t).card = i)
    (hj : ((ballSet M s t l).filter fun x =>
      x ≠ t ∧ (coxeterGraph M).dist x s = (coxeterGraph M).dist x t + (coxeterGraph M).dist s t).card = j) :
    max i j = l ∧ ∀ l' : ℕ, l' ≤ l → holeRho M s t (l' : ℤ) = if l' ≤ min i j then 1 else 0 := by
  exact ⟨F36.PathMax.pathMax cs hirr s t hst l hl hne hpath hsl i j hi hj,
    F36.PathBall.pathBallRho cs hirr s t hst l hl hne hpath hsl i j hi hj
      (F36.PathMax.pathMax cs hirr s t hst l hl hne hpath hsl i j hi hj)
      (fun a b r a' b' ha hb r' hr =>
        F36.LocBall.locBall cs hirr a b r a' b' ha hb r' hr (F36.BallGF.ballGF cs hirr))
      (F36.BallChain.ballChain cs hirr)⟩

end BALL

section CRYST

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the library's tree is the irreducible case): if every off-diagonal label
lies in `{2, 3, 4, 6}` (the library's hypothesis, a predicate on the entries of `M`), then `M` is crystallographic
(`IsCryst M`), with root lengths `ℓ > 0` (chosen along the forest) whose Cartan entries
`2 ℓ_i B(α_i, α_j) / ℓ_j`, `i ≠ j`, all lie in `{0, -1, -2, -3}`. -/
theorem crystPred [Finite W] (cs : CoxeterSystem M W)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) :
    IsCryst M ∧ ∃ ℓ : B → ℝ, (∀ i, 0 < ℓ i) ∧ ∀ i j, i ≠ j → ∃ k : ℤ, (k = 0 ∨ k = -1 ∨ k = -2 ∨ k = -3) ∧
      2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j := by
  exact F36.Cryst.crystPred cs hcr

/-- the lattice `∑_j ℤ ℓ_j α_j` is stable under every `σ(w)`. -/
theorem crystLattice (cs : CoxeterSystem M W) (ℓ : B → ℝ)
    (hℓ : ∀ i j, ∃ k : ℤ, 2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j)
    (w : W) :
    ∀ v ∈ AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j),
      CoxeterSystem.geometricRepresentation cs w v ∈
        AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j) := by
  exact F36.Cryst.crystLattice cs ℓ hℓ w

end CRYST

end F36
