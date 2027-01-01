/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base011.Iso
public import Library.Base002.Main
public import Library.StepsL57.Identc1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace AST

open F1

/- Decidability of the filters below is classical (the definitions are not meant to be evaluated). -/
open Classical

/-- A raw vertex for `t` cycles and `m = n / 2`: an interval `(a, b)` with `a, b ∈ {0, …, m + 1}`, a primary set `S` of cycles and
two signed partial functions `f_X`, `f_Y` on the cycles (`none` = undefined, `some true` = `+`, `some false` = `-`). -/
def AV (t m : ℕ) : Type := Fin (m + 2) × Fin (m + 2) × Finset (Fin t) × (Fin t → Option Bool) × (Fin t → Option Bool)

noncomputable instance instDecEqAV (t m : ℕ) : DecidableEq (AV t m) :=
  inferInstanceAs (DecidableEq (Fin (m + 2) × Fin (m + 2) × Finset (Fin t) × (Fin t → Option Bool) × (Fin t → Option Bool)))

noncomputable instance instFintypeAV (t m : ℕ) : Fintype (AV t m) :=
  inferInstanceAs (Fintype (Fin (m + 2) × Fin (m + 2) × Finset (Fin t) × (Fin t → Option Bool) × (Fin t → Option Bool)))

/-- The left end `a` of the interval of a raw vertex. -/
def lo {t m : ℕ} (v : AV t m) : ℕ := (v.1 : ℕ)

/-- The right end `b` of the interval of a raw vertex. -/
def hi {t m : ℕ} (v : AV t m) : ℕ := (v.2.1 : ℕ)

/-- The primary set `S` of a raw vertex. -/
def prim {t m : ℕ} (v : AV t m) : Finset (Fin t) := v.2.2.1

/-- The signed partial function `f_X` of a raw vertex. -/
def fX {t m : ℕ} (v : AV t m) : Fin t → Option Bool := v.2.2.2.1

/-- The signed partial function `f_Y` of a raw vertex. -/
def fY {t m : ℕ} (v : AV t m) : Fin t → Option Bool := v.2.2.2.2

/-- Positive odd cycles (`P`). -/
def IsP {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (C : Fin t) : Prop := pos C = true ∧ L C % 2 = 1

/-- Negative odd cycles (`M`). -/
def IsM {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (C : Fin t) : Prop := pos C = false ∧ L C % 2 = 1

/-- Positive even cycles (`E`). -/
def IsE {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (C : Fin t) : Prop := pos C = true ∧ L C % 2 = 0

/-- Negative even cycles (`N`). -/
def IsN {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (C : Fin t) : Prop := pos C = false ∧ L C % 2 = 0

/-- The set `P`. -/
noncomputable def setP {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter (IsP L pos)

/-- The set `M`. -/
noncomputable def setM {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter (IsM L pos)

/-- The set `E`. -/
noncomputable def setE {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter (IsE L pos)

/-- The set `N`. -/
noncomputable def setN {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter (IsN L pos)

/-- The weight `w(S)`: the total length of the cycles of `S`. -/
def wt {t : ℕ} (L : Fin t → ℕ) (S : Finset (Fin t)) : ℕ := ∑ C ∈ S, L C

/-- `ValidType` (1.1): every length is positive, `n ≥ 4`, `n` even, `w(all cycles) = n`, `q + ne` odd. -/
def ValidType (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Prop :=
  (∀ C, 0 < L C) ∧ 4 ≤ n ∧ n % 2 = 0 ∧ wt L Finset.univ = n ∧ ((setM L pos).card + (setN L pos).card) % 2 = 1

/-- `OpenA` (1.1): `ValidType` and `k ≥ 1`, `q ≥ 1`. -/
def OpenA (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Prop :=
  ValidType n L pos ∧ 1 ≤ (setE L pos).card ∧ 1 ≤ (setM L pos).card

/-- Intervals (1.2): `0 ≤ a < b ≤ m + 1` and `(a, b) ≠ (0, m + 1)`. -/
def IsInterval (m a b : ℕ) : Prop := a < b ∧ b ≤ m + 1 ∧ ¬ (a = 0 ∧ b = m + 1)

/-- `Left(I)`: `a = 0`. -/
def IsLeft (a : ℕ) : Prop := a = 0

/-- `Right(I)`: `b = m + 1`. -/
def IsRight (m b : ℕ) : Prop := b = m + 1

/-- `Block(I)`: `0 < a < b < m + 1` (with `a < b` from `IsInterval`). -/
def IsBlock (m a b : ℕ) : Prop := 0 < a ∧ b < m + 1

/-- `LeftSpin(I)`: `(a, b) = (0, m)`. -/
def IsLeftSpin (m a b : ℕ) : Prop := a = 0 ∧ b = m

/-- `RightSpin(I)`: `(a, b) = (1, m + 1)`. -/
def IsRightSpin (m a b : ℕ) : Prop := a = 1 ∧ b = m + 1

/-- `J ⊆ I` for `I = (a, b)`, `J = (c, d)`: `a ≤ c` and `d ≤ b`. -/
def Sub (a b c d : ℕ) : Prop := a ≤ c ∧ d ≤ b

/-- `I ⊥ J` for `I = (a, b)`, `J = (c, d)`: `b < c` or `d < a` (strict). -/
def Perp (a b c d : ℕ) : Prop := b < c ∨ d < a

/-- `Lam(I, J)`: disjoint or nested. -/
def Lam (a b c d : ℕ) : Prop := Perp a b c d ∨ Sub a b c d ∨ Sub c d a b

/-- The primary capacity (1.1): `2(b - a)` for a block, `2(b - a) - 1` for a left or right interval. -/
def cap (m a b : ℕ) : ℕ := if 0 < a ∧ b < m + 1 then 2 * (b - a) else 2 * (b - a) - 1

/-- The domain of a signed partial function. -/
noncomputable def dom {t : ℕ} (f : Fin t → Option Bool) : Finset (Fin t) := Finset.univ.filter (fun C => f C ≠ none)

/-- Agreement `f ∼ g`: equal values wherever both are defined. -/
def Agree {t : ℕ} (f g : Fin t → Option Bool) : Prop := ∀ C, f C ≠ none → g C ≠ none → f C = g C

/-- `ValidVertex` (1.4): an interval; the weight condition (1.2); the kind table (left: `S ⊆ P ∪ E`, `dom f_X = S`, `dom f_Y = ∅`;
right: `S ⊆ M ∪ E`, `dom f_X = ∅`, `dom f_Y = S`; block: `S ⊆ E`, `dom f_X = dom f_Y = S`); terminal admissibility (1.3), (1.4). -/
def ValidVertex (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (v : AV t (n / 2)) : Prop :=
  IsInterval (n / 2) (lo v) (hi v) ∧
  wt L (prim v) = cap (n / 2) (lo v) (hi v) ∧
  (IsLeft (lo v) → prim v ⊆ setP L pos ∪ setE L pos ∧ dom (fX v) = prim v ∧ dom (fY v) = ∅) ∧
  (IsRight (n / 2) (hi v) → prim v ⊆ setM L pos ∪ setE L pos ∧ dom (fX v) = ∅ ∧ dom (fY v) = prim v) ∧
  (IsBlock (n / 2) (lo v) (hi v) → prim v ⊆ setE L pos ∧ dom (fX v) = prim v ∧ dom (fY v) = prim v) ∧
  (IsLeftSpin (n / 2) (lo v) (hi v) → setN L pos = ∅ ∧ ∃ C₀, setM L pos = {C₀} ∧ L C₀ = 1) ∧
  (IsRightSpin (n / 2) (lo v) (hi v) → setN L pos = ∅ ∧ ∃ C₀, setP L pos = {C₀} ∧ L C₀ = 1)

/-- `Compatible(v, u)` (1.7) for `v = (I, S, f_X, f_Y)`, `u = (J, U, g_X, g_Y)`: `I ≠ J`; `Lam(I, J)`; `I ⊥ J → S ∩ U = ∅`;
`I ⊆ J → S ⊆ U`; `J ⊆ I → U ⊆ S`; `f_X ∼ g_X` and `f_Y ∼ g_Y`. -/
def Compatible {t m : ℕ} (v u : AV t m) : Prop :=
  (lo v, hi v) ≠ (lo u, hi u) ∧
  Lam (lo v) (hi v) (lo u) (hi u) ∧
  (Perp (lo v) (hi v) (lo u) (hi u) → Disjoint (prim v) (prim u)) ∧
  (Sub (lo u) (hi u) (lo v) (hi v) → prim v ⊆ prim u) ∧
  (Sub (lo v) (hi v) (lo u) (hi u) → prim u ⊆ prim v) ∧
  Agree (fX v) (fX u) ∧ Agree (fY v) (fY u)

/-- The faces (1.8): sets of valid vertices, pairwise compatible. -/
def IsAllocFace (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (s : Finset (AV t (n / 2))) : Prop :=
  (∀ v ∈ s, ValidVertex n L pos v) ∧ ∀ v ∈ s, ∀ u ∈ s, v ≠ u → Compatible v u

/-- The allocation complex `Alloc_int(n, T)` (1.8). -/
noncomputable def alloc (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Finset (AV t (n / 2))) :=
  (Finset.univ : Finset (Finset (AV t (n / 2)))).filter (IsAllocFace n L pos)

/-- `γ(T)`: `1` when `N` is empty, else `0`. -/
noncomputable def gam {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : ℕ := if setN L pos = ∅ then 1 else 0

/-- The facet cardinality `R(T) = k + ⌈p/2⌉ + ⌈q/2⌉ - γ(T)` (2.1), the ceilings as `(p + 1) / 2`, `(q + 1) / 2`. -/
noncomputable def facetCard {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : ℕ :=
  (setE L pos).card + ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 - gam L pos

def Purity : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), OpenA n L pos →
    (∀ s ∈ alloc n L pos, ∃ r ∈ alloc n L pos, s ⊆ r ∧ r.card = facetCard L pos) ∧
    (∀ r ∈ alloc n L pos, r.card ≤ facetCard L pos)

/-- The restriction of a signed partial function `f` to a set `S` of cycles (undefined outside `S`). -/
noncomputable def restr {t : ℕ} (S : Finset (Fin t)) (f : Fin t → Option Bool) : Fin t → Option Bool :=
  fun C => if C ∈ S then f C else none

/-- The extension order: `Ext f g` iff `g` extends `f` (same value wherever `f` is defined). -/
def Ext {t : ℕ} (f g : Fin t → Option Bool) : Prop := ∀ C, f C ≠ none → g C = f C

/-- A maximal chain `f_1 < f_3 < f_5 < ...` of `Sigma_odd(S)` (question 1.9) for a set `S` of cycles: its members `mem j`,
`j < ⌈|S|/2⌉ = (|S| + 1) / 2`, are signed partial functions with domain inside `S` of size `2j + 1`, each extending the earlier
ones (a chain of odd domain sizes that cannot be refined or extended has exactly one member of each odd size up to `|S|`, and
conversely; for `S` empty the chain is empty). -/
structure MaxChainOn {t : ℕ} (S : Finset (Fin t)) where
  mem : Fin ((S.card + 1) / 2) → (Fin t → Option Bool)
  dom_sub : ∀ j, dom (mem j) ⊆ S
  card_dom : ∀ j, (dom (mem j)).card = 2 * j.val + 1
  mono : ∀ i j, i ≤ j → Ext (mem i) (mem j)

/-- the faces of `Alloc` whose left footprint lies in `c_L` (for every left vertex,
`a = 0`, the restriction of its recorded `X`-signs to `P` is a member of `c_L`), whose right footprint lies in `c_R` (for every
right vertex, `b = m + 1`, the restriction of its recorded `Y`-signs to `M` is a member of `c_R`), and whose recorded even signs
agree with `g`, given as `gX C`, `gY C` for the even coordinates `(C, X)`, `(C, Y)`, `C ∈ E` (values off `E` are not used).
Terminal companions are not stored in the vertex type, so they are outside both footprints, as 2.6 requires. -/
noncomputable def piece (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) : Finset (Finset (AV t (n / 2))) :=
  (alloc n L pos).filter (fun s => ∀ v ∈ s,
    (IsLeft (lo v) → restr (setP L pos) (fX v) ∈ Set.range cL.mem) ∧
    (IsRight (n / 2) (hi v) → restr (setM L pos) (fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ setE L pos, fX v C ≠ none → fX v C = some (gX C)) ∧
    (∀ C ∈ setE L pos, fY v C ≠ none → fY v C = some (gY C)))

/-- A facet of the full piece: a face of the piece contained in no other face of the piece. -/
def IsPieceFacet (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (F : Finset (AV t (n / 2))) : Prop :=
  F ∈ piece n L pos cL cR gX gY ∧ ∀ r ∈ piece n L pos cL cR gX gY, F ⊆ r → r = F

def PieceCover : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), OpenA n L pos →
    (∀ s ∈ alloc n L pos, ∃ (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool),
      s ∈ piece n L pos cL cR gX gY) ∧
    (∀ (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool),
      ∀ s ∈ piece n L pos cL cR gX gY, ∃ r ∈ piece n L pos cL cR gX gY, s ⊆ r ∧ r.card = facetCard L pos)

/-- `dom f_1` for `j = 0`, and `dom f_(2j+1) \ dom f_(2j-1)` for `j ≥ 1`; -/
noncomputable def unitOf {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) : Finset (Fin t) :=
  if j.val = 0 then dom (c.mem j)
  else dom (c.mem j) \ dom (c.mem ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩)

/-- `ρ_1` of the chain `c`. -/
def IsFirstUnit {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (U : Finset (Fin t)) : Prop :=
  ∃ j : Fin ((S.card + 1) / 2), j.val = 0 ∧ unitOf c j = U

noncomputable def ordUnits {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) : Finset (Finset (Fin t)) :=
  (Finset.univ.image (unitOf cL)) ∪ (Finset.univ.image (unitOf cR)) ∪ ((setE L pos).image (fun C => {C}))

/-- The guard `G`: -/
noncomputable def guard {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) : Finset (Fin t) :=
  Finset.univ \ (ordUnits L pos cL cR).biUnion id

/-- The labels:  A label is its set of cycles. -/
noncomputable def labels {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) : Finset (Finset (Fin t)) :=
  if setN L pos = ∅ then ordUnits L pos cL cR else insert (guard L pos cL cR) (ordUnits L pos cL cR)

/-- `(w(U) + 1) / 2` for `λ_1` and `ρ_1`, `w(U) / 2` otherwise. -/
noncomputable def ordAdj {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (U : Finset (Fin t)) : ℕ :=
  if IsFirstUnit cL U ∨ IsFirstUnit cR U then (wt L U + 1) / 2 else wt L U / 2

/-- The adjusted weight `a(U)` of a label: -/
noncomputable def adj (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (U : Finset (Fin t)) : ℕ :=
  if U ∈ ordUnits L pos cL cR then ordAdj L pos cL cR U
  else (n / 2 + 1) - ∑ V ∈ ordUnits L pos cL cR, ordAdj L pos cL cR V

/-- `J` is a node strictly inside the node `I` (intervals `(a, b)` of leaf indices, closed): `J ≠ I` and `J ⊆ I`. -/
def Inside (J I : ℕ × ℕ) : Prop := J ≠ I ∧ I.1 ≤ J.1 ∧ J.2 ≤ I.2

/-- The number of children of the node `I` in the rooted plane tree whose non-root internal nodes have the leaf intervals `Fm`
(leaves `0, ..., m + 1`, root interval `(0, m + 1)`): -/
noncomputable def kids (Fm : Finset (ℕ × ℕ)) (I : ℕ × ℕ) : ℕ :=
  (Fm.filter (fun J => Inside J I ∧ ∀ K ∈ Fm, Inside J K → ¬ Inside K I)).card +
  ((Finset.Icc I.1 I.2).filter (fun x => ∀ J ∈ Fm, Inside J I → ¬ (J.1 ≤ x ∧ x ≤ J.2))).card

/-- the internal node with leaf interval `(a, b)`
is the pair `(a, b)`, the root is `(0, m + 1)`; a rooted plane tree with at least two children at every internal node is the same as
such a laminar family and a labelling `lab` of its internal nodes:
likewise on the right; -/
def IsWTree (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (Fm : Finset (ℕ × ℕ)) (lab : ℕ × ℕ → Finset (Fin t)) : Prop :=
  (∀ I ∈ Fm, IsInterval (n / 2) I.1 I.2) ∧
  (∀ I ∈ Fm, ∀ J ∈ Fm, I ≠ J → Lam I.1 I.2 J.1 J.2) ∧
  Set.BijOn lab (↑(insert (0, n / 2 + 1) Fm) : Set (ℕ × ℕ)) (↑(labels L pos cL cR) : Set (Finset (Fin t))) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, kids Fm I = adj n L pos cL cR (lab I) + 1) ∧
  (∀ j, ∀ I ∈ insert (0, n / 2 + 1) Fm, lab I = unitOf cL j → I.1 = 0) ∧
  (∀ i j, i < j → ∀ I ∈ insert (0, n / 2 + 1) Fm, ∀ J ∈ insert (0, n / 2 + 1) Fm,
    lab I = unitOf cL i → lab J = unitOf cL j → Inside I J) ∧
  (∀ j, ∀ I ∈ insert (0, n / 2 + 1) Fm, lab I = unitOf cR j → I.2 = n / 2 + 1) ∧
  (∀ i j, i < j → ∀ I ∈ insert (0, n / 2 + 1) Fm, ∀ J ∈ insert (0, n / 2 + 1) Fm,
    lab I = unitOf cR i → lab J = unitOf cR j → Inside I J) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, IsFirstUnit cL (lab I) → ∀ J ∈ Fm, Inside J I → J.1 ≠ 0) ∧
  ((setP L pos).card = 0 → ∀ J ∈ Fm, J.1 ≠ 0) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, IsFirstUnit cR (lab I) → ∀ J ∈ Fm, Inside J I → J.2 ≠ n / 2 + 1) ∧
  ((setM L pos).card = 0 → ∀ J ∈ Fm, J.2 ≠ n / 2 + 1) ∧
  (setN L pos ≠ ∅ → lab (0, n / 2 + 1) = guard L pos cL cR)

/-- The leaf intervals of a face: the intervals of its vertices. -/
noncomputable def ivs {t m : ℕ} (F : Finset (AV t m)) : Finset (ℕ × ℕ) := F.image (fun v => (lo v, hi v))

/-- the primary set of the vertex on `I` (all cycles
for the root `(0, m + 1)`) less the primary sets of the vertices of `F` strictly inside `I`. -/
noncomputable def resid {t m : ℕ} (F : Finset (AV t m)) (I : ℕ × ℕ) : Finset (Fin t) :=
  (if I = (0, m + 1) then Finset.univ else (F.filter (fun v => (lo v, hi v) = I)).biUnion prim) \
    (F.filter (fun v => Inside (lo v, hi v) I)).biUnion prim

/-- (i) the tree of a facet is such a tree
(in particular every residual is exactly one label); (ii) two facets with the same tree are equal; (iii) every such tree is the
tree of a facet. -/
def ClaimC1 : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool), OpenA n L pos →
    (∀ F, IsPieceFacet n L pos cL cR gX gY F → IsWTree n L pos cL cR (ivs F) (resid F)) ∧
    (∀ F F', IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → ivs F = ivs F' →
      (∀ I ∈ insert (0, n / 2 + 1) (ivs F), resid F I = resid F' I) → F = F') ∧
    (∀ (Fm : Finset (ℕ × ℕ)) (lab : ℕ × ℕ → Finset (Fin t)), IsWTree n L pos cL cR Fm lab →
      ∃ F, IsPieceFacet n L pos cL cR gX gY F ∧ ivs F = Fm ∧ ∀ I ∈ insert (0, n / 2 + 1) Fm, resid F I = lab I)

/-- the formal root `(0, m + 1)` and the intervals of the vertices of `F` (a node is named by
its interval; the intervals of a face are distinct). -/
noncomputable def nodes {t m : ℕ} (F : Finset (AV t m)) : Finset (ℕ × ℕ) := insert (0, m + 1) (ivs F)

/-- `I` is a node, `J` is the interval of a vertex of
`F` strictly inside `I`, and no vertex interval of `F` lies strictly between them. -/
def IsParent {t m : ℕ} (F : Finset (AV t m)) (I J : ℕ × ℕ) : Prop :=
  I ∈ nodes F ∧ J ∈ ivs F ∧ Inside J I ∧ ∀ K ∈ ivs F, Inside J K → ¬ Inside K I

/-- the cells `[c, c + 1]` with `a ≤ c < b`, each named by `c`, that lie in
no vertex interval of `F` strictly inside `I` (the cells of an interval `(a', b')` are `a' ≤ c < b'`). -/
noncomputable def ownCells {t m : ℕ} (F : Finset (AV t m)) (I : ℕ × ℕ) : Finset ℕ :=
  (Finset.Ico I.1 I.2).filter (fun c => ∀ J ∈ ivs F, Inside J I → ¬ (J.1 ≤ c ∧ c < J.2))

/-- The number `s` of own cells of a node; the node has the `s + 1` slots `0, 1, ..., s` (2.1). -/
noncomputable def width {t m : ℕ} (F : Finset (AV t m)) (I : ℕ × ℕ) : ℕ := (ownCells F I).card

/-- the number of own cells of `I` to the left of `J`. -/
noncomputable def slotOf {t m : ℕ} (F : Finset (AV t m)) (I J : ℕ × ℕ) : ℕ := ((ownCells F I).filter (fun c => c < J.1)).card

/-- slot `0` if `I` owns the first cell `[0, 1]`, and the last slot `s` if `I` owns the
last cell `[m, m + 1]`. -/
def Forbidden {t m : ℕ} (F : Finset (AV t m)) (I : ℕ × ℕ) (j : ℕ) : Prop :=
  (j = 0 ∧ 0 ∈ ownCells F I) ∨ (j = width F I ∧ m ∈ ownCells F I)

/-- the rightmost non-forbidden slot if `I` is a right vertex (`I = (a, m + 1)`, `a ≠ 0`),
the leftmost non-forbidden slot otherwise (the root, a block or a left vertex). -/
noncomputable def pref {t m : ℕ} (F : Finset (AV t m)) (I : ℕ × ℕ) : ℕ :=
  if I.2 = m + 1 ∧ I.1 ≠ 0 then sSup {j | j ≤ width F I ∧ ¬ Forbidden F I j}
  else sInf {j | j ≤ width F I ∧ ¬ Forbidden F I j}

/-- `BL` (resp. `BR`) holds the indices `j` of
the marked members `cL.mem j` of `c_L` (resp. `cR.mem j` of `c_R`; index `j` is the member with domain size `2j + 1`, that is
`f_(j+1)`, resp. `h_(j+1)`), `BX` (resp. `BY`) the positive even cycles `C` whose coordinate `(C, X)` (resp. `(C, Y)`) is marked. -/
def IsMarks {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) : Prop :=
  (∀ j ∈ BL, j < ((setP L pos).card + 1) / 2) ∧ (∀ j ∈ BR, j < ((setM L pos).card + 1) / 2) ∧
    BX ⊆ setE L pos ∧ BY ⊆ setE L pos

/-- `Q` is new for the mark set `B` : it records every mark of `B`.  A footprint mark `f` of `c_L` is recorded when a
left end vertex (`a = 0`) has left footprint `f` (the restriction of its `X`-signs to `P`); a mark of `c_R` likewise with right end
vertices (`b = m + 1`) and the `Y`-signs restricted to `M`; an even coordinate `(C, X)` (resp. `(C, Y)`) when some vertex carries an
`X`-sign (resp. `Y`-sign) at `C`. -/
def IsNew (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q : Finset (AV t (n / 2))) : Prop :=
  (∀ j ∈ BL, ∃ hj : j < ((setP L pos).card + 1) / 2,
    ∃ v ∈ Q, IsLeft (lo v) ∧ restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩) ∧
  (∀ j ∈ BR, ∃ hj : j < ((setM L pos).card + 1) / 2,
    ∃ v ∈ Q, IsRight (n / 2) (hi v) ∧ restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩) ∧
  (∀ C ∈ BX, ∃ v ∈ Q, fX v C ≠ none) ∧ (∀ C ∈ BY, ∃ v ∈ Q, fY v C ≠ none)

/-- by length, ties by the fixed index. -/
def CycLt {t : ℕ} (L : Fin t → ℕ) (C D : Fin t) : Prop := L C < L D ∨ (L C = L D ∧ C < D)

/-- `C` is the least member of `S` in the cycle order. -/
def IsLeastCyc {t : ℕ} (L : Fin t → ℕ) (S : Finset (Fin t)) (C : Fin t) : Prop := C ∈ S ∧ ∀ D ∈ S, D ≠ C → CycLt L C D

/-- The position of a positive even cycle `C` among the evens (4.1: the cycle order of 1.6), with the cycle `star` (if any) moved
to the front: `0` for `star`, else one more than the number of positive even cycles before `C`. -/
noncomputable def evPos {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (star : Option (Fin t)) (C : Fin t) : ℕ :=
  if star = some C then 0 else ((setE L pos).filter (fun D => CycLt L D C)).card + 1

/--  Classes: `0` the evens with a marked coordinate; `2` the other evens;  Positions: evens by `evPos` (cycle order, `star`
first); `λ_l < ... < λ_1` and `ρ_r < ... < ρ_1`.  With `star = none` this is the rank of 4.1; with
`star = some C_*` the global rank of 10.7 (`C_*` first inside its class). -/
noncomputable def rankOf {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))
    (U : Finset (Fin t)) : Option (ℕ × ℕ) :=
  if h : ∃ C, C ∈ setE L pos ∧ U = {C} then
    some (if h.choose ∈ BX ∨ h.choose ∈ BY then 0 else 2, evPos L pos star h.choose)
  else if h : ∃ j, unitOf cL j = U then
    some (if ∀ i, h.choose.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3,
      ((setP L pos).card + 1) / 2 - h.choose.val)
  else if h : ∃ j, unitOf cR j = U then
    some (if ∀ i, h.choose.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3,
      ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - h.choose.val)
  else none

/-- The lexicographic order of ranks: class first, then position. -/
def RankLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- both labels (residuals) are ranked (so `I` is not labelled `z`) and the
child's rank is smaller than the parent's. -/
def LiftApplies {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))
    (F : Finset (AV t m)) (I J : ℕ × ℕ) : Prop :=
  ∃ a b, rankOf L pos cL cR BL BR BX BY star (resid F I) = some a ∧
    rankOf L pos cL cR BL BR BX BY star (resid F J) = some b ∧ RankLt b a

def PullApplies {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (F : Finset (AV t m)) (I J : ℕ × ℕ) : Prop :=
  (∃ C, C ∈ setE L pos ∧ resid F J = {C}) ∧ slotOf F I J ≠ pref F I

def NormalAt {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))
    (Q F : Finset (AV t m)) : Prop :=
  ∀ v ∈ F, v ∉ Q → ∀ I, IsParent F I (lo v, hi v) →
    ¬ LiftApplies L pos cL cR BL BR BX BY star F I (lo v, hi v) ∧ ¬ PullApplies L pos F I (lo v, hi v)

/-- the vertices of `F` not in `Q` and inside no vertex of `Q` (their
nearest retained ancestor is the root); with the fixed children (the maximal vertices of `Q`) they make up the root group tree. -/
noncomputable def rootGroup {t m : ℕ} (Q F : Finset (AV t m)) : Finset (AV t m) :=
  F.filter (fun v => v ∉ Q ∧ ∀ q ∈ Q, ¬ Sub (lo q) (hi q) (lo v) (hi v))

def C4R3A : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F F' : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F → Q ⊆ F' →
    IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F → NormalAt L pos cL cR BL BR BX BY none Q F' →
    rootGroup Q F = rootGroup Q F'

/-- the numbers `l'`, `r'` of kept members of `c_L`, `c_R` and the kept positive even cycles `E'`.
If `ne > 0` everything is kept. the first even cycle (cycle order) with neither coordinate
marked; else `λ_l` if `f_l` is unmarked; else `ρ_r` if `h_r` is unmarked. -/
def RootChoice {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (l' r' : ℕ)
    (E' : Finset (Fin t)) : Prop :=
  (setN L pos ≠ ∅ → l' = ((setP L pos).card + 1) / 2 ∧ r' = ((setM L pos).card + 1) / 2 ∧ E' = setE L pos) ∧
  (setN L pos = ∅ →
    (∃ u, IsLeastCyc L ((setE L pos).filter (fun C => C ∉ BX ∧ C ∉ BY)) u ∧
      l' = ((setP L pos).card + 1) / 2 ∧ r' = ((setM L pos).card + 1) / 2 ∧ E' = setE L pos \ {u}) ∨
    ((∀ C ∈ setE L pos, C ∈ BX ∨ C ∈ BY) ∧ 1 ≤ ((setP L pos).card + 1) / 2 ∧
      ((setP L pos).card + 1) / 2 - 1 ∉ BL ∧
      l' = ((setP L pos).card + 1) / 2 - 1 ∧ r' = ((setM L pos).card + 1) / 2 ∧ E' = setE L pos) ∨
    ((∀ C ∈ setE L pos, C ∈ BX ∨ C ∈ BY) ∧ (((setP L pos).card + 1) / 2 = 0 ∨ ((setP L pos).card + 1) / 2 - 1 ∈ BL) ∧
      1 ≤ ((setM L pos).card + 1) / 2 ∧ ((setM L pos).card + 1) / 2 - 1 ∉ BR ∧
      l' = ((setP L pos).card + 1) / 2 ∧ r' = ((setM L pos).card + 1) / 2 - 1 ∧ E' = setE L pos))

/-- The intervals `L(A) = [0, (w(A) + 1) / 2]` and `R(A) = [(n + 1 - w(A)) / 2, m + 1]` of question 1.10 (for odd `w(A)`). -/
def LIv (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (A : Finset (Fin t)) : ℕ × ℕ := (0, (wt L A + 1) / 2)

/-- See `LIv`. -/
def RIv (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (A : Finset (Fin t)) : ℕ × ℕ := ((n + 1 - wt L A) / 2, n / 2 + 1)

/-- `side = true` for a left construction, `false` for a right one; `C_*`; the interval `Aiv` of
the vertex `A` of `F_*` whose residual is `C_*`; and `O`, the vertices of `F_*` not strictly inside `A`, each given by its interval
and primary set (in a full piece the signs of a vertex are fixed by them). a surviving side has a marked
even coordinate of the opposite kind (`Y` for the left side, `X` for the right side); Construction I on that side (the left one if
both qualify) with `C_*` the least such cycle placed last: `A` is the outermost block, `[1, 1 + w(E')/2]` (left) or
`[m - w(E')/2, m]` (right), with primary set `E'`, and `O` is `A`, the kept left vertices `L(dom f_i ∪ E')` (left) or
`L(dom f_i)` (right) and the kept right vertices `R(dom h_i)` (left) or `R(dom h_i ∪ E')` (right). `ne > 0`, no `X`-coordinate marked, some `Y`-coordinate marked and `P` empty, so only the right side survives:
Construction II on the right, `C_*` the least cycle with a marked coordinate, `A` the top right vertex `R(dom h_r ∪ E)` and
`O = {A}`. -/
def Setting107 (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))) : Prop :=
  (∃ l' r' E', RootChoice L pos BL BR BX BY l' r' E' ∧
    ((1 ≤ l' ∧ BY.Nonempty ∧ IsLeastCyc L BY Cstar ∧ Aiv = (1, 1 + wt L E' / 2) ∧
      O = insert (1, 1 + wt L E' / 2, E')
        (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image
            (fun i => ((LIv n L (dom (cL.mem i) ∪ E')).1, (LIv n L (dom (cL.mem i) ∪ E')).2, dom (cL.mem i) ∪ E'))) ∪
         ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image
            (fun i => ((RIv n L (dom (cR.mem i))).1, (RIv n L (dom (cR.mem i))).2, dom (cR.mem i))))))
    ∨
    (¬ (1 ≤ l' ∧ BY.Nonempty) ∧ 1 ≤ r' ∧ BX.Nonempty ∧ IsLeastCyc L BX Cstar ∧ Aiv = (n / 2 - wt L E' / 2, n / 2) ∧
      O = insert (n / 2 - wt L E' / 2, n / 2, E')
        (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image
            (fun i => ((LIv n L (dom (cL.mem i))).1, (LIv n L (dom (cL.mem i))).2, dom (cL.mem i)))) ∪
         ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image
            (fun i => ((RIv n L (dom (cR.mem i) ∪ E')).1, (RIv n L (dom (cR.mem i) ∪ E')).2, dom (cR.mem i) ∪ E')))))))
  ∨
  (setN L pos ≠ ∅ ∧ setP L pos = ∅ ∧ BX = ∅ ∧ BY.Nonempty ∧ IsLeastCyc L BY Cstar ∧
    ∃ jr : Fin (((setM L pos).card + 1) / 2), jr.val + 1 = ((setM L pos).card + 1) / 2 ∧
      Aiv = RIv n L (dom (cR.mem jr) ∪ setE L pos) ∧
      O = {((RIv n L (dom (cR.mem jr) ∪ setE L pos)).1, (RIv n L (dom (cR.mem jr) ∪ setE L pos)).2,
        dom (cR.mem jr) ∪ setE L pos)})

/-- The family `H` of 10.7: the facets of the piece that contain every vertex of `O` (a vertex with each listed interval and
primary set) and in which the residual of the node `A` is `{C_*}`. -/
def InH (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (Cstar : Fin t) (Aiv : ℕ × ℕ) (O : Finset (ℕ × ℕ × Finset (Fin t)))
    (F : Finset (AV t (n / 2))) : Prop :=
  IsPieceFacet n L pos cL cR gX gY F ∧ (∀ s ∈ O, ∃ v ∈ F, (lo v, hi v, prim v) = s) ∧ resid F Aiv = {Cstar}

/-- two completions of a new face that are both normal at it are equal; (Hb) the
statement (H-b) in its normal-completion form: every completion of a new face `Q` of a member of `H` that is normal at `Q` for the
global rank lies in `H` (with (U) and the existence of a normal completion (5.5) this says that the normal completion `N(Q)`
lies in `H`). -/
def C14R5A : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))),
    OpenA n L pos → IsMarks L pos BL BR BX BY → Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O →
    (∀ Q F F' : Finset (AV t (n / 2)), IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' →
      Q ⊆ F → Q ⊆ F' → IsNew n L pos cL cR BL BR BX BY Q →
      NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F → NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F' → F = F') ∧
    (∀ Q F F' : Finset (AV t (n / 2)), InH n L pos cL cR gX gY Cstar Aiv O F → Q ⊆ F → IsNew n L pos cL cR BL BR BX BY Q →
      IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F' → NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F' →
      InH n L pos cL cR gX gY Cstar Aiv O F')

def C4UNIQ : Prop := ClaimC1 → C4R3A

def C14HB : Prop := ClaimC1 → C14R5A

/-- two children of a node are separated by an own cell of the node. -/
noncomputable def slotKids {t m : ℕ} (F : Finset (AV t m)) (I : ℕ × ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range (width F I + 1)).flatMap (fun j =>
    if ∀ J, IsParent F I J → slotOf F I J ≠ j then [none]
    else ((ivs F).filter (fun J => IsParent F I J ∧ slotOf F I J = j)).toList.map some)

/-- the number of nodes
of the subtree of the child of `I` in slot `pf F I` (the vertex intervals of `F` inside or equal to that child), `0` if that slot
is empty. -/
noncomputable def prefSize {t m : ℕ} (F : Finset (AV t m)) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (I : ℕ × ℕ) : ℕ :=
  ((ivs F).filter (fun K => ∃ J, IsParent F I J ∧ slotOf F I J = pf F I ∧ J.1 ≤ K.1 ∧ K.2 ≤ J.2)).card

/-- The rank token of a pair-valued rank (4.1, 10.7: `rankOf`): `[1, class, position]` for a ranked label, `[0, 0, 0]` for the
neutral label `z` (never compared: it is always the root). -/
def rkTok2 {t : ℕ} (r : Finset (Fin t) → Option (ℕ × ℕ)) (U : Finset (Fin t)) : List ℕ :=
  match r U with
  | some p => [1, p.1, p.2]
  | none => [0, 0, 0]

/-- The rank token of a number-valued rank (the adapted ranks of 10.4 and 10.6): `[1, rank]` for a ranked label, `[0, 0]` for
`z`. -/
def rkTok1 {t : ℕ} (r : Finset (Fin t) → Option ℕ) (U : Finset (Fin t)) : List ℕ :=
  match r U with
  | some a => [1, a]
  | none => [0, 0]

/-- A slot entry: -/
def slotItem (c : ℕ × ℕ → List ℕ) (o : Option (ℕ × ℕ)) : List ℕ :=
  match o with
  | none => [0]
  | some J => c J

noncomputable def codeAux {t m : ℕ} (F : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ)
    (pf : Finset (AV t m) → ℕ × ℕ → ℕ) : ℕ → ℕ × ℕ → List ℕ
  | 0, _ => []
  | f + 1, I =>
    1 :: (rk (resid F I) ++ ((m + 2) * (m + 2) - prefSize F pf I) :: (slotKids F I).length ::
      (slotKids F I).flatMap (fun o => match o with
        | none => [0]
        | some J => codeAux F rk pf f J))

/-- The KEY of a face `F` (4.4): `key(F) := code(root of tau(F))`, the root being `(0, m + 1)`; -/
noncomputable def keyL57 {t m : ℕ} (F : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ)
    (pf : Finset (AV t m) → ℕ × ℕ → ℕ) : List ℕ :=
  codeAux F rk pf (m + 2) (0, m + 1)

/-- The vertex intervals of `F` are proper (`a < b`), as for every face of a piece. -/
def ProperIvs {t m : ℕ} (F : Finset (AV t m)) : Prop := ∀ J ∈ ivs F, J.1 < J.2

/-- on a face with proper intervals, the code of a node `I` is the same for every fuel larger than
`I.2 - I.1`; in particular `keyL57` is the code of the root with any fuel larger than `m + 1`. -/
def KeyFuel : Prop :=
  ∀ (t m : ℕ) (F : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (I : ℕ × ℕ) (f f' : ℕ),
    ProperIvs F → I.2 - I.1 < f → I.2 - I.1 < f' → codeAux F rk pf f I = codeAux F rk pf f' I

/-- for a rank token of fixed length, if the code of `I` in `F` followed by
`s` equals the code of `I'` in `F'` followed by `s'` (fuel enough on both sides), then the two codes are equal and `s = s'`. -/
def KeyPrefixFree : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (k : ℕ)
    (I I' : ℕ × ℕ) (f f' : ℕ) (s s' : List ℕ),
    (∀ U, (rk U).length = k) → ProperIvs F → ProperIvs F' → I.2 - I.1 < f → I'.2 - I'.1 < f' →
    codeAux F rk pf f I ++ s = codeAux F' rk pf f' I' ++ s' →
    codeAux F rk pf f I = codeAux F' rk pf f' I' ∧ s = s'

/-- equal codes have equal rank tokens, equal
preferred-slot sizes, the same number of slot entries and equal slot entries, slot by slot. -/
def KeyDecode : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (k : ℕ)
    (I I' : ℕ × ℕ) (f f' : ℕ),
    (∀ U, (rk U).length = k) → ProperIvs F → ProperIvs F' → I.2 - I.1 < f + 1 → I'.2 - I'.1 < f' + 1 →
    codeAux F rk pf (f + 1) I = codeAux F' rk pf (f' + 1) I' →
    rk (resid F I) = rk (resid F' I') ∧ prefSize F pf I = prefSize F' pf I' ∧
      (slotKids F I).map (slotItem (codeAux F rk pf f)) = (slotKids F' I').map (slotItem (codeAux F' rk pf f'))

/-- a smaller rank token gives a smaller code. -/
def KeyRankDesc : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (k : ℕ)
    (I I' : ℕ × ℕ) (f f' : ℕ),
    (∀ U, (rk U).length = k) → rk (resid F' I') < rk (resid F I) →
    codeAux F' rk pf (f' + 1) I' < codeAux F rk pf (f + 1) I

/-- the same rank token and a larger preferred-slot subtree give a
smaller code. -/
def KeyPrefDesc : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ)
    (I I' : ℕ × ℕ) (f f' : ℕ),
    rk (resid F' I') = rk (resid F I) → prefSize F pf I < prefSize F' pf I' →
    codeAux F' rk pf (f' + 1) I' < codeAux F rk pf (f + 1) I

/-- an ancestor keeps its label, its preferred-slot size and every child code but the one leading to
the changed node): with the same rank token, preferred-slot size and number of slot entries, if the slot entries agree before
some slot and there the entry of `F'` is smaller, then the code of `F'` is smaller (fuel enough on both sides). -/
def KeyCtxDesc : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (k : ℕ)
    (I I' : ℕ × ℕ) (f f' : ℕ) (A B B' : List (List ℕ)) (x x' : List ℕ),
    (∀ U, (rk U).length = k) → ProperIvs F → ProperIvs F' → I.2 - I.1 < f + 1 → I'.2 - I'.1 < f' + 1 →
    rk (resid F' I') = rk (resid F I) → prefSize F' pf I' = prefSize F pf I →
    (slotKids F' I').length = (slotKids F I).length →
    (slotKids F I).map (slotItem (codeAux F rk pf f)) = A ++ x :: B →
    (slotKids F' I').map (slotItem (codeAux F' rk pf f')) = A ++ x' :: B' →
    x' < x →
    codeAux F' rk pf (f' + 1) I' < codeAux F rk pf (f + 1) I

/-- `rkTok2` has length `3` and orders ranked labels by `RankLt`; `rkTok1` has
length `2` and orders ranked labels by `<`. -/
def KeyTok : Prop :=
  ∀ (t : ℕ), (∀ (r : Finset (Fin t) → Option (ℕ × ℕ)) (U : Finset (Fin t)), (rkTok2 r U).length = 3) ∧
    (∀ (r : Finset (Fin t) → Option ℕ) (U : Finset (Fin t)), (rkTok1 r U).length = 2) ∧
    (∀ (r : Finset (Fin t) → Option (ℕ × ℕ)) (U V : Finset (Fin t)) (a b : ℕ × ℕ), r U = some a → r V = some b →
      (rkTok2 r U < rkTok2 r V ↔ RankLt a b)) ∧
    (∀ (r : Finset (Fin t) → Option ℕ) (U V : Finset (Fin t)) (a b : ℕ), r U = some a → r V = some b →
      (rkTok1 r U < rkTok1 r V ↔ a < b))

def LaminarIvs {t m : ℕ} (F : Finset (AV t m)) : Prop := ∀ I ∈ ivs F, ∀ J ∈ ivs F, I ≠ J → Lam I.1 I.2 J.1 J.2

/-- the code of a node `I` depends only on whether `I` is a node, on the vertex intervals strictly inside `I`, and
on the labels (residuals) and preferred slots at `I` and at the vertex intervals strictly inside `I`. -/
def KeyLocal : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (I : ℕ × ℕ) (f : ℕ),
    (I ∈ nodes F ↔ I ∈ nodes F') → (∀ K, Inside K I → (K ∈ ivs F ↔ K ∈ ivs F')) →
    resid F I = resid F' I → pf F I = pf F' I →
    (∀ K ∈ ivs F, Inside K I → resid F K = resid F' K ∧ pf F K = pf F' K) →
    codeAux F rk pf f I = codeAux F' rk pf f I

/-- every proper ancestor of the changed node keeps its label, its preferred-slot size and every
child code but the one leading to the changed node): let `P` be a vertex interval of both faces `F`, `F'` (proper, laminar
intervals), with the same vertex intervals outside the strict interior of `P`, the same labels and preferred slots at every node of
`F` outside the closed subtree of `P`, and the same number of vertex intervals strictly inside `P`; if the code of `P` in `F'` is
smaller than in `F`, then the key of `F'` is smaller than the key of `F`. -/
def KeyLift : Prop :=
  ∀ (t m : ℕ) (F F' : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (k : ℕ)
    (P : ℕ × ℕ) (f : ℕ),
    (∀ U, (rk U).length = k) → ProperIvs F → ProperIvs F' → LaminarIvs F → LaminarIvs F' →
    P ∈ ivs F → P ∈ ivs F' →
    (∀ K, ¬ Inside K P → (K ∈ ivs F ↔ K ∈ ivs F')) →
    (∀ K ∈ nodes F, ¬ Inside K P → K ≠ P → resid F K = resid F' K ∧ pf F K = pf F' K) →
    ((ivs F').filter (fun K => Inside K P)).card = ((ivs F).filter (fun K => Inside K P)).card →
    P.2 - P.1 < f →
    codeAux F' rk pf f P < codeAux F rk pf f P →
    keyL57 F' rk pf < keyL57 F rk pf

def KEYAST : Prop :=
  KeyFuel ∧ KeyPrefixFree ∧ KeyDecode ∧ KeyRankDesc ∧ KeyPrefDesc ∧ KeyCtxDesc ∧ KeyTok ∧ KeyLocal ∧ KeyLift

/-- `Q` is a face of the full piece `X(c_L, c_R, g)` that
misses some mark of `B` (it is not new for `B`). -/
def InYB (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q : Finset (AV t (n / 2))) : Prop :=
  Q ∈ piece n L pos cL cR gX gY ∧ ¬ IsNew n L pos cL cR BL BR BX BY Q

/-- a facet of the piece that records every mark of `B`. -/
def IsNewFacet (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t))
    (F : Finset (AV t (n / 2))) : Prop :=
  IsPieceFacet n L pos cL cR gX gY F ∧ IsNew n L pos cL cR BL BR BX BY F

/-- `Q` lies in `W(F)` (8.1: `W_t = Y_B ∪ 2^(F_1) ∪ ... ∪ 2^(F_(t-1))` for `F = F_t` in the key order): `Q` is in `Y_B`, or `Q` is a
face of a new facet whose key is smaller than the key of `F`. -/
def InEarlier (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t))
    (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t (n / 2)) → ℕ × ℕ → ℕ) (F Q : Finset (AV t (n / 2))) : Prop :=
  InYB n L pos cL cR gX gY BL BR BX BY Q ∨
    ∃ F', IsNewFacet n L pos cL cR gX gY BL BR BX BY F' ∧ keyL57 F' rk pf < keyL57 F rk pf ∧ Q ⊆ F'

/-- the complex `2^F ∩ W(F)` is pure of dimension `d - 1` (every face of `F` in
`W(F)` lies in a ridge `F \ {x}` of `F` in `W(F)`, `x ∉ Q`), and it is non-empty (contains the empty face) unless `F` is the first
new facet and `B` is empty. -/
def ShellStep (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t))
    (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t (n / 2)) → ℕ × ℕ → ℕ) (F : Finset (AV t (n / 2))) : Prop :=
  (∀ Q ⊆ F, InEarlier n L pos cL cR gX gY BL BR BX BY rk pf F Q →
    ∃ x ∈ F, x ∉ Q ∧ InEarlier n L pos cL cR gX gY BL BR BX BY rk pf F (F.erase x)) ∧
  ((BL.Nonempty ∨ BR.Nonempty ∨ BX.Nonempty ∨ BY.Nonempty ∨
      ∃ F', IsNewFacet n L pos cL cR gX gY BL BR BX BY F' ∧ keyL57 F' rk pf < keyL57 F rk pf) →
    InEarlier n L pos cL cR gX gY BL BR BX BY rk pf F ∅)

/-- every new facet
passes the shelling step; the new facets are listed in increasing key. -/
def KeyRelShelling (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t))
    (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t (n / 2)) → ℕ × ℕ → ℕ) : Prop :=
  ∀ F, IsNewFacet n L pos cL cR gX gY BL BR BX BY F → ShellStep n L pos cL cR gX gY BL BR BX BY rk pf F

/-- `F` is new and every
other new facet has a larger key. -/
def LeastNewFacet (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t))
    (rk : Finset (Fin t) → List ℕ) (pf : Finset (AV t (n / 2)) → ℕ × ℕ → ℕ) (F : Finset (AV t (n / 2))) : Prop :=
  IsNewFacet n L pos cL cR gX gY BL BR BX BY F ∧
    ∀ F', IsNewFacet n L pos cL cR gX gY BL BR BX BY F' → F' ≠ F → keyL57 F rk pf < keyL57 F' rk pf

def C5REL : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    KeyRelShelling n L pos cL cR gX gY BL BR BX BY (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref

def RELSHELL : Prop := Purity → PieceCover → ClaimC1 → C5REL

def RSMove : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsNewFacet n L pos cL cR gX gY BL BR BX BY F → Q ⊆ F → ¬ NormalAt L pos cL cR BL BR BX BY none Q F →
    ∃ (F' : Finset (AV t (n / 2))) (x : AV t (n / 2)), IsPieceFacet n L pos cL cR gX gY F' ∧ x ∈ F ∧ x ∉ Q ∧
      F.erase x ⊆ F' ∧
      keyL57 F' (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref < keyL57 F (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref

/-- **RSMark** (the mark lemma 7.2): `F \ {x}` is not new (it lies in `Y_B`). -/
def RSMark : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsNewFacet n L pos cL cR gX gY BL BR BX BY F → Q ⊆ F → ¬ IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F →
    ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x)

/-- **RSUniq** (6.3, uniqueness): -/
def RSUniq : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F F' : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F → Q ⊆ F' →
    IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F → NormalAt L pos cL cR BL BR BX BY none Q F' → F = F'

def RELRED : Prop := RSMove → RSMark → RSUniq → C5REL

/-- from the named inputs `Purity`, `PieceCover` and `ClaimC1` (the tree bijection), the move statement 5.3 (`RSMove`): -/
def RSMOVE : Prop := Purity → PieceCover → ClaimC1 → RSMove

/-- **MoveFacet** (the facet-level move construction of 5.1-5.2 with the locality facts of 5.4): `F'` keeps every vertex of `F` but `v`; the vertex intervals of `F'` are those of
`F` with `J` replaced by `J'` (`J'` not among the others); every node `K` of `F` outside the closed subtree of `I` keeps its label
(residual) and its own cells; -/
def MoveFacet : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (F : Finset (AV t (n / 2))) (v : AV t (n / 2))
    (I : ℕ × ℕ),
    OpenA n L pos → IsMarks L pos BL BR BX BY → IsPieceFacet n L pos cL cR gX gY F → v ∈ F →
    IsParent F I (lo v, hi v) →
    (LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∨ PullApplies L pos F I (lo v, hi v)) →
    ∃ (F' : Finset (AV t (n / 2))) (J' : ℕ × ℕ), IsPieceFacet n L pos cL cR gX gY F' ∧ F.erase v ⊆ F' ∧
      ivs F' = insert J' ((ivs F).erase (lo v, hi v)) ∧ J' ∉ (ivs F).erase (lo v, hi v) ∧ Inside J' I ∧
      (∀ K ∈ nodes F, K ≠ I → ¬ Inside K I → resid F' K = resid F K ∧ ownCells F' K = ownCells F K) ∧
      ((LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∧ resid F' I = resid F (lo v, hi v)) ∨
        (PullApplies L pos F I (lo v, hi v) ∧ resid F' I = resid F I ∧ prefSize F pref I < prefSize F' pref I))

def MOVEF : Prop := Purity → PieceCover → ClaimC1 → MoveFacet

def RSMVRED : Prop := MOVEF → RSMOVE

/-- **MoveTree** (the tree side of the moves 5.1-5.2): every node of `F` other than `I` and `J` keeps its
label; every kept vertex interval keeps the set of labels of its closed subtree; -/
def MoveTree : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (F : Finset (AV t (n / 2))) (v : AV t (n / 2))
    (I : ℕ × ℕ),
    OpenA n L pos → IsMarks L pos BL BR BX BY → IsPieceFacet n L pos cL cR gX gY F → v ∈ F →
    IsParent F I (lo v, hi v) →
    (LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∨ PullApplies L pos F I (lo v, hi v)) →
    ∃ (J' : ℕ × ℕ) (lab' : ℕ × ℕ → Finset (Fin t)),
      IsWTree n L pos cL cR (insert J' ((ivs F).erase (lo v, hi v))) lab' ∧
      J' ∉ (ivs F).erase (lo v, hi v) ∧ Inside J' I ∧
      (∀ K ∈ nodes F, K ≠ I → K ≠ (lo v, hi v) → lab' K = resid F K) ∧
      (∀ K ∈ (ivs F).erase (lo v, hi v), ∀ C : Fin t,
        (∃ K0 ∈ ivs F, Sub K.1 K.2 K0.1 K0.2 ∧ C ∈ resid F K0) ↔
          (∃ K0 ∈ insert J' ((ivs F).erase (lo v, hi v)), Sub K.1 K.2 K0.1 K0.2 ∧ C ∈ lab' K0)) ∧
      ((LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∧ lab' I = resid F (lo v, hi v)) ∨
        (PullApplies L pos F I (lo v, hi v) ∧ lab' I = resid F I ∧
          ∀ G : Finset (AV t (n / 2)), ivs G = insert J' ((ivs F).erase (lo v, hi v)) →
            prefSize F pref I < prefSize G pref I))

def MOVET : Prop := Purity → PieceCover → ClaimC1 → MoveTree

def RSMVTR : Prop := (MOVET → MOVEF) ∧ (MOVET → RSMOVE)

def MOVETREE : Prop := Purity → PieceCover → ClaimC1 → MoveTree

/-- for the family without the
child `J` these are the cells of the contracted node `w` of the edge `I → J` (5.1-5.2: the w-cells). -/
noncomputable def ownT (T : Finset (ℕ × ℕ)) (I : ℕ × ℕ) : Finset ℕ :=
  (Finset.Ico I.1 I.2).filter (fun c => ∀ J ∈ T, Inside J I → ¬ (J.1 ≤ c ∧ c < J.2))

/-- The `k`-th member of a finite set of naturals in increasing order (`0` off range). -/
noncomputable def wf (W : Finset ℕ) (k : ℕ) : ℕ := if h : k < W.card then W.orderEmbOfFin rfl ⟨k, h⟩ else 0

/-- from the left end of w-slot `i` (the leaf after the w-cell of index `i - 1`, or `I.1`) to the right end of w-slot `i + sb`
(the left leaf of the w-cell of index `i + sb`, or `I.2`). -/
noncomputable def newIv (I : ℕ × ℕ) (W : Finset ℕ) (i sb : ℕ) : ℕ × ℕ :=
  (if i = 0 then I.1 else wf W (i - 1) + 1, if i + sb = W.card then I.2 else wf W (i + sb))

/-- The node of the old tree whose label a node of the re-split family carries: `p` at the outer node `I`, `q` at the new inner
interval `N`, itself elsewhere. -/
noncomputable def src (I N p q K : ℕ × ℕ) : ℕ × ℕ := if K = I then p else if K = N then q else K

noncomputable def swapLab {α : Type*} (lab : ℕ × ℕ → α) (I N p q : ℕ × ℕ) : ℕ × ℕ → α := fun K => lab (src I N p q K)

def WTail (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (Fm : Finset (ℕ × ℕ)) (lab : ℕ × ℕ → Finset (Fin t)) : Prop :=
  (∀ j, ∀ I ∈ insert (0, n / 2 + 1) Fm, lab I = unitOf cL j → I.1 = 0) ∧
  (∀ i j, i < j → ∀ I ∈ insert (0, n / 2 + 1) Fm, ∀ J ∈ insert (0, n / 2 + 1) Fm,
    lab I = unitOf cL i → lab J = unitOf cL j → Inside I J) ∧
  (∀ j, ∀ I ∈ insert (0, n / 2 + 1) Fm, lab I = unitOf cR j → I.2 = n / 2 + 1) ∧
  (∀ i j, i < j → ∀ I ∈ insert (0, n / 2 + 1) Fm, ∀ J ∈ insert (0, n / 2 + 1) Fm,
    lab I = unitOf cR i → lab J = unitOf cR j → Inside I J) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, IsFirstUnit cL (lab I) → ∀ J ∈ Fm, Inside J I → J.1 ≠ 0) ∧
  ((setP L pos).card = 0 → ∀ J ∈ Fm, J.1 ≠ 0) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, IsFirstUnit cR (lab I) → ∀ J ∈ Fm, Inside J I → J.2 ≠ n / 2 + 1) ∧
  ((setM L pos).card = 0 → ∀ J ∈ Fm, J.2 ≠ n / 2 + 1) ∧
  (setN L pos ≠ ∅ → lab (0, n / 2 + 1) = guard L pos cL cR)

/-- outer label from `J`, inner from `I`; -/
def MTRest : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (F : Finset (AV t (n / 2))) (v : AV t (n / 2))
    (I : ℕ × ℕ),
    OpenA n L pos → IsMarks L pos BL BR BX BY → IsPieceFacet n L pos cL cR gX gY F → v ∈ F →
    IsParent F I (lo v, hi v) →
    (LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∨ PullApplies L pos F I (lo v, hi v)) →
    ∃ (p q : ℕ × ℕ) (i : ℕ),
      ((p = (lo v, hi v) ∧ q = I ∧ LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v)) ∨
        (p = I ∧ q = (lo v, hi v) ∧ PullApplies L pos F I (lo v, hi v))) ∧
      i + adj n L pos cL cR (resid F q) ≤ adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F (lo v, hi v)) ∧
      WTail n L pos cL cR
        (insert (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F q)))
          ((ivs F).erase (lo v, hi v)))
        (swapLab (resid F) I
          (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F q))) p q) ∧
      (p = I → ∀ G : Finset (AV t (n / 2)),
        ivs G = insert (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F q)))
          ((ivs F).erase (lo v, hi v)) →
        prefSize F pref I < prefSize G pref I)

/-- The remaining clauses of MoveTree from the named inputs. -/
def MTREST : Prop := Purity → PieceCover → ClaimC1 → MTRest

def MTRED : Prop := MTREST → MOVETREE

/-- **PullTail** (5.2, the spine conjuncts): -/
def PullTail : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (F : Finset (AV t (n / 2))) (v : AV t (n / 2)) (I : ℕ × ℕ),
    OpenA n L pos → IsPieceFacet n L pos cL cR gX gY F → v ∈ F → IsParent F I (lo v, hi v) →
    PullApplies L pos F I (lo v, hi v) →
    pref F I + adj n L pos cL cR (resid F (lo v, hi v)) ≤
        adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F (lo v, hi v)) ∧
      WTail n L pos cL cR
        (insert (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) (pref F I) (adj n L pos cL cR (resid F (lo v, hi v))))
          ((ivs F).erase (lo v, hi v)))
        (swapLab (resid F) I
          (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) (pref F I) (adj n L pos cL cR (resid F (lo v, hi v))))
          I (lo v, hi v))

/-- **PullGrow** (5.2, 5.4, the growth): with the same input and the same re-split interval `J'` at index `pref F I`, in every
face `G` whose vertex intervals are those of `F` with `J` replaced by `J'`, the preferred-slot subtree of `I` has more nodes than
in `F`. -/
def PullGrow : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (F : Finset (AV t (n / 2))) (v : AV t (n / 2)) (I : ℕ × ℕ),
    OpenA n L pos → IsPieceFacet n L pos cL cR gX gY F → v ∈ F → IsParent F I (lo v, hi v) →
    PullApplies L pos F I (lo v, hi v) →
    ∀ G : Finset (AV t (n / 2)),
      ivs G = insert (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) (pref F I) (adj n L pos cL cR (resid F (lo v, hi v))))
        ((ivs F).erase (lo v, hi v)) →
      prefSize F pref I < prefSize G pref I

/-- **LiftTail** (5.1, the spine conjuncts): -/
def LiftTail : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (F : Finset (AV t (n / 2))) (v : AV t (n / 2))
    (I : ℕ × ℕ),
    OpenA n L pos → IsMarks L pos BL BR BX BY → IsPieceFacet n L pos cL cR gX gY F → v ∈ F →
    IsParent F I (lo v, hi v) → LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) →
    ∃ i : ℕ, i + adj n L pos cL cR (resid F I) ≤
        adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F (lo v, hi v)) ∧
      WTail n L pos cL cR
        (insert (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F I)))
          ((ivs F).erase (lo v, hi v)))
        (swapLab (resid F) I
          (newIv I (ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F I)))
          (lo v, hi v) I)

def PULLTAIL : Prop := Purity → PieceCover → ClaimC1 → PullTail

def PULLGROW : Prop := Purity → PieceCover → ClaimC1 → PullGrow

def LIFTTAIL : Prop := Purity → PieceCover → ClaimC1 → LiftTail

def MTSPLIT : Prop := PULLTAIL → PULLGROW → LIFTTAIL → MTREST

def TREEBIJ : Prop := Purity → PieceCover → ClaimC1

def RELSHPC : Prop := Purity → PieceCover → C5REL

/-- **PCi** (2.6(i), first half; cover): The text is the
first conjunct of `PieceCover`, byte for byte. -/
def PCCover : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), OpenA n L pos →
    (∀ s ∈ alloc n L pos, ∃ (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool),
      s ∈ piece n L pos cL cR gX gY)

/-- **PCii** (2.6(i), second half; piece purity): every face of a full piece lies in a face of the same piece with `R(T)`
vertices. The text is the second conjunct of `PieceCover`, byte for byte. -/
def PCPure : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), OpenA n L pos →
    (∀ (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool),
      ∀ s ∈ piece n L pos cL cR gX gY, ∃ r ∈ piece n L pos cL cR gX gY, s ⊆ r ∧ r.card = facetCard L pos)

/-- every face of `Alloc` has at most `R(T)` vertices. The text is the second conjunct of
`Purity`, byte for byte. -/
def Bound23 : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), OpenA n L pos →
    (∀ r ∈ alloc n L pos, r.card ≤ facetCard L pos)

/-- the cover half of PieceCover, closed. -/
def PCI : Prop := PCCover

/-- the bound (2.3), closed. -/
def P23 : Prop := Bound23

/-- PieceCover is its two halves. -/
def PCRED : Prop := PCCover → PCPure → PieceCover

/-- Purity from PieceCover ((2.2) = cover then piece purity) and the bound (2.3). -/
def PURRED : Prop := PieceCover → Bound23 → Purity

/-- the named input `PieceCover`, closed. -/
def PIECECOVER : Prop := PieceCover

/-- the named input `Purity`, closed. -/
def PURITY : Prop := Purity

def PCPC : Prop := PCPure → PieceCover

def PURPC : Prop := PCPure → Purity

def C5PC : Prop := PCPure → C5REL

end AST

namespace GLU

open F1

/- Decidability is classical (the definitions are not meant to be evaluated). -/
open Classical

/-- `r` is a strict total order on the elements satisfying `S`: irreflexive, transitive, and any two distinct elements are
comparable. -/
def IsStrictTotalOn {α : Type*} (S : α → Prop) (r : α → α → Prop) : Prop :=
  (∀ a, S a → ¬ r a a) ∧
  (∀ a b c, S a → S b → S c → r a b → r b c → r a c) ∧
  (∀ a b, S a → S b → a ≠ b → r a b ∨ r b a)

/-- a strict total order `lt` on the facets such that, for every facet `F`, every face `Q ⊆ F`
lying in a facet earlier than `F` lies in a ridge `F \ {x}`, `x ∈ F \ Q`, that lies in a facet earlier than `F`. -/
def IsShelling {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (lt : Finset V → Finset V → Prop) : Prop :=
  IsStrictTotalOn (fun F => F ∈ facets Δ) lt ∧
  ∀ F ∈ facets Δ, ∀ Q : Finset V, Q ⊆ F → (∃ F' ∈ facets Δ, lt F' F ∧ Q ⊆ F') →
    ∃ x ∈ F, x ∉ Q ∧ ∃ F' ∈ facets Δ, lt F' F ∧ F.erase x ⊆ F'

/-- shellable implies Cohen-Macaulay over `ℤ`): a finite simplicial complex whose facets all have
`d + 1` vertices and which has a shelling is Cohen-Macaulay over `ℤ` (Reisner's condition with integer coefficients, for every
face, the empty face included). -/
def SHELLCM : Prop :=
  ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)) (lt : Finset V → Finset V → Prop) (d : ℕ),
    IsComplex Δ → (∀ F ∈ facets Δ, F.card = d + 1) → IsShelling Δ lt → IsCM Δ

/-- a face of `X j` contained in no other face of `X j`, and new (`nw j F`). -/
def IsNewFacetOf {V : Type*} {ι : Type*} (X : ι → Finset (Finset V)) (nw : ι → Finset V → Prop) (j : ι)
    (F : Finset V) : Prop :=
  (F ∈ X j ∧ ∀ r ∈ X j, F ⊆ r → r = F) ∧ nw j F

/-- `Q` lies in `W(F)` (2.3) for the new facet `F` of the piece `X j`: `Q` is a face of `X j` that is not new, or `Q` lies in a
new facet of `X j` earlier than `F` in the local order `llt j`. -/
def InW {V : Type*} {ι : Type*} (X : ι → Finset (Finset V)) (nw : ι → Finset V → Prop)
    (llt : ι → Finset V → Finset V → Prop) (j : ι) (F Q : Finset V) : Prop :=
  (Q ∈ X j ∧ ¬ nw j Q) ∨ ∃ F', IsNewFacetOf X nw j F' ∧ llt j F' F ∧ Q ⊆ F'

/-- concatenation of relative shellings: for a complex `Δ` that is pure of facet size `d + 1`, an
ordered cover by subcomplexes `X j` (`j ∈ J`, strict total order `plt`) each pure of facet size `d + 1`, new-face predicates `nw j`
whose non-new faces of `X j` are exactly the faces of `X j` lying in an earlier piece, and local strict total orders `llt j` on the
new facets of `X j` that are relative shellings, the concatenation is a shelling of `Δ`. -/
def CONCAT : Prop :=
  ∀ (V : Type) [LinearOrder V] (ι : Type) (Δ : Finset (Finset V)) (d : ℕ) (J : Finset ι) (X : ι → Finset (Finset V))
    (plt : ι → ι → Prop) (nw : ι → Finset V → Prop) (llt : ι → Finset V → Finset V → Prop),
    IsComplex Δ →
    (∀ s ∈ Δ, ∃ r ∈ Δ, s ⊆ r ∧ r.card = d + 1) →
    (∀ r ∈ Δ, r.card ≤ d + 1) →
    (∀ s ∈ Δ, ∃ j ∈ J, s ∈ X j) →
    (∀ j ∈ J, ∀ s ∈ X j, s ∈ Δ ∧ ∀ q : Finset V, q ⊆ s → q ∈ X j) →
    (∀ j ∈ J, ∀ s ∈ X j, ∃ r ∈ X j, s ⊆ r ∧ r.card = d + 1) →
    IsStrictTotalOn (fun j => j ∈ J) plt →
    (∀ j ∈ J, ∀ Q ∈ X j, (¬ nw j Q ↔ ∃ i ∈ J, plt i j ∧ Q ∈ X i)) →
    (∀ j ∈ J, IsStrictTotalOn (IsNewFacetOf X nw j) (llt j)) →
    (∀ j ∈ J, ∀ F, IsNewFacetOf X nw j F → ∀ Q : Finset V, Q ⊆ F → InW X nw llt j F Q →
      ∃ x ∈ F, x ∉ Q ∧ InW X nw llt j F (F.erase x)) →
    ∃ lt : Finset V → Finset V → Prop, IsShelling Δ lt

end GLU

namespace GLUA

open F1

open Classical

/-- `lt` is a strict total order on the maximal chains of `Sigma_odd(S)` and a shelling
of the chain complex: a set `A` of members of `c` lying in an earlier chain misses a member `c.mem j` of `c` whose deletion (the
other members of `c`) lies in an earlier chain. -/
def ChainShelling {t : ℕ} (S : Finset (Fin t)) (lt : AST.MaxChainOn S → AST.MaxChainOn S → Prop) : Prop :=
  GLU.IsStrictTotalOn (fun _ => True) lt ∧
  ∀ (c : AST.MaxChainOn S) (A : Set (Fin t → Option Bool)), A ⊆ Set.range c.mem →
    (∃ c', lt c' c ∧ A ⊆ Set.range c'.mem) →
    ∃ j, c.mem j ∉ A ∧ ∃ c', lt c' c ∧ ∀ i, i ≠ j → c.mem i ∈ Set.range c'.mem

/-- for every finite set `S` of cycles the maximal chains of `Sigma_odd(S)` have a shelling order. -/
def CHAINSH : Prop := ∀ (t : ℕ) (S : Finset (Fin t)), ∃ lt, ChainShelling S lt

def KEYINJ : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : AST.MaxChainOn (AST.setP L pos))
    (cR : AST.MaxChainOn (AST.setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t))
    (F F' : Finset (AST.AV t (n / 2))),
    AST.OpenA n L pos → AST.IsMarks L pos BL BR BX BY →
    AST.IsNewFacet n L pos cL cR gX gY BL BR BX BY F → AST.IsNewFacet n L pos cL cR gX gY BL BR BX BY F' →
    AST.keyL57 F (AST.rkTok2 (AST.rankOf L pos cL cR BL BR BX BY none)) AST.pref =
      AST.keyL57 F' (AST.rkTok2 (AST.rankOf L pos cL cR BL BR BX BY none)) AST.pref → F = F'

def OPENACM : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AI.AV t (n / 2))],
    AI.OpenA n L pos → IsCM (AI.alloc n L pos)

def OPENARED : Prop := CHAINSH → KEYINJ → AST.Purity → AST.PieceCover → AST.C5REL → OPENACM

end GLUA

namespace GLUP

open F1 F2 GLU

open Classical

section Link

lemma restr_interval_iff {V : Type*} [DecidableEq V] {G τ A B : Finset V} (hτB : τ ⊆ B)
    (hdisj : Disjoint G τ) :
    A \ τ ⊆ G ∧ G ⊆ B \ τ ↔ A ⊆ G ∪ τ ∧ G ∪ τ ⊆ B := by
  constructor
  · intro h
    constructor
    · intro x hxA
      by_cases hxτ : x ∈ τ
      · exact Finset.mem_union_right G hxτ
      · exact Finset.mem_union_left τ (h.1 (Finset.mem_sdiff.mpr ⟨hxA, hxτ⟩))
    · exact Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (h.2 hx)).1) hτB
  · intro h
    constructor
    · intro x hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxτ : x ∉ τ := (Finset.mem_sdiff.mp hx).2
      rcases Finset.mem_union.mp (h.1 hxA) with hxG | hxτ'
      · exact hxG
      · exact absurd hxτ' hxτ
    · intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨h.2 (Finset.mem_union_left τ hx), Finset.disjoint_left.mp hdisj hx⟩

lemma erase_union_of_not_mem {V : Type*} [DecidableEq V] {v : V} {G τ : Finset V} (hv : v ∉ τ) :
    (G ∪ τ).erase v = G.erase v ∪ τ := by
  ext x
  constructor
  · intro hx
    have hxne : x ≠ v := (Finset.mem_erase.mp hx).1
    rcases Finset.mem_union.mp (Finset.mem_erase.mp hx).2 with hxG | hxτ
    · exact Finset.mem_union_left τ (Finset.mem_erase.mpr ⟨hxne, hxG⟩)
    · exact Finset.mem_union_right (G.erase v) hxτ
  · intro hx
    rcases Finset.mem_union.mp hx with hxG | hxτ
    · have hxne : x ≠ v := (Finset.mem_erase.mp hxG).1
      exact Finset.mem_erase.mpr
        ⟨hxne, Finset.mem_union_left τ (Finset.mem_erase.mp hxG).2⟩
    · have hxne : x ≠ v := by
        intro h
        exact hv (h ▸ hxτ)
      exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_union_right G hxτ⟩

theorem shellingPartition_link {V : Type*} [LinearOrder V] {κ : Type*} (Δ : Finset (Finset V))
    (hD : IsComplex Δ) (I : Finset κ) (F Rs : κ → Finset V) (rk : κ → ℕ)
    (hS : F2.ShellingPartition Δ I F Rs rk) (τ : Finset V) (hτ : τ ∈ Δ) :
    F2.ShellingPartition (link Δ τ) (I.filter (fun i => τ ⊆ F i)) (fun i => F i \ τ)
      (fun i => Rs i \ τ) rk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    exact Finset.mem_sdiff.mpr
      ⟨hS.sub i (Finset.mem_filter.mp hi).1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  · intro i hi G hRG hGF
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hτF : τ ⊆ F i := (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint G τ := Finset.disjoint_of_subset_left hGF Finset.sdiff_disjoint
    have hunion := (restr_interval_iff hτF hdisj).mp ⟨hRG, hGF⟩
    have hGτ : G ∪ τ ∈ Δ := hS.mem i hiI (G ∪ τ) hunion.1 hunion.2
    have hGΔ : G ∈ Δ := hD.2 (G ∪ τ) hGτ G (fun x hx => Finset.mem_union_left τ hx)
    unfold link
    exact Finset.mem_filter.mpr ⟨hGΔ, hdisj, hGτ⟩
  · intro G hG
    unfold link at hG
    obtain ⟨hGΔ, hdisj, hGτΔ⟩ := Finset.mem_filter.mp hG
    obtain ⟨i, hi, hR, hF⟩ := hS.cover (G ∪ τ) hGτΔ
    have hτF : τ ⊆ F i := fun x hx => hF (Finset.mem_union_right G hx)
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, hτF⟩, ?_⟩
    exact (restr_interval_iff hτF hdisj).mpr ⟨hR, hF⟩
  · intro i hi j hj G hRi hFi hRj hFj
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
    have hdisj : Disjoint G τ := Finset.disjoint_of_subset_left hFi Finset.sdiff_disjoint
    have hiuv := (restr_interval_iff (Finset.mem_filter.mp hi).2 hdisj).mp ⟨hRi, hFi⟩
    have hjuv := (restr_interval_iff (Finset.mem_filter.mp hj).2 hdisj).mp ⟨hRj, hFj⟩
    exact hS.unique i hiI j hjI (G ∪ τ) hiuv.1 hiuv.2 hjuv.1 hjuv.2
  · intro i hi j hj G hRi hFi v hv hRj hFj
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
    have hvR : v ∈ Rs i := (Finset.mem_sdiff.mp hv).1
    have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv).2
    have hdisj : Disjoint G τ := Finset.disjoint_of_subset_left hFi Finset.sdiff_disjoint
    have hiuv := (restr_interval_iff (Finset.mem_filter.mp hi).2 hdisj).mp ⟨hRi, hFi⟩
    have hdisjE : Disjoint (G.erase v) τ :=
      Finset.disjoint_of_subset_left (Finset.erase_subset v G) hdisj
    have hjuv := (restr_interval_iff (Finset.mem_filter.mp hj).2 hdisjE).mp ⟨hRj, hFj⟩
    have herase : (G ∪ τ).erase v = G.erase v ∪ τ := erase_union_of_not_mem hvτ
    exact hS.drop i hiI j hjI (G ∪ τ) hiuv.1 hiuv.2 v hvR (herase ▸ hjuv.1) (herase ▸ hjuv.2)

end Link

section Basics

variable {V : Type} [LinearOrder V]

/-- Every face of a finite complex lies in a facet. -/
theorem facet_above (Δ : Finset (Finset V)) (s : Finset V) (hs : s ∈ Δ) : ∃ F ∈ facets Δ, s ⊆ F := by
  have hne : (Δ.filter (fun F => s ⊆ F)).Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, subset_refl _⟩⟩
  obtain ⟨F, hFm, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hF, hsF⟩ := Finset.mem_filter.mp hFm
  refine ⟨F, Finset.mem_filter.mpr ⟨hF, fun t ht hFt => ?_⟩, hsF⟩
  exact Finset.eq_of_subset_of_card_le hFt (hmax t (Finset.mem_filter.mpr ⟨ht, hsF.trans hFt⟩))

/-- Membership in the facets, unfolded. -/
theorem mem_facets_iff (Δ : Finset (Finset V)) (s : Finset V) :
    s ∈ facets Δ ↔ s ∈ Δ ∧ ∀ t ∈ Δ, s ⊆ t → s = t := by
  unfold facets
  exact Finset.mem_filter

/-- The counting rank of a strict order on a finite set is strictly monotone. -/
theorem card_lt_of_rel {α : Type*} (S : Finset α) (r : α → α → Prop) (hS : IsStrictTotalOn (fun a => a ∈ S) r)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : r a b) :
    (S.filter (fun c => r c a)).card < (S.filter (fun c => r c b)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, fun h => hS.1 a ha (Finset.mem_filter.mp h).2⟩
  · intro c hc
    obtain ⟨hcS, hca⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hcS, hS.2.1 c a b hcS ha hb hca hab⟩

end Basics

section Shell

/-- a shelling of a complex whose facets have `d + 1` vertices makes it Cohen-Macaulay over `ℤ`. -/
theorem shellcm : SHELLCM := by
  intro V _ _ Δ lt d hΔ hcard hsh
  obtain ⟨hord, hstep⟩ := hsh
  let rk : Finset V → ℕ := fun F => ((facets Δ).filter (fun G => lt G F)).card
  have rk_lt : ∀ F ∈ facets Δ, ∀ G ∈ facets Δ, lt G F → rk G < rk F := fun F hF G hG hGF =>
    card_lt_of_rel (facets Δ) lt hord G F hG hF hGF
  let Rs : Finset V → Finset V := fun F => F.filter (fun x => ∃ F' ∈ facets Δ, lt F' F ∧ F.erase x ⊆ F')
  have key : ∀ F ∈ facets Δ, ∀ G : Finset V, Rs F ⊆ G → G ⊆ F → ∀ F' ∈ facets Δ, G ⊆ F' → ¬ lt F' F := by
    intro F hF G hR hGF F' hF' hGF' hlt
    obtain ⟨x, hxF, hxG, F'', hF'', hlt'', hsub⟩ := hstep F hF G hGF ⟨F', hF', hlt, hGF'⟩
    exact hxG (hR (Finset.mem_filter.mpr ⟨hxF, F'', hF'', hlt'', hsub⟩))
  have hpart : F2.ShellingPartition Δ (facets Δ) id Rs rk := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i _
      exact Finset.filter_subset _ _
    · intro i hi G _ hG
      exact hΔ.2 i ((mem_facets_iff Δ i).mp hi).1 G hG
    · intro G hG
      have hne : ((facets Δ).filter (fun F => G ⊆ F)).Nonempty := by
        obtain ⟨F, hF, hGF⟩ := facet_above Δ G hG
        exact ⟨F, Finset.mem_filter.mpr ⟨hF, hGF⟩⟩
      obtain ⟨F, hFm, hmin⟩ := Finset.exists_min_image _ rk hne
      obtain ⟨hF, hGF⟩ := Finset.mem_filter.mp hFm
      refine ⟨F, hF, ?_, hGF⟩
      intro x hx
      by_contra hxG
      obtain ⟨hxF, F', hF', hlt, hsub⟩ := Finset.mem_filter.mp hx
      have hGF' : G ⊆ F' := fun y hy =>
        hsub (Finset.mem_erase.mpr ⟨fun h => hxG (h ▸ hy), hGF hy⟩)
      have h1 := hmin F' (Finset.mem_filter.mpr ⟨hF', hGF'⟩)
      have h2 := rk_lt F hF F' hF' hlt
      omega
    · intro i hi j hj G hRi hFi hRj hFj
      by_contra hne
      rcases hord.2.2 i j hi hj hne with h | h
      · exact key j hj G hRj hFj i hi hFi h
      · exact key i hi G hRi hFi j hj hFj h
    · intro i hi j hj G hRi hFi v hv hRj hFj
      obtain ⟨_, F', hF', hlt, hsub⟩ := Finset.mem_filter.mp hv
      have hGF' : G.erase v ⊆ F' := (Finset.erase_subset_erase v hFi).trans hsub
      have hnot : ¬ lt F' j := key j hj (G.erase v) hRj hFj F' hF' hGF'
      by_cases hjF' : j = F'
      · subst hjF'
        exact rk_lt i hi j hj hlt
      · rcases hord.2.2 j F' hj hF' hjF' with h | h
        · exact (rk_lt F' hF' j hj h).trans (rk_lt i hi F' hF' hlt)
        · exact absurd h hnot
  have hbound : ∀ s ∈ Δ, s.card ≤ d + 1 := fun s hs => by
    obtain ⟨F, hF, hsF⟩ := facet_above Δ s hs
    rw [← hcard F hF]
    exact Finset.card_le_card hsF
  refine ⟨hΔ, ?_⟩
  intro τ hτ i hi
  have hlp := shellingPartition_link Δ hΔ (facets Δ) id Rs rk hpart τ hτ
  have hcx : IsComplex (link Δ τ) := F1.Sphere.sphereFacts.isComplex_link Δ τ hΔ hτ
  obtain ⟨M, hM, hac, hcrit⟩ :=
    F2.MorseComb.shellMatchProp (Finset V) (link Δ τ) ((facets Δ).filter (fun i => τ ⊆ id i))
      (fun i => id i \ τ) (fun i => Rs i \ τ) rk hcx hlp
  have hτb : τ.card ≤ d + 1 := hbound τ hτ
  have hcc : ∀ s ∈ critical (link Δ τ) M, (s.card : ℤ) = ((d : ℤ) - (τ.card : ℤ)) + 1 := by
    intro s hs
    rw [hcrit] at hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    have hjI : j ∈ facets Δ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hτF : τ ⊆ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hc : (j \ τ).card = j.card - τ.card := Finset.card_sdiff_of_subset hτF
    have hj' := hcard j hjI
    show ((j \ τ).card : ℤ) = ((d : ℤ) - (τ.card : ℤ)) + 1
    rw [hc]
    omega
  obtain ⟨hvan, _⟩ :=
    F2.MorseAlg.morseProp_of F2.MorseComb.morseLevelProp (link Δ τ) M ((d : ℤ) - (τ.card : ℤ)) hcx hM hac hcc
  apply hvan i
  have hsup : (link Δ τ).sup Finset.card ≤ d + 1 - τ.card := by
    apply Finset.sup_le
    intro t ht
    unfold link at ht
    obtain ⟨_, hdis, hu⟩ := Finset.mem_filter.mp ht
    have h1 := hbound _ hu
    rw [Finset.card_union_of_disjoint hdis] at h1
    omega
  have hi' : i < (((link Δ τ).sup Finset.card : ℕ) : ℤ) - 1 := hi
  omega

end Shell

section Concat

def FirstP {V : Type*} {ι : Type*} (J : Finset ι) (X : ι → Finset (Finset V)) (plt : ι → ι → Prop) (F : Finset V)
    (j : ι) : Prop :=
  j ∈ J ∧ F ∈ X j ∧ ∀ i ∈ J, plt i j → F ∉ X i

/-- The concatenated order: first piece first, then the local order inside the piece. -/
def gltP {V : Type*} {ι : Type*} (J : Finset ι) (X : ι → Finset (Finset V)) (plt : ι → ι → Prop)
    (llt : ι → Finset V → Finset V → Prop) (F G : Finset V) : Prop :=
  ∃ j k, FirstP J X plt F j ∧ FirstP J X plt G k ∧ (plt j k ∨ (j = k ∧ llt j F G))

/-- the concatenation of relative shellings of an ordered cover is a shelling. -/
theorem concat : CONCAT := by
  intro V _ ι Δ d J X plt nw llt hΔ hpure hbnd hcov hsubc hpp hpo hbd hlo hrel
  have hfac : ∀ F, F ∈ facets Δ ↔ F ∈ Δ ∧ F.card = d + 1 := by
    intro F
    constructor
    · intro hF
      obtain ⟨hFΔ, hmax⟩ := Finset.mem_filter.mp hF
      obtain ⟨r, hr, hFr, hrc⟩ := hpure F hFΔ
      have hFr' : F = r := hmax r hr hFr
      rw [hFr']
      exact ⟨hr, hrc⟩
    · rintro ⟨hFΔ, hc⟩
      refine Finset.mem_filter.mpr ⟨hFΔ, fun t ht hFt => ?_⟩
      exact Finset.eq_of_subset_of_card_le hFt (by rw [hc]; exact hbnd t ht)
  have first_unique : ∀ F j k, FirstP J X plt F j → FirstP J X plt F k → j = k := by
    intro F j k ⟨hj, hFj, hmj⟩ ⟨hk, hFk, hmk⟩
    by_contra hne
    rcases hpo.2.2 j k hj hk hne with h | h
    · exact hmk j hj h hFj
    · exact hmj k hk h hFk
  have first_exists : ∀ F ∈ Δ, ∃ j, FirstP J X plt F j := by
    intro F hF
    have hne : (J.filter (fun j => F ∈ X j)).Nonempty := by
      obtain ⟨j, hj, hFj⟩ := hcov F hF
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hFj⟩⟩
    obtain ⟨j, hjm, hmin⟩ := Finset.exists_min_image _ (fun j => (J.filter (fun c => plt c j)).card) hne
    obtain ⟨hj, hFj⟩ := Finset.mem_filter.mp hjm
    refine ⟨j, hj, hFj, fun i hi hij hFi => ?_⟩
    have h1 := hmin i (Finset.mem_filter.mpr ⟨hi, hFi⟩)
    have h2 := card_lt_of_rel J plt hpo i j hi hj hij
    omega
  have newfacet_of_first : ∀ F j, F ∈ facets Δ → FirstP J X plt F j → IsNewFacetOf X nw j F := by
    intro F j hF ⟨hj, hFj, hmj⟩
    obtain ⟨_, hmax⟩ := Finset.mem_filter.mp hF
    refine ⟨⟨hFj, fun r hr hFr => (hmax r (hsubc j hj r hr).1 hFr).symm⟩, ?_⟩
    by_contra hn
    obtain ⟨i, hi, hij, hFi⟩ := (hbd j hj F hFj).mp hn
    exact hmj i hi hij hFi
  have first_of_newfacet : ∀ F j, j ∈ J → IsNewFacetOf X nw j F → F ∈ facets Δ ∧ FirstP J X plt F j := by
    intro F j hj ⟨⟨hFj, hmax⟩, hn⟩
    obtain ⟨r, hr, hFr, hrc⟩ := hpp j hj F hFj
    have hrF : r = F := hmax r hr hFr
    rw [hrF] at hr hrc
    refine ⟨(hfac F).mpr ⟨(hsubc j hj F hr).1, hrc⟩, hj, hr, fun i hi hij hri => ?_⟩
    exact ((hbd j hj F hr).mpr ⟨i, hi, hij, hri⟩) hn
  refine ⟨gltP J X plt llt, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro F hF ⟨j, k, hFj, hFk, h⟩
    have hjk : j = k := first_unique F j k hFj hFk
    rcases h with h | ⟨_, h⟩
    · rw [hjk] at h
      exact hpo.1 k hFk.1 h
    · exact (hlo j hFj.1).1 F (newfacet_of_first F j hF hFj) h
  · intro F G H hF hG hH ⟨j, k, hFj, hGk, h1⟩ ⟨k', l, hGk', hHl, h2⟩
    have hkk : k' = k := first_unique G k' k hGk' hGk
    rw [hkk] at h2
    refine ⟨j, l, hFj, hHl, ?_⟩
    rcases h1 with h1 | ⟨hjk, h1⟩ <;> rcases h2 with h2 | ⟨hkl, h2⟩
    · exact Or.inl (hpo.2.1 j k l hFj.1 hGk.1 hHl.1 h1 h2)
    · rw [← hkl]
      exact Or.inl h1
    · rw [hjk]
      exact Or.inl h2
    · rw [← hjk] at hkl hGk h2
      rw [← hkl] at hHl ⊢
      exact Or.inr ⟨rfl, (hlo j hFj.1).2.1 F G H (newfacet_of_first F j hF hFj) (newfacet_of_first G j hG hGk)
        (newfacet_of_first H j hH hHl) h1 h2⟩
  · intro F G hF hG hne
    obtain ⟨j, hFj⟩ := first_exists F (Finset.mem_filter.mp hF).1
    obtain ⟨k, hGk⟩ := first_exists G (Finset.mem_filter.mp hG).1
    by_cases hjk : j = k
    · rw [← hjk] at hGk
      rcases (hlo j hFj.1).2.2 F G (newfacet_of_first F j hF hFj) (newfacet_of_first G j hG hGk) hne with h | h
      · exact Or.inl ⟨j, j, hFj, hGk, Or.inr ⟨rfl, h⟩⟩
      · exact Or.inr ⟨j, j, hGk, hFj, Or.inr ⟨rfl, h⟩⟩
    · rcases hpo.2.2 j k hFj.1 hGk.1 hjk with h | h
      · exact Or.inl ⟨j, k, hFj, hGk, Or.inl h⟩
      · exact Or.inr ⟨k, j, hGk, hFj, Or.inl h⟩
  · intro F hF Q hQF ⟨F', hF', ⟨i, j, hF'i, hFj, hij⟩, hQF'⟩
    have hj : j ∈ J := hFj.1
    have hnewF := newfacet_of_first F j hF hFj
    have hQj : Q ∈ X j := ((hsubc j hj F hFj.2.1).2) Q hQF
    have hW : InW X nw llt j F Q := by
      rcases hij with h | ⟨hij', h⟩
      · left
        have hQi : Q ∈ X i := ((hsubc i hF'i.1 F' hF'i.2.1).2) Q hQF'
        exact ⟨hQj, (hbd j hj Q hQj).mpr ⟨i, hF'i.1, h, hQi⟩⟩
      · right
        rw [hij'] at hF'i h
        exact ⟨F', newfacet_of_first F' j hF' hF'i, h, hQF'⟩
    obtain ⟨x, hxF, hxQ, hWx⟩ := hrel j hj F hnewF Q hQF hW
    refine ⟨x, hxF, hxQ, ?_⟩
    rcases hWx with ⟨hEj, hEn⟩ | ⟨F'', hF''new, hlt, hEF''⟩
    · obtain ⟨i, hi, hij, hEi⟩ := (hbd j hj (F.erase x) hEj).mp hEn
      obtain ⟨r, hr, hEr, hrc⟩ := hpp i hi (F.erase x) hEi
      have hrΔ : r ∈ Δ := (hsubc i hi r hr).1
      have hrf : r ∈ facets Δ := (hfac r).mpr ⟨hrΔ, hrc⟩
      obtain ⟨i', hri'⟩ := first_exists r hrΔ
      have hi'j : plt i' j := by
        by_cases he : i' = i
        · rw [he]
          exact hij
        · rcases hpo.2.2 i' i hri'.1 hi he with h | h
          · exact hpo.2.1 i' i j hri'.1 hi hj h hij
          · exact absurd hr (hri'.2.2 i hi h)
      exact ⟨r, hrf, ⟨i', j, hri', hFj, Or.inl hi'j⟩, hEr⟩
    · obtain ⟨hF''f, hF''j⟩ := first_of_newfacet F'' j hj hF''new
      exact ⟨F'', hF''f, ⟨j, j, hF''j, hFj, Or.inr ⟨rfl, hlt⟩⟩, hEF''⟩

end Concat

end GLUP

namespace GLUAP

open F1 GLU GLUA AST

open Classical

section Orders

/-- The lexicographic composition of two relations. -/
def lexR {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (p q : α × β) : Prop :=
  r p.1 q.1 ∨ (p.1 = q.1 ∧ s p.2 q.2)

theorem lexR_sto {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (hr : IsStrictTotalOn (fun _ => True) r)
    (hs : IsStrictTotalOn (fun _ => True) s) : IsStrictTotalOn (fun _ => True) (lexR r s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _ h
    rcases h with h | ⟨_, h⟩
    · exact hr.1 a.1 trivial h
    · exact hs.1 a.2 trivial h
  · intro a b c _ _ _ h1 h2
    unfold lexR at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (hr.2.1 _ _ _ trivial trivial trivial h1 h2)
    · rw [← e2]; exact Or.inl h1
    · rw [e1]; exact Or.inl h2
    · exact Or.inr ⟨e1.trans e2, hs.2.1 _ _ _ trivial trivial trivial h1 h2⟩
  · intro a b _ _ hne
    by_cases e : a.1 = b.1
    · have hne2 : a.2 ≠ b.2 := fun h => hne (Prod.ext e h)
      rcases hs.2.2 a.2 b.2 trivial trivial hne2 with h | h
      · exact Or.inl (Or.inr ⟨e, h⟩)
      · exact Or.inr (Or.inr ⟨e.symm, h⟩)
    · rcases hr.2.2 a.1 b.1 trivial trivial e with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)

/-- The lexicographic order of sign vectors, `-` (`false`) before `+` (`true`), first coordinate first. -/
def SLt {t : ℕ} (g' g : Fin t → Bool) : Prop := ∃ y, g' y = false ∧ g y = true ∧ ∀ z, z < y → g' z = g z

theorem slt_sto (t : ℕ) : IsStrictTotalOn (fun _ => True) (@SLt t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g _ ⟨y, h1, h2, _⟩
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro a b c _ _ _ ⟨y, ay, by', hy⟩ ⟨z, bz, cz, hz⟩
    rcases lt_trichotomy y z with h | h | h
    · refine ⟨y, ay, ?_, fun w hw => (hy w hw).trans (hz w (hw.trans h))⟩
      rw [← hz y h]; exact by'
    · subst h; rw [by'] at bz; exact Bool.noConfusion bz
    · refine ⟨z, ?_, cz, fun w hw => (hy w (hw.trans h)).trans (hz w hw)⟩
      rw [hy z h]; exact bz
  · intro a b _ _ hne
    have hD : (Finset.univ.filter (fun y => a y ≠ b y)).Nonempty := by
      by_contra hE
      apply hne
      funext y
      by_contra hy
      exact hE ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    set y := (Finset.univ.filter (fun y => a y ≠ b y)).min' hD with hydef
    have hy : a y ≠ b y := (Finset.mem_filter.mp (Finset.min'_mem _ hD)).2
    have hlow : ∀ z, z < y → a z = b z := by
      intro z hz
      by_contra hne'
      have hzD : z ∈ Finset.univ.filter (fun y => a y ≠ b y) := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne'⟩
      have := Finset.min'_le _ z hzD
      rw [← hydef] at this
      exact absurd hz (not_lt.mpr this)
    cases ha : a y <;> cases hb : b y
    · rw [ha, hb] at hy; exact absurd rfl hy
    · exact Or.inl ⟨y, ha, hb, hlow⟩
    · exact Or.inr ⟨y, hb, ha, fun z hz => (hlow z hz).symm⟩
    · rw [ha, hb] at hy; exact absurd rfl hy

theorem sto_weaken {α : Type*} (S : α → Prop) (r : α → α → Prop) (h : IsStrictTotalOn (fun _ => True) r) :
    IsStrictTotalOn S r :=
  ⟨fun a _ => h.1 a trivial, fun a b c _ _ _ => h.2.1 a b c trivial trivial trivial,
    fun a b _ _ => h.2.2 a b trivial trivial⟩

end Orders

section Pieces

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- `Finset.mem_filter` with the decidability instance as an explicit argument (filled by unification). -/
theorem mem_filter' {α : Type*} {p : α → Prop} (inst : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

theorem maxChain_ext {S : Finset (Fin t)} (c c' : MaxChainOn S) (h : c.mem = c'.mem) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

instance instFiniteMaxChainOn (S : Finset (Fin t)) : Finite (MaxChainOn S) :=
  Finite.of_injective (fun c : MaxChainOn S => c.mem) (fun a b h => maxChain_ext a b h)

theorem mem_alloc (s : Finset (AV t (n / 2))) : s ∈ alloc n L pos ↔ IsAllocFace n L pos s := by
  unfold alloc
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_piece (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool)
    (s : Finset (AV t (n / 2))) :
    s ∈ piece n L pos cL cR gX gY ↔ s ∈ alloc n L pos ∧ ∀ v ∈ s,
      (IsLeft (lo v) → restr (setP L pos) (fX v) ∈ Set.range cL.mem) ∧
      (IsRight (n / 2) (hi v) → restr (setM L pos) (fY v) ∈ Set.range cR.mem) ∧
      (∀ C ∈ setE L pos, fX v C ≠ none → fX v C = some (gX C)) ∧
      (∀ C ∈ setE L pos, fY v C ≠ none → fY v C = some (gY C)) := by
  unfold piece
  exact mem_filter' _ _ _

theorem alloc_isComplex : IsComplex (alloc n L pos) := by
  refine ⟨(mem_alloc _).mpr ⟨fun v hv => absurd hv (Finset.notMem_empty v), fun v hv => absurd hv (Finset.notMem_empty v)⟩, ?_⟩
  intro s hs q hq
  obtain ⟨h1, h2⟩ := (mem_alloc s).mp hs
  exact (mem_alloc q).mpr ⟨fun v hv => h1 v (hq hv), fun v hv u hu hvu => h2 v (hq hv) u (hq hu) hvu⟩

theorem piece_down (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool)
    (s : Finset (AV t (n / 2))) (hs : s ∈ piece n L pos cL cR gX gY) (q : Finset (AV t (n / 2))) (hq : q ⊆ s) :
    q ∈ piece n L pos cL cR gX gY := by
  obtain ⟨ha, hv⟩ := (mem_piece cL cR gX gY s).mp hs
  exact (mem_piece cL cR gX gY q).mpr ⟨alloc_isComplex.2 s ha q hq, fun v hvq => hv v (hq hvq)⟩

/-- Signs that are `false` off the positive even cycles. -/
def Canon (E : Finset (Fin t)) (g : Fin t → Bool) : Prop := ∀ C, C ∉ E → g C = false

/-- Canonical form of a sign vector. -/
def canon (E : Finset (Fin t)) (g : Fin t → Bool) : Fin t → Bool := fun C => if C ∈ E then g C else false

theorem canon_canon (E : Finset (Fin t)) (g : Fin t → Bool) : Canon E (canon E g) := by
  intro C hC
  simp [canon, hC]

theorem piece_canon (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool)
    (s : Finset (AV t (n / 2))) (hs : s ∈ piece n L pos cL cR gX gY) :
    s ∈ piece n L pos cL cR (canon (setE L pos) gX) (canon (setE L pos) gY) := by
  obtain ⟨ha, hv⟩ := (mem_piece cL cR gX gY s).mp hs
  refine (mem_piece _ _ _ _ s).mpr ⟨ha, fun v hvs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hv v hvs
  refine ⟨h1, h2, fun C hC hn => ?_, fun C hC hn => ?_⟩
  · rw [h3 C hC hn]; simp [canon, hC]
  · rw [h4 C hC hn]; simp [canon, hC]

/-- The marked members of a chain for the order `lt`: `c.mem j` whose deletion lies in an earlier chain. -/
def Marked {S : Finset (Fin t)} (lt : MaxChainOn S → MaxChainOn S → Prop) (c : MaxChainOn S)
    (j : Fin ((S.card + 1) / 2)) : Prop :=
  ∃ c', lt c' c ∧ ∀ i, i ≠ j → c.mem i ∈ Set.range c'.mem

/-- The mark indices of a chain. -/
noncomputable def markIdx {S : Finset (Fin t)} (lt : MaxChainOn S → MaxChainOn S → Prop) (c : MaxChainOn S) :
    Finset ℕ :=
  (Finset.range ((S.card + 1) / 2)).filter (fun j => ∃ hj : j < (S.card + 1) / 2, Marked lt c ⟨j, hj⟩)

theorem mem_markIdx {S : Finset (Fin t)} (lt : MaxChainOn S → MaxChainOn S → Prop) (c : MaxChainOn S) (j : ℕ) :
    j ∈ markIdx lt c ↔ ∃ hj : j < (S.card + 1) / 2, Marked lt c ⟨j, hj⟩ := by
  unfold markIdx
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

end Pieces

section Stitch

theorem openared : OPENARED := by
  intro hch hki hpur hpc hc5 n t L pos inst hOA
  have hOA' : AST.OpenA n L pos := hOA
  obtain ⟨ltL, hLsto, hLsh⟩ := hch t (setP L pos)
  obtain ⟨ltR, hRsto, hRsh⟩ := hch t (setM L pos)
  letI : LinearOrder (AST.AV t (n / 2)) := inst
  let ι := MaxChainOn (setP L pos) × MaxChainOn (setM L pos) × ((Fin t → Bool) × (Fin t → Bool))
  let E := setE L pos
  let J : Finset ι := (Set.toFinite {p : ι | Canon E p.2.2.1 ∧ Canon E p.2.2.2}).toFinset
  have memJ : ∀ p : ι, p ∈ J ↔ Canon E p.2.2.1 ∧ Canon E p.2.2.2 := fun p => by
    simp only [J, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  let X : ι → Finset (Finset (AST.AV t (n / 2))) := fun p => piece n L pos p.1 p.2.1 p.2.2.1 p.2.2.2
  let plt : ι → ι → Prop := lexR ltL (lexR ltR (lexR SLt SLt))
  have hplt : IsStrictTotalOn (fun _ => True) plt :=
    lexR_sto _ _ hLsto (lexR_sto _ _ hRsto (lexR_sto _ _ (slt_sto t) (slt_sto t)))
  let BL : ι → Finset ℕ := fun p => markIdx ltL p.1
  let BR : ι → Finset ℕ := fun p => markIdx ltR p.2.1
  let BX : ι → Finset (Fin t) := fun p => E.filter (fun C => p.2.2.1 C = true)
  let BY : ι → Finset (Fin t) := fun p => E.filter (fun C => p.2.2.2 C = true)
  let nw : ι → Finset (AST.AV t (n / 2)) → Prop := fun p Q =>
    IsNew n L pos p.1 p.2.1 (BL p) (BR p) (BX p) (BY p) Q
  let rkp : ι → Finset (Fin t) → List ℕ := fun p => rkTok2 (rankOf L pos p.1 p.2.1 (BL p) (BR p) (BX p) (BY p) none)
  let llt : ι → Finset (AST.AV t (n / 2)) → Finset (AST.AV t (n / 2)) → Prop := fun p F G =>
    keyL57 F (rkp p) pref < keyL57 G (rkp p) pref
  have hmarks : ∀ p : ι, IsMarks L pos (BL p) (BR p) (BX p) (BY p) := by
    intro p
    refine ⟨fun j hj => ?_, fun j hj => ?_, Finset.filter_subset _ _, Finset.filter_subset _ _⟩
    · exact ((mem_markIdx ltL p.1 j).mp hj).1
    · exact ((mem_markIdx ltR p.2.1 j).mp hj).1
  -- the purity numbers
  have hR1 : 1 ≤ facetCard L pos := by
    obtain ⟨⟨_, _, _, _, _⟩, hk, hq⟩ := hOA'
    unfold facetCard gam
    split_ifs <;> omega
  obtain ⟨hpure, hbnd⟩ := hpur n t L pos hOA'
  obtain ⟨hcov, hpp⟩ := hpc n t L pos hOA'
  set d := facetCard L pos - 1 with hd
  have hd1 : facetCard L pos = d + 1 := by omega

  have hbd : ∀ j ∈ J, ∀ Q ∈ X j, (¬ nw j Q ↔ ∃ i ∈ J, plt i j ∧ Q ∈ X i) := by
    intro p hp Q hQ
    obtain ⟨hpX, hpY⟩ := (memJ p).mp hp
    obtain ⟨hQa, hQv⟩ := (mem_piece p.1 p.2.1 p.2.2.1 p.2.2.2 Q).mp hQ
    constructor
    · intro hn
      simp only [nw, IsNew, not_and_or] at hn
      rcases hn with hA | hB | hC | hD
      · push_neg at hA
        obtain ⟨j, hjB, hnot⟩ := hA
        obtain ⟨hj, c', hc'lt, hc'⟩ := (mem_markIdx ltL p.1 j).mp hjB
        refine ⟨(c', p.2.1, p.2.2), (memJ _).mpr ⟨hpX, hpY⟩, Or.inl hc'lt, ?_⟩
        refine (mem_piece _ _ _ _ Q).mpr ⟨hQa, fun v hv => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hQv v hv
        refine ⟨fun hl => ?_, h2, h3, h4⟩
        obtain ⟨i, hi⟩ := h1 hl
        have hij : i ≠ ⟨j, hj⟩ := by
          intro e
          rw [e] at hi
          exact hnot hj v hv hl hi.symm
        exact hi ▸ hc' i hij
      · push_neg at hB
        obtain ⟨j, hjB, hnot⟩ := hB
        obtain ⟨hj, c', hc'lt, hc'⟩ := (mem_markIdx ltR p.2.1 j).mp hjB
        refine ⟨(p.1, c', p.2.2), (memJ _).mpr ⟨hpX, hpY⟩, Or.inr ⟨rfl, Or.inl hc'lt⟩, ?_⟩
        refine (mem_piece _ _ _ _ Q).mpr ⟨hQa, fun v hv => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hQv v hv
        refine ⟨h1, fun hr => ?_, h3, h4⟩
        obtain ⟨i, hi⟩ := h2 hr
        have hij : i ≠ ⟨j, hj⟩ := by
          intro e
          rw [e] at hi
          exact hnot hj v hv hr hi.symm
        exact hi ▸ hc' i hij
      · push_neg at hC
        obtain ⟨C, hCB, hnot⟩ := hC
        obtain ⟨hCE, hCt⟩ := Finset.mem_filter.mp hCB
        let g' := Function.update p.2.2.1 C false
        refine ⟨(p.1, p.2.1, (g', p.2.2.2)), (memJ _).mpr ⟨?_, hpY⟩, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨C, ?_, hCt, ?_⟩⟩⟩, ?_⟩
        · intro C' hC'
          have hne : C' ≠ C := fun e => hC' (e ▸ hCE)
          simp only [g', Function.update_of_ne hne]
          exact hpX C' hC'
        · simp [g']
        · intro z hz
          simp [g', Function.update_of_ne (ne_of_lt hz)]
        · refine (mem_piece _ _ _ _ Q).mpr ⟨hQa, fun v hv => ?_⟩
          obtain ⟨h1, h2, h3, h4⟩ := hQv v hv
          refine ⟨h1, h2, fun C' hC'E hn => ?_, h4⟩
          by_cases e : C' = C
          · subst e; exact absurd (hnot v hv) hn
          · simp only [g', Function.update_of_ne e]; exact h3 C' hC'E hn
      · push_neg at hD
        obtain ⟨C, hCB, hnot⟩ := hD
        obtain ⟨hCE, hCt⟩ := Finset.mem_filter.mp hCB
        let g' := Function.update p.2.2.2 C false
        refine ⟨(p.1, p.2.1, (p.2.2.1, g')), (memJ _).mpr ⟨hpX, ?_⟩, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ⟨C, ?_, hCt, ?_⟩⟩⟩⟩, ?_⟩
        · intro C' hC'
          have hne : C' ≠ C := fun e => hC' (e ▸ hCE)
          simp only [g', Function.update_of_ne hne]
          exact hpY C' hC'
        · simp [g']
        · intro z hz
          simp [g', Function.update_of_ne (ne_of_lt hz)]
        · refine (mem_piece _ _ _ _ Q).mpr ⟨hQa, fun v hv => ?_⟩
          obtain ⟨h1, h2, h3, h4⟩ := hQv v hv
          refine ⟨h1, h2, h3, fun C' hC'E hn => ?_⟩
          by_cases e : C' = C
          · subst e; exact absurd (hnot v hv) hn
          · simp only [g', Function.update_of_ne e]; exact h4 C' hC'E hn
    · rintro ⟨i, _, hip, hQi⟩ hnew
      obtain ⟨_, hQvi⟩ := (mem_piece i.1 i.2.1 i.2.2.1 i.2.2.2 Q).mp hQi
      obtain ⟨hA, hB, hC, hD⟩ := hnew
      rcases hip with h | ⟨e1, h | ⟨e2, h | ⟨_, h⟩⟩⟩
      · -- an earlier left chain
        let A : Set (Fin t → Option Bool) := {f | ∃ v ∈ Q, IsLeft (lo v) ∧ restr (setP L pos) (fX v) = f}
        have hAp : A ⊆ Set.range p.1.mem := by
          rintro f ⟨v, hv, hl, rfl⟩; exact (hQv v hv).1 hl
        have hAi : A ⊆ Set.range i.1.mem := by
          rintro f ⟨v, hv, hl, rfl⟩; exact (hQvi v hv).1 hl
        obtain ⟨j, hjA, c', hc'lt, hc'⟩ := hLsh p.1 A hAp ⟨i.1, h, hAi⟩
        have hjB : j.val ∈ BL p := (mem_markIdx ltL p.1 j.val).mpr ⟨j.isLt, c', hc'lt, hc'⟩
        obtain ⟨hj, v, hv, hl, hf⟩ := hA j.val hjB
        exact hjA ⟨v, hv, hl, hf⟩
      · -- an earlier right chain
        let A : Set (Fin t → Option Bool) := {f | ∃ v ∈ Q, IsRight (n / 2) (hi v) ∧ restr (setM L pos) (fY v) = f}
        have hAp : A ⊆ Set.range p.2.1.mem := by
          rintro f ⟨v, hv, hr, rfl⟩; exact (hQv v hv).2.1 hr
        have hAi : A ⊆ Set.range i.2.1.mem := by
          rintro f ⟨v, hv, hr, rfl⟩; exact (hQvi v hv).2.1 hr
        obtain ⟨j, hjA, c', hc'lt, hc'⟩ := hRsh p.2.1 A hAp ⟨i.2.1, h, hAi⟩
        have hjB : j.val ∈ BR p := (mem_markIdx ltR p.2.1 j.val).mpr ⟨j.isLt, c', hc'lt, hc'⟩
        obtain ⟨hj, v, hv, hr, hf⟩ := hB j.val hjB
        exact hjA ⟨v, hv, hr, hf⟩
      · -- an earlier X sign vector
        obtain ⟨y, hiy, hpy, _⟩ := h
        have hyE : y ∈ E := by
          by_contra hy
          rw [hpX y hy] at hpy
          exact Bool.false_ne_true hpy
        obtain ⟨v, hv, hvy⟩ := hC y (Finset.mem_filter.mpr ⟨hyE, hpy⟩)
        have e1' := (hQv v hv).2.2.1 y hyE hvy
        have e2' := (hQvi v hv).2.2.1 y hyE hvy
        rw [e1', hpy, hiy] at e2'
        exact Bool.noConfusion (Option.some.inj e2')
      · -- an earlier Y sign vector
        obtain ⟨y, hiy, hpy, _⟩ := h
        have hyE : y ∈ E := by
          by_contra hy
          rw [hpY y hy] at hpy
          exact Bool.false_ne_true hpy
        obtain ⟨v, hv, hvy⟩ := hD y (Finset.mem_filter.mpr ⟨hyE, hpy⟩)
        have e1' := (hQv v hv).2.2.2 y hyE hvy
        have e2' := (hQvi v hv).2.2.2 y hyE hvy
        rw [e1', hpy, hiy] at e2'
        exact Bool.noConfusion (Option.some.inj e2')

  obtain ⟨lt, hsh⟩ := GLUP.concat (AST.AV t (n / 2)) ι (alloc n L pos) d J X plt nw llt alloc_isComplex
    (fun s hs => by obtain ⟨r, hr, hsr, hrc⟩ := hpure s hs; exact ⟨r, hr, hsr, hd1 ▸ hrc⟩)
    (fun r hr => hd1 ▸ hbnd r hr)
    (fun s hs => by
      obtain ⟨cL, cR, gX, gY, hsp⟩ := hcov s hs
      exact ⟨(cL, cR, (canon E gX, canon E gY)), (memJ _).mpr ⟨canon_canon E gX, canon_canon E gY⟩,
        piece_canon cL cR gX gY s hsp⟩)
    (fun p _ s hs => ⟨((mem_piece p.1 p.2.1 p.2.2.1 p.2.2.2 s).mp hs).1, fun q hq => piece_down p.1 p.2.1 p.2.2.1 p.2.2.2 s hs q hq⟩)
    (fun p _ s hs => by
      obtain ⟨r, hr, hsr, hrc⟩ := hpp p.1 p.2.1 p.2.2.1 p.2.2.2 s hs
      exact ⟨r, hr, hsr, hd1 ▸ hrc⟩)
    (sto_weaken _ _ hplt) hbd
    (fun p _ => by
      refine ⟨fun F _ h => lt_irrefl _ h, fun F G H _ _ _ h1 h2 => lt_trans h1 h2, fun F G hF hG hne => ?_⟩
      rcases lt_trichotomy (keyL57 F (rkp p) pref) (keyL57 G (rkp p) pref) with h | h | h
      · exact Or.inl h
      · exact absurd (hki n t L pos p.1 p.2.1 p.2.2.1 p.2.2.2 (BL p) (BR p) (BX p) (BY p) F G hOA' (hmarks p) hF hG h) hne
      · exact Or.inr h)
    (fun p _ F hF Q hQ hW => by
      obtain ⟨x, hx, hxQ, hE⟩ :=
        (hc5 n t L pos p.1 p.2.1 p.2.2.1 p.2.2.2 (BL p) (BR p) (BX p) (BY p) hOA' (hmarks p) F hF).1 Q hQ hW
      have heq : ∀ i1 i2 : DecidableEq (AST.AV t (n / 2)), @Finset.erase _ i1 F x = @Finset.erase _ i2 F x := by
        intro i1 i2
        rw [Subsingleton.elim i1 i2]
      refine ⟨x, hx, hxQ, ?_⟩
      rw [heq _ (AST.instDecEqAV t (n / 2))]
      exact hE)

  have hcard : ∀ F ∈ facets (alloc n L pos), F.card = d + 1 := by
    intro F hF
    obtain ⟨hFa, hmax⟩ := (GLUP.mem_facets_iff _ F).mp hF
    obtain ⟨r, hr, hFr, hrc⟩ := hpure F hFa
    rw [hmax r hr hFr, ← hd1]
    exact hrc
  exact GLUP.shellcm (AST.AV t (n / 2)) (alloc n L pos) lt d alloc_isComplex hcard hsh

end Stitch

end GLUAP

namespace GLUC

open F1 GLU GLUA AST

open Classical

variable {t : ℕ}

theorem mem_dom' (f : Fin t → Option Bool) (x : Fin t) : x ∈ AST.dom f ↔ f x ≠ none := by
  unfold AST.dom
  rw [GLUAP.mem_filter']
  simp

/-- The code of the signed letter of `x` in `f`. -/
def code (f : Fin t → Option Bool) (x : Fin t) : ℕ := if f x = some true then t + x.val else x.val

/-- The code set of a signed partial function. -/
noncomputable def lets (f : Fin t → Option Bool) : Finset ℕ := (AST.dom f).image (code f)

theorem mem_lets (f : Fin t → Option Bool) (a : ℕ) : a ∈ lets f ↔ ∃ x, f x ≠ none ∧ code f x = a := by
  unfold lets
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (mem_dom' f x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (mem_dom' f x).mpr hx, rfl⟩

theorem code_minus (f : Fin t → Option Bool) (x : Fin t) (h : f x = some false) : code f x = x.val := by
  unfold code
  rw [h]
  simp

theorem code_plus (f : Fin t → Option Bool) (x : Fin t) (h : f x = some true) : code f x = t + x.val := by
  unfold code
  rw [h]
  simp

theorem code_ge (f : Fin t → Option Bool) (x : Fin t) : x.val ≤ code f x := by
  unfold code
  split_ifs <;> omega

/-- Equal codes: same element, same sign. -/
theorem code_inj (f g : Fin t → Option Bool) (x y : Fin t) (hx : f x ≠ none) (hy : g y ≠ none)
    (h : code f x = code g y) : x = y ∧ f x = g y := by
  have hxl := x.isLt
  have hyl := y.isLt
  unfold code at h
  rcases hfx : f x with _ | bx
  · exact absurd hfx hx
  rcases hgy : g y with _ | byy
  · exact absurd hgy hy
  rw [hfx, hgy] at h
  cases bx <;> cases byy <;> simp at h
  · exact ⟨Fin.ext h, rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext h, rfl⟩

theorem ext_trans {f g h : Fin t → Option Bool} (h1 : Ext f g) (h2 : Ext g h) : Ext f h := by
  intro C hC
  rw [h2 C (by rw [h1 C hC]; exact hC), h1 C hC]

theorem code_ext {f g : Fin t → Option Bool} (h : Ext f g) (x : Fin t) (hx : f x ≠ none) : code g x = code f x := by
  unfold code
  rw [h x hx]

theorem lets_mono {f g : Fin t → Option Bool} (h : Ext f g) : lets f ⊆ lets g := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := (mem_lets f a).mp ha
  exact (mem_lets g _).mpr ⟨x, by rw [h x hx]; exact hx, code_ext h x hx⟩

theorem card_lets (f : Fin t → Option Bool) : (lets f).card = (AST.dom f).card := by
  unfold lets
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact (code_inj f f x y ((mem_dom' f x).mp hx) ((mem_dom' f y).mp hy) hxy).1

theorem lets_inj {f g : Fin t → Option Bool} (h : lets f = lets g) : f = g := by
  have key : ∀ f g : Fin t → Option Bool, lets f = lets g → ∀ x, f x ≠ none → g x = f x := by
    intro f g h x hx
    have hm : code f x ∈ lets g := h ▸ (mem_lets f _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hc⟩ := (mem_lets g _).mp hm
    obtain ⟨e, e2⟩ := code_inj g f y x hy hx hc
    rw [e] at e2
    exact e2
  funext x
  by_cases hx : f x = none
  · by_cases hg : g x = none
    · rw [hx, hg]
    · exact key g f h.symm x hg
  · exact (key f g h x hx).symm

/-! ## Binary weights of finite sets of naturals (the colex order) -/

/-- The binary weight of a finite set of naturals. -/
def esum (s : Finset ℕ) : ℕ := ∑ x ∈ s, 2 ^ x

theorem sum_range_pow (m : ℕ) : ∑ x ∈ Finset.range m, 2 ^ x < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    first | omega | linarith

theorem sum_pow_lt (X : Finset ℕ) (m : ℕ) (h : ∀ x ∈ X, x < m) : ∑ x ∈ X, 2 ^ x < 2 ^ m := by
  have hsub : X ⊆ Finset.range m := fun x hx => Finset.mem_range.mpr (h x hx)
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_range_pow m)

theorem esum_lt (s s' : Finset ℕ) (m : ℕ) (hm : m ∈ s') (hms : m ∉ s) (h : ∀ x ∈ s, x ∉ s' → x < m) :
    esum s < esum s' := by
  unfold esum
  have e1 := Finset.sum_sdiff (f := fun x : ℕ => 2 ^ x) (Finset.inter_subset_left : s ∩ s' ⊆ s)
  have e2 := Finset.sum_sdiff (f := fun x : ℕ => 2 ^ x) (Finset.inter_subset_right : s ∩ s' ⊆ s')
  have h1 : ∑ x ∈ s \ (s ∩ s'), 2 ^ x < 2 ^ m := by
    refine sum_pow_lt _ m (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    exact h x hx1 (fun hx3 => hx2 (Finset.mem_inter.mpr ⟨hx1, hx3⟩))
  have h2 : 2 ^ m ≤ ∑ x ∈ s' \ (s ∩ s'), 2 ^ x :=
    Finset.single_le_sum (f := fun x : ℕ => 2 ^ x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_sdiff.mpr ⟨hm, fun h3 => hms (Finset.mem_inter.mp h3).1⟩)
  first | omega | linarith

theorem esum_ne (s s' : Finset ℕ) (h : s ≠ s') : esum s < esum s' ∨ esum s' < esum s := by
  have hD : ((s \ s') ∪ (s' \ s)).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hE
    exact h (Finset.Subset.antisymm hE.1 hE.2)
  have hmD : ((s \ s') ∪ (s' \ s)).max' hD ∈ (s \ s') ∪ (s' \ s) := Finset.max'_mem _ hD
  have hle : ∀ x ∈ (s \ s') ∪ (s' \ s), x ≤ ((s \ s') ∪ (s' \ s)).max' hD := fun x hx => Finset.le_max' _ x hx
  generalize ((s \ s') ∪ (s' \ s)).max' hD = m at hmD hle
  rcases Finset.mem_union.mp hmD with hm | hm
  · right
    refine esum_lt s' s m (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hm).2 (fun x hx hxs => ?_)
    have := hle x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩))
    rcases lt_or_eq_of_le this with h' | h'
    · exact h'
    · exfalso
      rw [h'] at hx
      exact (Finset.mem_sdiff.mp hm).2 hx
  · left
    refine esum_lt s s' m (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hm).2 (fun x hx hxs => ?_)
    have := hle x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩))
    rcases lt_or_eq_of_le this with h' | h'
    · exact h'
    · exfalso
      rw [h'] at hx
      exact (Finset.mem_sdiff.mp hm).2 hx

/-- The binary weight of the code set of a signed partial function. -/
noncomputable def wt {t : ℕ} (f : Fin t → Option Bool) : ℕ := esum (lets f)

theorem code_lt_t {t : ℕ} (f : Fin t → Option Bool) (x : Fin t) (h : code f x < t) : code f x = x.val := by
  unfold code at h ⊢
  split_ifs at h ⊢ <;> omega

/-! ## The order on chains -/

variable {S : Finset (Fin t)}

/-- `c'` comes before `c`: at the first member where they differ, the code set of `c'` is smaller in colex. -/
def CLt (c' c : MaxChainOn S) : Prop :=
  ∃ k : Fin ((S.card + 1) / 2), (∀ i, i < k → c'.mem i = c.mem i) ∧ wt (c'.mem k) < wt (c.mem k)

theorem clt_sto : IsStrictTotalOn (fun _ => True) (@CLt t S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c _ ⟨k, _, h⟩
    exact lt_irrefl _ h
  · intro a b c _ _ _ ⟨k, hk, h1⟩ ⟨m, hm, h2⟩
    rcases lt_trichotomy k m with h | h | h
    · refine ⟨k, fun i hi => (hk i hi).trans (hm i (hi.trans h)), ?_⟩
      rw [← hm k h]
      exact h1
    · subst h
      exact ⟨k, fun i hi => (hk i hi).trans (hm i hi), lt_trans h1 h2⟩
    · refine ⟨m, fun i hi => (hk i (hi.trans h)).trans (hm i hi), ?_⟩
      rw [hk m h]
      exact h2
  · intro a b _ _ hne
    have hD : (Finset.univ.filter (fun i => a.mem i ≠ b.mem i)).Nonempty := by
      by_contra hE
      apply hne
      apply GLUAP.maxChain_ext
      funext i
      by_contra hi
      exact hE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set k := (Finset.univ.filter (fun i => a.mem i ≠ b.mem i)).min' hD with hkdef
    have hk : a.mem k ≠ b.mem k := (Finset.mem_filter.mp (Finset.min'_mem _ hD)).2
    have hlow : ∀ i, i < k → a.mem i = b.mem i := by
      intro i hi
      by_contra hne'
      have hiD : i ∈ Finset.univ.filter (fun i => a.mem i ≠ b.mem i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
      have := Finset.min'_le _ i hiD
      rw [← hkdef] at this
      exact absurd hi (not_lt.mpr this)
    have hl : lets (a.mem k) ≠ lets (b.mem k) := fun e => hk (lets_inj e)
    rcases esum_ne _ _ hl with h | h
    · exact Or.inl ⟨k, hlow, h⟩
    · exact Or.inr ⟨k, fun i hi => (hlow i hi).symm, h⟩

/-! ## Replacing one member -/

/-- The chain `c` with the member `l` replaced by `f`. -/
noncomputable def repl (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) (f : Fin t → Option Bool)
    (hS : AST.dom f ⊆ S) (hc : (AST.dom f).card = 2 * l.val + 1)
    (hlo : ∀ i, i < l → Ext (c.mem i) f) (hhi : ∀ i, l < i → Ext f (c.mem i)) : MaxChainOn S where
  mem i := if i = l then f else c.mem i
  dom_sub i := by
    by_cases h : i = l
    · simp only [h, if_true]; exact hS
    · simp only [h, if_false]; exact c.dom_sub i
  card_dom i := by
    by_cases h : i = l
    · simp only [h, if_true]; exact hc
    · simp only [h, if_false]; exact c.card_dom i
  mono i j hij := by
    by_cases hi : i = l <;> by_cases hj : j = l
    · simp only [hi, hj, if_true]; intro C hC; rfl
    · simp only [hi, hj, if_true, if_false]
      exact hhi j (lt_of_le_of_ne (hi ▸ hij) (fun e => hj (e.symm.trans rfl)))
    · simp only [hi, hj, if_true, if_false]
      exact hlo i (lt_of_le_of_ne (hj ▸ hij) hi)
    · simp only [hi, hj, if_false]
      exact c.mono i j hij

theorem repl_lt (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) (f : Fin t → Option Bool)
    (hS : AST.dom f ⊆ S) (hc : (AST.dom f).card = 2 * l.val + 1)
    (hlo : ∀ i, i < l → Ext (c.mem i) f) (hhi : ∀ i, l < i → Ext f (c.mem i))
    (hcol : wt f < wt (c.mem l)) :
    CLt (repl c l f hS hc hlo hhi) c ∧ ∀ i, i ≠ l → c.mem i ∈ Set.range (repl c l f hS hc hlo hhi).mem := by
  refine ⟨⟨l, fun i hi => ?_, ?_⟩, fun i hi => ⟨i, ?_⟩⟩
  · show (if i = l then f else c.mem i) = c.mem i
    rw [if_neg (ne_of_lt hi)]
  · show wt (if l = l then f else c.mem l) < _
    rw [if_pos rfl]
    exact hcol
  · show (if i = l then f else c.mem i) = c.mem i
    rw [if_neg hi]

/-! ## The new letters of a member -/

/-- The codes new at member `l` (those of `c.mem l` not in `c.mem (l - 1)`; all of `c.mem 0` at `l = 0`). -/
noncomputable def newL (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) : Finset ℕ :=
  if h : l.val = 0 then lets (c.mem l) else lets (c.mem l) \ lets (c.mem ⟨l.val - 1, by omega⟩)

theorem not_mem_prev (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) (a : ℕ) (ha : a ∈ newL c l)
    (i : Fin ((S.card + 1) / 2)) (hi : i < l) : a ∉ lets (c.mem i) := by
  unfold newL at ha
  have hl : l.val ≠ 0 := by have := Fin.lt_def.mp hi; omega
  rw [dif_neg hl] at ha
  intro hai
  have hle : i ≤ (⟨l.val - 1, by omega⟩ : Fin ((S.card + 1) / 2)) := by
    rw [Fin.le_def]; have := Fin.lt_def.mp hi; simp; omega
  exact (Finset.mem_sdiff.mp ha).2 (lets_mono (c.mono _ _ hle) hai)

theorem mem_newL (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) (a : ℕ) :
    a ∈ newL c l ↔ a ∈ lets (c.mem l) ∧ ∀ i, i < l → a ∉ lets (c.mem i) := by
  constructor
  · intro ha
    refine ⟨?_, fun i hi => not_mem_prev c l a ha i hi⟩
    unfold newL at ha
    split_ifs at ha
    · exact ha
    · exact (Finset.mem_sdiff.mp ha).1
  · rintro ⟨ha, hp⟩
    unfold newL
    split_ifs with h
    · exact ha
    · exact Finset.mem_sdiff.mpr ⟨ha, hp _ (by rw [Fin.lt_def]; simp; omega)⟩

/-- The element of a code in a member. -/
theorem elem_of (f : Fin t → Option Bool) (a : ℕ) (ha : a ∈ lets f) : ∃ x, f x ≠ none ∧ code f x = a :=
  (mem_lets f a).mp ha

/-! ## Local descents give marked members -/

/-- No local improvement at `l`: no chain with all members but `l` kept comes before `c`. -/
def NoImp (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) : Prop :=
  ¬ ∃ c', CLt c' c ∧ ∀ i, i ≠ l → c.mem i ∈ Set.range c'.mem

/-- (NI-mid) no improvement at `l` with `l + 1` a member: every new code at `l` is below every new code at `l + 1`. -/
theorem noImp_mid (c : MaxChainOn S) (l l1 : Fin ((S.card + 1) / 2)) (hl1 : l1.val = l.val + 1) (hno : NoImp c l)
    (a : ℕ) (ha : a ∈ newL c l) (b : ℕ) (hb : b ∈ newL c l1) : a < b := by
  by_contra hab
  push_neg at hab
  have hll1 : l < l1 := by rw [Fin.lt_def]; omega
  obtain ⟨haL, haP⟩ := (mem_newL c l a).mp ha
  obtain ⟨hbL, hbP⟩ := (mem_newL c l1 b).mp hb
  have hab' : b < a := by
    rcases lt_or_eq_of_le hab with h | h
    · exact h
    · exact absurd (h ▸ haL) (hbP l hll1)
  obtain ⟨ea, hea, hca⟩ := elem_of _ a haL
  obtain ⟨eb, heb, hcb⟩ := elem_of _ b hbL
  have hebl : c.mem l eb = none := by
    by_contra hn
    apply hbP l hll1
    rw [← hcb, code_ext (c.mono l l1 (le_of_lt hll1)) eb hn]
    exact (mem_lets _ _).mpr ⟨eb, hn, rfl⟩
  have hne : ea ≠ eb := fun e => hea (e ▸ hebl)
  let g := c.mem l1
  let f : Fin t → Option Bool := fun x => if x ≠ ea ∧ (c.mem l x ≠ none ∨ x = eb) then g x else none
  have hext_lg : Ext (c.mem l) g := c.mono l l1 (le_of_lt hll1)
  have hf_ne : ∀ x, f x ≠ none ↔ x ≠ ea ∧ (c.mem l x ≠ none ∨ x = eb) := by
    intro x
    simp only [f]
    split_ifs with h
    · refine ⟨fun _ => h, fun _ => ?_⟩
      rcases h.2 with h2 | h2
      · rw [hext_lg x h2]; exact h2
      · rw [h2]; exact heb
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
  have hdom : AST.dom f = insert eb ((AST.dom (c.mem l)).erase ea) := by
    ext x
    rw [mem_dom', hf_ne, Finset.mem_insert, Finset.mem_erase, mem_dom']
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl h2
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨h ▸ hne.symm, Or.inr h⟩
      · exact ⟨h1, Or.inl h2⟩
  have hS : AST.dom f ⊆ S := by
    intro x hx
    rw [mem_dom', hf_ne] at hx
    rcases hx.2 with h | h
    · exact c.dom_sub l ((mem_dom' _ x).mpr h)
    · rw [h]; exact c.dom_sub l1 ((mem_dom' _ eb).mpr heb)
  have hc : (AST.dom f).card = 2 * l.val + 1 := by
    rw [hdom, Finset.card_insert_of_notMem, Finset.card_erase_of_mem ((mem_dom' _ ea).mpr hea), c.card_dom l]
    · omega
    · intro h
      exact ((mem_dom' _ eb).mp (Finset.mem_of_mem_erase h)) hebl
  have hfg : ∀ x, f x ≠ none → f x = g x := by
    intro x hx
    simp only [f]
    rw [if_pos ((hf_ne x).mp hx)]
  have hlo : ∀ i, i < l → Ext (c.mem i) f := by
    intro i hi x hx
    have hxl : c.mem l x ≠ none := by rw [c.mono i l (le_of_lt hi) x hx]; exact hx
    have hxa : x ≠ ea := by
      intro e
      apply haP i hi
      rw [← hca, ← e, code_ext (c.mono i l (le_of_lt hi)) x hx]
      exact (mem_lets _ _).mpr ⟨x, hx, rfl⟩
    rw [hfg x ((hf_ne x).mpr ⟨hxa, Or.inl hxl⟩)]
    exact ext_trans (c.mono i l (le_of_lt hi)) hext_lg x hx
  have hhi : ∀ i, l < i → Ext f (c.mem i) := by
    intro i hi x hx
    rw [hfg x hx]
    have hl1i : l1 ≤ i := by rw [Fin.le_def]; have := Fin.lt_def.mp hi; omega
    have hgx : g x ≠ none := by rw [← hfg x hx]; exact hx
    exact c.mono l1 i hl1i x hgx
  have hcol : wt f < wt (c.mem l) := by
    show esum (lets f) < esum (lets (c.mem l))
    refine esum_lt (lets f) (lets (c.mem l)) a haL ?_ ?_
    · intro haf
      obtain ⟨x, hx, hcx⟩ := (mem_lets f a).mp haf
      have hfx := hfg x hx
      have : code f x = code (c.mem l) ea := by rw [hcx, hca]
      have e := code_inj f (c.mem l) x ea hx hea this
      exact ((hf_ne x).mp hx).1 e.1
    · intro b' hb' hb'n
      obtain ⟨x, hx, hcx⟩ := (mem_lets f b').mp hb'
      obtain ⟨hxa, hxl | hxb⟩ := (hf_ne x).mp hx
      · exfalso
        apply hb'n
        rw [← hcx]
        have : code f x = code (c.mem l) x := by
          unfold code; rw [hfg x hx, hext_lg x hxl]
        rw [this]
        exact (mem_lets _ _).mpr ⟨x, hxl, rfl⟩
      · rw [← hcx, hxb]
        have : code f eb = code g eb := by unfold code; rw [hfg eb (hxb ▸ hx)]
        rw [this, hcb]
        exact hab'
  exact hno ⟨_, repl_lt c l f hS hc hlo hhi hcol⟩

/-! ## Facts about members -/

theorem mem_range_iff (c c' : MaxChainOn S) (i : Fin ((S.card + 1) / 2)) :
    c.mem i ∈ Set.range c'.mem ↔ c'.mem i = c.mem i := by
  constructor
  · rintro ⟨j, hj⟩
    have h1 := c'.card_dom j
    have h2 := c.card_dom i
    rw [hj] at h1
    have : j = i := Fin.ext (by omega)
    rw [this] at hj
    exact hj
  · intro h
    exact ⟨i, h⟩

theorem newL_nonempty (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) (hj : 0 < j.val) : (newL c j).Nonempty := by
  unfold newL
  rw [dif_neg (by omega)]
  by_contra hE
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE
  have h1 := Finset.card_le_card hE
  rw [card_lets, card_lets, c.card_dom, c.card_dom] at h1
  have h2 : ((⟨j.val - 1, by omega⟩ : Fin ((S.card + 1) / 2)).val) = j.val - 1 := rfl
  omega

/-- First appearance of an element in a chain: its code there is new, and stays the same above. -/
theorem first_app (c : MaxChainOn S) (z : Fin t) (j : Fin ((S.card + 1) / 2)) (hz : c.mem j z ≠ none) :
    ∃ j' : Fin ((S.card + 1) / 2), j' ≤ j ∧ c.mem j' z ≠ none ∧ code (c.mem j') z ∈ newL c j' ∧
      c.mem j z = c.mem j' z ∧ code (c.mem j) z = code (c.mem j') z := by
  have hne : (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => c.mem i z ≠ none)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hmin : ∀ i : Fin ((S.card + 1) / 2), c.mem i z ≠ none →
      (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => c.mem i z ≠ none)).min' hne ≤ i :=
    fun i hi => Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hj'm : c.mem ((Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => c.mem i z ≠ none)).min' hne) z ≠ none :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  generalize (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => c.mem i z ≠ none)).min' hne = j' at hmin hj'm
  have hj'le : j' ≤ j := hmin j hz
  have hext := c.mono j' j hj'le
  refine ⟨j', hj'le, hj'm, (mem_newL c j' _).mpr ⟨(mem_lets _ _).mpr ⟨z, hj'm, rfl⟩, fun i hi hin => ?_⟩,
    hext z hj'm, code_ext hext z hj'm⟩
  obtain ⟨y, hy, hcy⟩ := (mem_lets _ _).mp hin
  obtain ⟨e, _⟩ := code_inj _ _ y z hy hj'm hcy
  rw [e] at hy
  exact absurd hi (not_lt.mpr (hmin i hy))

theorem early_in (c c' : MaxChainOn S) (k : Fin ((S.card + 1) / 2)) (hk : ∀ i, i < k → c'.mem i = c.mem i)
    (z : Fin t) (j' : Fin ((S.card + 1) / 2)) (hj' : j' < k) (hz : c.mem j' z ≠ none) :
    code (c'.mem k) z ∈ lets (c.mem k) := by
  have hz' : c'.mem j' z ≠ none := by rw [hk j' hj']; exact hz
  have h1 : code (c'.mem k) z = code (c'.mem j') z := code_ext (c'.mono j' k (le_of_lt hj')) z hz'
  rw [h1, hk j' hj']
  exact lets_mono (c.mono j' k (le_of_lt hj')) ((mem_lets _ _).mpr ⟨z, hz, rfl⟩)

/-- Chaining (NI-mid) along a run of members without local improvement. -/
theorem chain_lt (c : MaxChainOn S) (k : Fin ((S.card + 1) / 2)) (m : ℕ)
    (hno : ∀ i : Fin ((S.card + 1) / 2), k ≤ i → i.val < k.val + m → NoImp c i) :
    ∀ d : ℕ, ∀ j : Fin ((S.card + 1) / 2), j.val = k.val + d + 1 → j.val ≤ k.val + m →
      ∀ x ∈ newL c k, ∀ w ∈ newL c j, x < w := by
  intro d
  induction d with
  | zero =>
    intro j hj hjm x hx w hw
    exact noImp_mid c k j (by omega) (hno k le_rfl (by omega)) x hx w hw
  | succ d ih =>
    intro j hj hjm x hx w hw
    have hjp : k.val + d + 1 < (S.card + 1) / 2 := by have := j.isLt; omega
    obtain ⟨z, hz⟩ := newL_nonempty c ⟨k.val + d + 1, hjp⟩ (by show 0 < k.val + d + 1; omega)
    have h1 := ih ⟨k.val + d + 1, hjp⟩ rfl (by show k.val + d + 1 ≤ k.val + m; omega) x hx z hz
    have h2 := noImp_mid c ⟨k.val + d + 1, hjp⟩ j (by show j.val = k.val + d + 1 + 1; omega)
      (hno ⟨k.val + d + 1, hjp⟩ (Fin.le_def.mpr (by show k.val ≤ k.val + d + 1; omega))
        (by show k.val + d + 1 < k.val + m; omega)) z hz w hw
    omega

/-! ## The last member -/

/-- (NI-top, signs) no improvement at the last member: its new codes are minus codes. -/
theorem noImp_top_sign (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) (htop : l.val + 1 = (S.card + 1) / 2)
    (hno : NoImp c l) (a : ℕ) (ha : a ∈ newL c l) : a < t := by
  by_contra hat
  push_neg at hat
  obtain ⟨haL, haP⟩ := (mem_newL c l a).mp ha
  obtain ⟨ea, hea, hca⟩ := elem_of _ a haL
  have hsg : c.mem l ea = some true := by
    by_contra hn
    have h1 : code (c.mem l) ea = ea.val := by unfold code; rw [if_neg hn]
    have := ea.isLt
    omega
  let f : Fin t → Option Bool := fun x => if x = ea then some false else c.mem l x
  have hfe : f ea = some false := by simp [f]
  have hfx : ∀ x, x ≠ ea → f x = c.mem l x := by intro x hx; simp only [f]; rw [if_neg hx]
  have hf_ne : ∀ x, f x ≠ none ↔ c.mem l x ≠ none := by
    intro x
    by_cases h : x = ea
    · rw [h, hfe, hsg]; simp
    · rw [hfx x h]
  have hdom : AST.dom f = AST.dom (c.mem l) := by
    ext x
    rw [mem_dom', mem_dom', hf_ne]
  have hS : AST.dom f ⊆ S := by rw [hdom]; exact c.dom_sub l
  have hc : (AST.dom f).card = 2 * l.val + 1 := by rw [hdom]; exact c.card_dom l
  have hlo : ∀ i, i < l → Ext (c.mem i) f := by
    intro i hi x hx
    have hxa : x ≠ ea := by
      intro e
      apply haP i hi
      rw [← hca, ← e, code_ext (c.mono i l (le_of_lt hi)) x hx]
      exact (mem_lets _ _).mpr ⟨x, hx, rfl⟩
    rw [hfx x hxa]
    exact c.mono i l (le_of_lt hi) x hx
  have hhi : ∀ i, l < i → Ext f (c.mem i) := by
    intro i hi
    exfalso
    have := i.isLt
    have := Fin.lt_def.mp hi
    omega
  have hcfe : code f ea = ea.val := by unfold code; rw [hfe]; simp
  have hcfx : ∀ x, x ≠ ea → code f x = code (c.mem l) x := by intro x hx; unfold code; rw [hfx x hx]
  have hcol : wt f < wt (c.mem l) := by
    show esum (lets f) < esum (lets (c.mem l))
    refine esum_lt (lets f) (lets (c.mem l)) a haL ?_ ?_
    · intro haf
      obtain ⟨x, hx, hcx⟩ := (mem_lets f a).mp haf
      by_cases hxe : x = ea
      · rw [hxe, hcfe] at hcx
        have := ea.isLt
        omega
      · rw [hcfx x hxe, ← hca] at hcx
        exact hxe (code_inj _ _ x ea ((hf_ne x).mp hx) hea hcx).1
    · intro b hb hbn
      obtain ⟨x, hx, hcx⟩ := (mem_lets f b).mp hb
      by_cases hxe : x = ea
      · rw [hxe, hcfe] at hcx
        have := ea.isLt
        omega
      · exfalso
        apply hbn
        rw [← hcx, hcfx x hxe]
        exact (mem_lets _ _).mpr ⟨x, (hf_ne x).mp hx, rfl⟩
  exact hno ⟨_, repl_lt c l f hS hc hlo hhi hcol⟩

/-- (NI-top, unused element) no improvement at the last member: its new codes are below every unused element of `S`. -/
theorem noImp_top_unused (c : MaxChainOn S) (l : Fin ((S.card + 1) / 2)) (htop : l.val + 1 = (S.card + 1) / 2)
    (hno : NoImp c l) (a : ℕ) (ha : a ∈ newL c l) (u : Fin t) (huS : u ∈ S) (hu : c.mem l u = none) :
    a < u.val := by
  by_contra hau
  push_neg at hau
  obtain ⟨haL, haP⟩ := (mem_newL c l a).mp ha
  obtain ⟨ea, hea, hca⟩ := elem_of _ a haL
  have hne : ea ≠ u := fun e => hea (by rw [e]; exact hu)
  have hau' : u.val < a := by
    rcases lt_or_eq_of_le hau with h | h
    · exact h
    · exfalso
      have hu' := u.isLt
      unfold code at hca
      split_ifs at hca
      · omega
      · exact hne (Fin.ext (by omega))
  let f : Fin t → Option Bool := fun x => if x = u then some false else if x = ea then none else c.mem l x
  have hfu : f u = some false := by simp [f]
  have hfa : f ea = none := by simp [f, hne]
  have hfx : ∀ x, x ≠ u → x ≠ ea → f x = c.mem l x := by
    intro x h1 h2; simp only [f]; rw [if_neg h1, if_neg h2]
  have hf_ne : ∀ x, f x ≠ none ↔ x = u ∨ (x ≠ ea ∧ c.mem l x ≠ none) := by
    intro x
    by_cases h1 : x = u
    · rw [h1, hfu]
      constructor
      · intro _; exact Or.inl rfl
      · intro _; simp
    · by_cases h2 : x = ea
      · rw [h2, hfa]
        constructor
        · intro h; exact absurd rfl h
        · rintro (h | ⟨h, _⟩)
          · exact absurd (h2.trans h) h1
          · exact absurd rfl h
      · rw [hfx x h1 h2]
        constructor
        · intro h; exact Or.inr ⟨h2, h⟩
        · rintro (h | ⟨_, h⟩)
          · exact absurd h h1
          · exact h
  have hdom : AST.dom f = insert u ((AST.dom (c.mem l)).erase ea) := by
    ext x
    rw [mem_dom', hf_ne, Finset.mem_insert, Finset.mem_erase, mem_dom']
  have hS : AST.dom f ⊆ S := by
    intro x hx
    rw [mem_dom', hf_ne] at hx
    rcases hx with h | ⟨_, h⟩
    · rw [h]; exact huS
    · exact c.dom_sub l ((mem_dom' _ x).mpr h)
  have hc : (AST.dom f).card = 2 * l.val + 1 := by
    rw [hdom, Finset.card_insert_of_notMem, Finset.card_erase_of_mem ((mem_dom' _ ea).mpr hea), c.card_dom l]
    · omega
    · intro h
      exact ((mem_dom' _ u).mp (Finset.mem_of_mem_erase h)) hu
  have hlo : ∀ i, i < l → Ext (c.mem i) f := by
    intro i hi x hx
    have hxl : c.mem l x ≠ none := by rw [c.mono i l (le_of_lt hi) x hx]; exact hx
    have hxu : x ≠ u := fun e => hxl (by rw [e]; exact hu)
    have hxa : x ≠ ea := by
      intro e
      apply haP i hi
      rw [← hca, ← e, code_ext (c.mono i l (le_of_lt hi)) x hx]
      exact (mem_lets _ _).mpr ⟨x, hx, rfl⟩
    rw [hfx x hxu hxa]
    exact c.mono i l (le_of_lt hi) x hx
  have hhi : ∀ i, l < i → Ext f (c.mem i) := by
    intro i hi
    exfalso
    have := i.isLt
    have := Fin.lt_def.mp hi
    omega
  have hcfu : code f u = u.val := by unfold code; rw [hfu]; simp
  have hcfx : ∀ x, x ≠ u → x ≠ ea → code f x = code (c.mem l) x := by
    intro x h1 h2; unfold code; rw [hfx x h1 h2]
  have hcol : wt f < wt (c.mem l) := by
    show esum (lets f) < esum (lets (c.mem l))
    refine esum_lt (lets f) (lets (c.mem l)) a haL ?_ ?_
    · intro haf
      obtain ⟨x, hx, hcx⟩ := (mem_lets f a).mp haf
      rcases (hf_ne x).mp hx with h | ⟨h1, h2⟩
      · rw [h, hcfu] at hcx
        omega
      · have hxu : x ≠ u := fun e => h2 (by rw [e]; exact hu)
        rw [hcfx x hxu h1, ← hca] at hcx
        exact h1 (code_inj _ _ x ea h2 hea hcx).1
    · intro b hb hbn
      obtain ⟨x, hx, hcx⟩ := (mem_lets f b).mp hb
      rcases (hf_ne x).mp hx with h | ⟨h1, h2⟩
      · rw [h, hcfu] at hcx
        omega
      · exfalso
        apply hbn
        have hxu : x ≠ u := fun e => h2 (by rw [e]; exact hu)
        rw [← hcx, hcfx x hxu h1]
        exact (mem_lets _ _).mpr ⟨x, h2, rfl⟩
  exact hno ⟨_, repl_lt c l f hS hc hlo hhi hcol⟩

/-! ## The shelling -/

theorem chainsh : CHAINSH := by
  intro t S
  refine ⟨CLt, clt_sto, ?_⟩
  rintro c A _ ⟨c', hlt, hAc'⟩
  by_contra hcon
  have hNo : ∀ j, c.mem j ∉ A → NoImp c j := by
    intro j hj himp
    exact hcon ⟨j, hj, himp⟩
  obtain ⟨k, hk, hE⟩ := hlt
  have hAg : ∀ i, c.mem i ∈ A → c'.mem i = c.mem i := fun i hi => (mem_range_iff c c' i).mp (hAc' hi)
  have hkA : c.mem k ∉ A := by
    intro hkA
    rw [hAg k hkA] at hE
    exact lt_irrefl _ hE
  have KEY : ∀ x ∈ newL c k, ∀ y ∈ lets (c'.mem k), y ∉ lets (c.mem k) → x < y := by
    by_cases hP : ∃ j0 : Fin ((S.card + 1) / 2), k < j0 ∧ c.mem j0 ∈ A
    · -- a later member lies in `A`: the first one bounds the run
      have hPn : (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => k < i ∧ c.mem i ∈ A)).Nonempty := by
        obtain ⟨j0, h1, h2⟩ := hP
        exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      have hmin : ∀ i : Fin ((S.card + 1) / 2), k < i → c.mem i ∈ A →
          (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => k < i ∧ c.mem i ∈ A)).min' hPn ≤ i :=
        fun i h1 h2 => Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      have hj0m : k < (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => k < i ∧ c.mem i ∈ A)).min' hPn ∧
          c.mem ((Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => k < i ∧ c.mem i ∈ A)).min' hPn) ∈ A :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hPn)).2
      generalize (Finset.univ.filter (fun i : Fin ((S.card + 1) / 2) => k < i ∧ c.mem i ∈ A)).min' hPn = j0 at hmin hj0m
      have hNoS : ∀ i : Fin ((S.card + 1) / 2), k ≤ i → i.val < k.val + (j0.val - k.val) → NoImp c i := by
        intro i hki hij
        apply hNo i
        intro hiA
        rcases lt_or_eq_of_le hki with h | h
        · have := Fin.le_def.mp (hmin i h hiA)
          omega
        · rw [← h] at hiA
          exact hkA hiA
      have hagree : c'.mem j0 = c.mem j0 := hAg j0 hj0m.2
      intro x hx y hy hyn
      obtain ⟨z, hz, hcz⟩ := (mem_lets _ y).mp hy
      have hkj0 : k ≤ j0 := le_of_lt hj0m.1
      have hz0 : c.mem j0 z = c'.mem k z := by rw [← hagree]; exact c'.mono k j0 hkj0 z hz
      have hc0 : code (c.mem j0) z = y := by rw [← hcz, ← hagree]; exact code_ext (c'.mono k j0 hkj0) z hz
      have hz0' : c.mem j0 z ≠ none := by rw [hz0]; exact hz
      obtain ⟨j', hj'le, hj'z, hj'new, _, hcj'⟩ := first_app c z j0 hz0'
      rcases lt_trichotomy j' k with h | h | h
      · exfalso
        apply hyn
        rw [← hcz]
        exact early_in c c' k hk z j' h hj'z
      · exfalso
        apply hyn
        rw [← hc0, hcj', h]
        exact (mem_lets _ _).mpr ⟨z, by rw [← h]; exact hj'z, rfl⟩
      · have := chain_lt c k (j0.val - k.val) hNoS (j'.val - k.val - 1) j'
          (by have := Fin.lt_def.mp h; omega)
          (by have := Fin.le_def.mp hj'le; have := Fin.lt_def.mp hj0m.1; omega) x hx _ hj'new
        rw [← hc0, hcj']
        exact this
    · -- no later member lies in `A`: the run reaches the last member
      push_neg at hP
      obtain ⟨top, htop⟩ : ∃ top : Fin ((S.card + 1) / 2), top.val + 1 = (S.card + 1) / 2 :=
        ⟨⟨(S.card + 1) / 2 - 1, by have := k.isLt; omega⟩,
          by show (S.card + 1) / 2 - 1 + 1 = (S.card + 1) / 2; have := k.isLt; omega⟩
      have hle_top : ∀ i : Fin ((S.card + 1) / 2), i ≤ top := fun i => Fin.le_def.mpr (by have := i.isLt; omega)
      have hNoT : ∀ i : Fin ((S.card + 1) / 2), k ≤ i → NoImp c i := by
        intro i hki
        apply hNo i
        rcases lt_or_eq_of_le hki with h | h
        · exact hP i h
        · rw [← h]; exact hkA
      have hNoS : ∀ j : Fin ((S.card + 1) / 2), k ≤ j → ∀ i : Fin ((S.card + 1) / 2), j ≤ i →
          i.val < j.val + (top.val + 1 - j.val) → NoImp c i :=
        fun j hj i hji _ => hNoT i (le_trans hj hji)
      have T2 : ∀ j : Fin ((S.card + 1) / 2), k ≤ j → ∀ w ∈ newL c j, w < t := by
        intro j hj w hw
        rcases lt_or_eq_of_le (hle_top j) with h | h
        · obtain ⟨z, hz⟩ := newL_nonempty c top (by have := Fin.lt_def.mp h; omega)
          have h1 := chain_lt c j (top.val + 1 - j.val) (hNoS j hj) (top.val - j.val - 1) top
            (by have := Fin.lt_def.mp h; omega) (by omega) w hw z hz
          have h2 := noImp_top_sign c top htop (hNoT top (le_trans hj (hle_top j))) z hz
          omega
        · rw [h] at hw
          exact noImp_top_sign c top htop (hNoT top (le_trans hj (hle_top j))) w hw
      have T3 : ∀ x ∈ newL c k, ∀ u : Fin t, u ∈ S → c.mem top u = none → x < u.val := by
        intro x hx u huS hu
        rcases lt_or_eq_of_le (hle_top k) with h | h
        · obtain ⟨z, hz⟩ := newL_nonempty c top (by have := Fin.lt_def.mp h; omega)
          have h1 := chain_lt c k (top.val + 1 - k.val) (hNoS k le_rfl) (top.val - k.val - 1) top
            (by have := Fin.lt_def.mp h; omega) (by omega) x hx z hz
          have h2 := noImp_top_unused c top htop (hNoT top (hle_top k)) z hz u huS hu
          omega
        · rw [h] at hx
          exact noImp_top_unused c top htop (hNoT top (hle_top k)) x hx u huS hu
      intro x hx y hy hyn
      obtain ⟨z, hz, hcz⟩ := (mem_lets _ y).mp hy
      have hxt := T2 k le_rfl x hx
      by_cases hzt : c.mem top z = none
      · have h1 := T3 x hx z (c'.dom_sub k ((mem_dom' _ z).mpr hz)) hzt
        have h2 := code_ge (c'.mem k) z
        omega
      · obtain ⟨j', _, hj'z, hj'new, _, _⟩ := first_app c z top hzt
        rcases lt_trichotomy j' k with h | h | h
        · exfalso
          apply hyn
          rw [← hcz]
          exact early_in c c' k hk z j' h hj'z
        · by_contra hxy
          push_neg at hxy
          have hy1 : code (c'.mem k) z = z.val := code_lt_t _ _ (by omega)
          have hy2 : code (c.mem j') z = z.val := code_lt_t _ _ (T2 j' (le_of_eq h.symm) _ hj'new)
          apply hyn
          rw [← hcz, hy1, ← hy2, h]
          exact (mem_lets _ _).mpr ⟨z, by rw [← h]; exact hj'z, rfl⟩
        · have hy2 : code (c.mem j') z = z.val := code_lt_t _ _ (T2 j' (le_of_lt h) _ hj'new)
          have h1 := chain_lt c k (top.val + 1 - k.val) (hNoS k le_rfl) (j'.val - k.val - 1) j'
            (by have := Fin.lt_def.mp h; omega) (by have := Fin.le_def.mp (hle_top j'); omega) x hx _ hj'new
          have h2 := code_ge (c'.mem k) z
          omega
  -- the code sets at `k` differ only in new codes, and the new codes of `c` at `k` are the smallest
  by_cases hss : lets (c'.mem k) ⊆ lets (c.mem k)
  · have hcard : (lets (c.mem k)).card ≤ (lets (c'.mem k)).card :=
      le_of_eq (by rw [card_lets, card_lets, c.card_dom, c'.card_dom])
    have heq := Finset.eq_of_subset_of_card_le hss hcard
    have := lets_inj heq
    rw [this] at hE
    exact lt_irrefl _ hE
  · obtain ⟨m, hm, hms⟩ := Finset.not_subset.mp hss
    have hlt2 : wt (c.mem k) < wt (c'.mem k) := by
      show esum (lets (c.mem k)) < esum (lets (c'.mem k))
      refine esum_lt _ _ m hm hms (fun x hx hxs => KEY x ?_ m hm hms)
      refine (mem_newL c k x).mpr ⟨hx, fun i hi hxi => hxs ?_⟩
      rw [← hk i hi] at hxi
      exact lets_mono (c'.mono i k (le_of_lt hi)) hxi
    exact absurd hE (not_lt.mpr (le_of_lt hlt2))

end GLUC

theorem unitProof_SHELLCM : GLU.SHELLCM := GLUP.shellcm
theorem unitProof_CONCAT : GLU.CONCAT := GLUP.concat
theorem unitProof_OPENARED : GLUA.OPENARED := GLUAP.openared
theorem unitProof_CHAINSH : GLUA.CHAINSH := GLUC.chainsh

namespace HF20B

open F1

open Classical

/-- dimension `k + t - 1`. -/
def OPENBCM : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AI.AV t (n / 2))],
    AI.ValidType n L pos → (AI.setM L pos).card = 0 → 1 ≤ (AI.setE L pos).card →
      IsCM (AI.alloc n L pos) ∧ ∀ r ∈ facets (AI.alloc n L pos), r.card = AI.facetCard L pos

def UNIT_OPENBCM : Prop := OPENBCM

end HF20B

namespace HXOPENBCMAux

open F1 AI

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem weightParity (hM : (setM L pos).card = 0) (S : Finset (Fin t)) :
    wt L S % 2 = (S ∩ setP L pos).card % 2 := by
  classical
  have noM := Finset.card_eq_zero.mp hM
  have odd_iff (c : Fin t) : L c % 2 = 1 ↔ c ∈ setP L pos := by
    simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and, IsP]
    refine ⟨fun hc => ⟨?_, hc⟩, And.right⟩
    cases hp : pos c with
    | true => rfl
    | false =>
      have hm : c ∈ setM L pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hc⟩
      simp [noM] at hm
  induction S using Finset.induction_on with
  | empty => simp [wt]
  | @insert c S hc ih =>
    have hci : c ∉ S ∩ setP L pos := fun h => hc (Finset.mem_inter.mp h).1
    by_cases h : c ∈ setP L pos
    · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem hci]
      simp only [wt, Finset.sum_insert hc] at ih ⊢
      have := (odd_iff c).mpr h
      omega
    · rw [Finset.insert_inter_of_notMem h]
      simp only [wt, Finset.sum_insert hc] at ih ⊢
      have hn := mt (odd_iff c).mp h
      omega

theorem openB_rank (hT : ValidType n L pos) (hM : (setM L pos).card = 0) :
    facetCard L pos = (setE L pos).card + (setP L pos).card / 2 := by
  have hn := hT.2.2.2.2
  rw [hM, zero_add] at hn
  have hn' : setN L pos ≠ ∅ := by
    intro h
    simp [h] at hn
  have h := weightParity hM Finset.univ
  rw [Finset.univ_inter, hT.2.2.2.1, hT.2.2.1] at h
  simp only [facetCard, gam, if_neg hn', hM]
  omega

theorem openB_vertex (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {v : AV t (n / 2)} (hv : ValidVertex n L pos v) :
    hi v ≤ n / 2 ∧ ¬ IsLeftSpin (n / 2) (lo v) (hi v) ∧
    (lo v = 0 ∧ (prim v ⊆ setP L pos ∪ setE L pos) ∧ (prim v ∩ setP L pos).card % 2 = 1 ∨
     0 < lo v ∧ prim v ⊆ setE L pos) := by
  classical
  obtain ⟨hi', hw, hl, hr, hb, hls, _⟩ := hv
  obtain ⟨hab, hbm, hfull⟩ := hi'
  have evenE (S : Finset (Fin t)) (hS : S ⊆ setE L pos) : wt L S % 2 = 0 := by
    rw [weightParity hM]
    have hemi : S ∩ setP L pos = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hcS, hcP⟩ := Finset.mem_inter.mp hc
      have he : IsE L pos c := (Finset.mem_filter.mp (hS hcS)).2
      have hp : IsP L pos c := (Finset.mem_filter.mp hcP).2
      exact (by omega : ¬ (0 : ℕ) = 1) (he.2.symm.trans hp.2)
    simp [hemi]
  have hi_le : hi v ≤ n / 2 := by
    by_contra! bad
    have r : IsRight (n / 2) (hi v) := by unfold IsRight; omega
    have h := (hr r).1
    rw [Finset.card_eq_zero.mp hM, Finset.empty_union] at h
    have he := evenE _ h
    rw [hw] at he
    simp only [cap, show ¬ (0 < lo v ∧ hi v < n / 2 + 1) by omega, if_false] at he
    omega
  refine ⟨hi_le, ?_, ?_⟩
  · intro hs
    have hn := hT.2.2.2.2
    simp [hM, (hls hs).1] at hn
  · by_cases h : lo v = 0
    · refine Or.inl ⟨h, (hl h).1, ?_⟩
      rw [← weightParity hM, hw]
      simp only [cap, h, lt_irrefl, false_and, if_false, Nat.sub_zero]
      omega
    · exact Or.inr ⟨by omega, (hb ⟨by omega, by omega⟩).1⟩

def siteSet {m : ℕ} (v : AV t m) : Finset ℕ :=
  Finset.Ico (max 1 (2 * lo v)) (2 * hi v)

theorem site_card (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {v : AV t (n / 2)} (hv : ValidVertex n L pos v) :
    (siteSet v).card = wt L (prim v) := by
  have hi' := (openB_vertex hT hM hv).1
  rw [hv.2.1, siteSet, Nat.card_Ico]
  unfold cap
  split <;> omega

abbrev apart {m : ℕ} (u v : AV t m) := Perp (lo u) (hi u) (lo v) (hi v)
abbrev inside {m : ℕ} (u v : AV t m) := Sub (lo v) (hi v) (lo u) (hi u)

theorem site_gap {m : ℕ} {v : AV t m} {A : Finset (AV t m)}
    (hv : lo v < hi v) (hA : ∀ u ∈ A, inside u v ∧ (lo u, hi u) ≠ (lo v, hi v))
    (hap : (A : Set (AV t m)).Pairwise apart) :
    A.biUnion siteSet ⊂ siteSet v := by
  classical
  have mem (w : AV t m) (i : ℕ) : i ∈ siteSet w ↔ max 1 (2 * lo w) ≤ i ∧ i < 2 * hi w :=
    Finset.mem_Ico
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu, hi⟩ := Finset.mem_biUnion.mp hi
    have ⟨h1, h2⟩ := (hA u hu).1
    exact (mem _ _).mpr (by have := (mem _ _).mp hi; omega)
  · intro heq
    let a := max 1 (2 * lo v)
    have ha : a ∈ A.biUnion siteSet := by
      rw [heq]
      exact (mem _ _).mpr ⟨le_rfl, by dsimp [a]; omega⟩
    obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
    have ⟨hl, hh⟩ := (hA u hu).1
    have hne := (hA u hu).2
    have hh' := (mem _ _).mp hau
    dsimp [a] at hh'
    have hlu : lo u = lo v := by omega
    have hhu : hi u < hi v := by
      by_contra! hn
      exact hne (Prod.ext hlu (by omega))
    have hb : 2 * hi u ∈ A.biUnion siteSet := by
      rw [heq]
      exact (mem _ _).mpr (by omega)
    obtain ⟨w, hw, hbw⟩ := Finset.mem_biUnion.mp hb
    have hw' := (mem _ _).mp hbw
    by_cases huw : u = w
    · subst w; omega
    · rcases hap hu hw huw with hd | hd <;> omega

noncomputable def score (E S : Finset (Fin t)) := S.card + (S ∩ E).card

theorem score_union {α : Type*} (A : Finset α) (f : α → Finset (Fin t))
    (E : Finset (Fin t)) (hd : (A : Set α).PairwiseDisjoint f) :
    score E (A.biUnion f) = ∑ u ∈ A, score E (f u) := by
  classical
  have hi : A.biUnion f ∩ E = A.biUnion (fun u => f u ∩ E) := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    grind
  have hd' : (A : Set α).PairwiseDisjoint (fun u => f u ∩ E) :=
    fun u hu v hv h => (hd hu hv h).mono (Finset.inter_subset_left) (Finset.inter_subset_left)
  simp only [score, hi, Finset.card_biUnion hd, Finset.card_biUnion hd', Finset.sum_add_distrib]

theorem score_eq (S : Finset (Fin t)) (hs : S ⊆ setP L pos ∪ setE L pos) :
    score (setE L pos) S = 2 * (S ∩ setE L pos).card + (S ∩ setP L pos).card := by
  classical
  have heq : S = (S ∩ setP L pos) ∪ (S ∩ setE L pos) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_inter]
    grind [Finset.mem_union]
  have hd : Disjoint (S ∩ setP L pos) (S ∩ setE L pos) := by
    refine Finset.disjoint_left.mpr (fun c hp he => ?_)
    have hh : IsP L pos c := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
    have hh' : IsE L pos c := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
    have := hh.2; have := hh'.2; omega
  have h := congrArg Finset.card heq
  rw [Finset.card_union_of_disjoint hd] at h
  unfold score
  omega

noncomputable def units {m : ℕ} (E : Finset (Fin t)) (v : AV t m) :=
  (score E (prim v) + 1) / 2

def extra {m : ℕ} (v : AV t m) : ℕ := if lo v = 0 then 1 else 0

theorem units_twice (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {v : AV t (n / 2)} (hv : ValidVertex n L pos v) :
    2 * units (setE L pos) v = score (setE L pos) (prim v) + extra v := by
  classical
  rcases (openB_vertex hT hM hv).2.2 with ⟨hl, hsub, ho⟩ | ⟨hl, hsub⟩
  · simp only [units, extra, hl, ite_true, score_eq _ hsub]
    omega
  · have hem : prim v ∩ setP L pos = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      have he : IsE L pos c := (Finset.mem_filter.mp (hsub (Finset.mem_inter.mp hc).1)).2
      have hp : IsP L pos c := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).2
      have := he.2; have := hp.2; omega
    have h := hsub.trans (Finset.subset_union_right (s₁ := setP L pos))
    simp [units, extra, Nat.ne_of_gt hl, score_eq _ h, hem] <;> omega

theorem extra_bound {m : ℕ} {A : Finset (AV t m)}
    (ha : (A : Set (AV t m)).Pairwise apart) : ∑ u ∈ A, extra u ≤ 1 := by
  classical
  by_cases he : ∃ u ∈ A, lo u = 0
  · obtain ⟨u, hu, hlo⟩ := he
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp [extra, hlo]
    · intro w hw hne
      rcases ha hw hu hne with h | h <;> simp [extra, show lo w ≠ 0 by omega]
  · have hz : ∀ w ∈ A, extra w = 0 := fun w hw => by
      simp [extra, show lo w ≠ 0 from fun hh => he ⟨w, hw, hh⟩]
    rw [Finset.sum_eq_zero hz]
    decide

theorem inside_units (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s)
    {v} (hv : v ∈ s) {A : Finset (AV t (n / 2))} (hAs : A ⊆ s)
    (ha : (A : Set (AV t (n / 2))).Pairwise apart) (hAv : ∀ u ∈ A, u ≠ v ∧ inside u v) :
    ∑ u ∈ A, units (setE L pos) u < units (setE L pos) v := by
  classical
  have hd : (A : Set (AV t (n / 2))).PairwiseDisjoint prim := fun u hu w hw hne =>
    (hs.2 u (hAs hu) w (hAs hw) hne).2.2.1 (ha hu hw hne)
  have hd' : (A : Set (AV t (n / 2))).PairwiseDisjoint siteSet := by
    intro u hu w hw hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_Ico.mp (show i ∈ siteSet u from hi)
    have hj' := Finset.mem_Ico.mp (show i ∈ siteSet w from hj)
    rcases ha hu hw hne with h | h <;> omega
  have hg := site_gap (hs.1 v hv).1.1 (A := A) (fun u hu =>
    ⟨(hAv u hu).2, (hs.2 u (hAs hu) v hv (hAv u hu).1).1⟩) ha
  have hsub : A.biUnion prim ⊆ prim v := by
    intro c hc
    obtain ⟨u, hu, hcu⟩ := Finset.mem_biUnion.mp hc
    exact (hs.2 u (hAs hu) v hv (hAv u hu).1).2.2.2.1 (hAv u hu).2 hcu
  have hlt : wt L (A.biUnion prim) < wt L (prim v) := by
    have hh := Finset.card_lt_card hg
    rw [Finset.card_biUnion hd', site_card hT hM (hs.1 v hv)] at hh
    unfold wt
    rw [Finset.sum_biUnion hd]
    convert hh using 1
    · exact Finset.sum_congr rfl (fun u hu => (site_card hT hM (hs.1 u (hAs hu))).symm)
    · rfl
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h => (Nat.ne_of_lt hlt) (congrArg (wt L) h)⟩)
  have hcard' := Finset.card_le_card (Finset.inter_subset_inter_right (u := setE L pos) hsub)
  have hscore : (∑ u ∈ A, score (setE L pos) (prim u)) < score (setE L pos) (prim v) := by
    rw [← score_union _ _ _ hd]
    unfold score
    omega
  have hx : ∑ u ∈ A, extra u ≤ extra v := by
    by_cases hh : lo v = 0
    · simpa [extra, hh] using extra_bound ha
    · have hz : ∀ u ∈ A, extra u = 0 := by
        intro u hu
        have h := (hAv u hu).2.1
        simp [extra, show lo u ≠ 0 by omega]
      simp [Finset.sum_eq_zero hz]
  have hsum := Finset.sum_congr (s₁ := A) rfl (fun u hu => units_twice hT hM (hs.1 u (hAs hu)))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have h := units_twice hT hM (hs.1 v hv)
  omega

theorem forest_bound (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    (s : Finset (AV t (n / 2))) (hs : IsAllocFace n L pos s) :
    ∃ A ⊆ s, (A : Set (AV t (n / 2))).Pairwise apart ∧ s.card ≤ ∑ u ∈ A, units (setE L pos) u := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s (fun w => hi w - lo w) hne
    have hsub := Finset.erase_subset v s
    obtain ⟨A, hAs, hap, hcount⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
      ⟨fun u hu => hs.1 u (hsub hu), fun u hu w hw => hs.2 u (hsub hu) w (hsub hw)⟩
    let B := A.filter (fun w => inside w v)
    let D := A.filter (fun w => ¬ inside w v)
    have hvA : v ∉ A := fun h => Finset.notMem_erase _ _ (hAs h)
    have hd (w) (hw : w ∈ D) : apart w v := by
      obtain ⟨hwA, hn⟩ := Finset.mem_filter.mp hw
      have hw' := hsub (hAs hwA)
      have hc := hs.2 w hw' v hv (by rintro rfl; exact hvA hwA)
      rcases hc.2.1 with h | h | h
      · exact h
      · have hm := hmax w hw'
        have hne := hc.1
        obtain ⟨hl, hh⟩ := h
        have hvlt := (hs.1 v hv).1.1
        change hi w - lo w ≤ hi v - lo v at hm
        exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · exact False.elim (hn h)
    have hB := inside_units hT hM hs hv (A := B)
      ((Finset.filter_subset _ _).trans (hAs.trans hsub))
      (fun u hu w hw => hap (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hw).1)
      (fun w hw => ⟨Finset.ne_of_mem_erase (hAs (Finset.mem_filter.mp hw).1), (Finset.mem_filter.mp hw).2⟩)
    refine ⟨insert v D, Finset.insert_subset hv ((Finset.filter_subset _ _).trans (hAs.trans hsub)), ?_, ?_⟩
    · intro u hu w hw hne'
      rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (hne' rfl).elim
      · exact Or.symm (hd w hw)
      · exact hd u hu
      · exact hap (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hw).1 hne'
    · rw [Finset.sum_insert (show v ∉ D from fun h => hvA (Finset.mem_filter.mp h).1)]
      have hsum := Finset.sum_filter_add_sum_filter_not A (fun w => inside w v) (units (setE L pos))
      change (∑ w ∈ B, _) + (∑ w ∈ D, _) = _ at hsum
      have := Finset.card_erase_add_one hv
      omega

theorem openB_face_bound (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s : Finset (AV t (n / 2))} (hs : s ∈ alloc n L pos) : s.card ≤ facetCard L pos := by
  classical
  have hf : IsAllocFace n L pos s := (Finset.mem_filter.mp hs).2
  obtain ⟨A, hAs, hap, hcount⟩ := forest_bound hT hM s hf
  have hd : (A : Set (AV t (n / 2))).PairwiseDisjoint prim := fun u hu w hw h =>
    (hf.2 u (hAs hu) w (hAs hw) h).2.2.1 (hap hu hw h)
  have hsub : A.biUnion prim ⊆ setP L pos ∪ setE L pos := by
    intro c hc
    obtain ⟨w, hw, hc⟩ := Finset.mem_biUnion.mp hc
    rcases (openB_vertex hT hM (hf.1 w (hAs hw))).2.2 with h | h
    · exact h.2.1 hc
    · exact Finset.mem_union_right _ (h.2 hc)
  have hsum := Finset.sum_congr (s₁ := A) rfl (fun u hu => units_twice hT hM (hf.1 u (hAs hu)))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← score_union _ _ _ hd, score_eq _ hsub] at hsum
  have he := Finset.card_le_card (Finset.inter_subset_right (s₁ := A.biUnion prim) (s₂ := setE L pos))
  have hp := Finset.card_le_card (Finset.inter_subset_right (s₁ := A.biUnion prim) (s₂ := setP L pos))
  have hx := extra_bound hap
  have hpar := weightParity hM Finset.univ
  rw [Finset.univ_inter, hT.2.2.2.1, hT.2.2.1] at hpar
  rw [openB_rank hT hM]
  omega

theorem disjoint_PE : Disjoint (setP L pos) (setE L pos) := by
  classical
  refine Finset.disjoint_left.mpr (fun c hp he => ?_)
  have p : IsP L pos c := (Finset.mem_filter.mp hp).2
  have e : IsE L pos c := (Finset.mem_filter.mp he).2
  have := p.2; have := e.2; omega

theorem weight_room (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {S : Finset (Fin t)} (hs : S ⊆ setP L pos ∪ setE L pos) : wt L S + 2 ≤ n := by
  classical
  have hn := hT.2.2.2.2
  rw [hM, zero_add] at hn
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (setN L pos).card by omega)
  have hneg : IsN L pos c := (Finset.mem_filter.mp hc).2
  have hlen := hT.1 c
  have hlen' := hneg.2
  have hnc : c ∉ S := by
    intro h
    have hfalse := hneg.1
    rcases Finset.mem_union.mp (hs h) with hp | he
    · have htrue := (show IsP L pos c from (Finset.mem_filter.mp hp).2).1
      simp_all
    · have htrue := (show IsE L pos c from (Finset.mem_filter.mp he).2).1
      simp_all
  have hw : wt L (insert c S) ≤ wt L Finset.univ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [hT.2.2.2.1] at hw
  simp only [wt, Finset.sum_insert hnc] at hw ⊢
  omega

/-- The first `j` cycles in an ordered set, saturated at its cardinality. -/
noncomputable def initial (S : Finset (Fin t)) (j : ℕ) :=
  ((Finset.univ : Finset (Fin (min j S.card))).map
    (Fin.castLEEmb (min_le_right j S.card))).map (S.orderEmbOfFin rfl).toEmbedding

theorem initial_card (S : Finset (Fin t)) (j : ℕ) :
    (initial S j).card = min j S.card := by simp [initial]

theorem initial_sub (S : Finset (Fin t)) (j : ℕ) : initial S j ⊆ S := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hc
  exact S.orderEmbOfFin_mem rfl i

theorem initial_mono (S : Finset (Fin t)) : Monotone (initial S) := by
  intro i j hij c hc
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hu
  apply Finset.mem_map.mpr
  refine ⟨_, Finset.mem_map.mpr ⟨⟨v.val, lt_of_lt_of_le v.isLt (min_le_min_right _ hij)⟩,
    Finset.mem_univ _, rfl⟩, rfl⟩

def signedOn (S : Finset (Fin t)) (c : Fin t) : Option Bool :=
  if c ∈ S then some true else none

theorem dom_signedOn (S : Finset (Fin t)) : dom (signedOn S) = S := by
  classical
  ext c
  simp [dom, signedOn]

theorem wt_strict (hL : ∀ c, 0 < L c) {S U : Finset (Fin t)} (h : S ⊂ U) :
    wt L S < wt L U := by
  obtain ⟨c, hc, hn⟩ := Finset.exists_of_ssubset h
  have hw : wt L (insert c S) ≤ wt L U := Finset.sum_le_sum_of_subset (Finset.insert_subset hc h.le)
  simp only [wt, Finset.sum_insert hn] at hw ⊢
  have := hL c
  omega

theorem make_chain {d : ℕ} (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    (a : ℕ) (ha : a ≤ 1) (S : Fin d → Finset (Fin t)) (hS : StrictMono S)
    (hsub : ∀ i, S i ⊆ setP L pos ∪ setE L pos)
    (hblock : a = 1 → ∀ i, S i ⊆ setE L pos)
    (hnon : ∀ i, 0 < wt L (S i))
    (hpar : ∀ i, wt L (S i) % 2 = 1 - a) :
    ∃ F ∈ alloc n L pos, F.card = d := by
  classical
  let b (i : Fin d) := (wt L (S i) + 1) / 2 + a
  have hgt (i : Fin d) : a < b i := by dsimp [b]; have := hnon i; omega
  have hb (i : Fin d) : b i ≤ n / 2 := by
    dsimp [b]; have := weight_room hT hM (hsub i); have := hpar i; omega
  have hb0 (h : a = 0) (i : Fin d) : b i < n / 2 := by
    dsimp [b]; have := weight_room hT hM (hsub i); have := hT.2.2.1; have := hpar i; omega
  have hbmono : StrictMono b := by
    intro i j hij
    have hw := wt_strict hT.1 (hS hij)
    have := hpar i; have := hpar j
    dsimp [b]; omega
  let v (i : Fin d) : AV t (n / 2) :=
    (⟨a, by omega⟩, ⟨b i, by have := hb i; omega⟩, S i, signedOn (S i),
      if a = 0 then fun _ => none else signedOn (S i))
  have hv (i : Fin d) : ValidVertex n L pos (v i) := by
    have hi_le := hb i
    have hg := hgt i
    have hp := hpar i
    simp only [ValidVertex, v, lo, AI.hi, prim, fX, fY, IsInterval, IsLeft, IsRight, IsBlock,
      IsLeftSpin, IsRightSpin, dom_signedOn]
    refine ⟨⟨hg, by omega, by omega⟩, ?_, ?_, by omega, ?_, ?_, by omega⟩
    · unfold cap
      split <;> dsimp [b] at * <;> omega
    · intro hh
      simp [hh, hsub i, dom]
    · rintro ⟨hh, _⟩
      simp [show a ≠ 0 by omega, dom_signedOn, hblock (by omega) i]
    · rintro ⟨hh, he⟩
      have := hb0 hh i
      omega
  have vinj : Function.Injective v := fun i j he => hbmono.injective (congrArg AI.hi he)
  refine ⟨Finset.univ.image v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by
    rw [Finset.card_image_of_injective _ vinj]; simp⟩
  constructor
  · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hv i
  intro u hu w hw hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
  have hij : i ≠ j := fun e => hne (congrArg v e)
  have hn : b i ≠ b j := fun e => hij (hbmono.injective e)
  have hg := hgt i; have hg' := hgt j
  have hcontains (i j : Fin d) (h : b i ≤ b j) : S i ⊆ S j :=
    hS.monotone (hbmono.le_iff_le.mp h)
  have hag (i j : Fin d) : Agree (signedOn (S i)) (signedOn (S j)) := by
    intro c; simp only [signedOn]; split <;> split <;> simp
  change (a, b i) ≠ (a, b j) ∧ Lam a (b i) a (b j) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨fun e => hn (congrArg Prod.snd e), ?_, ?_, ?_, ?_, hag i j, ?_⟩
  · unfold Lam AI.Sub; rcases le_total (b i) (b j) with h | h <;> grind
  · change Perp a (b i) a (b j) → _
    rintro (h | h) <;> omega
  · exact fun h => hcontains i j h.2
  · exact fun h => hcontains j i h.2
  · change Agree (if a = 0 then _ else _) (if a = 0 then _ else _)
    split
    · intro c; simp
    · exact hag i j

theorem openB_full_face (hT : ValidType n L pos) (hM : (setM L pos).card = 0) :
    ∃ F ∈ alloc n L pos, F.card = facetCard L pos := by
  classical
  rw [openB_rank hT hM]
  let P := setP L pos
  let E := setE L pos
  let d := E.card + P.card / 2
  let a := if P.card = 0 then 1 else 0
  let pj (i : Fin d) := min (2*i.val + 1) (P.card - 1)
  let ej (i : Fin d) := i.val + 1 - P.card / 2
  let S (i : Fin d) := initial P (pj i) ∪ initial E (ej i)
  have hpar := weightParity hM Finset.univ
  rw [Finset.univ_inter, hT.2.2.2.1, hT.2.2.1] at hpar
  change 0 = P.card % 2 at hpar
  have hp (i : Fin d) : (initial P (pj i)).card = pj i := by
    rw [initial_card, min_eq_left (by dsimp [pj]; omega)]
  have he (i : Fin d) : (initial E (ej i)).card = ej i := by
    have hi := i.isLt
    dsimp [d] at hi
    rw [initial_card, min_eq_left (by dsimp [ej]; omega)]
  have hdis : Disjoint P E := disjoint_PE
  have hsize (i : Fin d) : (S i).card = pj i + ej i := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint (hdis.mono (initial_sub _ _) (initial_sub _ _)), hp, he]
  have hmono : StrictMono S := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hsub : S i ⊆ S j := Finset.union_subset_union
      (initial_mono P (show pj i ≤ pj j by dsimp [pj]; omega))
      (initial_mono E (show ej i ≤ ej j by dsimp [ej]; omega))
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    have h := congrArg Finset.card heq
    rw [hsize, hsize] at h
    dsimp [pj, ej] at h
    omega
  have hsub (i : Fin d) : S i ⊆ P ∪ E := Finset.union_subset_union (initial_sub _ _) (initial_sub _ _)
  apply make_chain hT hM a (by dsimp [a]; split <;> decide) S hmono hsub
  · intro ha i
    have hz : P = ∅ := Finset.card_eq_zero.mp (by dsimp [a] at ha; split at ha <;> omega)
    apply Finset.union_subset _ (initial_sub E _)
    exact (initial_sub _ _).trans (by simp [hz])
  · intro i
    have hcard := hsize i
    dsimp [pj, ej] at hcard
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (S i).card by omega)
    have hwt : L c ≤ wt L (S i) := Finset.single_le_sum (fun c _ => Nat.zero_le (L c)) hc
    exact (hT.1 c).trans_le hwt
  · intro i
    rw [weightParity hM]
    have hi : S i ∩ P = initial P (pj i) := by
      ext c
      have hpi := @initial_sub t P (pj i)
      have hei := @initial_sub t E (ej i)
      simp only [S, Finset.mem_inter, Finset.mem_union]
      grind [Finset.disjoint_left]
    change (S i ∩ P).card % 2 = 1 - a
    rw [hi, hp]
    dsimp [a, pj]
    split <;> omega

theorem openB_full_facet [LinearOrder (AV t (n / 2))] (hT : ValidType n L pos)
    (hM : (setM L pos).card = 0) : ∃ F ∈ facets (alloc n L pos), F.card = facetCard L pos := by
  obtain ⟨s, hs, hcard⟩ := openB_full_face hT hM
  obtain ⟨F, hF, hsF⟩ := GLUP.facet_above _ _ hs
  have h1 := Finset.card_le_card hsF
  have h2 := openB_face_bound hT hM ((GLUP.mem_facets_iff _ _).mp hF).1
  exact ⟨F, hF, by omega⟩

theorem openB_rank_one [LinearOrder (AV t (n / 2))] (hT : ValidType n L pos)
    (hM : (setM L pos).card = 0) (hr : facetCard L pos = 1) :
    IsCM (alloc n L pos) ∧ ∀ F ∈ facets (alloc n L pos), F.card = facetCard L pos := by
  classical
  let Δ := alloc n L pos
  obtain ⟨B, hB, hcard⟩ := openB_full_face hT hM
  have hp (F : Finset (AV t (n / 2))) (hF : F ∈ facets Δ) : F.card = 1 := by
    obtain ⟨hm, hmax⟩ := (GLUP.mem_facets_iff _ _).mp hF
    have hle := openB_face_bound hT hM hm
    by_contra! hne
    have hzero := Finset.card_eq_zero.mp (show F.card = 0 by omega)
    have heq := hmax B hB (by simp [hzero])
    have h := congrArg Finset.card heq
    omega
  refine ⟨?_, fun F hF => (hp F hF).trans hr.symm⟩
  let e := Fintype.equivFin (Finset (AV t (n / 2)))
  let ltF (F G : Finset (AV t (n / 2))) := e F < e G
  refine GLUP.shellcm _ Δ ltF 0 GLUAP.alloc_isComplex hp ⟨?_, ?_⟩
  · exact ⟨fun F _ => lt_irrefl _, fun _ _ _ _ _ _ => lt_trans,
      fun F G _ _ hne => lt_or_gt_of_ne (fun h => hne (e.injective h))⟩
  · intro F hF Q hQ hearlier
    obtain ⟨G, hG, hlt, hQG⟩ := hearlier
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hp F hF)
    subst F
    refine ⟨x, by simp, ?_, G, hG, hlt, by simp⟩
    intro hx
    have hi : {x} ⊆ G := Finset.singleton_subset_iff.mpr (hQG hx)
    have heq := Finset.eq_of_subset_of_card_le hi (by rw [hp _ hG, Finset.card_singleton])
    exact (lt_irrefl _) (heq ▸ hlt : ltF G G)

structure Span (t : ℕ) where
  l : ℕ
  r : ℕ
  labels : Finset (Fin t)

def spanOf {m : ℕ} (v : AV t m) : Span t := ⟨lo v, hi v, prim v⟩
def Below (p q : Span t) := q.l ≤ p.l ∧ p.r ≤ q.r ∧ p.labels ⊆ q.labels
def Before (p q : Span t) := p.r < q.l ∧ Disjoint p.labels q.labels
def Fits (p q : Span t) :=
  (Below p q ∧ (p.l ≠ q.l ∨ p.r ≠ q.r)) ∨
  (Below q p ∧ (p.l ≠ q.l ∨ p.r ≠ q.r)) ∨ Before p q ∨ Before q p

theorem fits_old {m : ℕ} {u v : AV t m} (hc : Compatible u v) :
    Fits (spanOf u) (spanOf v) := by
  obtain ⟨hn, hlam, hdis, hsub, hsup, _⟩ := hc
  have hh : lo u ≠ lo v ∨ hi u ≠ hi v := by
    by_contra! h; exact hn (Prod.ext h.1 h.2)
  rcases hlam with (h | h) | h | h
  · exact Or.inr (Or.inr (Or.inl ⟨h, hdis (Or.inl h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, (hdis (Or.inr h)).symm⟩))
  · exact Or.inr (Or.inl ⟨⟨h.1, h.2, hsup h⟩, hh⟩)
  · exact Or.inl ⟨⟨h.1, h.2, hsub h⟩, hh⟩

theorem compat_of_fits {m : ℕ} {u v : AV t m} (hu : lo u < hi u) (hv : lo v < hi v)
    (hh : Fits (spanOf u) (spanOf v)) (hx : Agree (fX u) (fX v)) (hy : Agree (fY u) (fY v)) :
    Compatible u v := by
  dsimp [Fits, Below, Before, spanOf] at hh
  unfold Compatible Lam AI.Sub Perp
  refine ⟨?_, ?_, ?_, ?_, ?_, hx, hy⟩ <;> grind

theorem fits_symm {p q : Span t} (h : Fits p q) : Fits q p := by
  unfold Fits at *; grind

theorem commonSigns {α : Type*} (s : Finset α) (f : α → Fin t → Option Bool)
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Agree (f u) (f v)) :
    ∃ g : Fin t → Bool, ∀ v ∈ s, ∀ c, f v c ≠ none → f v c = some (g c) := by
  classical
  refine ⟨fun c => decide (∃ v ∈ s, f v c = some true), ?_⟩
  intro v hv c hn
  cases he : f v c with
  | none => exact (hn he).elim
  | some b =>
    cases b with
    | true => simp [show ∃ u ∈ s, f u c = some true from ⟨v, hv, he⟩]
    | false =>
      have ht : ¬ ∃ w ∈ s, f w c = some true := by
        rintro ⟨w, hw, hwc⟩
        have hne : v ≠ w := by rintro rfl; simp_all
        have := h v hv w hw hne c hn (by simp [hwc])
        simp_all
      simp [ht]

/-- A compatible unlabelled interval with a primary set can be given signs
simultaneously on all its coordinates. -/
theorem insert_span {s : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s) (p : Span t)
    (hl : p.l < p.r) (hr : p.r ≤ n / 2) (hspin : p.l = 0 → p.r < n / 2)
    (hp : p.labels ⊆ setP L pos ∪ setE L pos) (he : 0 < p.l → p.labels ⊆ setE L pos)
    (hw : wt L p.labels + (if p.l = 0 then 1 else 0) = 2 * (p.r - p.l))
    (hfit : ∀ v ∈ s, Fits p (spanOf v)) :
    ∃ w ∉ s, IsAllocFace n L pos (insert w s) := by
  classical
  obtain ⟨X, hX⟩ := commonSigns s fX (fun u hu v hv h => (hs.2 u hu v hv h).2.2.2.2.2.1)
  obtain ⟨Y, hY⟩ := commonSigns s fY (fun u hu v hv h => (hs.2 u hu v hv h).2.2.2.2.2.2)
  let fill (g : Fin t → Bool) (c : Fin t) := if c ∈ p.labels then some (g c) else none
  have hdom (g) : dom (fill g) = p.labels := by ext c; simp [dom, fill]
  let w : AV t (n / 2) := (⟨p.l, by omega⟩, ⟨p.r, by omega⟩, p.labels, fill X,
    if p.l = 0 then fun _ => none else fill Y)
  have hvalid : ValidVertex n L pos w := by
    simp only [ValidVertex, w, lo, hi, prim, fX, fY, IsInterval, IsLeft, IsRight, IsBlock,
      IsLeftSpin, IsRightSpin, hdom]
    refine ⟨⟨hl, by omega, by omega⟩, ?_, ?_, by omega, ?_, ?_, by omega⟩
    · unfold cap; split <;> split at hw <;> omega
    · intro h; simp [h, hp, dom]
    · rintro ⟨h, _⟩; simp [he h, hdom, show p.l ≠ 0 by omega]
    · rintro ⟨h, h'⟩; have := hspin h; omega
  have ag (g : Fin t → Bool) (f : Fin t → Option Bool) (hf : ∀ c, f c ≠ none → f c = some (g c)) :
      Agree (fill g) f := by intro c; dsimp [fill]; split <;> grind
  have compat (v) (hv : v ∈ s) : Compatible w v ∧ Compatible v w := by
    have hx : Agree (fX w) (fX v) := ag X _ (hX v hv)
    have hy : Agree (fY w) (fY v) := by
      change Agree (if p.l = 0 then _ else _) _
      split
      · intro c; simp
      · exact ag Y _ (hY v hv)
    have hf : Fits (spanOf w) (spanOf v) := hfit v hv
    exact ⟨compat_of_fits hl (hs.1 v hv).1.1 hf hx hy,
      compat_of_fits (hs.1 v hv).1.1 hl (fits_symm hf)
        (fun c h1 h2 => (hx c h2 h1).symm) (fun c h1 h2 => (hy c h2 h1).symm)⟩
  refine ⟨w, fun h => (compat w h).1.1 rfl, ?_⟩
  constructor
  · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hvalid
    · exact hs.1 v hv
  · intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (hne rfl).elim
    · exact (compat v hv).1
    · exact (compat u hu).2
    · exact hs.2 u hu v hv hne

/-- The immediate subintervals of a region are its frontier.  Leaves between
these intervals are implicit.  The outer region uses the same interface. -/
structure Frontier {m : ℕ} (s : Finset (AV t m)) (C : Span t)
    (A : Finset (AV t m)) : Prop where
  mem : A ⊆ s
  sub : ∀ u ∈ A, Below (spanOf u) C
  dis : (A : Set (AV t m)).Pairwise apart
  cover : ∀ v ∈ s, (∃ u ∈ A, Below (spanOf v) (spanOf u)) ∨
    Below C (spanOf v) ∨ Before C (spanOf v) ∨ Before (spanOf v) C

theorem frontier_fit {m : ℕ} {s A : Finset (AV t m)} {C p : Span t} (f : Frontier s C A)
    (hp : Below p C) (hproper : p.l > C.l ∨ p.r < C.r)
    (hchild : ∀ u ∈ A, (Below (spanOf u) p ∧ (lo u > p.l ∨ hi u < p.r)) ∨
      Before p (spanOf u) ∨ Before (spanOf u) p) :
    ∀ v ∈ s, Fits p (spanOf v) := by
  intro v hv
  rcases f.cover v hv with ⟨u, hu, hvu⟩ | hc | haf | hbf
  · rcases hchild u hu with ⟨hub, ht⟩ | hb | hb
    · exact Or.inr (Or.inl ⟨⟨hub.1.trans hvu.1, hvu.2.1.trans hub.2.1, hvu.2.2.trans hub.2.2⟩,
        by change p.l ≠ lo v ∨ p.r ≠ hi v; change lo u ≤ lo v ∧ hi v ≤ hi u ∧ _ at hvu; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hb.1.trans_le hvu.1, hb.2.mono_right hvu.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hvu.2.1.trans_lt hb.1, hb.2.mono_left hvu.2.2⟩))
  · exact Or.inl ⟨⟨hc.1.trans hp.1, hp.2.1.trans hc.2.1, hp.2.2.trans hc.2.2⟩, by
      have := hc.1; have := hc.2.1; omega⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hp.2.1.trans_lt haf.1, haf.2.mono_left hp.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hbf.1.trans_le hp.1, hbf.2.mono_right hp.2.2⟩))

def edges {m : ℕ} (v : AV t m) := Finset.Ico (lo v) (hi v)
noncomputable def freeEdges {m : ℕ} (C : Span t) (A : Finset (AV t m)) :=
  Finset.Ico C.l C.r \ A.biUnion edges

theorem edge_weight (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s A : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s) (hin : A ⊆ s)
    (hd : (A : Set (AV t (n / 2))).Pairwise apart) :
    2 * (A.biUnion edges).card = wt L (A.biUnion prim) + ∑ u ∈ A, extra u := by
  classical
  have he : (A : Set (AV t (n / 2))).PairwiseDisjoint edges := by
    intro u hu v hv hne
    refine Finset.disjoint_left.mpr (fun i hi hj => ?_)
    have hx := Finset.mem_Ico.mp hi
    have hy := Finset.mem_Ico.mp hj
    rcases hd hu hv hne with hh | hh <;> omega
  have hp : (A : Set (AV t (n / 2))).PairwiseDisjoint prim := fun u hu v hv h =>
    (hs.2 u (hin hu) v (hin hv) h).2.2.1 (hd hu hv h)
  rw [Finset.card_biUnion he, Finset.mul_sum, wt, Finset.sum_biUnion hp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  change 2 * (edges u).card = wt L (prim u) + extra u
  have hv := hs.1 u (hin hu)
  have hb := (openB_vertex hT hM hv).1
  have hl := hv.1.1
  rw [hv.2.1, edges, Nat.card_Ico]
  unfold cap extra
  split <;> split <;> omega

theorem ordered_cut (G : Finset ℕ) (j : ℕ) (hj : j < G.card) :
    ∃ e ∈ G, (G.filter (· < e)).card = j ∧ (G.filter (e < ·)).card = G.card - j - 1 := by
  classical
  let i : Fin G.card := ⟨j, hj⟩
  let f := G.orderEmbOfFin rfl
  refine ⟨f i, G.orderEmbOfFin_mem rfl i, ?_, ?_⟩
  · have h : G.filter (· < f i) = (Finset.Iio i).map f.toEmbedding := by
      ext x
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨hx, hlt⟩
        have hr : x ∈ Set.range f := by change x ∈ Set.range (G.orderEmbOfFin rfl); rwa [G.range_orderEmbOfFin]
        obtain ⟨y, rfl⟩ := hr
        exact ⟨y, Finset.mem_Iio.mpr (f.lt_iff_lt.mp hlt), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨G.orderEmbOfFin_mem rfl y, f.strictMono (Finset.mem_Iio.mp hy)⟩
    simp [h, i]
  · have h : G.filter (f i < ·) = (Finset.Ioi i).map f.toEmbedding := by
      ext x
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨hx, hlt⟩
        have hr : x ∈ Set.range f := by change x ∈ Set.range (G.orderEmbOfFin rfl); rwa [G.range_orderEmbOfFin]
        obtain ⟨y, rfl⟩ := hr
        exact ⟨y, Finset.mem_Ioi.mpr (f.lt_iff_lt.mp hlt), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨G.orderEmbOfFin_mem rfl y, f.strictMono (Finset.mem_Ioi.mp hy)⟩
    simp [h, i]; omega

theorem free_split {m : ℕ} {s A : Finset (AV t m)} {C : Span t} (f : Frontier s C A)
    {e : ℕ} (he : e ∈ freeEdges C A) :
    C.l ≤ e ∧ e < C.r ∧ (∀ u ∈ A, hi u ≤ e ∨ e < lo u) ∧
    e - C.l = ((freeEdges C A).filter (· < e)).card +
      ((A.filter (fun u => hi u ≤ e)).biUnion edges).card ∧
    C.r - (e+1) = ((freeEdges C A).filter (e < ·)).card +
      ((A.filter (fun u => e < lo u)).biUnion edges).card := by
  classical
  obtain ⟨hei, hno⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hL, hR⟩ := Finset.mem_Ico.mp hei
  have hsep (u) (hu : u ∈ A) : hi u ≤ e ∨ e < lo u := by
    by_contra! bad
    exact hno (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)
  have range (u) (hu : u ∈ A) := (f.sub u hu)
  simp only [Below, spanOf] at range
  refine ⟨hL, hR, hsep, ?_, ?_⟩
  all_goals
    rw [← Nat.card_Ico]
    symm
    apply Eq.trans (Finset.card_union_of_disjoint _).symm
    · congr 1
      ext i
      simp only [freeEdges, edges, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_biUnion, Finset.mem_Ico]
      grind
    · apply Finset.disjoint_left.mpr
      simp only [freeEdges, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
      grind

def residue {m : ℕ} (C : Span t) (A : Finset (AV t m)) := C.labels \ A.biUnion prim

theorem forbid_group (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s A B : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s)
    (hm : ¬ ∃ w ∉ s, IsAllocFace n L pos (insert w s)) {C : Span t} (f : Frontier s C A)
    (hc : C.labels ⊆ setP L pos ∪ setE L pos) (hcr : C.r ≤ n / 2)
    {U : Finset (Fin t)} (hU : U ⊆ residue C A) (hne : U.Nonempty) (hBA : B ⊆ A)
    {l r : ℕ} (hl : C.l ≤ l) (hr : r ≤ C.r) (hprop : C.l < l ∨ r < C.r)
    (hspin : l = 0 → r < n / 2) (hUE : 0 < l → U ⊆ setE L pos)
    (hgeom : ∀ u ∈ B, l ≤ lo u ∧ hi u ≤ r)
    (hout : ∀ u ∈ A, u ∉ B → r < lo u ∨ hi u < l)
    (hw : wt L U + wt L (B.biUnion prim) + (if l = 0 then 1 else 0) = 2 * (r-l)) :
    False := by
  classical
  let P := U ∪ B.biUnion prim
  let p : Span t := ⟨l, r, P⟩
  have hUB : Disjoint U (B.biUnion prim) := by
    apply Finset.disjoint_left.mpr
    rintro c hcu hcb
    obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.mp hcb
    exact (Finset.mem_sdiff.mp (hU hcu)).2 (Finset.mem_biUnion.mpr ⟨u, hBA hu, h⟩)
  have hW : wt L P + (if l = 0 then 1 else 0) = 2 * (r-l) := by
    simpa only [P, wt, Finset.sum_union hUB] using hw
  obtain ⟨c, hcu⟩ := hne
  have hpos := Finset.single_le_sum (f := L) (fun i _ => Nat.zero_le (L i)) hcu
  change L c ≤ wt L U at hpos
  have := hT.1 c
  have hab : l < r := by omega
  have hPC : P ⊆ C.labels := by
    apply Finset.union_subset (hU.trans Finset.sdiff_subset)
    intro i hi
    obtain ⟨u, hu, hi⟩ := Finset.mem_biUnion.mp hi
    exact (f.sub u (hBA hu)).2.2 hi
  apply hm
  apply insert_span hs p hab (hr.trans hcr) hspin (hPC.trans hc) _ hW
  · apply frontier_fit f ⟨hl, hr, hPC⟩ hprop
    intro u hu
    by_cases hb : u ∈ B
    · have hsub : prim u ⊆ P := fun i hi =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hb, hi⟩)
      have hnot : c ∉ prim u := fun hh => (Finset.mem_sdiff.mp (hU hcu)).2
        (Finset.mem_biUnion.mpr ⟨u, hu, hh⟩)
      have hlt := wt_strict hT.1 (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => hnot (heq ▸ Finset.mem_union_left _ hcu)⟩)
      obtain ⟨h1, h2⟩ := hgeom u hb
      refine Or.inl ⟨⟨h1, h2, hsub⟩, ?_⟩
      change l < lo u ∨ hi u < r
      by_contra! bad
      have hw' := (hs.1 u (f.mem hu)).2.1
      have hi' := (openB_vertex hT hM (hs.1 u (f.mem hu))).1
      unfold cap at hw'
      split at hw' <;> split at hW <;> omega
    · have hd : Disjoint P (prim u) := by
        refine Finset.disjoint_left.mpr (fun i hi hiu => ?_)
        rcases Finset.mem_union.mp hi with h | h
        · exact (Finset.mem_sdiff.mp (hU h)).2 (Finset.mem_biUnion.mpr ⟨u, hu, hiu⟩)
        · obtain ⟨w, hw, hiw⟩ := Finset.mem_biUnion.mp h
          have hne' : w ≠ u := by rintro rfl; exact hb hw
          have hperp := f.dis (hBA hw) hu hne'
          exact Finset.disjoint_left.mp ((hs.2 w (f.mem (hBA hw)) u (f.mem hu) hne').2.2.1 hperp) hiw hiu
      rcases hout u hu hb with h | h
      · exact Or.inr (Or.inl ⟨h, hd⟩)
      · exact Or.inr (Or.inr ⟨h, hd.symm⟩)
  · intro hl'
    change 0 < l at hl'
    apply Finset.union_subset (hUE hl')
    intro i hi
    obtain ⟨u, hu, hi⟩ := Finset.mem_biUnion.mp hi
    have h1 := (hgeom u hu).1
    rcases (openB_vertex hT hM (hs.1 u (f.mem (hBA hu)))).2.2 with h | h
    · have := h.1; omega
    · exact h.2 hi

/-- The number of free edges at a region bounds each residual even-cycle
insertion and each legal prefix insertion in a maximal face. -/
theorem no_cut (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s A : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s)
    (hm : ¬ ∃ w ∉ s, IsAllocFace n L pos (insert w s)) {C : Span t} (f : Frontier s C A)
    (hc : C.labels ⊆ setP L pos ∪ setE L pos) (hr : C.r ≤ n / 2) :
    (∀ c ∈ residue C A, c ∈ setE L pos → (freeEdges C A).card ≤ L c / 2) ∧
    (∀ U ⊆ residue C A, U.Nonempty → C.l = 0 →
      ∀ w, wt L U + 1 = 2*w + ∑ u ∈ A, extra u → (freeEdges C A).card ≤ w) := by
  classical
  let G := freeEdges C A
  constructor
  · intro c hcR hce
    by_contra! hgt
    obtain ⟨e, he, _, hcount⟩ := ordered_cut G (G.card - L c / 2 - 1) (by change L c / 2 < G.card at hgt; omega)
    have hcount' : (G.filter (e < ·)).card = L c / 2 := by
      change L c / 2 < G.card at hgt; omega
    obtain ⟨h1,h2,hsep,_,hsuff⟩ := free_split f he
    let B := A.filter (fun u => e < lo u)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hw := edge_weight hT hM hs (hBA.trans f.mem) (fun u hu v hv => f.dis (hBA hu) (hBA hv))
    have hz : (∑ u ∈ B, extra u) = 0 := Finset.sum_eq_zero (fun u hu => by
      have := (Finset.mem_filter.mp hu).2
      simp [extra, show lo u ≠ 0 by omega])
    have hcpar := (show IsE L pos c from (Finset.mem_filter.mp hce).2).2
    apply forbid_group hT hM hs hm f hc hr (U := {c}) (Finset.singleton_subset_iff.mpr hcR)
      (Finset.singleton_nonempty _) hBA (l := e+1) (r := C.r) (by omega) le_rfl (Or.inl (by omega))
      (by omega) (fun _ => Finset.singleton_subset_iff.mpr hce)
      (fun u hu => ⟨(Finset.mem_filter.mp hu).2, (f.sub u (hBA hu)).2.1⟩)
    · intro u hu hn
      have := hsep u hu
      simp only [B, Finset.mem_filter, hu, true_and] at hn
      omega
    · change C.r - (e+1) = (G.filter (e < ·)).card + (B.biUnion edges).card at hsuff
      simp only [wt, Finset.sum_singleton, show e+1 ≠ 0 by omega, ite_false, Nat.add_zero]
      change L c + wt L (B.biUnion prim) = _
      omega
  · intro U hU hne h0 w hsize
    by_contra! hgt
    obtain ⟨e, he, hleft, _⟩ := ordered_cut G w hgt
    obtain ⟨h1,h2,hsep,hpref,_⟩ := free_split f he
    let B := A.filter (fun u => hi u ≤ e)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hw := edge_weight hT hM hs (hBA.trans f.mem) (fun u hu v hv => f.dis (hBA hu) (hBA hv))
    have hx : (∑ u ∈ B, extra u) = ∑ u ∈ A, extra u := by
      apply Finset.sum_subset hBA
      intro u hu hn
      have h := hsep u hu
      simp only [B, Finset.mem_filter, hu, true_and] at hn
      simp [extra, show lo u ≠ 0 by omega]
    apply forbid_group hT hM hs hm f hc hr hU hne hBA (l := C.l) (r := e) le_rfl h2.le
      (Or.inr h2) (by omega) (by omega) (fun u hu => ⟨(f.sub u (hBA hu)).1, (Finset.mem_filter.mp hu).2⟩)
    · intro u hu hn
      have := hsep u hu
      simp only [B, Finset.mem_filter, hu, true_and] at hn
      omega
    · change e - C.l = (G.filter (· < e)).card + (B.biUnion edges).card at hpref
      simp only [h0, ite_true, Nat.sub_zero] at *
      omega

theorem wt_rigid (hT : ValidType n L pos) {U R : Finset (Fin t)} (h : U ⊆ R)
    (hw : wt L R ≤ wt L U) : U = R := by
  by_contra hn
  exact (Nat.not_lt_of_ge hw) (wt_strict hT.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, hn⟩))

theorem saturation (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s A : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s)
    (hm : ¬ ∃ w ∉ s, IsAllocFace n L pos (insert w s)) {C : Span t} (f : Frontier s C A)
    (hc : C.labels ⊆ setP L pos ∪ setE L pos) (he : 0 < C.l → C.labels ⊆ setE L pos)
    (hr : C.r ≤ n / 2) (q : ℕ) (hq : (if C.l = 0 then 1 else 0) ≤ q)
    (hwC : 2*(C.r-C.l) = wt L C.labels + q) :
    score (setE L pos) (residue C A) + (if C.l = 0 then 1 else 0) ≤ 2 + ∑ u ∈ A, extra u ∧
      (2 ≤ q → score (setE L pos) (residue C A) ≤ ∑ u ∈ A, extra u) := by
  classical
  let R := residue C A
  let x := ∑ u ∈ A, extra u
  let g := (freeEdges C A).card
  let z : ℕ := if C.l = 0 then 1 else 0
  change score _ R + z ≤ 2+x ∧ (2 ≤ q → score _ R ≤ x)
  have hx : x ≤ 1 := extra_bound f.dis
  have hz : z ≤ 1 := by dsimp [z]; split <;> decide
  have hxz : x ≤ z := by
    dsimp [z]; split
    · exact hx
    · rename_i h
      have hh (u) (hu : u ∈ A) : extra u = 0 := by
        have hh := (f.sub u hu).1
        change C.l ≤ lo u at hh
        simp [extra, show lo u ≠ 0 by omega]
      exact le_of_eq (Finset.sum_eq_zero hh)
  have hU : A.biUnion prim ⊆ C.labels := by
    intro i hi; obtain ⟨u, hu, hi⟩ := Finset.mem_biUnion.mp hi
    exact (f.sub u hu).2.2 hi
  have hI : A.biUnion edges ⊆ Finset.Ico C.l C.r := by
    intro i hi; obtain ⟨u, hu, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨(f.sub u hu).1.trans h1, h2.trans_le (f.sub u hu).2.1⟩
  have hwt : wt L R + wt L (A.biUnion prim) = wt L C.labels := Finset.sum_sdiff hU
  have hgap : g + (A.biUnion edges).card = C.r - C.l := by
    dsimp [g, freeEdges]
    rw [Finset.card_sdiff_of_subset hI, Nat.card_Ico]
    have hle := Finset.card_le_card hI
    rw [Nat.card_Ico] at hle
    omega
  have h2 := edge_weight hT hM hs f.mem f.dis
  change 2 * _ = _ + x at h2
  have balance : 2*g+x = wt L R + q := by omega
  obtain ⟨evenCut, oddCut⟩ := no_cut hT hM hs hm f hc hr
  have hRS : R ⊆ C.labels := Finset.sdiff_subset
  change z ≤ q at hq
  by_cases hsome : ∃ c ∈ R, c ∈ setE L pos
  · obtain ⟨c, hcr, hce⟩ := hsome
    have hb : g ≤ L c / 2 := evenCut c hcr hce
    have hsing : {c} = R := wt_rigid hT (Finset.singleton_subset_iff.mpr hcr) (by
      simp only [wt, Finset.sum_singleton]; change wt L R ≤ L c; omega)
    have hh : wt L R = L c := by rw [← hsing]; simp [wt]
    have hscore : score (setE L pos) R = 2 := by rw [← hsing]; simp [score, hce]
    omega
  have hn : Disjoint R (setE L pos) := Finset.disjoint_left.mpr (fun c h1 h2 => hsome ⟨c,h1,h2⟩)
  have hP : R ⊆ setP L pos := fun c hh => (Finset.mem_union.mp (hc (hRS hh))).resolve_right
    (fun hh' => hsome ⟨c,hh,hh'⟩)
  have hscore : score (setE L pos) R = R.card := by simp [score, Finset.disjoint_iff_inter_eq_empty.mp hn]
  rw [hscore]
  rcases R.eq_empty_or_nonempty with hh | hh
  · simp [hh]; omega
  obtain ⟨c, hcr⟩ := hh
  have hzero : C.l = 0 := by
    by_contra hn'
    exact hsome ⟨c,hcr,he (by omega) (hRS hcr)⟩
  have hz1 : z = 1 := by simp [z,hzero]
  by_cases h0 : x = 0
  · have odd := (show IsP L pos c from (Finset.mem_filter.mp (hP hcr)).2).2
    have hb : g ≤ (L c + 1)/2 := oddCut {c} (Finset.singleton_subset_iff.mpr hcr)
      (Finset.singleton_nonempty _) hzero _ (by simp only [wt, Finset.sum_singleton]; change _ = _ + x; omega)
    have hsing : {c} = R := wt_rigid hT (Finset.singleton_subset_iff.mpr hcr) (by
      change wt L R ≤ wt L {c}; simp only [wt, Finset.sum_singleton]; change wt L R ≤ L c; omega)
    have hlen : wt L R = L c := by rw [← hsing]; simp [wt]
    rw [← hsing, Finset.card_singleton]
    omega
  · by_cases hsmall : R.card ≤ 1
    · omega
    obtain ⟨U, hUR, htwo⟩ := Finset.exists_subset_card_eq (show 2 ≤ R.card by omega)
    have hpar := weightParity hM U
    rw [Finset.inter_eq_left.mpr (hUR.trans hP), htwo] at hpar
    have hb : g ≤ wt L U / 2 := oddCut U hUR (Finset.card_pos.mp (by omega)) hzero _
      (by change _ = _ + x; omega)
    have heq := wt_rigid hT hUR (by omega)
    have hw := congrArg (wt L) heq
    have hcard := congrArg Finset.card heq
    omega

def width (p : Span t) := p.r - p.l
def Under (p q : Span t) := q.l ≤ p.l ∧ p.r ≤ q.r ∧ width p < width q
noncomputable def children {m : ℕ} (s : Finset (AV t m)) (C : Span t) : Finset (AV t m) := by
  classical
  exact s.filter (fun u => Under (spanOf u) C ∧ ∀ v ∈ s, Under (spanOf v) C → ¬ Under (spanOf u) (spanOf v))

theorem under_of {p q : Span t} (h : Below p q) (hp : p.l < p.r)
    (hne : p.l ≠ q.l ∨ p.r ≠ q.r) : Under p q := by
  exact ⟨h.1, h.2.1, by have := h.1; have := h.2.1; unfold width; omega⟩

def Relative {m : ℕ} (s : Finset (AV t m)) (C : Span t) := ∀ v ∈ s,
  (Under (spanOf v) C ∧ Below (spanOf v) C) ∨ Below C (spanOf v) ∨ Before C (spanOf v) ∨ Before (spanOf v) C

theorem relative_old {s : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s)
    {v} (hv : v ∈ s) : Relative s (spanOf v) := by
  intro w hw
  by_cases h : w = v
  · subst w; exact Or.inr (Or.inl ⟨le_rfl,le_rfl,Finset.Subset.rfl⟩)
  rcases fits_old (hs.2 w hw v hv h) with ⟨hh,hn⟩ | ⟨hh,_⟩ | hh | hh
  · exact Or.inl ⟨under_of hh (hs.1 w hw).1.1 hn, hh⟩
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (Or.inr hh))
  · exact Or.inr (Or.inr (Or.inl hh))

theorem child_frontier {s : Finset (AV t (n / 2))} (hs : IsAllocFace n L pos s)
    (C : Span t) (rel : Relative s C) : Frontier s C (children s C) := by
  classical
  let A := children s C
  have mem (v : AV t (n/2)) : v ∈ A ↔ v ∈ s ∧ Under (spanOf v) C ∧
      ∀ w ∈ s, Under (spanOf w) C → ¬ Under (spanOf v) (spanOf w) := Finset.mem_filter
  refine ⟨fun u hu => ((mem u).mp hu).1, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hu',⟨h1,h2,hlt⟩,_⟩ := (mem u).mp hu
    have hv := (hs.1 u hu').1.1
    change (spanOf u).l < (spanOf u).r at hv
    rcases rel u hu' with ⟨_, h⟩ | ⟨ha,hb,_⟩ | ⟨ha,_⟩ | ⟨ha,_⟩
    · exact h
    all_goals unfold width at hlt; omega
  · intro u hu v hv hn
    obtain ⟨hu',huC,hmu⟩ := (mem _).mp hu
    obtain ⟨hv',hvC,hmv⟩ := (mem _).mp hv
    rcases fits_old (hs.2 u hu' v hv' hn) with ⟨h,hne⟩ | ⟨h,hne⟩ | h | h
    · exact (hmu v hv' hvC (under_of h (hs.1 u hu').1.1 hne)).elim
    · exact (hmv u hu' huC (under_of h (hs.1 v hv').1.1 (by grind))).elim
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro u hu
    rcases rel u hu with ⟨huc,hsub⟩ | oth
    · left
      let Z := s.filter (fun v => Under (spanOf v) C ∧ Below (spanOf u) (spanOf v))
      have hz : u ∈ Z := Finset.mem_filter.mpr ⟨hu,huc,le_rfl,le_rfl,Finset.Subset.rfl⟩
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image Z (fun w => width (spanOf w)) ⟨u,hz⟩
      obtain ⟨hvs,hvc,huv⟩ := Finset.mem_filter.mp hv
      refine ⟨v, (mem v).mpr ⟨hvs,hvc,?_⟩, huv⟩
      intro w hw hwc hvw
      have hvw' : v ≠ w := by rintro rfl; exact (lt_irrefl _) hvw.2.2
      have hc := hs.2 v hvs w hw hvw'
      have hp := hc.2.2.2.1 ⟨hvw.1,hvw.2.1⟩
      have hh : w ∈ Z := Finset.mem_filter.mpr ⟨hw,hwc,hvw.1.trans huv.1,huv.2.1.trans hvw.2.1, huv.2.2.trans hp⟩
      exact (Nat.not_lt_of_ge (hmax w hh)) hvw.2.2
    · exact Or.inr oth

theorem score_partition {s A : Finset (AV t (n/2))} (hs : IsAllocFace n L pos s)
    {C : Span t} (f : Frontier s C A) :
    score (setE L pos) C.labels = score (setE L pos) (residue C A) + ∑ u ∈ A, score (setE L pos) (prim u) := by
  classical
  have hd : (A : Set (AV t (n/2))).PairwiseDisjoint prim := fun u hu v hv h =>
    (hs.2 u (f.mem hu) v (f.mem hv) h).2.2.1 (f.dis hu hv h)
  rw [← score_union _ _ _ hd]
  have hsub : A.biUnion prim ⊆ C.labels := by
    intro c hc; obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp hc; exact (f.sub u hu).2.2 h
  have hh := Finset.card_sdiff_add_card_eq_card hsub
  have hs' := Finset.inter_subset_inter_right (u := setE L pos) hsub
  have hh' := Finset.card_sdiff_add_card_eq_card hs'
  have hr : residue C A ∩ setE L pos = (C.labels ∩ setE L pos) \ (A.biUnion prim ∩ setE L pos) := by
    ext c; simp [residue]; tauto
  unfold score
  rw [hr]
  change (C.labels \ A.biUnion prim).card + _ = _ at hh
  change _ = ((C.labels \ A.biUnion prim).card + _) + _
  omega

theorem openB_pure [LinearOrder (AV t (n / 2))] (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s : Finset (AV t (n/2))} (hfac : s ∈ facets (alloc n L pos)) : s.card = facetCard L pos := by
  classical
  obtain ⟨hs', hmax⟩ := (GLUP.mem_facets_iff _ _).mp hfac
  have hs : IsAllocFace n L pos s := (Finset.mem_filter.mp hs').2
  have hm : ¬ ∃ w ∉ s, IsAllocFace n L pos (insert w s) := by
    rintro ⟨w, hn, hf⟩
    have he := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩) (Finset.subset_insert w s)
    exact hn (he ▸ Finset.mem_insert_self w s)
  let root : Span t := ⟨0,n/2,setP L pos ∪ setE L pos⟩
  have htop (v) (hv : v ∈ s) : Under (spanOf v) root ∧ Below (spanOf v) root := by
    have ⟨hh, hn, h⟩ := openB_vertex hT hM (hs.1 v hv)
    have hsub : prim v ⊆ root.labels := by
      rcases h with h | h
      · exact h.2.1
      · exact h.2.trans Finset.subset_union_right
    have ht := (hs.1 v hv).1.1
    have hb : Below (spanOf v) root := ⟨Nat.zero_le _, hh, hsub⟩
    refine ⟨under_of hb ht ?_, hb⟩
    exact not_and_or.mp hn
  let A := children s root
  let K (v : AV t (n/2)) := children s (spanOf v)
  have fr : Frontier s root A := child_frontier hs root (fun v hv => Or.inl (htop v hv))
  have fv (v) (hv : v ∈ s) : Frontier s (spanOf v) (K v) := child_frontier hs _ (relative_old hs hv)
  let W (v : AV t (n/2)) := 2 * units (setE L pos) v
  have hW (B : Finset (AV t (n/2))) (hB : B ⊆ s) :
      ∑ u ∈ B, W u = (∑ u ∈ B, score (setE L pos) (prim u)) + ∑ u ∈ B, extra u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u hu => units_twice hT hM (hs.1 u (hB hu)))
  have inner (v) (hv : v ∈ s) : W v ≤ 2 + ∑ u ∈ K v, W u := by
    have hh := openB_vertex hT hM (hs.1 v hv)
    have hc : prim v ⊆ setP L pos ∪ setE L pos := (htop v hv).2.2.2
    have he : 0 < lo v → prim v ⊆ setE L pos := by
      intro h; rcases hh.2.2 with h' | h'; exact (Nat.ne_of_gt h h'.1).elim; exact h'.2
    have hw : 2 * (hi v - lo v) = wt L (prim v) + extra v := by
      rw [(hs.1 v hv).2.1]; unfold cap extra
      have := hh.1; have := (hs.1 v hv).1.1
      split <;> split <;> omega
    have hsat := (saturation hT hM hs hm (fv v hv) hc he hh.1 (extra v) le_rfl hw).1
    change score _ _ + extra v ≤ _ at hsat
    have hp := score_partition hs (fv v hv)
    change score _ (prim v) = _ at hp
    rw [hW _ (fv v hv).mem]
    change 2 * units _ v ≤ _
    rw [units_twice hT hM (hs.1 v hv)]
    omega
  have outer : score (setE L pos) root.labels ≤ ∑ u ∈ A, W u := by
    have room : wt L root.labels + 2 ≤ n := weight_room hT hM Finset.Subset.rfl
    have hn := hT.2.2.1
    let q := n - wt L root.labels
    have hq : 2 ≤ q := by dsimp [q]; omega
    have hsat := (saturation hT hM hs hm fr Finset.Subset.rfl (by simp [root]) le_rfl q
      (show 1 ≤ q by omega) (by change 2 * (n/2 - 0) = _; dsimp [q]; omega)).2 hq
    have hp := score_partition hs fr
    rw [hW _ fr.mem]
    omega
  have hd : (s : Set (AV t (n/2))).PairwiseDisjoint K := by
    intro v hv w hw hne
    refine Finset.disjoint_left.mpr (fun u huv huw => ?_)
    have hvu := (Finset.mem_filter.mp huv).2
    have hwu := (Finset.mem_filter.mp huw).2
    rcases fits_old (hs.2 v hv w hw hne) with ⟨h,hn⟩ | ⟨h,hn⟩ | h | h
    · exact hwu.2 v hv (under_of h (hs.1 v hv).1.1 hn) hvu.1
    · exact hvu.2 w hw (under_of h (hs.1 w hw).1.1 (by grind)) hwu.1
    all_goals
      have h1 := hvu.1.1; have h2 := hvu.1.2.1
      have h3 := hwu.1.1; have h4 := hwu.1.2.1
      have ht := (hs.1 u ((fv v hv).mem huv)).1.1
      change (spanOf u).l < (spanOf u).r at ht
      have := h.1
      omega
  have hdr : Disjoint A (s.biUnion K) := by
    refine Finset.disjoint_left.mpr (fun u hu h => ?_)
    obtain ⟨v,hv,huv⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hu).2.2 v hv (htop v hv).1 (Finset.mem_filter.mp huv).2.1
  have hsub : A ∪ s.biUnion K ⊆ s := by
    apply Finset.union_subset fr.mem
    intro u hu; obtain ⟨v,hv,hh⟩ := Finset.mem_biUnion.mp hu; exact (fv v hv).mem hh
  have hadd := Finset.sum_le_sum_of_subset (f := W) hsub
  rw [Finset.sum_union hdr, Finset.sum_biUnion hd] at hadd
  have hineq := Finset.sum_le_sum inner
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hineq
  have hscore := score_eq root.labels (show root.labels ⊆ setP L pos ∪ setE L pos from Finset.Subset.rfl)
  simp only [root, Finset.union_inter_cancel_right, Finset.union_inter_cancel_left] at hscore
  change score (setE L pos) (setP L pos ∪ setE L pos) ≤ _ at outer
  have upper := openB_face_bound hT hM hs'
  rw [openB_rank hT hM] at upper ⊢
  omega

section Gluing

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The vanishing implication in augmented integral Mayer--Vietoris. -/
theorem union_vanish {K H : Finset (Finset V)} (hK : IsComplex K) (hH : IsComplex H) (i : ℤ)
    (vK : Subsingleton (homology K i)) (vH : Subsingleton (homology H i))
    (vI : Subsingleton (homology (K ∩ H) (i-1))) : Subsingleton (homology (K ∪ H) i) := by
  classical
  have hu : IsComplex (K ∪ H) := ⟨Finset.mem_union_left _ hK.1, fun s hs t ht =>
    (Finset.mem_union.mp hs).elim (fun h => Finset.mem_union_left _ (hK.2 s h t ht))
      (fun h => Finset.mem_union_right _ (hH.2 s h t ht))⟩
  have hi : IsComplex (K ∩ H) := ⟨Finset.mem_inter.mpr ⟨hK.1,hH.1⟩, fun s hs t ht =>
    Finset.mem_inter.mpr ⟨hK.2 s (Finset.mem_inter.mp hs).1 t ht, hH.2 s (Finset.mem_inter.mp hs).2 t ht⟩⟩
  apply (Bridge.vanish_iff _ i hu).mpr
  intro z hz hdz
  let a : Finset V → ℤ := fun s => if s ∈ K then z s else 0
  let b := z-a
  have ha : a ∈ supp K ⊓ gradeC V i := by
    exact ⟨fun s hs => by simp [a,hs], fun s hs => by simp [a,hz.2 s hs]⟩
  have hb : b ∈ supp H ⊓ gradeC V i := by
    refine ⟨?_, (gradeC V i).sub_mem hz.2 ha.2⟩
    intro s hs
    change z s - (if s ∈ K then z s else 0) = 0
    split
    · simp
    · rename_i hk
      simp [hz.1 s (by simpa [hk,hs])]
  have hneg : gbd b = - gbd a := by simp [b,hdz]
  have hdA := Chain.gbd_supp K hK a ha.1
  have hdB := Chain.gbd_supp H hH b hb.1
  rw [hneg, Submodule.neg_mem_iff] at hdB
  have hdi : gbd a ∈ supp (K ∩ H) ⊓ gradeC V (i-1) := by
    refine ⟨fun s hs => ?_, Chain.gbd_grade _ _ (by simpa using ha.2)⟩
    by_cases h : s ∈ K
    · exact hdB s (fun h' => hs (Finset.mem_inter.mpr ⟨h,h'⟩))
    · exact hdA s h
  obtain ⟨c, hc, hdc⟩ := (Bridge.vanish_iff _ _ hi).mp vI _ hdi (Chain.gbd_gbd a)
  have hcK : c ∈ supp K := fun s h => hc.1 s (fun h' => h (Finset.mem_inter.mp h').1)
  have hcH : c ∈ supp H := fun s h => hc.1 s (fun h' => h (Finset.mem_inter.mp h').2)
  have hcG : c ∈ gradeC V i := by simpa using hc.2
  obtain ⟨y,hy,hdy⟩ := (Bridge.vanish_iff _ _ hK).mp vK (a-c)
    ⟨(supp K).sub_mem ha.1 hcK, (gradeC V i).sub_mem ha.2 hcG⟩ (by simp [hdc])
  obtain ⟨w,hw,hdw⟩ := (Bridge.vanish_iff _ _ hH).mp vH (b+c)
    ⟨(supp H).add_mem hb.1 hcH, (gradeC V i).add_mem hb.2 hcG⟩ (by simp [hneg,hdc])
  refine ⟨y+w, ⟨?_, (gradeC V _).add_mem hy.2 hw.2⟩, ?_⟩
  · intro s hs
    have hh := Finset.notMem_union.mp hs
    simp [hy.1 s hh.1,hw.1 s hh.2]
  · rw [map_add,hdy,hdw]; dsimp [b]; abel

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A chamber of a complex with signed vertex coordinates.  Coordinates in
`free` may take either sign and those in `zero` must be absent. -/
noncomputable def chamber (K : Finset (Finset V)) (value : I → V → Option Bool)
    (free zero : Finset I) (g : I → Bool) : Finset (Finset V) := by
  classical
  exact K.filter (fun s => ∀ j, j ∉ free → ∀ v ∈ s,
    value j v = none ∨ (j ∉ zero ∧ value j v = some (g j)))

theorem chamber_cx {K : Finset (Finset V)} (hK : IsComplex K) (val : I → V → Option Bool)
    (F Z : Finset I) (g : I → Bool) : IsComplex (chamber K val F Z g) :=
  ⟨Finset.mem_filter.mpr ⟨hK.1, fun _ _ v h => (Finset.notMem_empty v h).elim⟩,
   fun s hs t ht => Finset.mem_filter.mpr ⟨hK.2 s (Finset.mem_filter.mp hs).1 t ht,
     fun j hj v hv => (Finset.mem_filter.mp hs).2 j hj v (ht hv)⟩⟩

theorem chamber_sub (K : Finset (Finset V)) (val : I → V → Option Bool)
    (F Z : Finset I) (g : I → Bool) : chamber K val F Z g ⊆ K := Finset.filter_subset _ _

/-- Chamber link bounds with one degree lost per forbidden coordinate imply
the corresponding bound on the union over all signs. -/
theorem sign_gluing {K : Finset (Finset V)} (hK : IsComplex K) (val : I → V → Option Bool)
    (hcoh : ∀ s ∈ K, ∀ j, ∃ b, ∀ v ∈ s, val j v = none ∨ val j v = some b) (d : ℤ)
    (hbase : ∀ Z g i, i < d - (Z.card : ℤ) →
      Subsingleton (homology (chamber K val ∅ Z g) i)) :
    ∀ i < d, Subsingleton (homology K i) := by
  classical
  have aux (F : Finset I) : ∀ Z, Disjoint F Z → ∀ g i, i < d - (Z.card : ℤ) →
      Subsingleton (homology (chamber K val F Z g) i) := by
    induction F using Finset.induction_on with
    | empty => exact fun Z _ => hbase Z
    | @insert j F hj ih =>
      intro Z hd g i hi
      have hjZ : j ∉ Z := fun hh => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) hh
      have hFZ : Disjoint F Z := hd.mono_left (Finset.subset_insert _ _)
      let X (b : Bool) := chamber K val F Z (Function.update g j b)
      have hu : chamber K val (insert j F) Z g = X true ∪ X false := by
        ext s
        constructor
        · intro hs
          obtain ⟨hsk,hr⟩ := Finset.mem_filter.mp hs
          obtain ⟨b,hb⟩ := hcoh s hsk j
          have hh : s ∈ X b := by
            apply Finset.mem_filter.mpr
            refine ⟨hsk, fun k hk v hv => ?_⟩
            by_cases he : k = j
            · subst k; simpa [hjZ] using hb v hv
            · simpa [Function.update_of_ne he] using hr k (by simp [he,hk]) v hv
          cases b with
          | false => exact Finset.mem_union_right _ hh
          | true => exact Finset.mem_union_left _ hh
        · intro hs
          have hh (b) (hb : s ∈ X b) : s ∈ chamber K val (insert j F) Z g := by
            obtain ⟨hsk,hr⟩ := Finset.mem_filter.mp hb
            apply Finset.mem_filter.mpr
            refine ⟨hsk, fun k hk v hv => ?_⟩
            have hh : k ≠ j ∧ k ∉ F := by simpa using hk
            simpa [Function.update_of_ne hh.1] using hr k hh.2 v hv
          exact (Finset.mem_union.mp hs).elim (hh _) (hh _)
      have hinter : X true ∩ X false = chamber K val F (insert j Z) g := by
        ext s
        constructor
        · intro hs
          obtain ⟨ht,hf⟩ := Finset.mem_inter.mp hs
          obtain ⟨hsk,hrt⟩ := Finset.mem_filter.mp ht
          have hrf := (Finset.mem_filter.mp hf).2
          apply Finset.mem_filter.mpr
          refine ⟨hsk, fun k hk v hv => ?_⟩
          have ht' := hrt k hk v hv; have hf' := hrf k hk v hv
          by_cases he : k = j
          · subst k
            simp only [Function.update_self, hjZ, true_and] at ht' hf'
            exact Or.inl (by grind)
          · simpa [he,Function.update_of_ne he] using ht'
        · intro hs
          obtain ⟨hsk,hr⟩ := Finset.mem_filter.mp hs
          have hh (b) : s ∈ X b := by
            apply Finset.mem_filter.mpr
            refine ⟨hsk, fun k hk v hv => ?_⟩
            rcases hr k hk v hv with hn | ⟨hn,hv'⟩
            · exact Or.inl hn
            · have he : k ≠ j ∧ k ∉ Z := by simpa using hn
              exact Or.inr ⟨he.2, by simpa [Function.update_of_ne he.1] using hv'⟩
          exact Finset.mem_inter.mpr ⟨hh _,hh _⟩
      rw [hu]
      apply union_vanish (chamber_cx hK _ _ _ _) (chamber_cx hK _ _ _ _) i
        (ih Z hFZ _ i hi) (ih Z hFZ _ i hi)
      change Subsingleton (homology (X true ∩ X false) (i-1))
      rw [hinter]
      apply ih (insert j Z) (by simpa [Finset.disjoint_insert_right,hj] using hFZ)
      rw [Finset.card_insert_of_notMem hjZ]; push_cast; omega
  intro i hi
  have h := aux Finset.univ ∅ (by simp) (fun _ => false) i (by simpa using hi)
  simpa [chamber] using h

end Gluing

section Flags

variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W]

noncomputable def flagPart (K : Finset (Finset V)) (foot : Finset V → Finset W) (A : Finset W) :=
  K.filter (fun s => foot s ⊆ A)

theorem union_cx {ι : Type*} {J : Finset ι} {X : ι → Finset (Finset V)} (hn : J.Nonempty)
    (hX : ∀ j ∈ J, IsComplex (X j)) : IsComplex (J.biUnion X) := by
  obtain ⟨j,hj⟩ := hn
  refine ⟨Finset.mem_biUnion.mpr ⟨j,hj,(hX j hj).1⟩, ?_⟩
  intro s hs q hq
  obtain ⟨k,hk,hs⟩ := Finset.mem_biUnion.mp hs
  exact Finset.mem_biUnion.mpr ⟨k,hk,(hX k hk).2 s hs q hq⟩

theorem part_cx {K : Finset (Finset V)} (hK : IsComplex K) {foot : Finset V → Finset W}
    (h0 : foot ∅ = ∅) (hmono : Monotone foot) (A : Finset W) : IsComplex (flagPart K foot A) :=
  ⟨Finset.mem_filter.mpr ⟨hK.1, by simp [h0]⟩, fun s hs q hq => Finset.mem_filter.mpr
    ⟨hK.2 s (Finset.mem_filter.mp hs).1 q hq, (hmono hq).trans (Finset.mem_filter.mp hs).2⟩⟩

/-- Removing any nonempty set of individual ranks from a flag, one at a time,
gives a union whose vanishing bound drops by one. -/
theorem omissions {K : Finset (Finset V)} (hK : IsComplex K) {foot : Finset V → Finset W}
    (h0 : foot ∅ = ∅) (hmono : Monotone foot) (b : ℤ) (F M : Finset W)
    (hn : M.Nonempty) (hMF : M ⊆ F)
    (hparts : ∀ A ⊆ F, ∀ i : ℤ, i < b + A.card → Subsingleton (homology (flagPart K foot A) i)) :
    ∀ i : ℤ, i < b + F.card - 1 →
      Subsingleton (homology (M.biUnion (fun j => flagPart K foot (F.erase j))) i) := by
  classical
  induction M using Finset.induction_on generalizing F with
  | empty => simp at hn
  | @insert j M hj ih =>
    intro i hi
    have hjF := hMF (Finset.mem_insert_self j M)
    have hsub : M ⊆ F := (Finset.subset_insert _ _).trans hMF
    have he := Finset.card_erase_add_one hjF
    have hV := hparts (F.erase j) (Finset.erase_subset _ _) i (by omega)
    rcases M.eq_empty_or_nonempty with rfl | hne
    · simpa using hV
    rw [Finset.biUnion_insert]
    refine union_vanish (part_cx hK h0 hmono _) (union_cx hne (fun k _ => part_cx hK h0 hmono _))
      i hV (ih F hne hsub hparts i hi) ?_
    have hm : M ⊆ F.erase j := fun k hk => Finset.mem_erase.mpr ⟨fun e => hj (e ▸ hk),hsub hk⟩
    have hi' := ih (F.erase j) hne hm (fun A hA => hparts A (hA.trans (Finset.erase_subset _ _)))
      (i-1) (by omega)
    convert hi' using 2
    ext s
    simp only [Finset.mem_inter, Finset.mem_biUnion, flagPart, Finset.mem_filter, Finset.subset_erase]
    grind

/-- Assemble pieces indexed by maximal flags, using the ridge condition of a
shelling of the flags and integral vanishing over every subflag. -/
theorem assemble_flags {ι : Type*} {K : Finset (Finset V)} (hK : IsComplex K)
    (foot : Finset V → Finset W) (h0 : foot ∅ = ∅) (hmono : Monotone foot)
    (J : Finset ι) (flag : ι → Finset W) (rank : ι → ℕ) (len : ℕ)
    (hcard : ∀ j ∈ J, (flag j).card = len)
    (hinj : ∀ a ∈ J, ∀ b ∈ J, rank a = rank b → a = b)
    (hcov : ∀ s ∈ K, ∃ j ∈ J, foot s ⊆ flag j)
    (hridge : ∀ j ∈ J, ∀ Q ⊆ flag j, (∃ k ∈ J, rank k < rank j ∧ Q ⊆ flag k) →
      ∃ x ∈ flag j, x ∉ Q ∧ ∃ k ∈ J, rank k < rank j ∧ (flag j).erase x ⊆ flag k)
    (b i : ℤ) (hi : i < b + len)
    (hp : ∀ j ∈ J, ∀ A ⊆ flag j, ∀ d : ℤ, d < b + A.card → Subsingleton (homology (flagPart K foot A) d)) :
    Subsingleton (homology K i) := by
  classical
  let X (j : ι) := flagPart K foot (flag j)
  have aux (P : Finset ι) (hn : P.Nonempty) (hP : P ⊆ J)
      (hdown : ∀ j ∈ P, ∀ k ∈ J, rank k < rank j → k ∈ P) :
      Subsingleton (homology (P.biUnion X) i) := by
    induction P using Finset.strongInductionOn with
    | _ P ih =>
      obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image P rank hn
      let T := P.erase j
      have hTP : T ⊆ P := Finset.erase_subset _ _
      have hTk (k) : k ∈ T ↔ k ∈ J ∧ rank k < rank j := by
        constructor
        · intro hk
          have hk' := hTP hk
          exact ⟨hP hk', lt_of_le_of_ne (hmax k hk') (fun e => (Finset.ne_of_mem_erase hk) (hinj k (hP hk') j (hP hj) e))⟩
        · rintro ⟨hk,hh⟩
          exact Finset.mem_erase.mpr ⟨fun e => (lt_irrefl _) (e ▸ hh), hdown j hj k hk hh⟩
      have hTj : j ∈ J := hP hj
      have hv : Subsingleton (homology (X j) i) := hp j hTj _ Finset.Subset.rfl i (by rwa [hcard j hTj])
      have decomp : P.biUnion X = X j ∪ T.biUnion X := by
        rw [← Finset.biUnion_insert]; congr 1; exact (Finset.insert_erase hj).symm
      rw [decomp]
      rcases T.eq_empty_or_nonempty with hem | hne
      · simpa [hem] using hv
      obtain ⟨k,hk⟩ := hne
      have ht := ih T (Finset.erase_ssubset hj) ⟨k,hk⟩ (hTP.trans hP) (fun a ha b hb hh =>
        (hTk b).mpr ⟨hb, hh.trans ((hTk a).mp ha).2⟩)
      refine union_vanish (part_cx hK h0 hmono _) (union_cx ⟨k,hk⟩ (fun a _ => part_cx hK h0 hmono _))
        i hv ht ?_
      let M := (flag j).filter (fun x => ∃ k ∈ T, (flag j).erase x ⊆ flag k)
      have mne : M.Nonempty := by
        obtain ⟨x,hx,_,a,ha,hh,hf⟩ := hridge j hTj ∅ (Finset.empty_subset _)
          ⟨k,((hTk k).mp hk).1,((hTk k).mp hk).2, Finset.empty_subset _⟩
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,a,(hTk a).mpr ⟨ha,hh⟩,hf⟩⟩
      have hI : X j ∩ T.biUnion X = M.biUnion (fun x => flagPart K foot ((flag j).erase x)) := by
        ext q
        constructor
        · intro h
          obtain ⟨hj',ha⟩ := Finset.mem_inter.mp h
          obtain ⟨a,ha,hqa⟩ := Finset.mem_biUnion.mp ha
          obtain ⟨hq,hqj⟩ := Finset.mem_filter.mp hj'
          obtain ⟨x,hx,hxn,l,hl,hlr,hfl⟩ := hridge j hTj (foot q) hqj
            ⟨a,((hTk a).mp ha).1,((hTk a).mp ha).2,(Finset.mem_filter.mp hqa).2⟩
          exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,l,(hTk l).mpr ⟨hl,hlr⟩,hfl⟩,
            Finset.mem_filter.mpr ⟨hq,Finset.subset_erase.mpr ⟨hqj,hxn⟩⟩⟩
        · intro h
          obtain ⟨x,hx,hq⟩ := Finset.mem_biUnion.mp h
          obtain ⟨_,a,ha,hfa⟩ := Finset.mem_filter.mp hx
          obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hf.trans (Finset.erase_subset _ _)⟩,
            Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hm,hf.trans hfa⟩⟩⟩
      rw [hI]
      exact omissions hK h0 hmono b _ M mne (Finset.filter_subset _ _) (hp j hTj) _ (by rw [hcard j hTj]; omega)
  have heq : J.biUnion X = K := by
    ext q
    constructor
    · intro h; obtain ⟨_,_,ha⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp ha).1
    · intro h; obtain ⟨j,hj,hh⟩ := hcov q h; exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨h,hh⟩⟩
  obtain ⟨j,hj,_⟩ := hcov ∅ hK.1
  exact heq ▸ aux J ⟨j,hj⟩ Finset.Subset.rfl (fun _ _ _ h _ => h)

end Flags

section Construction

/- A rank lower bound preserved by gluing two complexes along an overlap
of one smaller rank.  The rank can be lower than the actual facet size. -/
inductive Built {V : Type*} [DecidableEq V] : Finset (Finset V) → ℕ → Prop
  | simplex (S : Finset V) (r : ℕ) (h : r ≤ S.card) : Built S.powerset r
  | glue {K H : Finset (Finset V)} (r : ℕ) : Built K r → Built H r → Built (K ∩ H) (r-1) → Built (K ∪ H) r

theorem Built.lower {V : Type*} [DecidableEq V] {K : Finset (Finset V)} {r : ℕ}
    (h : Built K r) {q : ℕ} (hq : q ≤ r) : Built K q := by
  induction h generalizing q with
  | simplex S r h => exact .simplex S q (hq.trans h)
  | glue r h₁ h₂ h₃ ih₁ ih₂ ih₃ => exact .glue q (ih₁ hq) (ih₂ hq) (ih₃ (Nat.sub_le_sub_right hq 1))

theorem Built.complex {V : Type*} [DecidableEq V] {K : Finset (Finset V)} {r : ℕ}
    (h : Built K r) : IsComplex K := by
  induction h with
  | simplex S r h =>
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ hs _ ht =>
      Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))⟩
  | glue r h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    exact ⟨Finset.mem_union_left _ ih₁.1, fun s hs q hq => (Finset.mem_union.mp hs).elim
      (fun h => Finset.mem_union_left _ (ih₁.2 s h q hq)) (fun h => Finset.mem_union_right _ (ih₂.2 s h q hq))⟩

theorem vanish_below_aug {V : Type*} [LinearOrder V] [Fintype V] {K : Finset (Finset V)}
    (hK : IsComplex K) (i : ℤ) (hi : i < -1) : Subsingleton (homology K i) := by
  apply (Bridge.vanish_iff _ _ hK).mpr
  intro z hz _
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [map_zero]; ext s
  exact (hz.2 s (by omega)).symm

theorem Built.vanish {V : Type} [LinearOrder V] [Fintype V] {K : Finset (Finset V)} {r : ℕ}
    (h : Built K r) (s : Finset V) (hs : s ∈ K) (i : ℤ) (hi : i < (r : ℤ) - 1 - s.card) :
    Subsingleton (homology (link K s) i) := by
  classical
  induction h generalizing i with
  | simplex S r h =>
    have hsub := Finset.mem_powerset.mp hs
    have heq : link S.powerset s = (S \ s).powerset := by
      ext q; simp only [Glue.mem_link_iff, Finset.mem_powerset, Finset.union_subset_iff]
      grind [Finset.subset_sdiff, Finset.disjoint_left]
    rw [heq]
    rcases (S \ s).eq_empty_or_nonempty with hem | hne
    · have hh := Finset.card_sdiff_of_subset hsub
      rw [hem,Finset.card_empty] at hh
      exact vanish_below_aug (Built.complex (.simplex _ 0 (Nat.zero_le _))) i (by omega)
    have hsc := Finset.card_pos.mpr hne
    let U := S \ s
    have hfac (F : Finset V) (hF : F ∈ facets U.powerset) : F = U :=
      ((GLUP.mem_facets_iff _ _).mp hF).2 U (by simp) (Finset.mem_powerset.mp ((GLUP.mem_facets_iff _ _).mp hF).1)
    have hCM := GLUP.shellcm V U.powerset (fun _ _ => False) (U.card-1)
      (Built.complex (.simplex _ 0 (Nat.zero_le _)))
      (fun F hF => by rw [hfac F hF]; change (S \ s).card = (S \ s).card-1+1; omega)
      ⟨⟨fun _ _ => id, fun _ _ _ _ _ _ h => h.elim, fun a b ha hb hn => (hn ((hfac a ha).trans (hfac b hb).symm)).elim⟩,
        fun _ _ _ _ he => by obtain ⟨_,_,h,_⟩ := he; exact h.elim⟩
    have hem : link U.powerset ∅ = U.powerset := by ext q; simp [Glue.mem_link_iff]
    have hsup : U.card ≤ U.powerset.sup Finset.card := Finset.le_sup (f := Finset.card) (by simp : U ∈ U.powerset)
    have hc : U.card = S.card-s.card := Finset.card_sdiff_of_subset hsub
    have hv := hCM.2 ∅ (by simp) i
    rw [hem] at hv
    apply hv; unfold dim; omega
  | @glue K H r hK hH hI ihK ihH ihI =>
    have hmem (P : Finset (Finset V)) (hc : IsComplex P) (q : Finset V) :
        q ∈ link P s ↔ Disjoint q s ∧ q ∪ s ∈ P := by
      rw [Glue.mem_link_iff]
      exact ⟨And.right, fun h => ⟨hc.2 _ h.2 _ Finset.subset_union_left,h⟩⟩
    have hu := (Built.glue r hK hH hI).complex
    have hl : link (K ∪ H) s = link K s ∪ link H s := by
      ext q; rw [hmem _ hu, Finset.mem_union, Finset.mem_union, hmem K hK.complex, hmem H hH.complex]; tauto
    rw [hl]
    have emptyL (P : Finset (Finset V)) (hP : IsComplex P) (hn : s ∉ P) : link P s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q h; exact hn (hP.2 _ ((hmem _ hP _).mp h).2 _ Finset.subset_union_right)
    by_cases hk : s ∈ K
    · by_cases hh : s ∈ H
      · have hsi := Finset.mem_inter.mpr ⟨hk,hh⟩
        have hli : link K s ∩ link H s = link (K ∩ H) s := by
          ext q; rw [Finset.mem_inter,hmem _ hK.complex,hmem _ hH.complex,hmem _ hI.complex,Finset.mem_inter]; tauto
        apply union_vanish (Sphere.sphereFacts.isComplex_link _ _ hK.complex hk)
          (Sphere.sphereFacts.isComplex_link _ _ hH.complex hh) _ (ihK hk i hi) (ihH hh i hi)
        rw [hli]
        exact ihI hsi (i-1) (by omega)
      · simpa [emptyL _ hH.complex hh] using ihK hk i hi
    · have hh := (Finset.mem_union.mp hs).resolve_left hk
      simpa [emptyL _ hK.complex hk] using ihH hh i hi

end Construction

section Operations

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

def verts (K : Finset (Finset V)) := K.biUnion id
def imageK (f : U → V) (K : Finset (Finset U)) := K.image (Finset.image f)

theorem vertex_mem {K : Finset (Finset V)} {s : Finset V} (hs : s ∈ K) : s ⊆ verts K :=
  fun _ h => Finset.mem_biUnion.mpr ⟨s,hs,h⟩

theorem verts_mono {K H : Finset (Finset V)} (h : K ⊆ H) : verts K ⊆ verts H := by
  intro v hv; obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hv; exact Finset.mem_biUnion.mpr ⟨s,h hs,hv⟩

theorem Built.image {K : Finset (Finset U)} {r : ℕ} (h : Built K r) (f : U → V)
    (hinj : Set.InjOn f (verts K : Set U)) : Built (imageK f K) r := by
  classical
  induction h with
  | simplex S r hs =>
    have he : imageK f S.powerset = (S.image f).powerset := by
      ext T
      constructor
      · intro ht; obtain ⟨s,hm,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hm))
      · intro ht
        have hh := Finset.mem_powerset.mp ht
        refine Finset.mem_image.mpr ⟨S.filter (fun x => f x ∈ T),Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
        ext x; simp only [Finset.mem_image,Finset.mem_filter]; grind [Finset.mem_image]
    rw [he]; apply Built.simplex
    rw [Finset.card_image_iff.mpr (hinj.mono (vertex_mem (by simp : S ∈ S.powerset)))]; exact hs
  | @glue K H r hK hH hI ihK ihH ihI =>
    have hk := ihK (hinj.mono (verts_mono (Finset.subset_union_left (s₁ := K) (s₂ := H))))
    have hh := ihH (hinj.mono (verts_mono (Finset.subset_union_right (s₁ := K) (s₂ := H))))
    have hi := ihI (hinj.mono (verts_mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₁ := K) (s₂ := H)))))
    have he : imageK f (K ∩ H) = imageK f K ∩ imageK f H := by
      ext s
      simp only [imageK,Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨a,⟨ha,hb⟩,he⟩; exact ⟨⟨a,ha,he⟩,a,hb,he⟩
      · rintro ⟨⟨a,ha,he⟩,b,hb,he'⟩
        have hab : a = b := by
          apply Finset.ext
          intro x
          have hxa := vertex_mem (Finset.mem_union_left H ha)
          have hxb := vertex_mem (Finset.mem_union_right K hb)
          constructor
          · intro hx
            have hm : f x ∈ b.image f := he' ▸ he ▸ Finset.mem_image_of_mem f hx
            obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hm
            exact hinj (hxb hy) (hxa hx) hxy ▸ hy
          · intro hx
            have hm : f x ∈ a.image f := by rw [he,← he']; exact Finset.mem_image_of_mem f hx
            obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hm
            exact hinj (hxa hy) (hxb hx) hxy ▸ hy
        exact ⟨a,⟨ha,hab ▸ hb⟩,he⟩
    rw [he] at hi
    simpa only [imageK,Finset.image_union] using Built.glue r hk hh hi

def mix (K H : Finset (Finset V)) := (K ×ˢ H).image (fun p => p.1 ∪ p.2)

theorem mem_mix {K H : Finset (Finset V)} {s} :
    s ∈ mix K H ↔ ∃ a ∈ K, ∃ b ∈ H, a ∪ b = s := by
  simp [mix,Finset.mem_product]; grind

theorem mix_comm (K H : Finset (Finset V)) : mix K H = mix H K := by
  ext s; simp only [mem_mix]; grind [Finset.union_comm]

theorem mix_glue {K L H : Finset (Finset V)} {r d : ℕ} (hd : Disjoint (verts (K ∪ L)) (verts H))
    (hk : Built (mix K H) (r+d)) (hl : Built (mix L H) (r+d)) (hi : Built (mix (K∩L) H) ((r-1)+d)) :
    Built (mix (K ∪ L) H) (r+d) := by
  classical
  have hu : mix (K ∪ L) H = mix K H ∪ mix L H := by
    ext s; simp only [mem_mix,Finset.mem_union]; grind
  have he : mix K H ∩ mix L H = mix (K ∩ L) H := by
    ext s; simp only [Finset.mem_inter,mem_mix]
    constructor
    · rintro ⟨⟨a,ha,b,hb,he⟩,a',ha',b',hb',he'⟩
      have recov (a b : Finset V) (ha : a ∈ K ∪ L) (hb : b ∈ H) :
          (a ∪ b) ∩ verts (K ∪ L) = a := by
        have hd' := Finset.disjoint_left.mp (hd.mono_right (vertex_mem hb))
        have hs := vertex_mem ha
        ext x; simp only [Finset.mem_union,Finset.mem_inter]; grind
      have hab : a = a' := by rw [← recov a b (Finset.mem_union_left _ ha) hb, he, ← he',
        recov a' b' (Finset.mem_union_right _ ha') hb']
      exact ⟨a,⟨ha,hab ▸ ha'⟩,b,hb,he⟩
    · rintro ⟨a,⟨ha,ha'⟩,b,hb,he⟩; exact ⟨⟨a,ha,b,hb,he⟩,a,ha',b,hb,he⟩
  rw [hu]; apply Built.glue _ hk hl; rw [he]; exact hi.lower (by omega)

theorem Built.joinParts {K H : Finset (Finset V)} {r d : ℕ} (hk : Built K r) (hh : Built H d)
    (hd : Disjoint (verts K) (verts H)) : Built (mix K H) (r+d) := by
  classical
  induction hk with
  | simplex S r hr =>
    induction hh with
    | simplex T d ht =>
      have he : mix S.powerset T.powerset = (S∪T).powerset := by
        ext q; rw [mem_mix,Finset.mem_powerset]
        constructor
        · rintro ⟨a,ha,b,hb,rfl⟩; exact Finset.union_subset_union (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb)
        · intro h; exact ⟨q∩S,Finset.mem_powerset.mpr Finset.inter_subset_right,q∩T,
            Finset.mem_powerset.mpr Finset.inter_subset_right,by ext x; simp only [Finset.mem_inter,Finset.mem_union]; grind [Finset.mem_union]⟩
      have hdis := hd.mono (vertex_mem (by simp : S ∈ S.powerset)) (vertex_mem (by simp : T ∈ T.powerset))
      rw [he]; apply Built.simplex; rw [Finset.card_union_of_disjoint hdis]; omega
    | @glue H L d hH hL hI ihH ihL ihI =>
      rw [mix_comm, Nat.add_comm]; apply mix_glue hd.symm
      · rw [mix_comm,Nat.add_comm]; exact ihH (hd.mono_right (verts_mono Finset.subset_union_left))
      · rw [mix_comm,Nat.add_comm]; exact ihL (hd.mono_right (verts_mono Finset.subset_union_right))
      · rw [mix_comm,Nat.add_comm]; exact ihI (hd.mono_right (verts_mono (Finset.inter_subset_left.trans Finset.subset_union_left)))
  | glue r hK hL hI ihK ihL ihI =>
    exact mix_glue hd (ihK (hd.mono_left (verts_mono Finset.subset_union_left)))
      (ihL (hd.mono_left (verts_mono Finset.subset_union_right)))
      (ihI (hd.mono_left (verts_mono (Finset.inter_subset_left.trans Finset.subset_union_left))))

end Operations

section OmissionCover

theorem built_cover {V ι : Type*} [DecidableEq V] [DecidableEq ι] (J : Finset ι)
    (hn : J.Nonempty) (X : Finset ι → Finset (Finset V)) (r : ℕ)
    (hi : ∀ A B, X A ∩ X B = X (A∪B))
    (hb : ∀ S ⊆ J, S.Nonempty → Built (X S) (r+1-S.card)) :
    Built (J.biUnion (fun j => X {j})) r := by
  classical
  induction J using Finset.induction_on generalizing X r with
  | empty => simp at hn
  | @insert j J hj ih =>
    have hx := hb {j} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
    simp only [Finset.card_singleton,Nat.add_sub_cancel] at hx
    rcases J.eq_empty_or_nonempty with he | hJ
    · simpa [he] using hx
    rw [Finset.biUnion_insert]
    apply Built.glue r hx (ih hJ X r hi (fun S hS => hb S (hS.trans (Finset.subset_insert _ _))))
    have heq : X {j} ∩ J.biUnion (fun a => X {a}) = J.biUnion (fun a => X (insert j {a})) := by
      ext s
      simp only [Finset.mem_inter,Finset.mem_biUnion]
      constructor
      · rintro ⟨h, a, ha, hh⟩
        exact ⟨a, ha, by simpa only [hi, Finset.singleton_union] using (Finset.mem_inter.mpr ⟨h,hh⟩ : s ∈ X {j} ∩ X {a})⟩
      · rintro ⟨a,ha,hh⟩
        have h : s ∈ X {j} ∩ X {a} := by simpa only [hi,Finset.singleton_union] using hh
        exact ⟨(Finset.mem_inter.mp h).1,a,ha,(Finset.mem_inter.mp h).2⟩
    rw [heq]
    apply ih hJ (fun A => X (insert j A)) (r-1)
    · intro A B; rw [hi]; congr 1; ext x; simp
    · intro S hS hne
      have h := hb (insert j S) (Finset.insert_subset_insert _ hS) (Finset.insert_nonempty _ _)
      rw [Finset.card_insert_of_notMem (fun hh => hj (hS hh))] at h
      have := Finset.card_pos.mpr hne
      exact h.lower (by omega)

end OmissionCover

namespace IntervalModel

open Classical

abbrev Node (α : Type*) := ℕ × ℕ × Finset α

variable {α : Type*} [DecidableEq α]

abbrev left (v : Node α) := v.1
abbrev state (v : Node α) := v.2.1
abbrev labels (v : Node α) := v.2.2
def mass (w : α → ℕ) (T : Finset α) := ∑ c ∈ T, w c
def right (w : α → ℕ) (v : Node α) := left v + state v + mass w (labels v)

def Legal (w : α → ℕ) (B : ℕ) (O H : Finset α) (D : Finset ℕ) (v : Node α) :=
  right w v ≤ B ∧
  ((left v = 0 ∧ state v ∈ D ∧ labels v ⊆ O∪H) ∨
   (0 < left v ∧ state v = 0 ∧ (labels v).Nonempty ∧ labels v ⊆ O))

def Nest (w : α → ℕ) (u v : Node α) :=
  left v ≤ left u ∧ right w u ≤ right w v ∧ state u ≤ state v ∧ labels u ⊆ labels v

def Match (w : α → ℕ) (u v : Node α) :=
  (left u,right w u) ≠ (left v,right w v) ∧
    (Nest w u v ∨ Nest w v u ∨ ((right w u < left v ∨ right w v < left u) ∧ Disjoint (labels u) (labels v)))

noncomputable def K (w : α → ℕ) (B : ℕ) (O H : Finset α) (D : Finset ℕ) : Finset (Finset (Node α)) := by
  classical
  let raw := Finset.range (B+1) ×ˢ ((insert 0 D) ×ˢ (O∪H).powerset)
  exact raw.powerset.filter (fun s => (∀ v ∈ s, Legal w B O H D v) ∧ (s : Set (Node α)).Pairwise (Match w))

theorem mem_K {w : α → ℕ} {B : ℕ} {O H : Finset α} {D : Finset ℕ} {s : Finset (Node α)} :
    s ∈ K w B O H D ↔ (∀ v ∈ s, Legal w B O H D v) ∧ (s : Set (Node α)).Pairwise (Match w) := by
  classical
  unfold K
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  apply Finset.mem_powerset.mpr
  intro v hv
  obtain ⟨hr,ht⟩ := h.1 v hv
  have hl : left v < B+1 := by unfold right at hr; omega
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hl, Finset.mem_product.mpr ⟨?_,Finset.mem_powerset.mpr ?_⟩⟩
  · rcases ht with h | h
    · exact Finset.mem_insert_of_mem h.2.1
    · exact Finset.mem_insert.mpr (Or.inl h.2.1)
  · rcases ht with h | h
    · exact h.2.2
    · exact h.2.2.2.trans Finset.subset_union_left

theorem model_cx (w : α → ℕ) (B : ℕ) (O H : Finset α) (D : Finset ℕ) : IsComplex (K w B O H D) := by
  refine ⟨mem_K.mpr (by simp), fun s hs q hq => ?_⟩
  obtain ⟨hv,hp⟩ := mem_K.mp hs
  exact mem_K.mpr ⟨fun v hh => hv v (hq hh), fun _ ha _ hb => hp (hq ha) (hq hb)⟩

def capacity (w : α → ℕ) (O H : Finset α) (D : Finset ℕ) :=
  if D = ∅ then 1 + mass w O else D.sup id + mass w (O∪H)

theorem mass_lt (w : α → ℕ) (hw : ∀ c, 0 < w c) {S T : Finset α} (h : S ⊂ T) :
    mass w S < mass w T := by
  obtain ⟨c,hc,hn⟩ := Finset.exists_of_ssubset h
  have hh : mass w (insert c S) ≤ mass w T := Finset.sum_le_sum_of_subset (Finset.insert_subset hc h.le)
  simp only [mass,Finset.sum_insert hn] at hh ⊢; have := hw c; omega

theorem mass_pos (w : α → ℕ) (hw : ∀ c, 0 < w c) {S : Finset α} (h : S.Nonempty) :
    0 < mass w S := by simpa [mass] using mass_lt w hw (Finset.empty_ssubset.mpr h)

theorem intervals_wide {w : α → ℕ} (hw : ∀ c, 0 < w c) {D : Finset ℕ} (hD : 0 ∉ D)
    {B O H v} (hv : Legal w B O H D v) : left v < right w v := by
  unfold right
  rcases hv.2 with h | h
  · have hne : state v ≠ 0 := fun e => hD (e ▸ h.2.1); omega
  · have := mass_pos w hw h.2.2.1; omega

theorem outermost {w : α → ℕ} {s : Finset (Node α)} (hwide : ∀ u ∈ s, left u < right w u)
    (hp : (s : Set (Node α)).Pairwise (Match w)) :
    ∃ A ⊆ s, (∀ u ∈ s, ∃ v ∈ A, Nest w u v) ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → (right w u < left v ∨ right w v < left u) ∧ Disjoint (labels u) (labels v)) := by
  classical
  let A := s.filter (fun u => ∀ v ∈ s, Nest w u v → v = u)
  refine ⟨A,Finset.filter_subset _ _,?_,?_⟩
  · intro u hu
    let Z := s.filter (Nest w u)
    have hz : u ∈ Z := Finset.mem_filter.mpr ⟨hu,le_rfl,le_rfl,le_rfl,Finset.Subset.rfl⟩
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image Z (fun x => right w x-left x) ⟨u,hz⟩
    obtain ⟨hvs,huv⟩ := Finset.mem_filter.mp hv
    refine ⟨v, Finset.mem_filter.mpr ⟨hvs,?_⟩,huv⟩
    intro z hzs hvz
    by_contra hne
    have hzw : z ∈ Z := Finset.mem_filter.mpr ⟨hzs,hvz.1.trans huv.1,huv.2.1.trans hvz.2.1,
      huv.2.2.1.trans hvz.2.2.1, huv.2.2.2.trans hvz.2.2.2⟩
    have hh := hmax z hzw
    have ht := hwide v hvs
    have hi := hvz.1; have hr := hvz.2.1
    exact (hp hzs hvs hne).1 (Prod.ext (by omega) (by omega))
  · intro u hu v hv hne
    obtain ⟨hus,hm⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvs,hm'⟩ := Finset.mem_filter.mp hv
    rcases (hp hus hvs hne).2 with h | h | h
    · exact (hne (hm v hvs h).symm).elim
    · exact (hne (hm' u hus h)).elim
    · exact h

theorem free_edge {w : α → ℕ} {A : Finset (Node α)} {a b : ℕ} (hab : a < b)
    (hsub : ∀ u ∈ A, a ≤ left u ∧ right w u ≤ b ∧ (left u ≠ a ∨ right w u ≠ b))
    (hd : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → right w u < left v ∨ right w v < left u) :
    (∑ u ∈ A, (right w u - left u)) < b-a := by
  classical
  let ed (v : Node α) := Finset.Ico (left v) (right w v)
  have hdis : (A : Set (Node α)).PairwiseDisjoint ed := by
    intro u hu v hv hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hh := Finset.mem_Ico.mp hi; have hh' := Finset.mem_Ico.mp hj
    rcases hd u hu v hv hne with h | h <;> omega
  have hh : A.biUnion ed ⊂ Finset.Ico a b := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx; obtain ⟨u,hu,hx⟩ := Finset.mem_biUnion.mp hx
      have ht := Finset.mem_Ico.mp hx
      exact Finset.mem_Ico.mpr ⟨(hsub u hu).1.trans ht.1,ht.2.trans_le (hsub u hu).2.1⟩
    · intro heq
      have h0 : a ∈ A.biUnion ed := heq ▸ Finset.mem_Ico.mpr ⟨le_rfl,hab⟩
      obtain ⟨u,hu,ha⟩ := Finset.mem_biUnion.mp h0
      obtain ⟨hl,hr,hn⟩ := hsub u hu
      have h' := Finset.mem_Ico.mp ha
      have hh : right w u ∈ A.biUnion ed := heq ▸ Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨v,hv,hh⟩ := Finset.mem_biUnion.mp hh
      have h'' := Finset.mem_Ico.mp hh
      by_cases huv : u = v
      · subst v; omega
      · rcases hd u hu v hv huv with h | h <;> omega
  simpa only [Finset.card_biUnion hdis,ed,Nat.card_Ico] using Finset.card_lt_card hh

/-- If the maximal intervals are proper and the face uses all labels, the
available width strictly exceeds the total label weight plus every used
prefix offset. -/
theorem slack_of_full_use {w : α → ℕ} (hw : ∀ c, 0 < w c) {D : Finset ℕ} (hD : 0 ∉ D)
    {B O H s} (hs : s ∈ K w B O H D) {a b u : ℕ} {T : Finset α}
    (hproper : ∀ v ∈ s, a ≤ left v ∧ right w v ≤ b ∧ (left v ≠ a ∨ right w v ≠ b))
    (hr : a < b) (hused : T ⊆ s.biUnion labels)
    (hu : u = 0 ∨ ∃ v ∈ s, u ≤ state v) : mass w T + u < b-a := by
  classical
  obtain ⟨hv,hp⟩ := mem_K.mp hs
  obtain ⟨A,hAs,hcov,hd⟩ := outermost (fun v h => intervals_wide hw hD (hv v h)) hp
  have hmass : mass w T ≤ mass w (A.biUnion labels) := by
    apply Finset.sum_le_sum_of_subset
    intro c hc
    obtain ⟨v,hv,hcv⟩ := Finset.mem_biUnion.mp (hused hc)
    obtain ⟨v',hv',hn⟩ := hcov v hv
    exact Finset.mem_biUnion.mpr ⟨v',hv',hn.2.2.2 hcv⟩
  have hd' : (A : Set (Node α)).PairwiseDisjoint labels := fun v hv q hq hn => (hd v hv q hq hn).2
  have hwt : mass w (A.biUnion labels) = ∑ v ∈ A, mass w (labels v) := Finset.sum_biUnion hd'
  have hstate : u ≤ ∑ v ∈ A, state v := by
    rcases hu with rfl | ⟨v,hv,hu⟩
    · omega
    · obtain ⟨q,hq,hn⟩ := hcov v hv
      exact (hu.trans hn.2.2.1).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
  have bound := free_edge hr (fun v h => hproper v (hAs h)) (fun v hv q hq hn => (hd v hv q hq hn).1)
  have hlength (v : Node α) : right w v - left v = state v + mass w (labels v) := by unfold right; omega
  simp only [hlength,Finset.sum_add_distrib] at bound
  omega

def forbidden (h : ℕ) (S : Finset (Option α)) : Finset ℕ :=
  if none ∈ S then {h} else ∅

noncomputable def omitPart (w : α → ℕ) (B : ℕ) (O H : Finset α) (D : Finset ℕ) (h : ℕ) (S : Finset (Option α)) :=
  K w B (O \ S.eraseNone) (H \ S.eraseNone) (D \ forbidden h S)

theorem mem_omit {w : α → ℕ} {B : ℕ} {O H : Finset α} {D : Finset ℕ} {h S s} :
    s ∈ omitPart w B O H D h S ↔ s ∈ K w B O H D ∧ ∀ v ∈ s,
      (∀ c ∈ labels v, some c ∉ S) ∧ (left v = 0 → state v = h → none ∉ S) := by
  classical
  have un : (O \ S.eraseNone) ∪ (H \ S.eraseNone) = (O∪H) \ S.eraseNone := by ext; simp; tauto
  have sub (X T : Finset α) : X ⊆ T \ S.eraseNone ↔ X ⊆ T ∧ ∀ c ∈ X, some c ∉ S := by
    simp only [Finset.subset_iff,Finset.mem_sdiff,Finset.mem_eraseNone]; grind
  have st (d : ℕ) : d ∈ D \ forbidden h S ↔ d ∈ D ∧ (d = h → none ∉ S) := by
    by_cases e : none ∈ S <;> simp [forbidden,e]
  have legal (v : Node α) : Legal w B (O\S.eraseNone) (H\S.eraseNone) (D\forbidden h S) v ↔
      Legal w B O H D v ∧ (∀ c ∈ labels v, some c ∉ S) ∧ (left v = 0 → state v = h → none ∉ S) := by
    simp only [Legal,un,sub,st]; by_cases e : left v = 0 <;> simp [e,Nat.pos_of_ne_zero] <;> tauto
  simp only [omitPart,mem_K,legal,forall_and]
  tauto

theorem omit_inter (w : α → ℕ) (B : ℕ) (O H : Finset α) (D : Finset ℕ) (h : ℕ) (A C : Finset (Option α)) :
    omitPart w B O H D h A ∩ omitPart w B O H D h C = omitPart w B O H D h (A∪C) := by
  ext s; simp only [Finset.mem_inter,mem_omit,Finset.mem_union,not_or,forall_and]; tauto

theorem capacity_mono {w : α → ℕ} {O H O' H' : Finset α} {D D' : Finset ℕ} (hD : 0 ∉ D)
    (ho : O' ⊆ O) (hh : H' ⊆ H) (hd : D' ⊆ D) :
    capacity w O' H' D' ≤ capacity w O H D := by
  have h1 : mass w O' ≤ mass w O := Finset.sum_le_sum_of_subset ho
  have h2 : mass w O' ≤ mass w (O∪H) := Finset.sum_le_sum_of_subset (ho.trans Finset.subset_union_left)
  have h3 : mass w (O'∪H') ≤ mass w (O∪H) := Finset.sum_le_sum_of_subset (Finset.union_subset_union ho hh)
  have h4 : D'.sup id ≤ D.sup id := Finset.sup_mono hd
  unfold capacity; split <;> split
  · omega
  · rename_i hn
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hh : x ≤ D.sup id := Finset.le_sup (f := id) hx
    have hpos : x ≠ 0 := fun e => hD (e ▸ hx); omega
  · rename_i hn hz
    exact (hn (Finset.subset_empty.mp (hz ▸ hd))).elim
  · omega

def smaller (w : α → ℕ) (n : ℕ) := ∀ (O H : Finset α) (D : Finset ℕ) (B : ℕ),
  O.card+H.card+D.card < n → 0 ∉ D → Disjoint O H → capacity w O H D ≤ B → Built (K w B O H D) (O.card+D.card)

theorem omission_bounds {w : α → ℕ} {B : ℕ} {O H : Finset α} {D : Finset ℕ}
    (hD : 0 ∉ D) (hOH : Disjoint O H) {J : Finset (Option α)} (h : ℕ)
    (hj : ∀ c, some c ∈ J → c ∈ O∪H) (hj0 : none ∈ J → h ∈ D)
    (ih : smaller w (O.card+H.card+D.card))
    (hcap : ∀ S ⊆ J, S.Nonempty → capacity w (O\S.eraseNone) (H\S.eraseNone) (D\forbidden h S) ≤ B)
    (r : ℕ) (hr : r+1 ≤ O.card+D.card) (hne : J.Nonempty) :
    Built (J.biUnion (fun j => omitPart w B O H D h {j})) r := by
  classical
  apply built_cover J hne (omitPart w B O H D h) r (omit_inter _ _ _ _ _ _)
  intro S hS hn
  let Os := O\S.eraseNone
  let Hs := H\S.eraseNone
  let Ds := D\forbidden h S
  have hO : Os ⊆ O := Finset.sdiff_subset
  have hH : Hs ⊆ H := Finset.sdiff_subset
  have hDs : Ds ⊆ D := Finset.sdiff_subset
  have ho := Finset.card_le_card hO; have hh := Finset.card_le_card hH; have hd := Finset.card_le_card hDs
  have hlt : Os.card + Hs.card + Ds.card < O.card + H.card + D.card := by
    obtain ⟨x,hx⟩ := hn
    cases x with
    | none =>
      have hm := hj0 (hS hx)
      have hstrict : Ds ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hDs,fun eq => by
        have ht : h ∈ Ds := eq ▸ hm; simp [Ds,forbidden,hx] at ht⟩
      have := Finset.card_lt_card hstrict; omega
    | some x =>
      have hx' := Finset.mem_eraseNone.mpr hx
      rcases Finset.mem_union.mp (hj x (hS hx)) with hm | hm
      · have hn : Os ≠ O := fun eq => (Finset.mem_sdiff.mp (eq ▸ hm : x ∈ Os)).2 hx'
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hO,hn⟩); omega
      · have hn : Hs ≠ H := fun eq => (Finset.mem_sdiff.mp (eq ▸ hm : x ∈ Hs)).2 hx'
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hH,hn⟩); omega
  apply (ih Os Hs Ds B hlt (fun hn => hD (hDs hn)) (hOH.mono hO hH) (hcap S hS hn)).lower
  have hcount : O.card ≤ Os.card + S.eraseNone.card := by
    have hsub : O ⊆ Os ∪ S.eraseNone := by intro c hc; by_cases hx : c ∈ S.eraseNone <;> simp_all [Os]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases hz : none ∈ S
  · have hd' : Ds.card+1 = D.card := by
      simpa [Ds,forbidden,hz,Finset.sdiff_singleton_eq_erase] using Finset.card_erase_add_one (hj0 (hS hz))
    have hsz := Finset.card_eraseNone_of_mem hz
    have := Finset.card_pos.mpr hn; omega
  · have hd' : Ds = D := by simp [Ds,forbidden,hz]
    have := Finset.card_eraseNone_le (s := S)
    rw [hd']; omega

/-- Just below full ordinary capacity every face omits an ordinary label. -/
theorem deficient {w : α → ℕ} (hw : ∀ c, 0 < w c) (Q : Finset α) (hn : Q.Nonempty)
    (ih : smaller w Q.card) : Built (K w (mass w Q) Q ∅ ∅) (Q.card-1) := by
  classical
  let J := Q.image some
  let X := omitPart w (mass w Q) Q ∅ ∅ 0
  have heq : K w (mass w Q) Q ∅ ∅ = J.biUnion (fun j => X {j}) := by
    ext s
    constructor
    · intro hs
      have hmiss : ¬ Q ⊆ s.biUnion labels := by
        intro h
        by_cases hwQ : 1 < mass w Q
        · have hh := slack_of_full_use hw (Finset.notMem_empty 0) hs (a := 1) (b := mass w Q + 1)
            (fun v hv => by
              have h := (mem_K.mp hs).1 v hv
              rcases h.2 with h' | h'
              · exact (Finset.notMem_empty _ h'.2.1).elim
              · exact ⟨h'.1,by have := h.1; omega,Or.inr (by have := h.1; omega)⟩)
            (by omega) h (Or.inl rfl : 0 = 0 ∨ _)
          omega
        · have := mass_pos w hw hn
          obtain ⟨c,hc⟩ := hn
          obtain ⟨v,hv,_⟩ := Finset.mem_biUnion.mp (h hc)
          have ht := (mem_K.mp hs).1 v hv
          have hwide := intervals_wide hw (Finset.notMem_empty 0) ht
          have hr := ht.1
          rcases ht.2 with h' | h'
          · exact (Finset.notMem_empty _ h'.2.1).elim
          · have := h'.1; omega
      obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp hmiss
      refine Finset.mem_biUnion.mpr ⟨some c,Finset.mem_image_of_mem _ hc,mem_omit.mpr ⟨hs,?_⟩⟩
      intro v hv
      refine ⟨fun x hx => ?_, by simp⟩
      simp only [Finset.mem_singleton,Option.some.injEq]
      rintro rfl; exact hn (Finset.mem_biUnion.mpr ⟨v,hv,hx⟩)
    · intro hh; obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hh; exact (mem_omit.mp h).1
  rw [heq]
  apply omission_bounds (Finset.notMem_empty _) (Finset.disjoint_empty_right _) 0
    (by intro c hc; simpa [J] using hc) (by simp [J]) (by simpa using ih) _ (Q.card-1)
    (by simp; have := Finset.card_pos.mpr hn; omega) (hn.image _)
  intro S hS hne
  obtain ⟨j,hj⟩ := hne
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (hS hj)
  have hsub : Q\S.eraseNone ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq =>
    (Finset.mem_sdiff.mp (show c ∈ Q\S.eraseNone by rw [eq]; exact hc)).2 (Finset.mem_eraseNone.mpr hj)⟩
  have := mass_lt w hw hsub
  simp [capacity]; omega

theorem full_capacity {w : α → ℕ} (hw : ∀ c, 0 < w c) (O H : Finset α) (D : Finset ℕ)
    (hD : 0 ∉ D) (hOH : Disjoint O H) (ih : smaller w (O.card+H.card+D.card)) :
    Built (K w (capacity w O H D) O H D) (O.card+D.card) := by
  classical
  let B := capacity w O H D
  let T := if D = ∅ then O else O∪H
  let a : ℕ := if D = ∅ then 1 else 0
  let h := D.sup id
  let z : Node α := (a,h,T)
  let J : Finset (Option α) := T.image some ∪ (if D = ∅ then ∅ else {none})
  let X := omitPart w B O H D h
  have hmax (e : D ≠ ∅) : h ∈ D := by
    have hh := Finset.sup_mem_of_nonempty (f := id) (Finset.nonempty_iff_ne_empty.mpr e)
    simpa [h] using hh
  have hB : B = a+h+mass w T := by by_cases e : D = ∅ <;> simp [B,capacity,a,h,T,e]
  have hall {v : Node α} (hleg : Legal w B O H D v) : Nest w v z := by
    have hb : right w z = B := hB.symm
    refine ⟨?_,hb ▸ hleg.1,?_,?_⟩
    · change a ≤ left v; dsimp [a]; split
      · rename_i e; rcases hleg.2 with hh | hh
        · simp [e] at hh
        · exact hh.1
      · omega
    · rcases hleg.2 with hh | hh
      · exact Finset.le_sup (f := id) hh.2.1
      · change state v ≤ h; rw [hh.2.1]; omega
    · change labels v ⊆ T
      rcases hleg.2 with hh | hh
      · have e : D ≠ ∅ := fun e => by simpa [e] using hh.2.1
        simpa [T,e] using hh.2.2
      · dsimp [T]; split
        · exact hh.2.2.2
        · exact hh.2.2.2.trans Finset.subset_union_left
  have uniq {v : Node α} (hv : Legal w B O H D v) (hl : left v = a) (hr : right w v = B) : v = z := by
    obtain ⟨_,_,hst,hsub⟩ := hall hv
    change state v ≤ h at hst
    change labels v ⊆ T at hsub
    have hle : mass w (labels v) ≤ mass w T := Finset.sum_le_sum_of_subset hsub
    unfold right at hr
    have heqs : state v = h := by omega
    have heql : labels v = T := by
      by_contra hn
      have := mass_lt w hw (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩); omega
    exact Prod.ext hl (Prod.ext heqs heql)
  have hj (c) : some c ∈ J ↔ c ∈ T := by by_cases e : D = ∅ <;> simp [J,e]
  have hj0 : none ∈ J ↔ D ≠ ∅ := by by_cases e : D = ∅ <;> simp [J,e]
  by_cases hz : O.card+D.card = 0
  · have ho := Finset.card_eq_zero.mp (show O.card = 0 by omega)
    have hd := Finset.card_eq_zero.mp (show D.card = 0 by omega)
    have hem : K w B O H D = (∅ : Finset (Node α)).powerset := by
      ext s; rw [mem_K]; simp only [Finset.mem_powerset,Finset.subset_empty]
      constructor
      · intro hh; apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv; rcases (hh.1 v hv).2 with h' | h'
        · simp [hd] at h'
        · have eq := Finset.subset_empty.mp (ho ▸ h'.2.2.2); simpa [eq] using h'.2.2.1
      · rintro rfl; simp
    change Built (K w B O H D) _; rw [hem,hz]; exact .simplex _ _ (by simp)
  have hJN : J.Nonempty := by
    by_cases e : D = ∅
    · have hh : 0 < O.card := Nat.pos_of_ne_zero (by simpa [e] using hz)
      obtain ⟨c,hc⟩ := Finset.card_pos.mp hh
      exact ⟨some c,(hj c).mpr (by simpa [T,e] using hc)⟩
    · exact ⟨none,hj0.mpr e⟩
  have hzleg : Legal w B O H D z := by
    refine ⟨hB.ge,?_⟩
    by_cases e : D = ∅
    · right
      have hh : 0 < O.card := Nat.pos_of_ne_zero (by simpa [e] using hz)
      simpa [z,T,a,h,e] using Finset.card_pos.mp hh
    · left; simp [z,T,a,e,hmax e]
  have ab : a < B := intervals_wide hw hD hzleg |> fun hh => by change a < a+h+mass w T at hh; omega
  let Rest := (K w B O H D).filter (fun F => z ∉ F)
  have hrest : Rest = J.biUnion (fun j => X {j}) := by
    ext s
    constructor
    · intro hsr
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hsr
      by_contra! hnot
      have bad (j) (hj : j ∈ J) : ¬ s ∈ X {j} := fun hh => hnot (Finset.mem_biUnion.mpr ⟨j,hj,hh⟩)
      have used : T ⊆ s.biUnion labels := by
        intro c hc
        by_contra hx
        apply bad (some c) ((hj c).mpr hc)
        refine mem_omit.mpr ⟨hs, fun v hv => ⟨?_,by simp⟩⟩
        intro x hxl
        simp only [Finset.mem_singleton,Option.some.injEq]
        rintro rfl; exact hx (Finset.mem_biUnion.mpr ⟨v,hv,hxl⟩)
      have stateUsed : h=0 ∨ ∃ v ∈ s, h ≤ state v := by
        by_cases e : D = ∅
        · left; simp [h,e]
        · right; by_contra! hh
          apply bad none (hj0.mpr e)
          exact mem_omit.mpr ⟨hs,fun v hv => ⟨by simp,fun _ hh' => by have := hh v hv; omega⟩⟩
      have slack := slack_of_full_use hw hD hs (b := B) (a := a) (fun v hv => by
        have hl := (mem_K.mp hs).1 v hv
        exact ⟨(hall hl).1,hl.1,by by_contra! hp; exact hn ((uniq hl hp.1 hp.2) ▸ hv)⟩) ab used stateUsed
      omega
    · intro hh; obtain ⟨j,hj',hs⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨hs,hmiss⟩ := mem_omit.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨hs,fun hz' => ?_⟩
      cases j with
      | some c => exact (hmiss z hz').1 c ((hj c).mp hj') (by simp)
      | none => exact (hmiss z hz').2 (by simp [z,a,hj0.mp hj']) rfl (by simp)
  have hc : Built Rest (O.card+D.card-1) := by
    rw [hrest]
    apply omission_bounds hD hOH h (fun c hh => by
      have ht := (hj c).mp hh; dsimp [T] at ht; split at ht
      · exact Finset.mem_union_left _ ht
      · exact ht) (fun hh => hmax (hj0.mp hh)) ih _ _ (by omega) hJN
    intro S hS hn
    exact capacity_mono hD Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
  have hd : Disjoint (verts ({z} : Finset _).powerset) (verts Rest) := by
    refine Finset.disjoint_left.mpr (fun v hv hr => ?_)
    obtain ⟨q,hq,hv⟩ := Finset.mem_biUnion.mp hv
    have hh := Finset.mem_singleton.mp (Finset.mem_powerset.mp hq hv)
    obtain ⟨s,hs,hr⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hs).2 (hh ▸ hr)
  have hcone : mix ({z} : Finset _).powerset Rest = K w B O H D := by
    ext F; rw [mem_mix]
    constructor
    · rintro ⟨q,hq,s,hs,rfl⟩
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
      have hh := mem_K.mp hs
      have hqz : ∀ v ∈ q, v = z := fun _ hv => Finset.mem_singleton.mp (Finset.mem_powerset.mp hq hv)
      have hm (v) (hv : v ∈ s) : Match w v z ∧ Match w z v := by
        have hne : (left v,right w v) ≠ (left z,right w z) := by
          intro heq; apply hn
          have he := uniq (hh.1 v hv) (congrArg Prod.fst heq) ((congrArg Prod.snd heq).trans hB.symm)
          exact he ▸ hv
        exact ⟨⟨hne,Or.inl (hall (hh.1 v hv))⟩,⟨Ne.symm hne,Or.inr (Or.inl (hall (hh.1 v hv)))⟩⟩
      apply mem_K.mpr
      constructor
      · intro v hv; rcases Finset.mem_union.mp hv with hb | hb
        · exact hqz v hb ▸ hzleg
        · exact hh.1 v hb
      · intro u hu v hv hn'
        rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
        · exact (hn' ((hqz u hu).trans (hqz v hv).symm)).elim
        · exact hqz u hu ▸ (hm v hv).2
        · exact hqz v hv ▸ (hm u hu).1
        · exact hh.2 hu hv hn'
    · intro hf
      refine ⟨F ∩ {z},Finset.mem_powerset.mpr Finset.inter_subset_right,F.erase z,
        Finset.mem_filter.mpr ⟨(model_cx _ _ _ _ _).2 F hf _ (Finset.erase_subset _ _),Finset.notMem_erase _ _⟩,?_⟩
      ext x; simp; grind
  have result := (Built.simplex ({z} : Finset _) 1 (by simp)).joinParts hc hd
  rw [hcone] at result
  exact result.lower (by omega)

theorem anchor_bound {w : α → ℕ} {B O H D v} (hv : Legal w B O H D v) (hl : left v = 0) :
    right w v ≤ capacity w O H D := by
  rcases hv.2 with hh | hh
  · have hn : D ≠ ∅ := fun e => by simpa [e] using hh.2.1
    have he : state v ≤ D.sup id := Finset.le_sup (f := id) hh.2.1
    have hm : mass w (labels v) ≤ mass w (O∪H) := Finset.sum_le_sum_of_subset hh.2.2
    simp only [right,capacity,if_neg hn,hl,Nat.zero_add]; omega
  · have := hh.1; omega

theorem capacity_split {w : α → ℕ} {Q O H : Finset α} (ho : Q ⊆ O)
    (hOH : Disjoint O H) (D : Finset ℕ) :
    capacity w (O\Q) H D + mass w Q = capacity w O H D := by
  have hadd : mass w (O\Q) + mass w Q = mass w O := Finset.sum_sdiff ho
  have hh := hOH.mono_left (Finset.sdiff_subset (t := Q))
  by_cases e : D=∅ <;> simp [capacity,e,mass,Finset.sum_union hOH,Finset.sum_union hh] at hadd ⊢ <;> omega

theorem match_symm {w : α → ℕ} {u v : Node α} (hm : Match w u v) : Match w v u := by
  rcases hm with ⟨hne,h | h | ⟨h,hd⟩⟩
  · exact ⟨Ne.symm hne,Or.inr (Or.inl h)⟩
  · exact ⟨Ne.symm hne,Or.inl h⟩
  · exact ⟨Ne.symm hne,Or.inr (Or.inr ⟨h.symm,hd.symm⟩)⟩

def shiftIn (a : ℕ) (v : Node α) : Node α := (left v+(a-1),v.2)
def raiseOut (w : α → ℕ) (Q : Finset α) (a : ℕ) (v : Node α) : Node α :=
  if right w v = a then (left v,state v,labels v∪Q) else v

theorem shift_match (w : α → ℕ) (a : ℕ) (v u : Node α) :
    Match w (shiftIn a v) (shiftIn a u) ↔ Match w v u := by
  have hr (x : Node α) : right w (shiftIn a x) = right w x + (a-1) := by
    simp only [right,shiftIn,left,state,labels]; omega
  simp only [Match,Nest,hr]
  simp only [shiftIn,left,state,labels,ne_eq,Prod.mk.injEq,Nat.add_right_cancel_iff,
    Nat.add_le_add_iff_right,Nat.add_lt_add_iff_right]

theorem raise_shape (w : α → ℕ) (Q : Finset α) (a : ℕ) (v : Node α) (hd : Disjoint (labels v) Q) :
    left (raiseOut w Q a v) = left v ∧ state (raiseOut w Q a v) = state v ∧
    labels (raiseOut w Q a v) = (if right w v = a then labels v ∪ Q else labels v) ∧
    right w (raiseOut w Q a v) = (if right w v = a then a+mass w Q else right w v) := by
  by_cases he : right w v = a
  · have h := he
    simp only [right] at h
    rw [show raiseOut w Q a v = (left v,state v,labels v∪Q) by simp [raiseOut,he]]
    rw [if_pos he,if_pos he]
    refine ⟨rfl,rfl,rfl,?_⟩
    change left v + state v + mass w (labels v∪Q) = a + mass w Q
    rw [show mass w (labels v∪Q) = mass w (labels v)+mass w Q from Finset.sum_union hd]
    omega
  · simp [raiseOut,he]

theorem raise_match (w : α → ℕ) (Q : Finset α) (a : ℕ) (v u : Node α)
    (hdv : Disjoint (labels v) Q) (hdu : Disjoint (labels u) Q)
    (hv : right w v ≤ a) (hu : right w u ≤ a) (hvl : left v < right w v) (hul : left u < right w u) :
    Match w (raiseOut w Q a v) (raiseOut w Q a u) ↔ Match w v u := by
  obtain ⟨l₁,s₁,t₁,r₁⟩ := raise_shape w Q a v hdv
  obtain ⟨l₂,s₂,t₂,r₂⟩ := raise_shape w Q a u hdu
  simp only [Match,Nest,l₁,s₁,t₁,r₁,l₂,s₂,t₂,r₂,Prod.mk.injEq]
  have hv' := Finset.disjoint_left.mp hdv
  have hu' := Finset.disjoint_left.mp hdu
  by_cases he : right w v = a <;> by_cases he' : right w u = a <;>
    simp only [he,he',↓reduceIte,Finset.subset_iff,Finset.disjoint_left,Finset.mem_union] <;> grind

set_option maxHeartbeats 1200000 in
theorem terminal_link {w : α → ℕ} (hw : ∀ c, 0 < w c) {O H : Finset α} {D : Finset ℕ}
    (hD : 0 ∉ D) (hOH : Disjoint O H) {Q : Finset α} (hQ : Q ⊆ O) (hnQ : Q.Nonempty)
    {a B : ℕ} (ha : 0 < a) (hB : a+mass w Q = B) (hslack : capacity w O H D < B) :
    let z : Node α := (a,0,Q)
    let inner := K w (mass w Q) Q ∅ ∅
    let outer := K w a (O\Q) H D
    let N := (K w B O H D).filter (fun F => ∀ v ∈ F, Match w z v ∧ (right w v = B → left v < a))
    N = mix (imageK (shiftIn a) inner) (imageK (raiseOut w Q a) outer) ∧
      Set.InjOn (shiftIn a) (verts inner : Set (Node α)) ∧
      Set.InjOn (raiseOut w Q a) (verts outer : Set (Node α)) ∧
      Disjoint (verts (imageK (shiftIn a) inner)) (verts (imageK (raiseOut w Q a) outer)) := by
  classical
  intro z inner outer N
  have wz : right w z = B := by simpa [z,right,left,state,labels] using hB
  have hqpos := mass_pos w hw hnQ
  have hsl : capacity w (O\Q) H D < a := by have := capacity_split (w := w) hQ hOH D; omega
  have hdis (v : Node α) (hv : Legal w a (O\Q) H D v) : Disjoint (labels v) Q := by
    rcases hv.2 with hh | hh
    · apply Finset.disjoint_left.mpr
      intro x hx hxQ
      rcases Finset.mem_union.mp (hh.2.2 hx) with h | h
      · exact (Finset.mem_sdiff.mp h).2 hxQ
      · exact Finset.disjoint_left.mp hOH (hQ hxQ) h
    · exact Finset.sdiff_disjoint.mono_left hh.2.2.2
  let Good (v : Node α) := Legal w B O H D v ∧ Match w z v ∧ (right w v = B → left v < a)
  have sin (v : Node α) (hv : Legal w (mass w Q) Q ∅ ∅ v) :
      Good (shiftIn a v) ∧ a ≤ left (shiftIn a v) ∧ right w (shiftIn a v) < B ∧ labels (shiftIn a v) ⊆ Q := by
    obtain ⟨hr,hh|hh⟩ := hv
    · exact (Finset.notMem_empty _ hh.2.1).elim
    obtain ⟨hl,hs,hn,ht⟩ := hh
    have hleft : a ≤ left (shiftIn a v) := by change a ≤ left v + (a-1); omega
    have hright : right w (shiftIn a v) < B := by
      change left v+(a-1)+state v+mass w (labels v)<B
      unfold right at hr; omega
    refine ⟨⟨⟨hright.le,Or.inr ⟨by omega,hs,hn,ht.trans hQ⟩⟩,⟨?_,Or.inr (Or.inl ⟨hleft,hright.le.trans wz.ge,hs.le,ht⟩)⟩,by omega⟩,
      hleft,hright,ht⟩
    intro heq; have := congrArg Prod.snd heq; dsimp only at this; omega
  have sout (v : Node α) (hv : Legal w a (O\Q) H D v) :
      Good (raiseOut w Q a v) ∧ left (raiseOut w Q a v) < a := by
    have wide := intervals_wide hw hD hv
    have ht := hv.1
    obtain ⟨l,st,lab,r⟩ := raise_shape w Q a v (hdis v hv)
    have hleft : left (raiseOut w Q a v) < a := by omega
    refine ⟨⟨?_,⟨fun eq => by have := congrArg Prod.fst eq; change a = _ at this; omega,?_⟩,fun _ => hleft⟩,hleft⟩
    · refine ⟨by rw [r]; split <;> omega,?_⟩
      rcases hv.2 with hh | hh
      · have hb := anchor_bound hv hh.1
        have hn : right w v ≠ a := by omega
        exact Or.inl ⟨l.trans hh.1,st ▸ hh.2.1,by
          rw [lab,if_neg hn]; exact hh.2.2.trans (Finset.union_subset_union Finset.sdiff_subset Finset.Subset.rfl)⟩
      · obtain ⟨hpos,hs,hn,hsub⟩ := hh
        refine Or.inr ⟨l ▸ hpos,st.trans hs,?_,?_⟩
        · rw [lab]; split
          · exact hn.mono Finset.subset_union_left
          · exact hn
        · rw [lab]; split
          · exact Finset.union_subset (hsub.trans Finset.sdiff_subset) hQ
          · exact hsub.trans Finset.sdiff_subset
    · by_cases hend : right w v = a
      · exact Or.inl ⟨hleft.le, by rw [r,wz,if_pos hend,hB],Nat.zero_le _,by rw [lab,if_pos hend]; exact Finset.subset_union_right⟩
      · have hb : right w (raiseOut w Q a v) < a := by rw [r,if_neg hend]; omega
        exact Or.inr (Or.inr ⟨Or.inr hb, by rw [lab,if_neg hend]; exact (hdis v hv).symm⟩)
  have cross (u v : Node α) (hu : Legal w (mass w Q) Q ∅ ∅ u) (hv : Legal w a (O\Q) H D v) :
      Match w (shiftIn a u) (raiseOut w Q a v) := by
    obtain ⟨_,hul,hur,huQ⟩ := sin u hu
    have hvl := (sout v hv).2
    obtain ⟨l,st,lab,r⟩ := raise_shape w Q a v (hdis v hv)
    refine ⟨fun e => by have := congrArg Prod.fst e; change left _ = left _ at this; omega,?_⟩
    by_cases hend : right w v = a
    · have hus : state u = 0 := by rcases hu.2 with hh | hh; exact (Finset.notMem_empty _ hh.2.1).elim; exact hh.2.1
      exact Or.inl ⟨by omega,by rw [r,if_pos hend,hB]; omega,by change state u ≤ _; rw [hus]; omega,
        by rw [lab,if_pos hend]; exact huQ.trans Finset.subset_union_right⟩
    · have hvt := hv.1
      exact Or.inr (Or.inr ⟨Or.inr (by rw [r,if_neg hend]; omega),by rw [lab,if_neg hend]; exact (hdis v hv).symm.mono_left huQ⟩)
  have inverse (v : Node α) (hv : Good v) :
      (∃ u, Legal w (mass w Q) Q ∅ ∅ u ∧ shiftIn a u = v) ∨
      (∃ u, Legal w a (O\Q) H D u ∧ raiseOut w Q a u = v) := by
    obtain ⟨leg,⟨hne,hm⟩,last⟩ := hv
    have wide := intervals_wide hw hD leg
    have maxr := leg.1
    rcases hm with hin | hout | ⟨hperp,hd⟩
    · obtain ⟨hl,hr,_,hqv⟩ := hin
      change left v ≤ a at hl; rw [wz] at hr
      have hterminal : right w v = B := by omega
      have hlt := last hterminal
      have hpos : 0 < left v := by
        by_contra! h; have := anchor_bound leg (by omega); omega
      have hb := leg.2.resolve_left (fun hh => (Nat.ne_of_gt hpos) hh.1)
      let u : Node α := (left v,0,labels v\Q)
      have hsum : mass w (labels v\Q) + mass w Q = mass w (labels v) := Finset.sum_sdiff hqv
      have huR : right w u = a := by
        change left v+0+mass w (labels v\Q) = a
        unfold right at hterminal; have := hb.2.1; omega
      right; refine ⟨u,⟨huR.le, Or.inr ⟨hpos,rfl,?_,fun x hx => Finset.mem_sdiff.mpr ⟨hb.2.2.2 (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩⟩⟩,?_⟩
      · apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        change labels v\Q = ∅ at he
        change left v + 0 + mass w (labels v\Q) = a at huR
        rw [he] at huR; simp [mass] at huR; omega
      · simp only [raiseOut,if_pos huR,u,left,state,labels,Finset.sdiff_union_of_subset hqv]
        exact Prod.ext rfl (Prod.ext hb.2.1.symm (Finset.sdiff_union_of_subset hqv))
    · obtain ⟨hl,hr,hs,hsub⟩ := hout
      change a ≤ left v at hl; change state v ≤ 0 at hs
      have hlt : right w v < B := by by_contra! hh; have := last (by omega); omega
      let u : Node α := (left v-(a-1),0,labels v)
      have hub : right w u ≤ mass w Q := by
        change left v-(a-1)+0+mass w (labels v) ≤ mass w Q
        unfold right at hlt; omega
      have hpos : 0 < left v := by omega
      have hb := leg.2.resolve_left (fun hh => (Nat.ne_of_gt hpos) hh.1)
      left; refine ⟨u,⟨hub,Or.inr ⟨by change 0 < left v-(a-1); omega,rfl,hb.2.2.1,hsub⟩⟩,?_⟩
      exact Prod.ext (by change left v-(a-1)+(a-1)=left v; omega) (Prod.ext hb.2.1.symm rfl)
    · have hr : right w v < a := by
        rcases hperp with h | h
        · rw [wz] at h; omega
        · exact h
      right; refine ⟨v,⟨hr.le,?_⟩,by simp [raiseOut, Nat.ne_of_lt hr]⟩
      rcases leg.2 with hh | hh
      · refine Or.inl ⟨hh.1,hh.2.1,fun c hc => ?_⟩
        rcases Finset.mem_union.mp (hh.2.2 hc) with ho | hH
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ho,fun hq => Finset.disjoint_left.mp hd hq hc⟩)
        · exact Finset.mem_union_right _ hH
      · exact Or.inr ⟨hh.1,hh.2.1,hh.2.2.1,fun c hc => Finset.mem_sdiff.mpr ⟨hh.2.2.2 hc,fun hq => Finset.disjoint_left.mp hd hq hc⟩⟩
  have atVertex {K' : Finset (Finset (Node α))} {v : Node α} {P : Node α → Prop}
      (h : ∀ s ∈ K', ∀ v ∈ s, P v) (hv : v ∈ verts K') : P v := by
    obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hv; exact h s hs v hv
  have li : ∀ v ∈ verts inner, Legal w (mass w Q) Q ∅ ∅ v := fun v =>
    atVertex (fun s hs => (mem_K.mp hs).1)
  have lo' : ∀ v ∈ verts outer, Legal w a (O\Q) H D v := fun v =>
    atVertex (fun s hs => (mem_K.mp hs).1)
  have i_inj : Function.Injective (shiftIn a : Node α → Node α) := by
    intro v u he
    have e : v.1+(a-1)=u.1+(a-1) := congrArg Prod.fst he
    have e' := congrArg (fun q : Node α => q.2) he
    change v.2=u.2 at e'
    exact Prod.ext (Nat.add_right_cancel e) e'
  have o_inj (u v) (hu : Legal w a (O\Q) H D u) (hv : Legal w a (O\Q) H D v)
      (eq : raiseOut w Q a u = raiseOut w Q a v) : u=v := by
    obtain ⟨l,st,lab,r⟩ := raise_shape w Q a u (hdis u hu)
    obtain ⟨l',st',lab',r'⟩ := raise_shape w Q a v (hdis v hv)
    have hl : left u = left v := l.symm.trans ((congrArg left eq).trans l')
    have hs : state u = state v := st.symm.trans ((congrArg state eq).trans st')
    have hlabel := lab.symm.trans ((congrArg labels eq).trans lab')
    apply Prod.ext hl (Prod.ext hs ?_)
    have hh := Finset.disjoint_left.mp (hdis u hu); have hh' := Finset.disjoint_left.mp (hdis v hv)
    ext c; by_cases hQ' : c ∈ Q
    · grind
    · have e := Finset.ext_iff.mp hlabel c
      by_cases hu' : right w u = a <;> by_cases hv' : right w v = a <;>
        simpa only [hu',hv',↓reduceIte,Finset.mem_union,hQ',or_false] using e
  refine ⟨?_,i_inj.injOn,fun u hu v hv => o_inj u v (lo' u hu) (lo' v hv),?_⟩
  · ext s
    have hn : s ∈ N ↔ (∀ v ∈ s, Good v) ∧ (s : Set (Node α)).Pairwise (Match w) := by
      simp only [N,Finset.mem_filter,mem_K,Good]; grind
    rw [hn,mem_mix]
    constructor
    · rintro ⟨hg,hp⟩
      let A := (verts inner).filter (fun v => shiftIn a v ∈ s)
      let C := (verts outer).filter (fun v => raiseOut w Q a v ∈ s)
      have hA : A ∈ inner := mem_K.mpr ⟨fun _ h => li _ (Finset.mem_filter.mp h).1,
        fun u hu v hv hn => (shift_match _ _ _ _).mp (hp (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (fun eq => hn (i_inj eq)))⟩
      have hC : C ∈ outer := by
        apply mem_K.mpr; refine ⟨fun _ h => lo' _ (Finset.mem_filter.mp h).1,?_⟩
        intro u hu v hv hne; obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu; obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
        have h1 := lo' u hu; have h2 := lo' v hv
        apply (raise_match _ _ _ _ _ (hdis u h1) (hdis v h2) h1.1 h2.1 (intervals_wide hw hD h1) (intervals_wide hw hD h2)).mp
        exact hp hu' hv' (fun eq => hne (o_inj _ _ h1 h2 eq))
      refine ⟨_,Finset.mem_image_of_mem _ hA,_,Finset.mem_image_of_mem _ hC,?_⟩
      ext x
      change x ∈ A.image (shiftIn a) ∪ C.image (raiseOut w Q a) ↔ _
      simp only [Finset.mem_union,Finset.mem_image,A,C,Finset.mem_filter]
      constructor
      · grind
      · intro hx; rcases inverse x (hg x hx) with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
        · left; refine ⟨u,⟨vertex_mem (s := {u}) (mem_K.mpr (by simpa using hu)) (Finset.mem_singleton_self _),hx⟩,rfl⟩
        · right; refine ⟨u,⟨vertex_mem (s := {u}) (mem_K.mpr (by simpa using hu)) (Finset.mem_singleton_self _),hx⟩,rfl⟩
    · rintro ⟨S,hS,T,hT,rfl⟩
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨la,pa⟩ := mem_K.mp hA; obtain ⟨lc,pc⟩ := mem_K.mp hC
      constructor
      · intro v hv; rcases Finset.mem_union.mp hv with hv | hv <;> obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
        · exact (sin u (la u hu)).1
        · exact (sout u (lc u hu)).1
      · intro u hu v hv hne
        rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv <;>
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
        · exact (shift_match _ _ _ _).mpr (pa hi hj (fun h => hne (congrArg _ h)))
        · exact cross i j (la i hi) (lc j hj)
        · exact match_symm (cross j i (la j hj) (lc i hi))
        · have h1 := lc i hi; have h2 := lc j hj
          exact (raise_match _ _ _ _ _ (hdis i h1) (hdis j h2) h1.1 h2.1 (intervals_wide hw hD h1) (intervals_wide hw hD h2)).mpr
            (pc hi hj (fun h => hne (congrArg _ h)))
  · apply Finset.disjoint_left.mpr
    intro x hi ho
    obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨q,hq,hy⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hy
    have h1 := (sin u ((mem_K.mp hA).1 u hu)).2.1
    have h2 := (sout v ((mem_K.mp hC).1 v hv)).2
    rw [eu] at h1; rw [ev] at h2; omega

theorem grow {w : α → ℕ} (hw : ∀ c, 0 < w c) (O H : Finset α) (D : Finset ℕ)
    (hD : 0 ∉ D) (hOH : Disjoint O H) (ih : smaller w (O.card+H.card+D.card)) (B : ℕ)
    (hcap : capacity w O H D ≤ B) (prev : Built (K w B O H D) (O.card+D.card)) :
    Built (K w (B+1) O H D) (O.card+D.card) := by
  classical
  let K' := K w (B+1) O H D
  let endV := (verts K').filter (fun x => right w x = B+1)
  let stage (A : Finset (Node α)) := K'.filter (fun F => ∀ v ∈ F, right w v = B+1 → v ∈ A)
  have hbase : stage ∅ = K w B O H D := by
    ext F
    simp only [stage,K',Finset.mem_filter,mem_K,Legal,Finset.notMem_empty,imp_false]
    constructor
    · rintro ⟨⟨leg,pair⟩,hl⟩
      exact ⟨fun v hv => ⟨by have := (leg v hv).1; have := hl v hv; omega,(leg v hv).2⟩,pair⟩
    · rintro ⟨leg,pair⟩
      exact ⟨⟨fun v hv => ⟨by have := (leg v hv).1; omega,(leg v hv).2⟩,pair⟩,
        fun v hv => by have := (leg v hv).1; omega⟩
  have hall : stage endV = K' := by
    apply Finset.filter_true_of_mem
    intro F hF v hv he; exact Finset.mem_filter.mpr ⟨vertex_mem hF hv,he⟩
  change Built K' _
  rw [←hall]
  suffices go : ∀ A ⊆ endV, (∀ x ∈ A, ∀ y ∈ endV, left y < left x → y ∈ A) →
      Built (stage A) (O.card+D.card) by exact go _ Finset.Subset.rfl (by grind)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A rec =>
    intro hA horder
    by_cases ha : A.Nonempty
    case neg => have e := Finset.not_nonempty_iff_eq_empty.mp ha; rw [e,hbase]; exact prev
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image A left ha
    let T := A.erase z
    have hT : T ⊆ A := Finset.erase_subset _ _
    have hsmall : Built (stage T) (O.card+D.card) := by
      apply rec T (Finset.erase_ssubset hz) (hT.trans hA)
      intro x hx y hy hlt
      exact Finset.mem_erase.mpr ⟨fun e => by have := hmax x (hT hx); rw [e] at hlt; omega,horder x (hT hx) y hy hlt⟩
    obtain ⟨hvz,hrz⟩ := Finset.mem_filter.mp (hA hz)
    obtain ⟨f,hf,hzf⟩ := Finset.mem_biUnion.mp hvz
    have zleg := (mem_K.mp hf).1 z hzf
    have zblock := zleg.2.resolve_left (fun hh => by have := anchor_bound zleg hh.1; omega)
    obtain ⟨zpos,zs,hn,hq⟩ := zblock
    let Q := labels z
    let a := left z
    change Q ⊆ O at hq
    change Q.Nonempty at hn
    have zeq : (a,0,Q) = z := Prod.ext rfl (Prod.ext zs.symm rfl)
    have he : a+mass w Q=B+1 := by simpa [right,zs,a,Q] using hrz
    let N := K'.filter (fun F => ∀ v ∈ F, Match w z v ∧ (right w v=B+1 → left v<a))
    obtain ⟨eqN,hi,ho,hd⟩ := terminal_link hw hD hOH hq hn zpos he (by omega)
    rw [zeq] at eqN
    have hbi := deficient hw Q hn (fun O' H' D' B' hlt => ih O' H' D' B' (by have := Finset.card_le_card hq; change _ < Q.card at hlt; omega))
    have hcount : (O\Q).card + Q.card = O.card := by rw [Finset.card_sdiff_of_subset hq]; have := Finset.card_le_card hq; omega
    have hn' : 0 < Q.card := Finset.card_pos.mpr hn
    have hbo := ih (O\Q) H D a (by omega) hD (hOH.mono_left Finset.sdiff_subset)
      (by have := capacity_split (w := w) hq hOH D; omega)
    have bn : Built N (O.card+D.card-1) := by
      change Built _ _; rw [show N = _ from eqN]
      convert (hbi.image _ hi).joinParts (hbo.image _ ho) hd using 1 <;> omega
    have nmem {F} : F ∈ N ↔ F ∈ stage T ∧ ∀ v ∈ F, Match w z v := by
      simp only [N,stage,Finset.mem_filter]
      constructor
      · rintro ⟨hf,p⟩
        exact ⟨⟨hf,fun v hv e => Finset.mem_erase.mpr ⟨fun eq => by have lt := (p v hv).2 e; change left v < left z at lt; exact (ne_of_lt lt) (congrArg left eq),
          horder z hz v (Finset.mem_filter.mpr ⟨vertex_mem hf hv,e⟩) ((p v hv).2 e)⟩⟩,fun v hv => (p v hv).1⟩
      · rintro ⟨⟨hf,p⟩,c⟩
        refine ⟨hf,fun v hv => ⟨c v hv,fun e => ?_⟩⟩
        have hle := hmax v (hT (p v hv e))
        change left v < left z
        exact lt_of_le_of_ne hle (fun eq => (c v hv).1 (Prod.ext eq.symm (hrz.trans e.symm)))
    let P := ({z} : Finset (Node α)).powerset
    have noZ {F} (hf : F ∈ stage T) : z ∉ F := fun hzF => Finset.notMem_erase z A ((Finset.mem_filter.mp hf).2 z hzF hrz)
    have coneDis : Disjoint (verts P) (verts N) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨f,hf,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨q,hq',hy⟩ := Finset.mem_biUnion.mp hy
      have he := Finset.mem_singleton.mp (Finset.mem_powerset.mp hf hx)
      exact noZ (nmem.mp hq').1 (he ▸ hy)
    have cone := (Built.simplex ({z} : Finset (Node α)) 1 (by simp)).joinParts bn coneDis
    have splitA : stage A = stage T ∪ mix P N := by
      ext F; simp only [Finset.mem_union,mem_mix]
      constructor
      · intro hf
        obtain ⟨hf',p⟩ := Finset.mem_filter.mp hf
        by_cases hzF : z ∈ F
        · right
          refine ⟨{z},by simp [P],F.erase z,nmem.mpr ⟨Finset.mem_filter.mpr ⟨(model_cx _ _ _ _ _).2 _ hf' _ (Finset.erase_subset _ _),
            fun v hv e => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,p v (Finset.mem_of_mem_erase hv) e⟩⟩,
            fun v hv => (mem_K.mp hf').2 hzF (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.mem_erase.mp hv).1)⟩,by simp [hzF]⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hf',fun v hv e => Finset.mem_erase.mpr ⟨fun eq => hzF (eq ▸ hv),p v hv e⟩⟩)
      · rintro (hf | ⟨p,hp,q,hq',rfl⟩)
        · obtain ⟨hf,p⟩ := Finset.mem_filter.mp hf; exact Finset.mem_filter.mpr ⟨hf,fun v hv e => hT (p v hv e)⟩
        · obtain ⟨hq',hmatch⟩ := nmem.mp hq'; obtain ⟨hq',pold⟩ := Finset.mem_filter.mp hq'
          have pZ {x} (hx : x ∈ p) : x = z := Finset.mem_singleton.mp (Finset.mem_powerset.mp hp hx)
          obtain ⟨leg,pair⟩ := mem_K.mp hq'
          apply Finset.mem_filter.mpr; refine ⟨mem_K.mpr ⟨?_,?_⟩,?_⟩
          · intro v hv; rcases Finset.mem_union.mp hv with h | h
            · exact pZ h ▸ zleg
            · exact leg _ h
          · intro u hu v hv huv; rcases Finset.mem_union.mp hu with h | h <;> rcases Finset.mem_union.mp hv with h' | h'
            · exact (huv ((pZ h).trans (pZ h').symm)).elim
            · exact pZ h ▸ hmatch v h'
            · exact pZ h' ▸ match_symm (hmatch u h)
            · exact pair h h' huv
          · intro v hv e; rcases Finset.mem_union.mp hv with h | h
            · exact pZ h ▸ hz
            · exact hT (pold _ h e)
    have inter : stage T ∩ mix P N = N := by
      ext F; rw [Finset.mem_inter,mem_mix]
      constructor
      · rintro ⟨hf,p,hp,q,hq',rfl⟩
        have pe : p = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro v hv; have e := Finset.mem_singleton.mp (Finset.mem_powerset.mp hp hv)
          exact noZ hf (Finset.mem_union_left _ (e ▸ hv))
        simpa [pe] using hq'
      · intro hf; exact ⟨(nmem.mp hf).1,∅,by simp [P],F,hf,by simp⟩
    rw [splitA]; apply Built.glue _ hsmall
    · exact cone.lower (by omega)
    · rw [inter]; exact bn

theorem interval_built {w : α → ℕ} (hw : ∀ c, 0 < w c) (O H : Finset α) (D : Finset ℕ)
    (hD : 0 ∉ D) (hOH : Disjoint O H) (B : ℕ) (hcap : capacity w O H D ≤ B) :
    Built (K w B O H D) (O.card+D.card) := by
  suffices main : ∀ j, smaller w j by exact main _ O H D B (Nat.lt_succ_self _) hD hOH hcap
  intro j
  induction j with
  | zero => intro O H D B h; omega
  | succ j ih =>
    intro O H D B h hD hOH hcap
    have small : smaller w (O.card+H.card+D.card) := fun O' H' D' B' hh => ih O' H' D' B' (by omega)
    induction B, hcap using Nat.le_induction with
    | base => exact full_capacity hw O H D hD hOH small
    | succ B h rec => exact grow hw O H D hD hOH small B h rec

end IntervalModel

/-- Complete a chain of subsets by filling in every skipped cardinality. -/
theorem extend_domains (S : Finset (Fin t)) (D : Finset (Finset (Fin t)))
    (hsub : ∀ U ∈ D, U ⊆ S) (hch : ∀ U ∈ D, ∀ V ∈ D, U ⊆ V ∨ V ⊆ U) :
    ∃ B : ℕ → Finset (Fin t), Monotone B ∧ (∀ i, B i ⊆ S ∧ (B i).card = min i S.card) ∧
      ∀ U ∈ D, B U.card = U := by
  classical
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => ∅, fun _ _ _ => Finset.Subset.rfl, by simp, fun U hU => ?_⟩
      exact (Finset.subset_empty.mp (hsub U hU)).symm
    let D' := D.erase S
    have hlast : ∃ c ∈ S, ∀ U ∈ D', c ∉ U := by
      rcases D'.eq_empty_or_nonempty with h | h
      · obtain ⟨c,hc⟩ := hne; exact ⟨c,hc,by simp [h]⟩
      obtain ⟨U,hu,hmax⟩ := Finset.exists_max_image D' Finset.card h
      have hU := Finset.mem_erase.mp hu
      obtain ⟨c,hc,hcu⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub U hU.2,hU.1⟩)
      refine ⟨c,hc,fun V hv hcv => hcu (?_ : c ∈ U)⟩
      rcases hch V (Finset.mem_of_mem_erase hv) U hU.2 with h | h
      · exact h hcv
      · exact (Finset.eq_of_subset_of_card_le h (hmax V hv)).symm ▸ hcv
    obtain ⟨c,hc,hc'⟩ := hlast
    let S' := S.erase c
    have hd : ∀ U ∈ D', U ⊆ S' := fun U hu => Finset.subset_erase.mpr
      ⟨hsub U (Finset.mem_of_mem_erase hu), hc' U hu⟩
    obtain ⟨B,hm,hB,hD⟩ := ih S' (Finset.erase_ssubset hc) D' hd
      (fun U hu V hv => hch U (Finset.mem_of_mem_erase hu) V (Finset.mem_of_mem_erase hv))
    let C (i : ℕ) := if i < S.card then B i else S
    have hsize : S'.card + 1 = S.card := Finset.card_erase_add_one hc
    refine ⟨C, ?_, ?_, ?_⟩
    · intro i j hij
      unfold C; split <;> split
      · exact hm hij
      · exact (hB i).1.trans (Finset.erase_subset _ _)
      · omega
      · exact Finset.Subset.rfl
    · intro i
      dsimp [C]; split
      · refine ⟨(hB i).1.trans (Finset.erase_subset _ _), ?_⟩
        rw [(hB i).2]; omega
      · exact ⟨Finset.Subset.rfl,by omega⟩
    · intro U hu
      by_cases he : U = S
      · simp [C,he]
      · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub U hu,he⟩)
        simpa only [C,ite_eq_left_iff,if_pos hlt] using hD U (Finset.mem_erase.mpr ⟨he,hu⟩)

noncomputable def footP {m : ℕ} (P : Finset (Fin t)) (s : Finset (AV t m)) :=
  (s.filter (fun u => lo u = 0)).image (fun u => AST.restr P (fX u))

theorem footP_mono {m : ℕ} (P : Finset (Fin t)) : Monotone (@footP t m P) := by
  intro s q h
  exact Finset.image_subset_image (Finset.filter_subset_filter _ h)

theorem cover_footprint (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s : Finset (AV t (n/2))} (hs : s ∈ alloc n L pos) :
    ∃ c : AST.MaxChainOn (setP L pos), ∀ f ∈ footP (setP L pos) s, f ∈ Set.range c.mem := by
  classical
  let P := setP L pos
  let A := s.filter (fun u => lo u = 0)
  let D := A.image (fun u => prim u ∩ P)
  have hf : IsAllocFace n L pos s := (Finset.mem_filter.mp hs).2
  have chain (u) (hu : u ∈ A) (v) (hv : v ∈ A) : prim u ⊆ prim v ∨ prim v ⊆ prim u := by
    obtain ⟨hu,hlu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hlv⟩ := Finset.mem_filter.mp hv
    by_cases heq : u = v
    · subst v; exact Or.inl Finset.Subset.rfl
    have h := hf.2 u hu v hv heq
    rcases h.2.1 with (hh | hh) | hh | hh
    · omega
    · omega
    · exact Or.inr (h.2.2.2.2.1 hh)
    · exact Or.inl (h.2.2.2.1 hh)
  obtain ⟨B,hB,hsub,hfull⟩ := extend_domains P D (fun U hU => by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hU
      exact Finset.inter_subset_right)
    (fun U hU V hV => by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hV
      exact (chain u hu v hv).imp Finset.inter_subset_inter_right Finset.inter_subset_inter_right)
  obtain ⟨g,hg⟩ := commonSigns s fX (fun u hu v hv hn => (hf.2 u hu v hv hn).2.2.2.2.2.1)
  let mem (j : Fin ((P.card+1)/2)) (c : Fin t) : Option Bool :=
    if c ∈ B (2*j.val+1) then some (g c) else none
  have dom_mem (j) : AST.dom (mem j) = B (2*j.val+1) := by ext c; simp [AST.dom,mem]
  let C : AST.MaxChainOn P := {
    mem := mem
    dom_sub := fun j => (dom_mem j) ▸ (hsub _).1
    card_dom := fun j => by rw [dom_mem, (hsub _).2]; have := j.isLt; omega
    mono := fun i j hij c hc => by
      have hci : c ∈ B (2*i.val+1) := by simpa [mem] using hc
      have hij' : i.val ≤ j.val := hij
      simp [mem,hci,hB (show 2*i.val+1 ≤ 2*j.val+1 by omega) hci] }
  refine ⟨C, ?_⟩
  intro f h
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hs',hv0⟩ := Finset.mem_filter.mp hv
  let U := prim v ∩ P
  have hodd : U.card % 2 = 1 := by
    rcases (openB_vertex hT hM (hf.1 v hs')).2.2 with hh | hh
    · exact hh.2.2
    · have := hh.1; omega
  have hUle : U.card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
  let j : Fin ((P.card+1)/2) := ⟨U.card/2, by omega⟩
  have hidx : 2*j.val+1 = U.card := by dsimp [j]; omega
  have hBU := hfull U (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  have hXD : AI.dom (fX v) = prim v := ((hf.1 v hs').2.2.1 hv0).2.1
  refine ⟨j, ?_⟩
  funext c
  change (if c ∈ B (2*j.val+1) then some (g c) else none) = _
  rw [hidx,hBU]
  have hiff : fX v c ≠ none ↔ c ∈ prim v := by rw [← hXD]; simp [AI.dom]
  by_cases hcp : c ∈ P <;> by_cases hcv : c ∈ prim v
  · simp [U,hcv,hcp,AST.restr,hg v hs' c (hiff.mpr hcv),P] at *
  · have hh : fX v c = none := by grind
    simp [U,hcv,AST.restr,hh]
  · simp [U,hcp,AST.restr,P] at *
  · simp [U,hcp,AST.restr,P] at *

def coord {m : ℕ} (j : Fin t × Bool) (v : AV t m) := if j.2 then fY v j.1 else fX v j.1

/-- The positive-even signed coordinates that the face does not record. -/
noncomputable def absentCoords (L : Fin t → ℕ) (pos : Fin t → Bool) {m : ℕ} (s : Finset (AV t m)) :
    Finset (Fin t × Bool) := by
  classical
  exact Finset.univ.filter (fun j => j.1 ∈ setE L pos ∧ ∀ v ∈ s, coord j v = none)

theorem openB_link_dim [LinearOrder (AV t (n/2))] (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {s : Finset (AV t (n/2))} (hs : s ∈ alloc n L pos) :
    dim (link (alloc n L pos) s) = (facetCard L pos : ℤ) - s.card - 1 := by
  classical
  letI : DecidableEq (AV t (n/2)) := LinearOrder.toDecidableEq
  let Δ := alloc n L pos
  have hΔ : IsComplex Δ := GLUAP.alloc_isComplex
  obtain ⟨F, hF, hsF⟩ := GLUP.facet_above Δ s hs
  have hcard := openB_pure hT hM hF
  have hFΔ := ((GLUP.mem_facets_iff Δ F).mp hF).1
  have hfl : F \ s ∈ link Δ s := Glue.mem_link_iff.mpr ⟨hΔ.2 F hFΔ _ Finset.sdiff_subset,
    Finset.sdiff_disjoint, by simpa only [Finset.sdiff_union_of_subset hsF] using hFΔ⟩
  have hl := Finset.le_sup (f := Finset.card) hfl
  rw [Finset.card_sdiff_of_subset hsF, hcard] at hl
  have hu : (link Δ s).sup Finset.card ≤ facetCard L pos - s.card := by
    apply Finset.sup_le
    intro q hq
    obtain ⟨_, hd, hf⟩ := Glue.mem_link_iff.mp hq
    have hh := openB_face_bound hT hM hf
    rw [Finset.card_union_of_disjoint hd] at hh
    omega
  have := openB_face_bound hT hM hs
  change (((link Δ s).sup Finset.card : ℕ) : ℤ) - 1 = _
  omega

/-- The link in the chamber with fixed positive-even signs outside the face
and with the coordinates in `Z` forbidden. -/
noncomputable def chamberLink [LinearOrder (AV t (n/2))] (L : Fin t → ℕ) (pos : Fin t → Bool)
    (s : Finset (AV t (n/2))) (Z : Finset (absentCoords L pos s)) (g : absentCoords L pos s → Bool) :=
  chamber (link (alloc n L pos) s) (fun j : absentCoords L pos s => coord j.val) ∅ Z g

theorem openB_cm_of_chamber_links [LinearOrder (AV t (n/2))] (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    (hLC : ∀ s ∈ alloc n L pos, ∀ (Z : Finset (absentCoords L pos s)) (g : absentCoords L pos s → Bool)
      (i : ℤ), i < (facetCard L pos : ℤ) - s.card - 1 - Z.card →
        Subsingleton (homology (chamberLink L pos s Z g) i)) : IsCM (alloc n L pos) := by
  classical
  have hcx : IsComplex (alloc n L pos) := GLUAP.alloc_isComplex
  refine ⟨hcx, fun s hs i hi => ?_⟩
  rw [openB_link_dim hT hM hs] at hi
  apply sign_gluing (Sphere.sphereFacts.isComplex_link _ _ hcx hs)
    (fun j : absentCoords L pos s => coord j.val) _ _ (hLC s hs) i hi
  intro q hq j
  have hq' : q ∈ alloc n L pos := (Glue.mem_link_iff.mp hq).1
  have hf : IsAllocFace n L pos q := (Finset.mem_filter.mp hq').2
  have hc (v) (hv : v ∈ q) (w) (hw : w ∈ q) (hn : v ≠ w) :
      coord j.val v ≠ none → coord j.val w ≠ none → coord j.val v = coord j.val w := by
    have hh := (hf.2 v hv w hw hn).2.2.2.2.2
    unfold coord
    split
    · exact hh.2 _
    · exact hh.1 _
  by_cases ht : ∃ v ∈ q, coord j.val v = some true
  · obtain ⟨w,hw,hh⟩ := ht
    refine ⟨true, fun v hv => ?_⟩
    by_cases h : coord j.val v = none
    · exact Or.inl h
    · by_cases e : v = w
      · exact Or.inr (e ▸ hh)
      · exact Or.inr ((hc v hv w hw e h (by simp [hh])).trans hh)
  · refine ⟨false, fun v hv => ?_⟩
    cases he : coord j.val v with
    | none => simp
    | some b => cases b <;> simp_all

noncomputable def chainStates {P : Finset (Fin t)} (c : AST.MaxChainOn P) :=
  Finset.univ.image c.mem

/-- The link restricted to one signed odd-cycle flag and one sign chamber. -/
noncomputable def flagLink [LinearOrder (AV t (n/2))] (L : Fin t → ℕ) (pos : Fin t → Bool)
    (s : Finset (AV t (n/2))) (Z : Finset (absentCoords L pos s)) (g : absentCoords L pos s → Bool)
    (R : Finset (Fin t → Option Bool)) :=
  flagPart (chamberLink L pos s Z g) (footP (setP L pos)) R

/-- The subflag link bounds suffice.  The chain shelling supplies the
codimension-one intersections; each forbidden sign costs one degree. -/
theorem openB_cm_of_flag_links [LinearOrder (AV t (n/2))] (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    (hpiece : ∀ s ∈ alloc n L pos, ∀ (Z : Finset (absentCoords L pos s)) (g : absentCoords L pos s → Bool)
      (c : AST.MaxChainOn (setP L pos)) (R : Finset (Fin t → Option Bool)),
      R ⊆ chainStates c → footP (setP L pos) s ⊆ R →
      ∀ i : ℤ, i < ((setE L pos).card : ℤ) + R.card - 1 - s.card - Z.card →
      Subsingleton (homology (flagLink L pos s Z g R) i)) : IsCM (alloc n L pos) := by
  classical
  apply openB_cm_of_chamber_links hT hM
  intro s hs Z g i hi
  letI : DecidableEq (AV t (n/2)) := LinearOrder.toDecidableEq
  let P := setP L pos
  let T := footP P s
  let K := chamberLink L pos s Z g
  let ι := AST.MaxChainOn P
  let J : Finset ι := (Set.toFinite {c : ι | T ⊆ chainStates c}).toFinset
  have hJ (c : ι) : c ∈ J ↔ T ⊆ chainStates c := by simp [J]
  have memStates (c : ι) (x) : x ∈ chainStates c ↔ x ∈ Set.range c.mem := by simp [chainStates,Set.mem_range]
  have cardStates (c : ι) : (chainStates c).card = (P.card + 1)/2 := by
    have inj : Function.Injective c.mem := by
      intro a b he
      have hh := congrArg (fun f => (AST.dom f).card) he
      simp only [c.card_dom] at hh
      apply Fin.ext; omega
    rw [chainStates, Finset.card_image_of_injective _ inj]; simp
  let F (c : ι) := chainStates c \ T
  let foot (q : Finset (AV t (n/2))) := footP P q \ T
  let len := (P.card+1)/2 - T.card
  have hcov (q : Finset (AV t (n/2))) (hq : q ∈ K) : ∃ c ∈ J, foot q ⊆ F c := by
    have hlink : q ∈ link (alloc n L pos) s := chamber_sub _ _ _ _ _ hq
    obtain ⟨c,hc⟩ := cover_footprint hT hM (Glue.mem_link_iff.mp hlink).2.2
    have hsub : footP P (q ∪ s) ⊆ chainStates c := fun x hx => (memStates c x).mpr (hc x hx)
    refine ⟨c,(hJ c).mpr ((footP_mono P Finset.subset_union_right).trans hsub),?_⟩
    exact Finset.sdiff_subset_sdiff ((footP_mono P Finset.subset_union_left).trans hsub) Finset.Subset.rfl
  have hcx : IsComplex (alloc n L pos) := GLUAP.alloc_isComplex
  have hK : IsComplex K := chamber_cx (Sphere.sphereFacts.isComplex_link _ _ hcx hs) _ _ _ _
  obtain ⟨c0,hc0,_⟩ := hcov ∅ hK.1
  have hTC := Finset.card_le_card ((hJ c0).mp hc0)
  rw [cardStates] at hTC
  have hlen (c) (hc : c ∈ J) : (F c).card = len := by
    dsimp only [F,len]
    rw [Finset.card_sdiff_of_subset ((hJ c).mp hc), cardStates]
  obtain ⟨ord,hsto,hshell⟩ := GLUC.chainsh t P
  let rk (c : ι) := (J.filter (fun x => ord x c)).card
  have hrk {c c' : ι} (hc : c ∈ J) (hc' : c' ∈ J) : ord c c' ↔ rk c < rk c' := by
    have hlt {a b : ι} (ha : a ∈ J) (hb : b ∈ J) (h : ord a b) : rk a < rk b :=
      GLUP.card_lt_of_rel J ord (GLUAP.sto_weaken _ _ hsto) a b ha hb h
    refine ⟨hlt hc hc', fun h => ?_⟩
    have hne : c ≠ c' := by rintro rfl; exact (lt_irrefl _) h
    exact (hsto.2.2 c c' trivial trivial hne).resolve_right (fun h' => (Nat.not_lt_of_ge h.le) (hlt hc' hc h'))
  let b : ℤ := (setE L pos).card + (T.card : ℤ) - 1 - s.card - Z.card
  apply assemble_flags hK foot (by simp [foot,footP]) (fun _ _ h => Finset.sdiff_subset_sdiff (footP_mono P h) Finset.Subset.rfl)
    J F rk len hlen _ hcov _ b i _ _
  · intro a ha b hb h
    by_contra hne
    rcases hsto.2.2 a b trivial trivial hne with hab | hba
    · have := (hrk ha hb).mp hab; omega
    · have := (hrk hb ha).mp hba; omega
  · intro c hc Q hQ he
    obtain ⟨a,ha,hr,hQa⟩ := he
    let Z' := T ∪ Q
    have hQ' (k : ι) (hk : k ∈ J) (hh : Q ⊆ F k) :
        (Z' : Set (Fin t → Option Bool)) ⊆ Set.range k.mem :=
      fun x hx => (memStates k x).mp (Finset.union_subset ((hJ k).mp hk) (hh.trans Finset.sdiff_subset) hx)
    obtain ⟨j,hjn,c',hord,hkeep⟩ := hshell c Z' (hQ' c hc hQ) ⟨a,(hrk ha hc).mpr hr,hQ' a ha hQa⟩
    have hnot : c.mem j ∉ T ∧ c.mem j ∉ Q := Finset.notMem_union.mp hjn
    have keeps (x) (hx : x ∈ chainStates c) (hne : x ≠ c.mem j) : x ∈ chainStates c' := by
      obtain ⟨l,rfl⟩ := (memStates c x).mp hx
      exact (memStates c' _).mpr (hkeep l (fun eq => hne (congrArg c.mem eq)))
    have hc' : c' ∈ J := (hJ c').mpr (fun x hx => keeps x ((hJ c).mp hc hx) (fun eq => hnot.1 (eq ▸ hx)))
    refine ⟨c.mem j,Finset.mem_sdiff.mpr ⟨(memStates c _).mpr ⟨j,rfl⟩,hnot.1⟩,hnot.2,
      c',hc',(hrk hc' hc).mp hord,?_⟩
    intro x hx
    obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hh,ht⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨keeps x hh hn,ht⟩
  · have hpar := weightParity hM Finset.univ
    rw [Finset.univ_inter,hT.2.2.2.1,hT.2.2.1] at hpar
    rw [openB_rank hT hM] at hi
    dsimp [b,len,P] at *; omega
  · intro c hc A hA d hd
    have had : Disjoint A T := Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hA hx)).2)
    have hR : A ∪ T ⊆ chainStates c := Finset.union_subset (hA.trans Finset.sdiff_subset) ((hJ c).mp hc)
    have heq : flagPart K foot A = flagLink L pos s Z g (A ∪ T) := by
      ext q
      simp only [flagLink,flagPart,Finset.mem_filter,foot,K]
      grind [Finset.mem_sdiff]
    rw [heq]
    apply hpiece s hs Z g c _ hR Finset.subset_union_right
    rw [Finset.card_union_of_disjoint had]
    dsimp [b] at hd; push_cast; omega

/-- A fixed odd-state and sign piece.  In a sign assignment `none`
forbids that coordinate, while a Boolean fixes its recorded sign. -/
noncomputable def fixedPiece (n : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool)
    (R : Finset (Fin t → Option Bool)) (g : Fin t × Bool → Option Bool) :=
  (alloc n L pos).filter (fun F => footP (setP L pos) F ⊆ R ∧
    ∀ v ∈ F, ∀ j : Fin t × Bool, j.1 ∈ setE L pos → coord j v ≠ none → coord j v = g j)

noncomputable def ordinary (E : Finset (Fin t)) (g : Fin t × Bool → Option Bool) :=
  E.filter (fun c => g (c,false) ≠ none ∧ g (c,true) ≠ none)

theorem memFixed {F : Finset (AV t (n/2))} {R p} : F ∈ fixedPiece n L pos R p ↔
    F ∈ alloc n L pos ∧ footP (setP L pos) F ⊆ R ∧
    ∀ v ∈ F, ∀ j : Fin t × Bool, j.1 ∈ setE L pos → coord j v ≠ none → coord j v = p j :=
  GLUAP.mem_filter' _ _ _

theorem link_as_fixed_piece [LinearOrder (AV t (n/2))]
    {s : Finset (AV t (n/2))} (hs : s ∈ alloc n L pos)
    (Z : Finset (absentCoords L pos s)) (g : absentCoords L pos s → Bool)
    {R : Finset (Fin t → Option Bool)} (hRs : footP (setP L pos) s ⊆ R) :
    ∃ p, s ∈ fixedPiece n L pos R p ∧
      flagLink L pos s Z g R = link (fixedPiece n L pos R p) s ∧
      (setE L pos).card ≤ (ordinary (setE L pos) p).card + Z.card := by
  classical
  letI : DecidableEq (AV t (n/2)) := LinearOrder.toDecidableEq
  let P := setP L pos
  let E := setE L pos
  let D := absentCoords L pos s
  have hf : IsAllocFace n L pos s := (Finset.mem_filter.mp hs).2
  obtain ⟨gX,hX⟩ := commonSigns s fX (fun u hu v hv hn => (hf.2 u hu v hv hn).2.2.2.2.2.1)
  obtain ⟨gY,hY⟩ := commonSigns s fY (fun u hu v hv hn => (hf.2 u hu v hv hn).2.2.2.2.2.2)
  let old (j : Fin t × Bool) := if j.2 then gY j.1 else gX j.1
  have holds (v) (hv : v ∈ s) (j) (hn : coord j v ≠ none) : coord j v = some (old j) := by
    cases hb : j.2 <;> simp [coord,old,hb] at hn ⊢ <;> first | exact hX _ hv _ hn | exact hY _ hv _ hn
  let p (j : Fin t × Bool) := if h : j ∈ D then
    (if (⟨j,h⟩ : D) ∈ Z then none else some (g ⟨j,h⟩)) else some (old j)
  have hD (j : Fin t × Bool) : j ∈ D ↔ j.1 ∈ E ∧ ∀ v ∈ s, coord j v = none := by
    simp [D,absentCoords,E]
  have hsign (v) (hv : v ∈ s) (j) (_ : j.1 ∈ E) (hn : coord j v ≠ none) : coord j v = p j := by
    have nj : j ∉ D := fun h => hn (((hD j).mp h).2 v hv)
    simpa [p,nj] using holds v hv j hn
  have hsp : s ∈ fixedPiece n L pos R p := by
    exact memFixed.mpr ⟨hs,hRs,hsign⟩
  refine ⟨p,hsp,?_,?_⟩
  · ext q
    have memq : q ∈ flagLink L pos s Z g R ↔ (q ∈ link (alloc n L pos) s ∧
        ∀ j : D, ∀ v ∈ q, coord j.val v = none ∨ (j ∉ Z ∧ coord j.val v = some (g j))) ∧ footP P q ⊆ R := by
      simp [flagLink,flagPart,chamberLink,chamber,D,P]
    rw [memq, Glue.mem_link_iff (Δ := fixedPiece n L pos R p)]
    constructor
    · rintro ⟨⟨hl,hch⟩,hfoot⟩
      obtain ⟨hqa,hdis,hus⟩ := Glue.mem_link_iff.mp hl
      have hu : IsAllocFace n L pos (q ∪ s) := (Finset.mem_filter.mp hus).2
      have hqsign (v) (hv : v ∈ q) (j) (hj : j.1 ∈ E) (hn : coord j v ≠ none) : coord j v = p j := by
        by_cases h : j ∈ D
        · obtain ⟨hz,hv'⟩ := (hch ⟨j,h⟩ v hv).resolve_left hn
          simpa [p,h,hz] using hv'
        · obtain ⟨w,hw,hnw⟩ : ∃ w ∈ s, coord j w ≠ none := by
            by_contra! hh; exact h ((hD j).mpr ⟨hj,hh⟩)
          have hne : v ≠ w := fun he => Finset.disjoint_left.mp hdis hv (he ▸ hw)
          have ha := (hu.2 v (Finset.mem_union_left _ hv) w (Finset.mem_union_right _ hw) hne).2.2.2.2.2
          have hvw : coord j v = coord j w := by
            cases hb : j.2 <;> simp [coord,hb] at hn hnw ⊢ <;> first | exact ha.1 _ hn hnw | exact ha.2 _ hn hnw
          exact hvw.trans (hsign w hw j hj hnw)
      have hfp : footP P (q ∪ s) ⊆ R := by
        intro x hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hv,hl⟩ := Finset.mem_filter.mp hv
        rcases Finset.mem_union.mp hv with h | h
        · exact hfoot (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨h,hl⟩,rfl⟩)
        · exact hRs (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨h,hl⟩,rfl⟩)
      exact ⟨memFixed.mpr ⟨hqa,hfoot,hqsign⟩,hdis,
        memFixed.mpr ⟨hus,hfp,fun v hv =>
          (Finset.mem_union.mp hv).elim (hqsign v) (hsign v)⟩⟩
    · rintro ⟨hqp,hd,hup⟩
      obtain ⟨hq,hqf,hqs⟩ := memFixed.mp hqp
      refine ⟨⟨Glue.mem_link_iff.mpr ⟨hq,hd,(memFixed.mp hup).1⟩,?_⟩,hqf⟩
      intro j v hv
      by_cases hn : coord j.val v = none
      · exact Or.inl hn
      · have hh := hqs v hv j.val ((hD _).mp j.property).1 hn
        by_cases hz : j ∈ Z
        · simp [p,j.property,hz] at hh; contradiction
        · exact Or.inr ⟨hz,by simpa [p,j.property,hz] using hh⟩
  · let bad := Z.image (fun j => j.val.1)
    have hboth : E ⊆ ordinary E p ∪ bad := by
      intro c hc
      by_cases h : c ∈ bad
      · exact Finset.mem_union_right _ h
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      have hh (b : Bool) : p (c,b) ≠ none := by
        dsimp [p]; split
        · rename_i hd
          simp [show (⟨(c,b),hd⟩ : D) ∉ Z from fun hm => h (Finset.mem_image.mpr ⟨_,hm,rfl⟩)]
        · simp
      exact ⟨hc,hh false,hh true⟩
    have := (Finset.card_le_card hboth).trans (Finset.card_union_le _ _)
    have hl : bad.card ≤ Z.card := Finset.card_image_le
    change E.card ≤ (ordinary E p).card + Z.card; omega

noncomputable def offset (L : Fin t → ℕ) (f : Fin t → Option Bool) := (wt L (dom f)+1)/2

theorem state_table (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {c : AST.MaxChainOn (setP L pos)} {R} (hR : R ⊆ chainStates c) :
    let D := R.image (offset L)
    0 ∉ D ∧ D.card = R.card ∧ ∃ odd : ℕ → Fin t → Option Bool,
      odd 0 = (fun _ => none) ∧ (∀ f ∈ R, odd (offset L f) = f) ∧
      (∀ d ∈ D, odd d ∈ R ∧ dom (odd d) ⊆ setP L pos ∧ wt L (dom (odd d))+1 = 2*d) ∧
      (∀ a ∈ insert 0 D, ∀ b ∈ insert 0 D, (dom (odd a) ⊆ dom (odd b) ↔ a ≤ b) ∧ Agree (odd a) (odd b)) := by
  classical
  intro D
  have memC {f} (hf : f ∈ R) : ∃ j, c.mem j = f := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hR hf); exact ⟨j,hj⟩
  have domMono {i j} (le : i ≤ j) : dom (c.mem i) ⊆ dom (c.mem j) := by
    intro k hk
    have hn : c.mem i k ≠ none := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(c.mono i j le k hn).symm ▸ hn⟩
  have parity (j) : wt L (dom (c.mem j)) % 2 = 1 := by
    rw [weightParity hM,Finset.inter_eq_left.mpr (show dom (c.mem j) ⊆ _ from c.dom_sub j)]
    change (AST.dom (c.mem j)).card % 2 = 1
    rw [c.card_dom]; omega
  have keyeq (j) : wt L (dom (c.mem j))+1 = 2*offset L (c.mem j) := by have := parity j; unfold offset; omega
  have mono : StrictMono (fun j => offset L (c.mem j)) := by
    intro i j hij
    have hd : dom (c.mem i) ⊂ dom (c.mem j) := Finset.ssubset_iff_subset_ne.mpr ⟨domMono hij.le,fun eq => by
      have hh := congrArg Finset.card eq
      change (AST.dom (c.mem i)).card = (AST.dom (c.mem j)).card at hh
      rw [c.card_dom,c.card_dom] at hh; have : i.val < j.val := hij; omega⟩
    change offset L (c.mem i) < offset L (c.mem j)
    have := wt_strict hT.1 hd; have := keyeq i; have := keyeq j; omega
  have positive {f} (hf : f ∈ R) : 0 < offset L f := by
    obtain ⟨j,rfl⟩ := memC hf; have := keyeq j; omega
  have inj : Set.InjOn (offset L) (R : Set (Fin t → Option Bool)) := by
    intro f hf g hg eq; obtain ⟨i,rfl⟩ := memC hf; obtain ⟨j,rfl⟩ := memC hg
    exact congrArg c.mem (mono.injective eq)
  have z : 0 ∉ D := by rintro h; obtain ⟨f,hf,e⟩ := Finset.mem_image.mp h; have := positive hf; omega
  let odd (d : ℕ) : Fin t → Option Bool := if h : ∃ f ∈ R, offset L f = d then h.choose else fun _ => none
  have recov (f) (hf : f ∈ R) : odd (offset L f) = f := by
    have h : ∃ g ∈ R, offset L g = offset L f := ⟨f,hf,rfl⟩
    simpa [odd,h] using inj h.choose_spec.1 hf h.choose_spec.2
  have zero : odd 0 = fun _ => none := by
    have hn : ¬∃ f ∈ R, offset L f = 0 := by rintro ⟨f,hf,h⟩; have := positive hf; omega
    simp [odd,hn]
  have rep {d} (hd : d ∈ D) : ∃ j, odd d = c.mem j ∧ offset L (c.mem j) = d ∧ c.mem j ∈ R := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hd; obtain ⟨j,rfl⟩ := memC hf
    exact ⟨j,recov _ hf,rfl,hf⟩
  refine ⟨z,Finset.card_image_of_injOn inj,odd,zero,recov,?_,?_⟩
  · intro d hd; obtain ⟨j,e,rfl,h⟩ := rep hd; rw [e]; exact ⟨h,c.dom_sub j,keyeq j⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [zero,dom,Agree]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · obtain ⟨i,ei,rfl,_⟩ := rep ha
      have hn : (dom (c.mem i)).Nonempty := Finset.card_pos.mp (by change 0 < (AST.dom (c.mem i)).card; rw [c.card_dom]; omega)
      simp [zero,dom,Agree,ei,show offset L (c.mem i) ≠ 0 by have := keyeq i; omega] at *
      obtain ⟨x,hx⟩ := hn; exact ⟨x,(Finset.mem_filter.mp hx).2⟩
    obtain ⟨i,ei,rfl,_⟩ := rep ha; obtain ⟨j,ej,rfl,_⟩ := rep hb
    rw [ei,ej]
    refine ⟨⟨fun h => ?_,fun h => domMono (mono.le_iff_le.mp h)⟩,?_⟩
    · have hh := Finset.card_le_card h
      change (AST.dom (c.mem i)).card ≤ (AST.dom (c.mem j)).card at hh
      rw [c.card_dom,c.card_dom] at hh
      apply mono.monotone; change i.val ≤ j.val; omega
    · intro x h1 h2; rcases le_total i j with h | h
      · exact (c.mono i j h x h1).symm
      · exact c.mono j i h x h2

open IntervalModel

set_option maxHeartbeats 1500000 in
theorem fixed_built (hT : ValidType n L pos) (hM : (setM L pos).card = 0)
    {c : AST.MaxChainOn (setP L pos)} {R} (hR : R ⊆ chainStates c) (p : Fin t × Bool → Option Bool) :
    Built (fixedPiece n L pos R p) ((ordinary (setE L pos) p).card + R.card) := by
  classical
  let E := setE L pos
  let P := setP L pos
  let O := ordinary E p
  let U := E.filter (fun i => p (i,false) ≠ none)
  let H := U\O
  let D := R.image (offset L)
  let B := n / 2
  let w (x : Fin t) := max 1 (L x / 2)
  have hw (x) : 0 < w x := by dsimp [w]; omega
  have hOU : O ⊆ U := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩
  have hUE : U ⊆ E := Finset.filter_subset _ _
  have hOE := hOU.trans hUE
  have hOH : Disjoint O H := Finset.disjoint_sdiff
  have hU : O ∪ H = U := Finset.union_sdiff_of_subset hOU
  have wtE {A : Finset (Fin t)} (h : A ⊆ E) : wt L A = 2*mass w A := by
    rw [wt,mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx; have he := (show IsE L pos x from (Finset.mem_filter.mp (h hx)).2).2
    have := hT.1 x; dsimp [w]; omega
  obtain ⟨hD,countD,odd,zero,read,member,order⟩ := state_table hT hM hR
  change 0 ∉ D at hD
  change D.card = R.card at countD
  have zd : dom (odd 0) = ∅ := by simp [zero,dom]
  have hDP {d} (hd : d ∈ insert 0 D) : dom (odd d) ⊆ P := by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp [zd]
    · exact (member d hd).2.1
  have halfroom {d} (hd : d ∈ D) : d + mass w U < B := by
    have hp := (member d hd).2.1
    have dis := disjoint_PE.mono hp hUE
    have room := weight_room hT hM (Finset.union_subset_union hp hUE)
    rw [show wt L (dom (odd d)∪U) = wt L (dom (odd d))+wt L U from Finset.sum_union dis,wtE hUE] at room
    have := (member d hd).2.2; have := hT.2.2.1; dsimp [B]; omega
  have hcap : capacity w O H D ≤ B := by
    by_cases e : D=∅
    · have room := weight_room hT hM (hOE.trans (Finset.subset_union_right (s₁ := P)))
      rw [wtE hOE] at room; simp only [capacity,e,if_true,B]; omega
    · have hh : D.sup id ∈ D := by simpa using Finset.sup_mem_of_nonempty (f := id) (Finset.nonempty_iff_ne_empty.mpr e)
      simpa [capacity,e,hU] using (halfroom hh).le
  let M := K w B O H D
  let okay (v : AV t B) := ValidVertex n L pos v ∧ (lo v = 0 → AST.restr P (fX v) ∈ R) ∧
    ∀ j : Fin t × Bool, j.1 ∈ E → coord j v ≠ none → coord j v = p j
  have piece {F} : F ∈ fixedPiece n L pos R p ↔ (∀ v ∈ F, okay v) ∧
      (F : Set (AV t B)).Pairwise Compatible := by
    rw [memFixed]
    simp only [alloc,Finset.mem_filter,Finset.mem_univ,true_and,IsAllocFace,footP,Finset.subset_iff,
      Finset.mem_image,Finset.mem_filter,okay,Set.Pairwise,Finset.mem_coe]
    constructor
    · rintro ⟨⟨h,pair⟩,foot,sign⟩
      exact ⟨fun v hv => ⟨h v hv,fun hl => foot ⟨v,⟨hv,hl⟩,rfl⟩,sign v hv⟩,pair⟩
    · rintro ⟨h,pair⟩
      exact ⟨⟨fun v hv => (h v hv).1,pair⟩,fun _ ⟨v,⟨hv,hl⟩,e⟩ => e ▸ (h v hv).2.1 hl, fun v hv => (h v hv).2.2⟩
  let oddOf (v : AV t B) := AST.restr P (fX v)
  let enc (v : AV t B) : Node (Fin t) := (lo v,offset L (oddOf v),prim v∩E)
  let X (x : Node (Fin t)) (i : Fin t) := if i ∈ labels x then p (i,false) else odd (state x) i
  let Y (x : Node (Fin t)) (i : Fin t) := if left x ≠ 0 ∧ i ∈ labels x then p (i,true) else none
  let dec (x : Node (Fin t)) : AV t B :=
    (⟨min (left x) (B+1),by omega⟩,⟨min (right w x) (B+1),by omega⟩,
      dom (odd (state x)) ∪ labels x, X x, Y x)
  have shape {x} (hx : Legal w B O H D x) :
      lo (dec x) = left x ∧ hi (dec x) = right w x ∧ state x ∈ insert 0 D ∧ labels x ⊆ U ∧
      (left x ≠ 0 → state x = 0 ∧ labels x ⊆ O) := by
    have wide := intervals_wide hw hD hx; have hr := hx.1
    refine ⟨min_eq_left (by omega),min_eq_left (by omega),?_,?_,?_⟩
    · rcases hx.2 with h | h
      · exact Finset.mem_insert_of_mem h.2.1
      · simp [h.2.1]
    · rcases hx.2 with h | h
      · exact hU ▸ h.2.2
      · exact h.2.2.2.trans hOU
    · intro hl; obtain h := hx.2.resolve_left (fun h => hl h.1); exact ⟨h.2.1,h.2.2.2⟩
  have model_ok {x} (hx : Legal w B O H D x) : okay (dec x) ∧ enc (dec x) = x := by
    obtain ⟨hl,hr,hd,hu,hb⟩ := shape hx
    have hP := hDP hd; have he := hu.trans hUE
    have dis := disjoint_PE.mono hP he
    let A := dom (odd (state x))
    have primx : prim (dec x) = A ∪ labels x := rfl
    have xx : dom (fX (dec x)) = A ∪ labels x := by
      ext i
      change (i ∈ dom (X x)) ↔ _
      by_cases h : i ∈ labels x
      · simp [dom,X,h,(Finset.mem_filter.mp (hu h)).2]
      · simp [A,dom,X,h]
    have ox : oddOf (dec x) = odd (state x) := by
      funext i; change (if i ∈ P then X x i else none) = _
      by_cases hp : i ∈ P
      · have hn : i ∉ labels x := fun hi => Finset.disjoint_left.mp disjoint_PE hp (he hi)
        simp [hp,X,hn]
      · have hn : odd (state x) i = none := by
          by_contra h; exact hp (hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        simp [hp,hn]
    have key : offset L (odd (state x)) = state x := by
      rcases Finset.mem_insert.mp hd with e | h
      · simp [e,offset,zd,wt]
      · have := (member _ h).2.2; unfold offset; omega
    have labelrec : (A∪labels x) ∩ E = labels x := by
      ext i; simp only [Finset.mem_inter,Finset.mem_union]
      have hh := Finset.disjoint_left.mp (disjoint_PE.mono_left hP)
      change (i ∈ dom (odd (state x)) ∨ _) ∧ _ ↔ _; grind
    refine ⟨?_,Prod.ext hl (Prod.ext (by change offset L (oddOf (dec x)) = _; rw [ox,key]) labelrec)⟩
    have wide := intervals_wide hw hD hx; have bnd := hx.1
    have room (hz : left x=0) : right w x < B := by
      have hh := hx.2.resolve_right (fun h => by have := h.1; omega)
      have hc := halfroom hh.2.1
      have hm : mass w (labels x) ≤ mass w U := Finset.sum_le_sum_of_subset hu
      unfold right; omega
    have hweight : wt L (prim (dec x)) + (if left x = 0 then 1 else 0) = 2*(right w x-left x) := by
      rw [primx,show wt L (A∪labels x) = wt L A + wt L (labels x) from Finset.sum_union dis,wtE he]
      unfold right; dsimp [A]
      split
      · rename_i h; have hh := hx.2.resolve_right (fun h' => by have := h'.1; omega)
        have := (member _ hh.2.1).2.2; omega
      · rename_i h; rw [(hb h).1,zd]; simp [wt]
    refine ⟨?_,fun hz => ?_,?_⟩
    · unfold ValidVertex
      rw [hl,hr]; refine ⟨⟨wide,by omega,by omega⟩,?_,?_,by rintro (h : right w x = B+1); omega,?_,?_,?_⟩
      · unfold cap; split <;> split at hweight <;> omega
      · intro hz; exact ⟨primx ▸ Finset.union_subset_union hP he,xx.trans primx.symm,by
          ext i; change i ∈ dom (Y x) ↔ _; simp [dom,Y,show left x = 0 from hz]⟩
      · rintro ⟨hz,_⟩; have nz : left x ≠ 0 := Nat.ne_of_gt hz
        have ae : A = ∅ := by simp [A,(hb nz).1,zd]
        rw [primx,ae,Finset.empty_union]
        refine ⟨he,by simpa [ae] using xx,?_⟩
        ext i; change i ∈ dom (Y x) ↔ _
        by_cases h : i ∈ labels x
        · simp [dom,Y,nz,h,(Finset.mem_filter.mp ((hb nz).2 h)).2.2]
        · simp [dom,Y,h]
      · rintro ⟨hz,hend⟩; have := room hz; omega
      · rintro ⟨_,hend⟩; omega
    · change oddOf (dec x) ∈ R
      have hz' := hl.symm.trans hz
      have h := hx.2.resolve_right (fun hh => by have := hh.1; omega)
      rw [ox]; exact (member _ h.2.1).1
    · rintro ⟨i,b⟩ hei; cases b
      · change X x i ≠ none → X x i = p _
        by_cases h : i ∈ labels x
        · simp [X,h]
        · have hn : odd (state x) i = none := by
            by_contra hn; exact Finset.disjoint_left.mp disjoint_PE (hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)) hei
          simp [X,h,hn]
      · change Y x i ≠ none → Y x i = p _
        unfold Y; split <;> simp
  have alloc_ok {v} (hv : okay v) : Legal w B O H D (enc v) ∧ dec (enc v) = v := by
    obtain ⟨valid,foot,sign⟩ := hv
    obtain ⟨bound,nspin,cases⟩ := openB_vertex hT hM valid
    have wide := valid.1.1
    have hX : dom (fX v) = prim v := by
      rcases cases with h | h
      · exact (valid.2.2.1 h.1).2.1
      · exact (valid.2.2.2.2.1 ⟨h.1,by omega⟩).2.1
    have hf : dom (oddOf v) = prim v ∩ P := by
      ext i; by_cases hp : i∈P <;> simp [oddOf,AST.restr,dom,hp,←hX]
    let T := prim v ∩ E
    have he : T ⊆ E := Finset.inter_subset_right
    have hprim : dom (oddOf v) ∪ T = prim v := by
      rw [hf]; ext i; simp only [T,Finset.mem_union,Finset.mem_inter]
      rcases cases with h | h
      · have sub := h.2.1; grind [Finset.mem_union]
      · have sub := h.2; grind
    have hxf {i} (hi : i ∈ prim v) : fX v i ≠ none := (Finset.mem_filter.mp (hX ▸ hi : i ∈ dom (fX v))).2
    have hxe {i} (hi : i ∈ T) : fX v i = p (i,false) := sign (i,false) (he hi) (hxf (Finset.mem_inter.mp hi).1)
    have hu : T ⊆ U := fun i hi => Finset.mem_filter.mpr ⟨he hi, (hxe hi) ▸ hxf (Finset.mem_inter.mp hi).1⟩
    have hblock (hn : lo v ≠ 0) : dom (fY v) = prim v ∧ oddOf v = (fun _ => none) ∧ T ⊆ O := by
      have bl := valid.2.2.2.2.1 ⟨by omega,by omega⟩
      refine ⟨bl.2.2,?_,?_⟩
      · funext i; by_contra h
        have hi : i ∈ dom (oddOf v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        rw [hf] at hi; exact Finset.disjoint_left.mp disjoint_PE (Finset.mem_inter.mp hi).2 (bl.1 (Finset.mem_inter.mp hi).1)
      · intro i hi
        have hn : fY v i ≠ none := (Finset.mem_filter.mp (bl.2.2 ▸ (Finset.mem_inter.mp hi).1 : i ∈ dom (fY v))).2
        have ey : fY v i = p (i,true) := sign (i,true) (he hi) hn
        exact Finset.mem_filter.mpr ⟨he hi,(Finset.mem_filter.mp (hu hi)).2,ey ▸ hn⟩
    have hrec : odd (offset L (oddOf v)) = oddOf v := by
      by_cases h : lo v=0
      · exact read _ (foot h)
      · simp [(hblock h).2.1,offset,dom,wt,zero]
    have wteq := valid.2.1
    have sum : wt L (prim v) = wt L (dom (oddOf v)) + 2*mass w T := by
      have hdP : dom (oddOf v) ⊆ P := hf ▸ Finset.inter_subset_right
      have hadd : wt L (dom (oddOf v) ∪ T) = wt L (dom (oddOf v)) + wt L T :=
        Finset.sum_union (disjoint_PE.mono hdP he)
      rw [hprim,wtE he] at hadd; exact hadd
    have hend : right w (enc v) = hi v := by
      change lo v + offset L (oddOf v) + mass w T = hi v
      by_cases h : lo v=0
      · simp [cap,h] at wteq
        have hw := (member _ (Finset.mem_image_of_mem (offset L) (foot h))).2.2
        change wt L (dom (odd (offset L (oddOf v))))+1 = 2*offset L (oddOf v) at hw
        rw [hrec] at hw; omega
      · have hh := (hblock h).2.1
        simp [cap,show 0 < lo v by omega,show hi v<n/2+1 by omega] at wteq
        have hz : wt L (dom (oddOf v)) = 0 := by simp [hh,dom,wt]
        rw [show offset L (oddOf v) = 0 by simp [offset,hz]]
        omega
    have leg : Legal w B O H D (enc v) := by
      refine ⟨hend ▸ bound,?_⟩
      by_cases h : lo v = 0
      · exact Or.inl ⟨h,Finset.mem_image_of_mem _ (foot h),hU ▸ hu⟩
      · obtain ⟨_,hf',ho⟩ := hblock h
        refine Or.inr ⟨by change 0 < lo v; omega,by change offset L (oddOf v)=0; simp [hf',offset,dom,wt],?_,ho⟩
        by_contra! er
        change T = ∅ at er
        have hz : wt L (dom (oddOf v)) = 0 := by simp [hf',dom,wt]
        have hm : mass w T = 0 := by simp [er,mass]
        simp [cap,show 0 < lo v by omega,show hi v<n/2+1 by omega] at wteq; omega
    refine ⟨leg,?_⟩
    obtain ⟨hl,hr,_,_,_⟩ := shape leg
    have ep : prim (dec (enc v)) = prim v := by change dom (odd (offset L (oddOf v))) ∪ T = _; rw [hrec,hprim]
    apply Prod.ext (Fin.ext hl) (Prod.ext (Fin.ext (hr.trans hend)) (Prod.ext ep (Prod.ext ?_ ?_)))
    · funext i
      change (if i ∈ T then p (i,false) else odd (offset L (oddOf v)) i) = fX v i
      rw [hrec]; by_cases hi : i ∈ T
      · simpa [hi] using (hxe hi).symm
      · simp only [if_neg hi,oddOf,AST.restr]; split
        · rfl
        · rename_i hp
          by_contra hn
          have hc : i ∈ dom (fX v) := Finset.mem_filter.mpr ⟨Finset.mem_univ i,Ne.symm hn⟩
          have hv' : i ∈ prim v := hX ▸ (hc : i ∈ dom (fX v))
          rw [←hprim,hf] at hv'; simp [hi,hp] at hv'
    · funext i
      change (if lo v ≠ 0 ∧ i ∈ T then p (i,true) else none) = fY v i
      split
      · rename_i h
        have hh := (hblock h.1).1
        have hy : fY v i ≠ none := (Finset.mem_filter.mp (hh ▸ (Finset.mem_inter.mp h.2).1 : i ∈ dom (fY v))).2
        exact (sign (i,true) (he h.2) hy).symm
      · rename_i h; by_contra hn
        have hy : i∈dom (fY v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hn⟩
        by_cases hz : lo v=0
        · rw [(valid.2.2.1 hz).2.2] at hy; simp at hy
        · have bl := valid.2.2.2.2.1 ⟨by omega,by omega⟩
          rw [bl.2.2] at hy; exact h ⟨hz,Finset.mem_inter.mpr ⟨hy,bl.1 hy⟩⟩
  have pair {x y} (hx : Legal w B O H D x) (hy : Legal w B O H D y) :
      Match w x y ↔ Compatible (dec x) (dec y) := by
    obtain ⟨lx,rx,dx,ux,bx⟩ := shape hx; obtain ⟨ly,ry,dy,uy,by'⟩ := shape hy
    have ex := ux.trans hUE; have ey := uy.trans hUE
    have px := hDP dx; have py := hDP dy
    have sub {a b} (da : state a ∈ insert 0 D) (db : state b ∈ insert 0 D)
        (ea : labels a ⊆ E) (eb : labels b ⊆ E) : prim (dec a) ⊆ prim (dec b) ↔ state a ≤ state b ∧ labels a ⊆ labels b := by
      change dom (odd (state a)) ∪ labels a ⊆ dom (odd (state b)) ∪ labels b ↔ _
      rw [←(order _ da _ db).1]
      have hd : Disjoint P E := disjoint_PE
      have pa := hDP da; have pb := hDP db
      constructor
      · intro h
        constructor
        · intro i hi
          exact (Finset.mem_union.mp (h (Finset.mem_union_left _ hi))).resolve_right
            (fun ei => Finset.disjoint_left.mp hd (pa hi) (eb ei))
        · intro i hi
          exact (Finset.mem_union.mp (h (Finset.mem_union_right _ hi))).resolve_left
            (fun pi => Finset.disjoint_left.mp hd (pb pi) (ea hi))
      · exact fun h => Finset.union_subset_union h.1 h.2
    have dis : Perp (left x) (right w x) (left y) (right w y) →
        (Disjoint (prim (dec x)) (prim (dec y)) ↔ Disjoint (labels x) (labels y)) := by
      intro hp
      change Disjoint (_ ∪ labels x) (_ ∪ labels y) ↔ _
      have de := disjoint_PE.mono px ey; have ed := (disjoint_PE.mono py ex).symm
      have h0 : left x ≠ 0 ∨ left y ≠ 0 := by rcases hp with h | h <;> omega
      rcases h0 with h | h
      · rw [(bx h).1,zd,Finset.empty_union]; simp [Finset.disjoint_union_right,ed]
      · rw [(by' h).1,zd,Finset.empty_union]; simp [Finset.disjoint_union_left,de]
    have signs : Agree (fX (dec x)) (fX (dec y)) ∧ Agree (fY (dec x)) (fY (dec y)) := by
      constructor
      · intro i
        change X x i ≠ none → X y i ≠ none → X x i = X y i
        have empty {d} (hd : d ∈ insert 0 D) (h : i ∈ E) : odd d i = none := by
          by_contra hn; exact Finset.disjoint_left.mp disjoint_PE (hDP hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)) h
        by_cases a : i ∈ labels x <;> by_cases b : i ∈ labels y
        · simp [X,a,b]
        · simp [X,a,b,empty dy (ex a)]
        · simp [X,a,b,empty dx (ey b)]
        · simpa [X,a,b] using (order _ dx _ dy).2 i
      · intro i; change Y x i ≠ none → Y y i ≠ none → Y x i = Y y i
        unfold Y; split <;> split <;> simp
    have wx := intervals_wide hw hD hx; have wy := intervals_wide hw hD hy
    simp only [Compatible,lx,ly,rx,ry,signs.1,signs.2,and_true,sub dx dy ex ey,sub dy dx ey ex]
    unfold Match Nest Lam AI.Sub
    unfold Perp at dis ⊢; simp only [ne_eq,Prod.mk.injEq]; grind only
  have Mleg {x} (hx : x ∈ verts M) : Legal w B O H D x := by
    obtain ⟨f,hf,hx⟩ := Finset.mem_biUnion.mp hx; exact (mem_K.mp hf).1 x hx
  have dinj : Set.InjOn dec (verts M : Set (Node (Fin t))) := by
    intro x hx y hy eq
    exact (model_ok (Mleg hx)).2.symm.trans ((congrArg enc eq).trans (model_ok (Mleg hy)).2)
  have same : fixedPiece n L pos R p = imageK dec M := by
    ext F; rw [piece, imageK,Finset.mem_image]
    constructor
    · rintro ⟨h,compat⟩
      refine ⟨F.image enc,mem_K.mpr ⟨?_,?_⟩,?_⟩
      · intro x hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx; exact (alloc_ok (h v hv)).1
      · intro x hx y hy hne
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨lu,ru⟩ := alloc_ok (h u hu); obtain ⟨lv,rv⟩ := alloc_ok (h v hv)
        apply (pair lu lv).mpr; rw [ru,rv]; exact compat hu hv (fun e => hne (congrArg enc e))
      · ext v; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x,⟨u,hu,rfl⟩,rfl⟩; rwa [(alloc_ok (h u hu)).2]
        · intro hv; exact ⟨_,⟨v,hv,rfl⟩,(alloc_ok (h v hv)).2⟩
    · rintro ⟨G,hG,rfl⟩; obtain ⟨leg,pairG⟩ := mem_K.mp hG
      constructor
      · intro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv; exact (model_ok (leg x hx)).1
      · intro u hu v hv hn; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu; obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
        exact (pair (leg x hx) (leg y hy)).mp (pairG hx hy (fun e => hn (congrArg dec e)))
  rw [same,←countD]
  exact (interval_built hw O H D hD hOH B hcap).image dec dinj

theorem vanishWith {V : Type} (d : DecidableEq V) [inst : LinearOrder V] [Fintype V]
    {K : Finset (Finset V)} {r} (hb : @Built V d K r) (s : Finset V) (hs : s ∈ K)
    (i : ℤ) (hi : i < (r : ℤ)-1-s.card) : Subsingleton (homology (link K s) i) := by
  have eq : d = inst.toDecidableEq := Subsingleton.elim _ _
  rw [eq] at hb
  exact hb.vanish s hs i hi

end HXOPENBCMAux

namespace HF20B

theorem unitProof_OPENBCM : UNIT_OPENBCM := by
  intro n t L pos inst hT hM hE
  by_cases h1 : AI.facetCard L pos = 1
  · exact HXOPENBCMAux.openB_rank_one hT hM h1
  refine ⟨HXOPENBCMAux.openB_cm_of_flag_links hT hM ?_, fun F hF => HXOPENBCMAux.openB_pure hT hM hF⟩
  intro s hs Z g c R hRc hRs i hi
  obtain ⟨p,hp,eq,hcard⟩ := HXOPENBCMAux.link_as_fixed_piece hs Z g hRs
  rw [eq]
  apply HXOPENBCMAux.vanishWith _ (HXOPENBCMAux.fixed_built hT hM hRc p) s hp i
  push_cast
  omega

end HF20B

namespace L57J

open F1 Classical

section Prelim

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem mem_dom {f : Fin t → Option Bool} {C : Fin t} : C ∈ AI.dom f ↔ f C ≠ none := by
  simp [AI.dom]

theorem dom_none : AI.dom (fun _ : Fin t => (none : Option Bool)) = ∅ := by
  simp [AI.dom]

theorem eq_none_of_dom {f : Fin t → Option Bool} (h : AI.dom f = ∅) : (fun _ => none) = f := by
  funext C
  by_contra hC
  have hm : C ∈ AI.dom f := mem_dom.2 (Ne.symm hC)
  rw [h] at hm
  simp at hm

theorem mem_setP {C : Fin t} : C ∈ AI.setP L pos ↔ pos C = true ∧ L C % 2 = 1 := by
  simp [AI.setP, AI.IsP]

theorem mem_setM {C : Fin t} : C ∈ AI.setM L pos ↔ pos C = false ∧ L C % 2 = 1 := by
  simp [AI.setM, AI.IsM]

theorem mem_setE {C : Fin t} : C ∈ AI.setE L pos ↔ pos C = true ∧ L C % 2 = 0 := by
  simp [AI.setE, AI.IsE]

theorem wt_sdiff {S S' : Finset (Fin t)} (h : S ⊆ S') : AI.wt L (S' \ S) + AI.wt L S = AI.wt L S' :=
  Finset.sum_sdiff h

theorem wt_pos (hL : ∀ C, 0 < L C) {S : Finset (Fin t)} (h : S.Nonempty) : 0 < AI.wt L S :=
  Finset.sum_pos (fun C _ => hL C) h

theorem wt_lt (hL : ∀ C, 0 < L C) {S S' : Finset (Fin t)} (h : S ⊂ S') : AI.wt L S < AI.wt L S' := by
  obtain ⟨C, hC', hC⟩ := Finset.exists_of_ssubset h
  exact Finset.sum_lt_sum_of_subset (Finset.ssubset_iff_subset_ne.1 h).1 hC' hC (hL C) (fun _ _ _ => Nat.zero_le _)

theorem nonempty_of_wt_pos {S : Finset (Fin t)} (h : 0 < AI.wt L S) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS] at h
    simp [AI.wt] at h
  · exact hS

theorem card_le_wt (hL : ∀ C, 0 < L C) (S : Finset (Fin t)) : S.card ≤ AI.wt L S := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun C _ => by have := hL C; omega)

theorem eq_singleton_of_wt_one (hL : ∀ C, 0 < L C) {T : Finset (Fin t)} (h : AI.wt L T = 1) :
    ∃ C, T = {C} ∧ L C = 1 := by
  have h1 : T.card ≤ 1 := by have := card_le_wt hL T; omega
  have h2 : T.Nonempty := nonempty_of_wt_pos (L := L) (by omega)
  have h3 : T.card = 1 := le_antisymm h1 (Finset.card_pos.2 h2)
  obtain ⟨C, hC⟩ := Finset.card_eq_one.1 h3
  refine ⟨C, hC, ?_⟩
  rw [hC] at h
  simpa [AI.wt] using h

theorem wt_mod_two (S : Finset (Fin t)) :
    AI.wt L S % 2 = (S.filter (fun C => L C % 2 = 1)).card % 2 := by
  refine Finset.induction_on S ?_ ?_
  · simp [AI.wt]
  · intro a s ha ih
    unfold AI.wt at ih ⊢
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : L a % 2 = 1
    · rw [if_pos hodd, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.1 hm).1)]
      omega
    · rw [if_neg hodd]
      omega

theorem wt_even_of_subset_E {S : Finset (Fin t)} (h : S ⊆ AI.setE L pos) : AI.wt L S % 2 = 0 := by
  have hm := wt_mod_two (L := L) S
  have he : S.filter (fun C => L C % 2 = 1) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro C hC hodd
    have := (mem_setE.1 (h hC)).2
    omega
  rw [he, Finset.card_empty] at hm
  omega

theorem compl_singleton (hT : AI.ValidType n L pos) {S : Finset (Fin t)} (hw : AI.wt L S = n - 1) :
    ∃ C₀, (∀ C, C ∉ S ↔ C = C₀) ∧ L C₀ = 1 := by
  obtain ⟨hL, h4, _, hsum, _⟩ := hT
  have hs := wt_sdiff (L := L) (Finset.subset_univ S)
  have h1 : AI.wt L (Finset.univ \ S) = 1 := by omega
  obtain ⟨C₀, hC, hL1⟩ := eq_singleton_of_wt_one hL h1
  refine ⟨C₀, fun C => ?_, hL1⟩
  have hiff : C ∈ Finset.univ \ S ↔ C ∈ ({C₀} : Finset (Fin t)) := by rw [hC]
  simpa using hiff

theorem left_spin (hT : AI.ValidType n L pos) {S : Finset (Fin t)} (hsub : S ⊆ AI.setP L pos ∪ AI.setE L pos)
    (hw : AI.wt L S = n - 1) : AI.setN L pos = ∅ ∧ ∃ C₀, AI.setM L pos = {C₀} ∧ L C₀ = 1 := by
  obtain ⟨C₀, hC, hL1⟩ := compl_singleton hT hw
  have hneg : ∀ C, pos C = false → C = C₀ := by
    intro C hp
    apply (hC C).1
    intro hS
    have hm := hsub hS
    rw [Finset.mem_union, mem_setP, mem_setE] at hm
    rcases hm with ⟨h3, _⟩ | ⟨h3, _⟩
    · rw [hp] at h3; exact absurd h3 (by decide)
    · rw [hp] at h3; exact absurd h3 (by decide)
  have hN : AI.setN L pos = ∅ := by
    unfold AI.setN
    apply Finset.filter_eq_empty_iff.2
    intro C _ hNC
    have hCC := hneg C hNC.1
    have h2 := hNC.2
    rw [hCC] at h2
    omega
  have hM : AI.setM L pos ⊆ {C₀} := by
    intro C hC'
    rw [Finset.mem_singleton]
    exact hneg C (mem_setM.1 hC').1
  have hodd := hT.2.2.2.2
  rw [hN, Finset.card_empty] at hodd
  rcases Finset.subset_singleton_iff.1 hM with h | h
  · rw [h, Finset.card_empty] at hodd
    omega
  · exact ⟨hN, C₀, h, hL1⟩

theorem right_spin (hT : AI.ValidType n L pos) {S : Finset (Fin t)} (hsub : S ⊆ AI.setM L pos ∪ AI.setE L pos)
    (hodd : AI.wt L S % 2 = 1) (hw : AI.wt L S = n - 1) :
    AI.setN L pos = ∅ ∧ ∃ C₀, AI.setP L pos = {C₀} ∧ L C₀ = 1 := by
  obtain ⟨C₀, hC, hL1⟩ := compl_singleton hT hw
  have hC₀ : C₀ ∉ S := (hC C₀).2 rfl
  have hN : AI.setN L pos = ∅ := by
    unfold AI.setN
    apply Finset.filter_eq_empty_iff.2
    intro C _ hNC
    have h1 : pos C = false := hNC.1
    have h2 : L C % 2 = 0 := hNC.2
    have hCC : C = C₀ := by
      apply (hC C).1
      intro hS
      have hm := hsub hS
      rw [Finset.mem_union, mem_setM, mem_setE] at hm
      rcases hm with ⟨_, h3⟩ | ⟨h3, _⟩
      · omega
      · rw [h1] at h3; exact absurd h3 (by decide)
    rw [hCC] at h2
    omega
  have hPout : ∀ C, pos C = true → L C % 2 = 1 → C = C₀ := by
    intro C hp ho
    apply (hC C).1
    intro hS
    have hm := hsub hS
    rw [Finset.mem_union, mem_setM, mem_setE] at hm
    rcases hm with ⟨h3, _⟩ | ⟨_, h3⟩
    · rw [hp] at h3; exact absurd h3 (by decide)
    · omega
  have hpos : pos C₀ = true := by
    by_contra hp
    have hp' : pos C₀ = false := by simpa using hp
    have hMeq : AI.setM L pos = insert C₀ (S.filter (fun C => L C % 2 = 1)) := by
      ext C
      rw [mem_setM, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨_, ho⟩
        by_cases hS : C ∈ S
        · exact Or.inr ⟨hS, ho⟩
        · exact Or.inl ((hC C).1 hS)
      · rintro (hCC | ⟨hS, ho⟩)
        · rw [hCC]; exact ⟨hp', by omega⟩
        · have hm := hsub hS
          rw [Finset.mem_union, mem_setM, mem_setE] at hm
          rcases hm with hm | ⟨_, h3⟩
          · exact hm
          · omega
    have hcard : (insert C₀ (S.filter (fun C => L C % 2 = 1))).card = (S.filter (fun C => L C % 2 = 1)).card + 1 :=
      Finset.card_insert_of_notMem (fun hm => hC₀ (Finset.mem_filter.1 hm).1)
    have hpar := wt_mod_two (L := L) S
    have hodd' := hT.2.2.2.2
    rw [hN, hMeq, hcard, Finset.card_empty] at hodd'
    omega
  have hP : AI.setP L pos = {C₀} := by
    have hsub1 : AI.setP L pos ⊆ {C₀} := by
      intro C hC'
      rw [Finset.mem_singleton]
      exact hPout C (mem_setP.1 hC').1 (mem_setP.1 hC').2
    rcases Finset.subset_singleton_iff.1 hsub1 with h | h
    · have hmem : C₀ ∈ AI.setP L pos := mem_setP.2 ⟨hpos, by omega⟩
      rw [h] at hmem
      simp at hmem
    · exact h
  exact ⟨hN, C₀, hP, hL1⟩

theorem av_ext {m : ℕ} {v u : AI.AV t m} (h1 : AI.lo v = AI.lo u) (h2 : AI.hi v = AI.hi u)
    (h3 : AI.prim v = AI.prim u) (h4 : AI.fX v = AI.fX u) (h5 : AI.fY v = AI.fY u) : v = u := by
  obtain ⟨a, b, S, f, g⟩ := v
  obtain ⟨a', b', S', f', g'⟩ := u
  have ha : a = a' := Fin.ext h1
  have hb : b = b' := Fin.ext h2
  change S = S' at h3
  change f = f' at h4
  change g = g' at h5
  subst ha hb h3 h4 h5
  rfl

end Prelim

section Shapes

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem left_shape (hT : AI.ValidType n L pos) {S : Finset (Fin t)} {f : Fin t → Option Bool}
    (h : IsLeftLabel n L pos S f) :
    AI.lo (lam n L (Sum.inl (S, f))) = 0 ∧ AI.hi (lam n L (Sum.inl (S, f))) = leftIdx L S ∧
    AI.prim (lam n L (Sum.inl (S, f))) = S ∧ AI.fX (lam n L (Sum.inl (S, f))) = f ∧
    AI.fY (lam n L (Sum.inl (S, f))) = (fun _ => none) ∧
    1 ≤ leftIdx L S ∧ leftIdx L S ≤ n / 2 ∧ AI.wt L S + 1 = 2 * leftIdx L S := by
  obtain ⟨hL, h4, h2, _, _⟩ := hT
  obtain ⟨hne, hle, _, hodd, _⟩ := h
  have hw := wt_pos hL hne
  have i1 : 1 ≤ leftIdx L S := by unfold leftIdx; omega
  have i2 : leftIdx L S ≤ n / 2 := by unfold leftIdx; omega
  have i3 : AI.wt L S + 1 = 2 * leftIdx L S := by unfold leftIdx; omega
  refine ⟨?_, ?_, rfl, rfl, rfl, i1, i2, i3⟩
  · show min 0 (n / 2 + 1) = 0
    exact Nat.min_eq_left (Nat.zero_le _)
  · show min (leftIdx L S) (n / 2 + 1) = leftIdx L S
    exact Nat.min_eq_left (by omega)

theorem right_shape (hT : AI.ValidType n L pos) {S : Finset (Fin t)} {g : Fin t → Option Bool}
    (h : IsRightLabel n L pos S g) :
    AI.lo (lam n L (Sum.inr (Sum.inl (S, g)))) = rightIdx n L S ∧
    AI.hi (lam n L (Sum.inr (Sum.inl (S, g)))) = n / 2 + 1 ∧
    AI.prim (lam n L (Sum.inr (Sum.inl (S, g)))) = S ∧
    AI.fX (lam n L (Sum.inr (Sum.inl (S, g)))) = (fun _ => none) ∧
    AI.fY (lam n L (Sum.inr (Sum.inl (S, g)))) = g ∧
    1 ≤ rightIdx n L S ∧ rightIdx n L S ≤ n / 2 ∧ AI.wt L S + 1 + 2 * rightIdx n L S = 2 * (n / 2) + 2 := by
  obtain ⟨hL, h4, h2, _, _⟩ := hT
  obtain ⟨hne, hle, _, hodd, _⟩ := h
  have hw := wt_pos hL hne
  have j1 : 1 ≤ rightIdx n L S := by unfold rightIdx; omega
  have j2 : rightIdx n L S ≤ n / 2 := by unfold rightIdx; omega
  have j3 : AI.wt L S + 1 + 2 * rightIdx n L S = 2 * (n / 2) + 2 := by unfold rightIdx; omega
  refine ⟨?_, ?_, rfl, rfl, rfl, j1, j2, j3⟩
  · show min (rightIdx n L S) (n / 2 + 1) = rightIdx n L S
    exact Nat.min_eq_left (by omega)
  · show min (n / 2 + 1) (n / 2 + 1) = n / 2 + 1
    exact Nat.min_self _

theorem mixed_shape (hT : AI.ValidType n L pos) {S : Finset (Fin t)} {f g : Fin t → Option Bool}
    {a b : Fin (n / 2)} (h : IsMixedLabel n L pos S f g a b) :
    AI.lo (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) = a ∧
    AI.hi (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) = (b : ℕ) + 1 ∧
    AI.prim (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) = S ∧
    AI.fX (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) = f ∧
    AI.fY (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) = g ∧
    1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ b ∧ (b : ℕ) + 1 ≤ n / 2 ∧ AI.wt L S = 2 * ((b : ℕ) + 1 - a) := by
  obtain ⟨hne, hsub, _, _, ha1, hab, _, hw⟩ := h
  have hb := b.isLt
  have hev := wt_even_of_subset_E hsub
  refine ⟨?_, ?_, rfl, rfl, rfl, ha1, hab, by omega, by omega⟩
  · show min (a : ℕ) (n / 2 + 1) = a
    exact Nat.min_eq_left (by omega)
  · show min ((b : ℕ) + 1) (n / 2 + 1) = (b : ℕ) + 1
    exact Nat.min_eq_left (by omega)

end Shapes

section Valid

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem left_valid (hT : AI.ValidType n L pos) {S : Finset (Fin t)} {f : Fin t → Option Bool}
    (h : IsLeftLabel n L pos S f) : AI.ValidVertex n L pos (lam n L (Sum.inl (S, f))) := by
  obtain ⟨e1, e2, e3, e4, e5, i1, i2, i3⟩ := left_shape hT h
  have hn := hT.2.2.1
  have h4 := hT.2.1
  obtain ⟨_, _, hsub, _, hdom⟩ := h
  unfold AI.ValidVertex
  rw [e1, e2, e3, e4, e5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AI.IsInterval; omega
  · unfold AI.cap; rw [if_neg (by omega)]; omega
  · intro _; exact ⟨hsub, hdom, dom_none⟩
  · intro hr; unfold AI.IsRight at hr; omega
  · intro hb; unfold AI.IsBlock at hb; omega
  · intro hs; unfold AI.IsLeftSpin at hs
    exact left_spin hT hsub (by omega)
  · intro hs; unfold AI.IsRightSpin at hs; omega

theorem right_valid (hT : AI.ValidType n L pos) {S : Finset (Fin t)} {g : Fin t → Option Bool}
    (h : IsRightLabel n L pos S g) : AI.ValidVertex n L pos (lam n L (Sum.inr (Sum.inl (S, g)))) := by
  obtain ⟨e1, e2, e3, e4, e5, j1, j2, j3⟩ := right_shape hT h
  have hn := hT.2.2.1
  have h4 := hT.2.1
  obtain ⟨_, _, hsub, hodd, hdom⟩ := h
  unfold AI.ValidVertex
  rw [e1, e2, e3, e4, e5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AI.IsInterval; omega
  · unfold AI.cap; rw [if_neg (by omega)]; omega
  · intro hl; unfold AI.IsLeft at hl; omega
  · intro _; exact ⟨hsub, dom_none, hdom⟩
  · intro hb; unfold AI.IsBlock at hb; omega
  · intro hs; unfold AI.IsLeftSpin at hs; omega
  · intro hs; unfold AI.IsRightSpin at hs
    exact right_spin hT hsub hodd (by omega)

theorem mixed_valid (hT : AI.ValidType n L pos) {S : Finset (Fin t)} {f g : Fin t → Option Bool}
    {a b : Fin (n / 2)} (h : IsMixedLabel n L pos S f g a b) :
    AI.ValidVertex n L pos (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) := by
  obtain ⟨e1, e2, e3, e4, e5, k1, k2, k3, k4⟩ := mixed_shape hT h
  obtain ⟨_, hsub, hdf, hdg, _⟩ := h
  unfold AI.ValidVertex
  rw [e1, e2, e3, e4, e5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AI.IsInterval; omega
  · unfold AI.cap; rw [if_pos (by omega)]; omega
  · intro hl; unfold AI.IsLeft at hl; omega
  · intro hr; unfold AI.IsRight at hr; omega
  · intro _; exact ⟨hsub, hdf, hdg⟩
  · intro hs; unfold AI.IsLeftSpin at hs; omega
  · intro hs; unfold AI.IsRightSpin at hs; omega

theorem lam_valid (hT : AI.ValidType n L pos) (x : Lab t n) (hx : IsLabel n L pos x) :
    AI.ValidVertex n L pos (lam n L x) := by
  rcases x with ⟨S, f⟩ | ⟨S, g⟩ | ⟨S, f, g, a, b⟩
  · exact left_valid hT hx
  · exact right_valid hT hx
  · exact mixed_valid hT hx

end Valid

section Bij

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem lam_inj (hT : AI.ValidType n L pos) (x y : Lab t n) (hx : IsLabel n L pos x) (hy : IsLabel n L pos y)
    (h : lam n L x = lam n L y) : x = y := by
  have h1 := congrArg AI.lo h
  have h2 := congrArg AI.hi h
  have h3 := congrArg AI.prim h
  have h4 := congrArg AI.fX h
  have h5 := congrArg AI.fY h
  rcases x with ⟨S, f⟩ | ⟨S, g⟩ | ⟨S, f, g, a, b⟩ <;>
    rcases y with ⟨S', f'⟩ | ⟨S', g'⟩ | ⟨S', f', g', c, d⟩
  · obtain ⟨_, _, e3, e4, _⟩ := left_shape hT hx
    obtain ⟨_, _, e3', e4', _⟩ := left_shape hT hy
    rw [e3, e3'] at h3
    rw [e4, e4'] at h4
    subst h3 h4
    rfl
  · obtain ⟨e1, _⟩ := left_shape hT hx
    obtain ⟨e1', _, _, _, _, j1, _⟩ := right_shape hT hy
    rw [e1, e1'] at h1
    omega
  · obtain ⟨e1, _⟩ := left_shape hT hx
    obtain ⟨e1', _, _, _, _, k1, _⟩ := mixed_shape hT hy
    rw [e1, e1'] at h1
    omega
  · obtain ⟨e1, _, _, _, _, j1, _⟩ := right_shape hT hx
    obtain ⟨e1', _⟩ := left_shape hT hy
    rw [e1, e1'] at h1
    omega
  · obtain ⟨_, _, e3, _, e5, _⟩ := right_shape hT hx
    obtain ⟨_, _, e3', _, e5', _⟩ := right_shape hT hy
    rw [e3, e3'] at h3
    rw [e5, e5'] at h5
    subst h3 h5
    rfl
  · obtain ⟨_, e2, _⟩ := right_shape hT hx
    obtain ⟨_, e2', _, _, _, _, _, k3, _⟩ := mixed_shape hT hy
    rw [e2, e2'] at h2
    omega
  · obtain ⟨e1, _, _, _, _, k1, _⟩ := mixed_shape hT hx
    obtain ⟨e1', _⟩ := left_shape hT hy
    rw [e1, e1'] at h1
    omega
  · obtain ⟨_, e2, _, _, _, _, _, k3, _⟩ := mixed_shape hT hx
    obtain ⟨_, e2', _⟩ := right_shape hT hy
    rw [e2, e2'] at h2
    omega
  · obtain ⟨e1, e2, e3, e4, e5, _⟩ := mixed_shape hT hx
    obtain ⟨e1', e2', e3', e4', e5', _⟩ := mixed_shape hT hy
    rw [e1, e1'] at h1
    rw [e2, e2'] at h2
    rw [e3, e3'] at h3
    rw [e4, e4'] at h4
    rw [e5, e5'] at h5
    have hac : a = c := Fin.ext h1
    have hbd : b = d := Fin.ext (by omega)
    subst h3 h4 h5 hac hbd
    rfl

theorem lam_surj (hT : AI.ValidType n L pos) (v : AI.AV t (n / 2)) (hv : AI.ValidVertex n L pos v) :
    ∃ x : Lab t n, IsLabel n L pos x ∧ lam n L x = v := by
  have hn := hT.2.2.1
  have h4 := hT.2.1
  obtain ⟨hI, hcap, hLft, hRgt, hBlk, _, _⟩ := hv
  unfold AI.IsInterval at hI
  unfold AI.cap at hcap
  by_cases h0 : AI.lo v = 0
  · obtain ⟨hsub, hdX, hdY⟩ := hLft h0
    rw [if_neg (by omega)] at hcap
    have hw : 0 < AI.wt L (AI.prim v) := by omega
    refine ⟨Sum.inl (AI.prim v, AI.fX v), ⟨nonempty_of_wt_pos hw, by omega, hsub, by omega, hdX⟩, ?_⟩
    apply av_ext
    · show min 0 (n / 2 + 1) = AI.lo v
      rw [Nat.min_eq_left (Nat.zero_le _)]
      omega
    · show min (leftIdx L (AI.prim v)) (n / 2 + 1) = AI.hi v
      unfold leftIdx
      rw [Nat.min_eq_left (by omega)]
      omega
    · rfl
    · rfl
    · exact eq_none_of_dom hdY
  · by_cases hm : AI.hi v = n / 2 + 1
    · obtain ⟨hsub, hdX, hdY⟩ := hRgt hm
      rw [if_neg (by omega)] at hcap
      have hw : 0 < AI.wt L (AI.prim v) := by omega
      refine ⟨Sum.inr (Sum.inl (AI.prim v, AI.fY v)), ⟨nonempty_of_wt_pos hw, by omega, hsub, by omega, hdY⟩, ?_⟩
      apply av_ext
      · show min (rightIdx n L (AI.prim v)) (n / 2 + 1) = AI.lo v
        unfold rightIdx
        rw [Nat.min_eq_left (by omega)]
        omega
      · show min (n / 2 + 1) (n / 2 + 1) = AI.hi v
        rw [Nat.min_self]
        omega
      · rfl
      · exact eq_none_of_dom hdX
      · rfl
    · obtain ⟨hsub, hdX, hdY⟩ := hBlk ⟨by omega, by omega⟩
      rw [if_pos ⟨by omega, by omega⟩] at hcap
      have hw : 0 < AI.wt L (AI.prim v) := by omega
      have hev := wt_even_of_subset_E hsub
      refine ⟨Sum.inr (Sum.inr (AI.prim v, AI.fX v, AI.fY v, ⟨AI.lo v, by omega⟩, ⟨AI.hi v - 1, by omega⟩)),
        ⟨nonempty_of_wt_pos hw, hsub, hdX, hdY, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show 1 ≤ AI.lo v
        omega
      · show AI.lo v ≤ AI.hi v - 1
        omega
      · show AI.hi v - 1 ≤ n / 2 - 1
        omega
      · show AI.hi v - 1 - AI.lo v + 1 = AI.wt L (AI.prim v) / 2
        omega
      · apply av_ext
        · show min (AI.lo v) (n / 2 + 1) = AI.lo v
          exact Nat.min_eq_left (by omega)
        · show min (AI.hi v - 1 + 1) (n / 2 + 1) = AI.hi v
          rw [Nat.min_eq_left (by omega)]
          omega
        · rfl
        · rfl
        · rfl

end Bij

section Compat

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem compatible_comm {m : ℕ} {v u : AI.AV t m} : AI.Compatible v u ↔ AI.Compatible u v := by
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨Ne.symm h1, by omega, fun hp => (h3 (by omega)).symm, h5, h4, fun C a b => (h6 C b a).symm,
      fun C a b => (h7 C b a).symm⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨Ne.symm h1, by omega, fun hp => (h3 (by omega)).symm, h5, h4, fun C a b => (h6 C b a).symm,
      fun C a b => (h7 C b a).symm⟩

theorem cLL (hT : AI.ValidType n L pos) {S S' : Finset (Fin t)} {f f' : Fin t → Option Bool}
    (h : IsLeftLabel n L pos S f) (h' : IsLeftLabel n L pos S' f') :
    LabCompat n L (Sum.inl (S, f)) (Sum.inl (S', f')) ↔
      AI.Compatible (lam n L (Sum.inl (S, f))) (lam n L (Sum.inl (S', f'))) := by
  obtain ⟨e1, e2, e3, e4, e5, i1, i2, i3⟩ := left_shape hT h
  obtain ⟨e1', e2', e3', e4', e5', i1', i2', i3'⟩ := left_shape hT h'
  have hL := hT.1
  have hd : AI.dom f = S := h.2.2.2.2
  have hd' : AI.dom f' = S' := h'.2.2.2.2
  simp only [LabCompat]
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  rw [e1, e2, e3, e4, e5, e1', e2', e3', e4', e5']
  constructor
  · rintro (⟨hss, hsg⟩ | ⟨hss, hsg⟩)
    · have hw := wt_lt hL hss
      refine ⟨fun he => ?_, by omega, fun hp => by omega, fun _ => (Finset.ssubset_iff_subset_ne.1 hss).1,
        fun hs => by omega, fun C h1 _ => ?_, fun C h1 _ => (h1 rfl).elim⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S := by rw [← hd]; exact mem_dom.2 h1
        exact (hsg C hC).symm
    · have hw := wt_lt hL hss
      refine ⟨fun he => ?_, by omega, fun hp => by omega, fun hs => by omega,
        fun _ => (Finset.ssubset_iff_subset_ne.1 hss).1, fun C _ h2 => ?_, fun C h1 _ => (h1 rfl).elim⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S' := by rw [← hd']; exact mem_dom.2 h2
        exact hsg C hC
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hne : leftIdx L S ≠ leftIdx L S' := fun he => h1 (by rw [he])
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : S ⊆ S' := h4 ⟨le_refl 0, le_of_lt hlt⟩
      have hneq : S ≠ S' := fun he => hne (by rw [he])
      refine Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩, fun C hC => ?_⟩
      have hf : f C ≠ none := mem_dom.1 (by rw [hd]; exact hC)
      have hf' : f' C ≠ none := mem_dom.1 (by rw [hd']; exact hsub hC)
      exact (h6 C hf hf').symm
    · have hsub : S' ⊆ S := h5 ⟨le_refl 0, le_of_lt hlt⟩
      have hneq : S' ≠ S := fun he => hne (by rw [he])
      refine Or.inr ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩, fun C hC => ?_⟩
      have hf : f C ≠ none := mem_dom.1 (by rw [hd]; exact hsub hC)
      have hf' : f' C ≠ none := mem_dom.1 (by rw [hd']; exact hC)
      exact h6 C hf hf'

theorem cRR (hT : AI.ValidType n L pos) {S S' : Finset (Fin t)} {g g' : Fin t → Option Bool}
    (h : IsRightLabel n L pos S g) (h' : IsRightLabel n L pos S' g') :
    LabCompat n L (Sum.inr (Sum.inl (S, g))) (Sum.inr (Sum.inl (S', g'))) ↔
      AI.Compatible (lam n L (Sum.inr (Sum.inl (S, g)))) (lam n L (Sum.inr (Sum.inl (S', g')))) := by
  obtain ⟨e1, e2, e3, e4, e5, j1, j2, j3⟩ := right_shape hT h
  obtain ⟨e1', e2', e3', e4', e5', j1', j2', j3'⟩ := right_shape hT h'
  have hL := hT.1
  have hd : AI.dom g = S := h.2.2.2.2
  have hd' : AI.dom g' = S' := h'.2.2.2.2
  simp only [LabCompat]
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  rw [e1, e2, e3, e4, e5, e1', e2', e3', e4', e5']
  constructor
  · rintro (⟨hss, hsg⟩ | ⟨hss, hsg⟩)
    · have hw := wt_lt hL hss
      refine ⟨fun he => ?_, by omega, fun hp => by omega, fun _ => (Finset.ssubset_iff_subset_ne.1 hss).1,
        fun hs => by omega, fun C h1 _ => (h1 rfl).elim, fun C h1 _ => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S := by rw [← hd]; exact mem_dom.2 h1
        exact (hsg C hC).symm
    · have hw := wt_lt hL hss
      refine ⟨fun he => ?_, by omega, fun hp => by omega, fun hs => by omega,
        fun _ => (Finset.ssubset_iff_subset_ne.1 hss).1, fun C h1 _ => (h1 rfl).elim, fun C _ h2 => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S' := by rw [← hd']; exact mem_dom.2 h2
        exact hsg C hC
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hne : rightIdx n L S ≠ rightIdx n L S' := fun he => h1 (by rw [he])
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : S' ⊆ S := h5 ⟨le_of_lt hlt, le_refl _⟩
      have hneq : S' ≠ S := fun he => hne (by rw [he])
      refine Or.inr ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩, fun C hC => ?_⟩
      have hf : g C ≠ none := mem_dom.1 (by rw [hd]; exact hsub hC)
      have hf' : g' C ≠ none := mem_dom.1 (by rw [hd']; exact hC)
      exact h7 C hf hf'
    · have hsub : S ⊆ S' := h4 ⟨le_of_lt hlt, le_refl _⟩
      have hneq : S ≠ S' := fun he => hne (by rw [he])
      refine Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩, fun C hC => ?_⟩
      have hf : g C ≠ none := mem_dom.1 (by rw [hd]; exact hC)
      have hf' : g' C ≠ none := mem_dom.1 (by rw [hd']; exact hsub hC)
      exact (h7 C hf hf').symm

theorem cMM (hT : AI.ValidType n L pos) {S S' : Finset (Fin t)} {f g f' g' : Fin t → Option Bool}
    {a b c d : Fin (n / 2)} (h : IsMixedLabel n L pos S f g a b) (h' : IsMixedLabel n L pos S' f' g' c d) :
    LabCompat n L (Sum.inr (Sum.inr (S, f, g, a, b))) (Sum.inr (Sum.inr (S', f', g', c, d))) ↔
      AI.Compatible (lam n L (Sum.inr (Sum.inr (S, f, g, a, b)))) (lam n L (Sum.inr (Sum.inr (S', f', g', c, d)))) := by
  obtain ⟨e1, e2, e3, e4, e5, k1, k2, k3, k4⟩ := mixed_shape hT h
  obtain ⟨e1', e2', e3', e4', e5', k1', k2', k3', k4'⟩ := mixed_shape hT h'
  have hL := hT.1
  have hdf : AI.dom f = S := h.2.2.1
  have hdg : AI.dom g = S := h.2.2.2.1
  have hdf' : AI.dom f' = S' := h'.2.2.1
  have hdg' : AI.dom g' = S' := h'.2.2.2.1
  simp only [LabCompat]
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  rw [e1, e2, e3, e4, e5, e1', e2', e3', e4', e5']
  constructor
  · rintro (⟨hss, hca, hbd, hab, hsg⟩ | ⟨hss, hac, hdb, hab, hsg⟩ | ⟨hdis, k, hk⟩)
    · have hw := wt_lt hL hss
      have hne : ¬ ((a : ℕ) = c ∧ (b : ℕ) = d) := fun ⟨p1, p2⟩ => hab (by rw [Fin.ext p1, Fin.ext p2])
      refine ⟨fun he => ?_, by omega, fun hp => by omega, fun _ => (Finset.ssubset_iff_subset_ne.1 hss).1,
        fun hs => by omega, fun C h1 _ => ?_, fun C h1 _ => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S := by rw [← hdf]; exact mem_dom.2 h1
        exact (hsg C hC).1.symm
      · have hC : C ∈ S := by rw [← hdg]; exact mem_dom.2 h1
        exact (hsg C hC).2.symm
    · have hw := wt_lt hL hss
      have hne : ¬ ((a : ℕ) = c ∧ (b : ℕ) = d) := fun ⟨p1, p2⟩ => hab (by rw [Fin.ext p1, Fin.ext p2])
      refine ⟨fun he => ?_, by omega, fun hp => by omega, fun hs => by omega,
        fun _ => (Finset.ssubset_iff_subset_ne.1 hss).1, fun C _ h2 => ?_, fun C _ h2 => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S' := by rw [← hdf']; exact mem_dom.2 h2
        exact (hsg C hC).1
      · have hC : C ∈ S' := by rw [← hdg']; exact mem_dom.2 h2
        exact (hsg C hC).2
    · refine ⟨fun he => ?_, by omega, fun _ => hdis, fun hs => by omega, fun hs => by omega,
        fun C h1 h2 => ?_, fun C h1 h2 => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S := by rw [← hdf]; exact mem_dom.2 h1
        have hC' : C ∈ S' := by rw [← hdf']; exact mem_dom.2 h2
        exact absurd hC' (Finset.disjoint_left.1 hdis hC)
      · have hC : C ∈ S := by rw [← hdg]; exact mem_dom.2 h1
        have hC' : C ∈ S' := by rw [← hdg']; exact mem_dom.2 h2
        exact absurd hC' (Finset.disjoint_left.1 hdis hC)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hab : (a, b) ≠ (c, d) := by
      intro he
      simp only [Prod.mk.injEq] at he
      apply h1
      rw [he.1, he.2]
    rcases h2 with hp | hs | hs
    · refine Or.inr (Or.inr ⟨h3 hp, ?_⟩)
      rcases hp with hp | hp
      · exact ⟨(b : ℕ) + 1, Or.inl ⟨by omega, hp⟩⟩
      · exact ⟨(d : ℕ) + 1, Or.inr ⟨by omega, hp⟩⟩
    · have hsub : S' ⊆ S := h5 hs
      have hneq : S' ≠ S := by
        intro he
        rw [he] at k4'
        apply h1
        have : (a : ℕ) = c := by omega
        have : (b : ℕ) = d := by omega
        simp only [Prod.mk.injEq]
        omega
      refine Or.inr (Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩, by omega, by omega, hab, fun C hC => ?_⟩)
      have p1 : f C ≠ none := mem_dom.1 (by rw [hdf]; exact hsub hC)
      have p2 : f' C ≠ none := mem_dom.1 (by rw [hdf']; exact hC)
      have p3 : g C ≠ none := mem_dom.1 (by rw [hdg]; exact hsub hC)
      have p4 : g' C ≠ none := mem_dom.1 (by rw [hdg']; exact hC)
      exact ⟨h6 C p1 p2, h7 C p3 p4⟩
    · have hsub : S ⊆ S' := h4 hs
      have hneq : S ≠ S' := by
        intro he
        rw [he] at k4
        apply h1
        have : (a : ℕ) = c := by omega
        have : (b : ℕ) = d := by omega
        simp only [Prod.mk.injEq]
        omega
      refine Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩, by omega, by omega, hab, fun C hC => ?_⟩
      have p1 : f C ≠ none := mem_dom.1 (by rw [hdf]; exact hC)
      have p2 : f' C ≠ none := mem_dom.1 (by rw [hdf']; exact hsub hC)
      have p3 : g C ≠ none := mem_dom.1 (by rw [hdg]; exact hC)
      have p4 : g' C ≠ none := mem_dom.1 (by rw [hdg']; exact hsub hC)
      exact ⟨(h6 C p1 p2).symm, (h7 C p3 p4).symm⟩

theorem cLR (hT : AI.ValidType n L pos) {S U : Finset (Fin t)} {f g : Fin t → Option Bool}
    (h : IsLeftLabel n L pos S f) (h' : IsRightLabel n L pos U g) :
    LabCompat n L (Sum.inl (S, f)) (Sum.inr (Sum.inl (U, g))) ↔
      AI.Compatible (lam n L (Sum.inl (S, f))) (lam n L (Sum.inr (Sum.inl (U, g)))) := by
  obtain ⟨e1, e2, e3, e4, e5, i1, i2, i3⟩ := left_shape hT h
  obtain ⟨e1', e2', e3', e4', e5', j1, j2, j3⟩ := right_shape hT h'
  have hn := hT.2.2.1
  simp only [LabCompat]
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  rw [e1, e2, e3, e4, e5, e1', e2', e3', e4', e5']
  constructor
  · rintro ⟨hdis, hw⟩
    refine ⟨fun he => ?_, by omega, fun _ => hdis, fun hs => by omega, fun hs => by omega,
      fun C _ h2 => (h2 rfl).elim, fun C h1 _ => (h1 rfl).elim⟩
    simp only [Prod.mk.injEq] at he
    omega
  · rintro ⟨_, h2, h3, _⟩
    have hij : leftIdx L S < rightIdx n L U := by omega
    exact ⟨h3 (Or.inl hij), by omega⟩

theorem cLM (hT : AI.ValidType n L pos) {S U : Finset (Fin t)} {f f' g' : Fin t → Option Bool}
    {a b : Fin (n / 2)} (h : IsLeftLabel n L pos S f) (h' : IsMixedLabel n L pos U f' g' a b) :
    LabCompat n L (Sum.inl (S, f)) (Sum.inr (Sum.inr (U, f', g', a, b))) ↔
      AI.Compatible (lam n L (Sum.inl (S, f))) (lam n L (Sum.inr (Sum.inr (U, f', g', a, b)))) := by
  obtain ⟨e1, e2, e3, e4, e5, i1, i2, i3⟩ := left_shape hT h
  obtain ⟨e1', e2', e3', e4', e5', k1, k2, k3, k4⟩ := mixed_shape hT h'
  have hd : AI.dom f = S := h.2.2.2.2
  have hd' : AI.dom f' = U := h'.2.2.1
  simp only [LabCompat]
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  rw [e1, e2, e3, e4, e5, e1', e2', e3', e4', e5']
  constructor
  · rintro (⟨hdis, hia⟩ | ⟨hsub, hsg, hbi⟩)
    · refine ⟨fun he => ?_, by omega, fun _ => hdis, fun hs => by omega, fun hs => by omega,
        fun C h1 h2 => ?_, fun C h1 _ => (h1 rfl).elim⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S := by rw [← hd]; exact mem_dom.2 h1
        have hC' : C ∈ U := by rw [← hd']; exact mem_dom.2 h2
        exact absurd hC' (Finset.disjoint_left.1 hdis hC)
    · refine ⟨fun he => ?_, by omega, fun hp => by omega, fun hs => by omega, fun _ => hsub,
        fun C _ h2 => ?_, fun C h1 _ => (h1 rfl).elim⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC' : C ∈ U := by rw [← hd']; exact mem_dom.2 h2
        exact hsg C hC'
  · rintro ⟨_, h2, h3, _, h5, h6, _⟩
    rcases h2 with hp | hs | hs
    · have hia : leftIdx L S < (a : ℕ) := by omega
      exact Or.inl ⟨h3 hp, hia⟩
    · have hsub : U ⊆ S := h5 hs
      refine Or.inr ⟨hsub, fun C hC => ?_, by omega⟩
      have p1 : f C ≠ none := mem_dom.1 (by rw [hd]; exact hsub hC)
      have p2 : f' C ≠ none := mem_dom.1 (by rw [hd']; exact hC)
      exact h6 C p1 p2
    · omega

theorem cRM (hT : AI.ValidType n L pos) {S U : Finset (Fin t)} {g f' g' : Fin t → Option Bool}
    {a b : Fin (n / 2)} (h : IsRightLabel n L pos S g) (h' : IsMixedLabel n L pos U f' g' a b) :
    LabCompat n L (Sum.inr (Sum.inl (S, g))) (Sum.inr (Sum.inr (U, f', g', a, b))) ↔
      AI.Compatible (lam n L (Sum.inr (Sum.inl (S, g)))) (lam n L (Sum.inr (Sum.inr (U, f', g', a, b)))) := by
  obtain ⟨e1, e2, e3, e4, e5, j1, j2, j3⟩ := right_shape hT h
  obtain ⟨e1', e2', e3', e4', e5', k1, k2, k3, k4⟩ := mixed_shape hT h'
  have hd : AI.dom g = S := h.2.2.2.2
  have hd' : AI.dom g' = U := h'.2.2.2.1
  simp only [LabCompat]
  unfold AI.Compatible AI.Lam AI.Perp AI.Sub AI.Agree
  rw [e1, e2, e3, e4, e5, e1', e2', e3', e4', e5']
  constructor
  · rintro (⟨hsub, hsg, hja⟩ | ⟨hdis, hbj⟩)
    · refine ⟨fun he => ?_, by omega, fun hp => by omega, fun hs => by omega, fun _ => hsub,
        fun C h1 _ => (h1 rfl).elim, fun C _ h2 => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC' : C ∈ U := by rw [← hd']; exact mem_dom.2 h2
        exact hsg C hC'
    · refine ⟨fun he => ?_, by omega, fun _ => hdis, fun hs => by omega, fun hs => by omega,
        fun C h1 _ => (h1 rfl).elim, fun C h1 h2 => ?_⟩
      · simp only [Prod.mk.injEq] at he
        omega
      · have hC : C ∈ S := by rw [← hd]; exact mem_dom.2 h1
        have hC' : C ∈ U := by rw [← hd']; exact mem_dom.2 h2
        exact absurd hC' (Finset.disjoint_left.1 hdis hC)
  · rintro ⟨_, h2, h3, _, h5, _, h7⟩
    rcases h2 with hp | hs | hs
    · have hbj : (b : ℕ) + 2 ≤ rightIdx n L S := by omega
      exact Or.inr ⟨h3 hp, hbj⟩
    · have hsub : U ⊆ S := h5 hs
      refine Or.inl ⟨hsub, fun C hC => ?_, by omega⟩
      have p1 : g C ≠ none := mem_dom.1 (by rw [hd]; exact hsub hC)
      have p2 : g' C ≠ none := mem_dom.1 (by rw [hd']; exact hC)
      exact h7 C p1 p2
    · omega

theorem compat_iff (hT : AI.ValidType n L pos) (x y : Lab t n) (hx : IsLabel n L pos x) (hy : IsLabel n L pos y) :
    LabCompat n L x y ↔ AI.Compatible (lam n L x) (lam n L y) := by
  rcases x with ⟨S, f⟩ | ⟨S, g⟩ | ⟨S, f, g, a, b⟩ <;>
    rcases y with ⟨S', f'⟩ | ⟨S', g'⟩ | ⟨S', f', g', c, d⟩
  · exact cLL hT hx hy
  · exact cLR hT hx hy
  · exact cLM hT hx hy
  · exact (cLR hT hy hx).trans compatible_comm
  · exact cRR hT hx hy
  · exact cRM hT hx hy
  · exact (cLM hT hy hx).trans compatible_comm
  · exact (cRM hT hy hx).trans compatible_comm
  · exact cMM hT hx hy

end Compat

section Iso

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem mem_J11 {s : Finset (Lab t n)} : s ∈ J11 n L pos ↔ IsJFace n L pos s := by
  unfold J11
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_alloc {s : Finset (AI.AV t (n / 2))} : s ∈ AI.alloc n L pos ↔ AI.IsAllocFace n L pos s := by
  unfold AI.alloc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

variable [LinearOrder (Lab t n)] [LinearOrder (AI.AV t (n / 2))]

theorem mem_vertsJ {x : Lab t n} : x ∈ F11.verts (J11 n L pos) ↔ IsLabel n L pos x := by
  rw [F11.Iso.mem_verts, mem_J11]
  constructor
  · rintro ⟨h1, _⟩
    exact h1 x (Finset.mem_singleton_self x)
  · intro h
    refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
    · rw [Finset.mem_singleton] at hy
      rw [hy]
      exact h
    · rw [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz

theorem mem_vertsA {v : AI.AV t (n / 2)} : v ∈ F11.verts (AI.alloc n L pos) ↔ AI.ValidVertex n L pos v := by
  rw [F11.Iso.mem_verts, mem_alloc]
  constructor
  · rintro ⟨h1, _⟩
    exact h1 v (Finset.mem_singleton_self v)
  · intro h
    refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
    · rw [Finset.mem_singleton] at hy
      rw [hy]
      exact h
    · rw [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz

theorem simpIso (hT : AI.ValidType n L pos) : F11.SimpIso (J11 n L pos) (AI.alloc n L pos) := by
  let F : F11.verts (J11 n L pos) → F11.verts (AI.alloc n L pos) :=
    fun x => ⟨lam n L x.1, mem_vertsA.2 (lam_valid hT x.1 (mem_vertsJ.1 x.2))⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y hxy => Subtype.ext (lam_inj hT x.1 y.1 (mem_vertsJ.1 x.2) (mem_vertsJ.1 y.2)
      (congrArg Subtype.val hxy)), fun v => ?_⟩
    obtain ⟨x, hx, hxv⟩ := lam_surj hT v.1 (mem_vertsA.1 v.2)
    exact ⟨⟨x, mem_vertsJ.2 hx⟩, Subtype.ext hxv⟩
  refine ⟨Equiv.ofBijective F hF, fun s hs x hx => ?_, fun s hs v hv => ?_, fun s => ?_⟩
  · exact mem_vertsJ.2 ((mem_J11.1 hs).1 x hx)
  · exact mem_vertsA.2 ((mem_alloc.1 hs).1 v hv)
  · rw [mem_J11, mem_alloc]
    constructor
    · rintro ⟨_, hp⟩
      refine ⟨fun v hv => ?_, fun v hv u hu hvu => ?_⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hv
        exact mem_vertsA.1 w.2
      · obtain ⟨w1, hw1, rfl⟩ := Finset.mem_map.1 hv
        obtain ⟨a1, ha1, rfl⟩ := Finset.mem_map.1 hw1
        obtain ⟨w2, hw2, rfl⟩ := Finset.mem_map.1 hu
        obtain ⟨a2, ha2, rfl⟩ := Finset.mem_map.1 hw2
        have hne : a1.1 ≠ a2.1 := by
          intro he
          apply hvu
          rw [Subtype.ext he]
        have hc := hp a1.1 (Finset.mem_map_of_mem _ ha1) a2.1 (Finset.mem_map_of_mem _ ha2) hne
        exact (compat_iff hT a1.1 a2.1 (mem_vertsJ.1 a1.2) (mem_vertsJ.1 a2.2)).1 hc
    · rintro ⟨_, hp⟩
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hx
        exact mem_vertsJ.1 a.2
      · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨a2, ha2, rfl⟩ := Finset.mem_map.1 hy
        have hne : lam n L a1.1 ≠ lam n L a2.1 := fun he =>
          hxy (lam_inj hT a1.1 a2.1 (mem_vertsJ.1 a1.2) (mem_vertsJ.1 a2.2) he)
        have hc := hp (lam n L a1.1) (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ ha1))
          (lam n L a2.1) (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ ha2)) hne
        exact (compat_iff hT a1.1 a2.1 (mem_vertsJ.1 a1.2) (mem_vertsJ.1 a2.2)).2 hc

end Iso

theorem unitProof_C3 : C3Statement := by
  intro n t L pos hT
  refine ⟨fun x hx => lam_valid hT x hx, fun x y hx hy h => lam_inj hT x y hx hy h,
    fun v hv => lam_surj hT v hv, fun x y hx hy _ => compat_iff hT x y hx hy, ?_⟩
  intro i1 i2
  have hiso := simpIso (L := L) (pos := pos) hT
  exact ⟨hiso, F11.Iso.siFacts.isCM _ _ _ _ hiso⟩

end L57J

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

/-- The combination `∑_k c_k a_k` of the simple roots (`k = 1..n`). -/
def comb (M : ℤ) (c : ℤ → ℤ) : Vec := ∑ k ∈ Icc 1 (2 * M), c k • asimp M k

lemma asimp_ev (M k t : ℤ) : asimp M k t =
    if k < 2 * M then ((if t = k then 1 else 0) - (if t = k + 1 then 1 else 0))
    else ((if t = 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0)) := by
  unfold asimp
  by_cases h : k < 2 * M <;> simp [h, e]

lemma comb_apply {M : ℤ} (hM : 1 ≤ M) (c : ℤ → ℤ) (t : ℤ) : comb M c t =
    (if 1 ≤ t ∧ t ≤ 2 * M - 1 then c t else 0) - (if 1 ≤ t - 1 ∧ t - 1 ≤ 2 * M - 1 then c (t - 1) else 0) +
    c (2 * M) * ((if t = 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0)) := by
  unfold comb
  rw [Finset.sum_apply]
  have hI : Icc 1 (2 * M) = insert (2 * M) (Icc 1 (2 * M - 1)) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hI, sum_insert (by simp only [mem_Icc]; omega)]
  have h1 : ∀ k ∈ Icc 1 (2 * M - 1), (c k • asimp M k) t =
      (if t = k then c k else 0) - (if k = t - 1 then c k else 0) := by
    intro k hk
    rw [mem_Icc] at hk
    simp only [Pi.smul_apply, smul_eq_mul, asimp_ev, if_pos (show k < 2 * M by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_ite_eq, sum_ite_eq']
  simp only [Pi.smul_apply, smul_eq_mul, asimp_ev, if_neg (show ¬ (2 * M < 2 * M) by omega), mem_Icc]
  ring

/-- Induction upward from `a` on the integers. -/
lemma int_ind {a : ℤ} {P : ℤ → Prop} (h0 : P a) (hs : ∀ k, a ≤ k → P k → P (k + 1)) : ∀ k, a ≤ k → P k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = a + m := ⟨(k - a).toNat, by omega⟩
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have := hs (a + m) (by omega) (ih (by omega))
    push_cast
    rwa [← add_assoc]

/-- Uniqueness of the simple-root coefficients on the nodes `1..n`. -/
lemma comb_inj {M : ℤ} (hM : 2 ≤ M) {c c' : ℤ → ℤ} (h : comb M c = comb M c') :
    ∀ k ∈ Icc 1 (2 * M), c k = c' k := by
  have hp : ∀ t, comb M c t = comb M c' t := fun t => by rw [h]
  have low : ∀ k : ℤ, 1 ≤ k → (k ≤ 2 * M - 2 → c k = c' k) := by
    refine int_ind ?_ ?_
    · intro _
      have := hp 1
      rw [comb_apply (by omega), comb_apply (by omega)] at this
      split_ifs at this <;> first | (exfalso; omega) | (simp only [mul_zero, add_zero, sub_zero, zero_sub, mul_one, zero_add] at this; linarith)
    · intro k hk ih hk2
      have h0 := ih (by omega)
      have := hp (k + 1)
      rw [comb_apply (by omega), comb_apply (by omega), show k + 1 - 1 = k by ring] at this
      split_ifs at this <;> first | (exfalso; omega) | (simp only [mul_zero, add_zero, sub_zero, zero_sub, mul_one, zero_add] at this; linarith)
  have hn2 := low (2 * M - 2) (by omega) le_rfl
  have hfin : c (2 * M - 1) = c' (2 * M - 1) ∧ c (2 * M) = c' (2 * M) := by
    have e1 := hp (2 * M - 1)
    have e2 := hp (2 * M)
    rw [comb_apply (by omega), comb_apply (by omega), show 2 * M - 1 - 1 = 2 * M - 2 by ring] at e1
    rw [comb_apply (by omega), comb_apply (by omega)] at e2
    split_ifs at e1 e2 <;> first | (exfalso; omega) |
      (simp only [mul_zero, add_zero, sub_zero, zero_sub, mul_one, zero_add] at e1 e2; constructor <;> linarith)
  intro k hk
  rw [mem_Icc] at hk
  by_cases hk1 : k ≤ 2 * M - 2
  · exact low k hk.1 hk1
  · by_cases hk2 : k = 2 * M - 1
    · subst hk2; exact hfin.1
    · have : k = 2 * M := by omega
      subst this; exact hfin.2

/-- The pairing of a rational vector with the simple root `a_k`. -/
def cw (M : ℤ) (y : QVec) (k : ℤ) : ℚ := if k < 2 * M then y k - y (k + 1) else y (2 * M - 1) + y (2 * M)

lemma sum_eQ (s : Finset ℤ) (t : ℤ) : (∑ x ∈ s, eQ x) t = if t ∈ s then 1 else 0 := by
  rw [Finset.sum_apply]; unfold eQ; rw [sum_ite_eq]

lemma omega_apply (M k t : ℤ) : omega M k t =
    if k ≤ 2 * M - 2 then (if 1 ≤ t ∧ t ≤ k then 1 else 0)
    else if k = 2 * M - 1 then ((if 1 ≤ t ∧ t ≤ 2 * M - 1 then 1 else 0) - (if t = 2 * M then 1 else 0)) / 2
    else ((if 1 ≤ t ∧ t ≤ 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0)) / 2 := by
  unfold omega
  split_ifs with h1 h2 <;>
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, sum_eQ, mem_Icc, eQ] <;>
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- Telescoping on an integer interval. -/
lemma tele (f : ℤ → ℚ) (a : ℤ) : ∀ b : ℤ, a - 1 ≤ b → ∑ k ∈ Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  intro b hb
  revert b hb
  refine int_ind ?_ ?_
  · rw [Finset.Icc_eq_empty (by omega), sum_empty, show a - 1 + 1 = a by ring, sub_self]
  · intro b hb ih
    have : Icc a (b + 1) = insert (b + 1) (Icc a b) := by ext k; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp only [mem_Icc]; omega), ih]
    ring

/-- The dual expansion: a rational vector supported on the axes `1..n` is `∑_k ⟨y, a_k⟩ ω_k`. -/
lemma dualExp {M : ℤ} (hM : 2 ≤ M) (y : QVec) (hy : ∀ t, ¬ (1 ≤ t ∧ t ≤ 2 * M) → y t = 0) :
    y = ∑ k ∈ Icc 1 (2 * M), cw M y k • omega M k := by
  funext t
  rw [Finset.sum_apply]
  have hI : Icc 1 (2 * M) = insert (2 * M) (insert (2 * M - 1) (Icc 1 (2 * M - 2))) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hI, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
  have h1 : ∀ k ∈ Icc 1 (2 * M - 2), (cw M y k • omega M k) t =
      if k ∈ Icc t (2 * M - 2) ∧ 1 ≤ t then y k - y (k + 1) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    simp only [Pi.smul_apply, smul_eq_mul, omega_apply, if_pos hk.2, cw, if_pos (show k < 2 * M by omega), mem_Icc]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [sum_congr rfl h1]
  simp only [Pi.smul_apply, smul_eq_mul, omega_apply, cw, if_neg (show ¬ (2 * M ≤ 2 * M - 2) by omega),
    if_neg (show ¬ (2 * M - 1 ≤ 2 * M - 2) by omega), if_neg (show ¬ (2 * M = 2 * M - 1) by omega),
    if_pos (show (2 * M - 1 = 2 * M - 1) by omega), if_pos (show 2 * M - 1 < 2 * M by omega),
    if_neg (show ¬ (2 * M < 2 * M) by omega), show 2 * M - 1 + 1 = 2 * M by ring]
  by_cases ht : 1 ≤ t ∧ t ≤ 2 * M - 2
  · have hs : ∑ k ∈ Icc 1 (2 * M - 2), (if k ∈ Icc t (2 * M - 2) ∧ 1 ≤ t then y k - y (k + 1) else 0) =
        ∑ k ∈ Icc t (2 * M - 2), (y k - y (k + 1)) := by
      rw [← sum_filter]
      congr 1
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [hs, tele y t (2 * M - 2) (by omega), show 2 * M - 2 + 1 = 2 * M - 1 by ring]
    simp only [if_pos (show 1 ≤ t ∧ t ≤ 2 * M - 1 by omega), if_neg (show ¬ (t = 2 * M) by omega)]
    try simp only [↓reduceIte, ite_self]
    ring
  · have hs : ∑ k ∈ Icc 1 (2 * M - 2), (if k ∈ Icc t (2 * M - 2) ∧ 1 ≤ t then y k - y (k + 1) else 0) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [mem_Icc] at hk
      rw [if_neg (by simp only [mem_Icc]; omega)]
    rw [hs]
    by_cases h2 : t = 2 * M - 1
    · subst h2
      simp only [if_pos (show 1 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M - 1 by omega), if_neg (show ¬ (2 * M - 1 = 2 * M) by omega)]
      try simp only [↓reduceIte, ite_self]
      ring
    · by_cases h3 : t = 2 * M
      · subst h3
        simp only [if_neg (show ¬ (1 ≤ 2 * M ∧ 2 * M ≤ 2 * M - 1) by omega)]
        try simp only [↓reduceIte, ite_self]
        ring
      · rw [hy t (by omega)]
        simp only [if_neg (show ¬ (1 ≤ t ∧ t ≤ 2 * M - 1) by omega), if_neg h3]
        try simp only [↓reduceIte, ite_self]
        ring

/-- The sign `ε_k` of node `k` (white `-1`, otherwise `+1`). -/
def eps (M k : ℤ) : ℚ := if White M k then -1 else 1

lemma eps_eq (M k : ℤ) : eps M k = if k % 2 = 0 ∧ 2 ≤ k ∧ k ≤ 2 * M - 2 then -1 else 1 := by
  by_cases h : White M k
  · have h' : k % 2 = 0 ∧ 2 ≤ k ∧ k ≤ 2 * M - 2 := h
    rw [if_pos h']; unfold eps; rw [if_pos h]
  · have h' : ¬ (k % 2 = 0 ∧ 2 ≤ k ∧ k ≤ 2 * M - 2) := h
    rw [if_neg h']; unfold eps; rw [if_neg h]

/-- A criterion for `y = λ_a`: `a = ∑ c_k a_k`, `y` supported on `1..n`, and `⟨y, a_k⟩ = ε_k c_k` on every node. -/
lemma isLam_of {M : ℤ} (hM : 2 ≤ M) (a : Vec) (c : ℤ → ℤ) (y : QVec) (ha : a = comb M c)
    (hy : ∀ t, ¬ (1 ≤ t ∧ t ≤ 2 * M) → y t = 0)
    (hc : ∀ k, 1 ≤ k → k ≤ 2 * M → cw M y k = eps M k * (c k : ℚ)) : IsLam M a y := by
  refine ⟨c, ha, ?_⟩
  rw [dualExp hM y hy]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  rw [hc k hk.1 hk.2]
  rfl

/-- `λ_a` is unique. -/
lemma lam_unique {M : ℤ} (hM : 2 ≤ M) {a : Vec} {y y' : QVec} (h : IsLam M a y) (h' : IsLam M a y') : y = y' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  have := comb_inj hM (c := c) (c' := c') (by unfold comb; rw [← hc, ← hc'])
  apply sum_congr rfl
  intro k hk
  rw [this k hk]

/-- `lamv` is `λ_a` whenever `λ_a` exists. -/
lemma lamv_eq {M : ℤ} (hM : 2 ≤ M) {a : Vec} {y : QVec} (h : IsLam M a y) : lamv M a = y := by
  have hx : ∃ y, IsLam M a y := ⟨y, h⟩
  unfold lamv
  rw [dif_pos hx]
  exact lam_unique hM (Classical.choose_spec hx) h

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

/-- `λ` of `-a_(2i-1)` (`1 ≤ i < M`): minus the prefix indicator through `2i - 1`. -/
def rowN (i : ℤ) : QVec := fun t => if 1 ≤ t ∧ t ≤ 2 * i - 1 then -1 else 0

/-- `λ` of `-a_(n-1)`: `-ω_(n-1) = -(D_(n-1) - e_n)/2`. -/
def rowNa (M : ℤ) : QVec := fun t => if 1 ≤ t ∧ t ≤ 2 * M - 1 then -1 / 2 else if t = 2 * M then 1 / 2 else 0

/-- `λ` of `-a_n`: `-ω_n = -(D_(n-1) + e_n)/2`. -/
def rowNb (M : ℤ) : QVec := fun t => if 1 ≤ t ∧ t ≤ 2 * M - 1 then -1 / 2 else if t = 2 * M then -1 / 2 else 0

/-- `λ` of `e_(2j-2) + e_(2j-1)` (`2 ≤ j ≤ M`): the alternating row `d_Q` on `Q_j = [2j-1, n-1]` (`+1` at odd axes). -/
def rowU (M j : ℤ) : QVec := fun t => if 2 * j - 1 ≤ t ∧ t ≤ 2 * M - 1 then (if t % 2 = 1 then 1 else -1) else 0

/-- `λ` of `e_1 - e_n` (`s = -1`) and of `e_1 + e_n` (`s = +1`): `(d_(Q_1) + s e_n) / 2`. -/
def rowU1 (M : ℤ) (s : ℚ) : QVec := fun t =>
  if 1 ≤ t ∧ t ≤ 2 * M - 1 then (if t % 2 = 1 then 1 / 2 else -1 / 2) else if t = 2 * M then s / 2 else 0

/-- `λ` of `e_(max(1, 2a-2)) - e_(2b)`: the indicator of the odd axes of `T_ab = [2a-1, 2b]`. -/
def rowPa (a b : ℤ) : QVec := fun t => if 2 * a - 1 ≤ t ∧ t ≤ 2 * b ∧ t % 2 = 1 then 1 else 0

/-- `λ` of `e_(2a-1) - e_(2b+1)`: minus the indicator of the even axes of `T_ab`. -/
def rowPb (a b : ℤ) : QVec := fun t => if 2 * a - 1 ≤ t ∧ t ≤ 2 * b ∧ t % 2 = 0 then -1 else 0

/-- The rows layer: `λ` of every carrier root, and uniqueness of `λ`. -/
def RowsStatement : Prop :=
  ∀ M : ℤ, 2 ≤ M →
    (∀ (a : Vec) (y y' : QVec), IsLam M a y → IsLam M a y' → y = y') ∧
    (∀ i, 1 ≤ i → i < M → IsLam M (- asimp M (2 * i - 1)) (rowN i)) ∧
    IsLam M (- asimp M (2 * M - 1)) (rowNa M) ∧ IsLam M (- asimp M (2 * M)) (rowNb M) ∧
    (∀ j, 2 ≤ j → j ≤ M → IsLam M (e (2 * j - 2) + e (2 * j - 1)) (rowU M j)) ∧
    IsLam M (e 1 - e (2 * M)) (rowU1 M (-1)) ∧ IsLam M (e 1 + e (2 * M)) (rowU1 M 1) ∧
    (∀ a b, 1 ≤ a → a ≤ b → b ≤ M - 1 →
      IsLam M (e (max 1 (2 * a - 2)) - e (2 * b)) (rowPa a b) ∧ IsLam M (e (2 * a - 1) - e (2 * b + 1)) (rowPb a b))

lemma lam_N {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M) :
    IsLam M (- asimp M (2 * i - 1)) (rowN i) := by
  refine isLam_of hM _ (fun k => if k = 2 * i - 1 then -1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.neg_apply, asimp_ev, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowN]; rw [if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowN]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma lam_Na {M : ℤ} (hM : 2 ≤ M) : IsLam M (- asimp M (2 * M - 1)) (rowNa M) := by
  refine isLam_of hM _ (fun k => if k = 2 * M - 1 then -1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.neg_apply, asimp_ev, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowNa]; rw [if_neg (by omega), if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowNa]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma lam_Nb {M : ℤ} (hM : 2 ≤ M) : IsLam M (- asimp M (2 * M)) (rowNb M) := by
  refine isLam_of hM _ (fun k => if k = 2 * M then -1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.neg_apply, asimp_ev, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowNb]; rw [if_neg (by omega), if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowNb]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

set_option maxHeartbeats 2000000 in
lemma lam_U {M : ℤ} (hM : 2 ≤ M) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M) :
    IsLam M (e (2 * j - 2) + e (2 * j - 1)) (rowU M j) := by
  refine isLam_of hM _ (fun k => if k = 2 * j - 2 then 1 else if 2 * j - 1 ≤ k ∧ k ≤ 2 * M - 2 then 2
    else if 2 * M - 1 ≤ k then 1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.add_apply, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowU]; rw [if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowU]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma lam_U1m {M : ℤ} (hM : 2 ≤ M) : IsLam M (e 1 - e (2 * M)) (rowU1 M (-1)) := by
  refine isLam_of hM _ (fun k => if 1 ≤ k ∧ k ≤ 2 * M - 1 then 1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.sub_apply, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowU1]; rw [if_neg (by omega), if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowU1]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma lam_U1p {M : ℤ} (hM : 2 ≤ M) : IsLam M (e 1 + e (2 * M)) (rowU1 M 1) := by
  refine isLam_of hM _ (fun k => if 1 ≤ k ∧ k ≤ 2 * M - 2 then 1 else if k = 2 * M then 1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.add_apply, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowU1]; rw [if_neg (by omega), if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowU1]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma lam_Pa {M : ℤ} (hM : 2 ≤ M) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) :
    IsLam M (e (max 1 (2 * a - 2)) - e (2 * b)) (rowPa a b) := by
  refine isLam_of hM _ (fun k => if max 1 (2 * a - 2) ≤ k ∧ k ≤ 2 * b - 1 then 1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.sub_apply, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowPa]; rw [if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowPa]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma lam_Pb {M : ℤ} (hM : 2 ≤ M) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) :
    IsLam M (e (2 * a - 1) - e (2 * b + 1)) (rowPb a b) := by
  refine isLam_of hM _ (fun k => if 2 * a - 1 ≤ k ∧ k ≤ 2 * b then 1 else 0) _ ?_ ?_ ?_
  · funext t; rw [comb_apply (by omega)]; simp only [Pi.sub_apply, e]
    split_ifs <;> omega
  · intro t ht; simp only [rowPb]; rw [if_neg (by omega)]
  · intro k hk1 hk2; rw [eps_eq]; simp only [cw, rowPb]
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem rows : RowsStatement := fun M hM =>
  ⟨fun _ _ _ h h' => lam_unique hM h h', fun i h1 h2 => lam_N hM i h1 h2, lam_Na hM, lam_Nb hM,
    fun j h1 h2 => lam_U hM j h1 h2, lam_U1m hM, lam_U1p hM,
    fun a b h1 h2 h3 => ⟨lam_Pa hM a b h1 h2 h3, lam_Pb hM a b h1 h2 h3⟩⟩

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

/-- A positive root `e_x + e_y` (`1 ≤ x < y ≤ n`) is not a negative simple root. -/
lemma posp_ne {M x y : ℤ} (hx : 1 ≤ x) (hxy : x < y) (k : ℤ) : e x + e y ≠ - asimp M k := by
  intro h
  have h1 := congrFun h x
  have h2 := congrFun h y
  simp only [Pi.add_apply, Pi.neg_apply, asimp_ev, e] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- A positive root `e_x - e_y` (`1 ≤ x < y ≤ n`) is not a negative simple root. -/
lemma posm_ne {M x y : ℤ} (hx : 1 ≤ x) (hxy : x < y) (k : ℤ) : e x - e y ≠ - asimp M k := by
  intro h
  have h1 := congrFun h x
  have h2 := congrFun h y
  simp only [Pi.sub_apply, Pi.neg_apply, asimp_ev, e] at h1 h2
  split_ifs at h1 h2 <;> omega

lemma tau_negBlack {M : ℤ} (k : ℤ) (h1 : 1 ≤ k) (h2 : k ≤ 2 * M) (hk : ¬ White M k) :
    tau M true (- asimp M k) = - asimp M k := by
  unfold tau
  rw [if_pos ⟨k, h1, h2, hk, rfl⟩]

lemma tau_of_ne {M : ℤ} (hM : 2 ≤ M) (v : Vec) (hv : ∀ k, v ≠ - asimp M k) :
    tau M true v = fun t => v (piW M t) := by
  unfold tau
  rw [if_neg (by rintro ⟨k, -, -, -, h⟩; exact hv k h), prodRef_W M hM]

lemma dl_fix {M : ℤ} (v : Vec) (h : v (2 * M) = 0) : dl M v = v := by
  funext t; unfold dl; split_ifs with ht
  · rw [ht, h]; rfl
  · rfl

lemma sig_N {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M) :
    sig M (- asimp M (2 * i - 1)) = - asimp M (2 * i - 1) := by
  unfold sig
  rw [dl_fix _ (by simp only [Pi.neg_apply, asimp_ev]; split_ifs <;> omega)]
  exact tau_negBlack _ (by omega) (by omega) (by unfold White; omega)

lemma dl_Na {M : ℤ} (hM : 2 ≤ M) : dl M (- asimp M (2 * M - 1)) = - asimp M (2 * M) := by
  funext t; simp only [dl, Pi.neg_apply, asimp_ev]; split_ifs <;> omega

lemma dl_Nb {M : ℤ} (hM : 2 ≤ M) : dl M (- asimp M (2 * M)) = - asimp M (2 * M - 1) := by
  funext t; simp only [dl, Pi.neg_apply, asimp_ev]; split_ifs <;> omega

lemma sig_Na {M : ℤ} (hM : 2 ≤ M) : sig M (- asimp M (2 * M - 1)) = - asimp M (2 * M) := by
  unfold sig; rw [dl_Na hM]; exact tau_negBlack _ (by omega) le_rfl (by unfold White; omega)

lemma sig_Nb {M : ℤ} (hM : 2 ≤ M) : sig M (- asimp M (2 * M)) = - asimp M (2 * M - 1) := by
  unfold sig; rw [dl_Nb hM]; exact tau_negBlack _ (by omega) (by omega) (by unfold White; omega)

lemma sig_U {M : ℤ} (hM : 2 ≤ M) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M) :
    sig M (e (2 * j - 2) + e (2 * j - 1)) = e (2 * j - 2) + e (2 * j - 1) := by
  unfold sig
  rw [dl_fix _ (by simp only [Pi.add_apply, e]; split_ifs <;> omega)]
  rw [tau_of_ne hM _ (posp_ne (by omega) (by omega))]
  funext t; simp only [piW, Pi.add_apply, e]; split_ifs <;> omega

lemma sig_U1m {M : ℤ} (hM : 2 ≤ M) : sig M (e 1 - e (2 * M)) = e 1 + e (2 * M) := by
  unfold sig
  have hd : dl M (e 1 - e (2 * M)) = e 1 + e (2 * M) := by
    funext t; simp only [dl, Pi.add_apply, Pi.sub_apply, e]; split_ifs <;> omega
  rw [hd]
  rw [tau_of_ne hM _ (posp_ne (by omega) (by omega))]
  funext t; simp only [piW, Pi.add_apply, e]; split_ifs <;> omega

lemma sig_U1p {M : ℤ} (hM : 2 ≤ M) : sig M (e 1 + e (2 * M)) = e 1 - e (2 * M) := by
  unfold sig
  have hd : dl M (e 1 + e (2 * M)) = e 1 - e (2 * M) := by
    funext t; simp only [dl, Pi.add_apply, Pi.sub_apply, e]; split_ifs <;> omega
  rw [hd]
  rw [tau_of_ne hM _ (posm_ne (by omega) (by omega))]
  funext t; simp only [piW, Pi.sub_apply, e]; split_ifs <;> omega

lemma sig_Pa {M : ℤ} (hM : 2 ≤ M) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) :
    sig M (e (max 1 (2 * a - 2)) - e (2 * b)) = e (2 * a - 1) - e (2 * b + 1) := by
  unfold sig
  rw [dl_fix _ (by simp only [Pi.sub_apply, e]; split_ifs <;> omega)]
  rw [tau_of_ne hM _ (posm_ne (by omega) (by omega))]
  funext t; simp only [piW, Pi.sub_apply, e]; split_ifs <;> omega

lemma sig_Pb {M : ℤ} (hM : 2 ≤ M) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) :
    sig M (e (2 * a - 1) - e (2 * b + 1)) = e (max 1 (2 * a - 2)) - e (2 * b) := by
  unfold sig
  rw [dl_fix _ (by simp only [Pi.sub_apply, e]; split_ifs <;> omega)]
  rw [tau_of_ne hM _ (posm_ne (by omega) (by omega))]
  funext t; simp only [piW, Pi.sub_apply, e]; split_ifs <;> omega

/-- The twist sign: `+1` when `dl a` is a negative black simple root. -/
def tsign (M : ℤ) (a : Vec) : ℚ := if ∃ k : ℤ, InU M false k ∧ dl M a = - asimp M k then 1 else -1

lemma twist_eq (M : ℕ) (p : SPerm (2 * M)) (v : Vec × QVec) :
    twist M p v = (sig (M : ℤ) v.1, tsign (M : ℤ) v.1 • spAct p v.2) := rfl

lemma tsign_negBlack {M : ℤ} (a : Vec) (k : ℤ) (h1 : 1 ≤ k) (h2 : k ≤ 2 * M) (hk : ¬ White M k)
    (h : dl M a = - asimp M k) : tsign M a = 1 := by
  unfold tsign; rw [if_pos ⟨k, ⟨h1, h2, hk⟩, h⟩]

lemma tsign_of_ne {M : ℤ} (a : Vec) (h : ∀ k, dl M a ≠ - asimp M k) : tsign M a = -1 := by
  unfold tsign
  rw [if_neg (by rintro ⟨k, -, hk⟩; exact h k hk)]

/-- the left carriers `N_i` keep the root (or exchange the two spin roots)
with multiplier `+1`; the right carriers `U_j` and the mixed carriers `P_ab` keep or exchange the roots with multiplier `-1`. -/
def TwistStatement : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (p : SPerm (2 * M)) (y : QVec),
    (∀ i : ℤ, 1 ≤ i → i < M →
      twist M p (- asimp M (2 * i - 1), y) = (- asimp M (2 * i - 1), spAct p y)) ∧
    twist M p (- asimp M (2 * M - 1), y) = (- asimp M (2 * M), spAct p y) ∧
    twist M p (- asimp M (2 * M), y) = (- asimp M (2 * M - 1), spAct p y) ∧
    (∀ j : ℤ, 2 ≤ j → j ≤ M →
      twist M p (e (2 * j - 2) + e (2 * j - 1), y) = (e (2 * j - 2) + e (2 * j - 1), - spAct p y)) ∧
    twist M p (e 1 - e (2 * M), y) = (e 1 + e (2 * M), - spAct p y) ∧
    twist M p (e 1 + e (2 * M), y) = (e 1 - e (2 * M), - spAct p y) ∧
    (∀ a b : ℤ, 1 ≤ a → a ≤ b → b ≤ M - 1 →
      twist M p (e (max 1 (2 * a - 2)) - e (2 * b), y) = (e (2 * a - 1) - e (2 * b + 1), - spAct p y) ∧
      twist M p (e (2 * a - 1) - e (2 * b + 1), y) = (e (max 1 (2 * a - 2)) - e (2 * b), - spAct p y))

theorem twist_carriers : TwistStatement := by
  intro M hM p y
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    rw [twist_eq, sig_N hM' i h1 h2, tsign_negBlack _ (2 * i - 1) (by omega) (by omega) (by unfold White; omega)
      (dl_fix _ (by simp only [Pi.neg_apply, asimp_ev]; split_ifs <;> omega)), one_smul]
  · rw [twist_eq, sig_Na hM', tsign_negBlack _ (2 * (M : ℤ)) (by omega) le_rfl (by unfold White; omega) (dl_Na hM'),
      one_smul]
  · rw [twist_eq, sig_Nb hM', tsign_negBlack _ (2 * (M : ℤ) - 1) (by omega) (by omega) (by unfold White; omega)
      (dl_Nb hM'), one_smul]
  · intro j h1 h2
    have hd : dl (M : ℤ) (e (2 * j - 2) + e (2 * j - 1)) = e (2 * j - 2) + e (2 * j - 1) :=
      dl_fix _ (by simp only [Pi.add_apply, e]; split_ifs <;> omega)
    rw [twist_eq, sig_U hM' j h1 h2, tsign_of_ne _ (by rw [hd]; exact posp_ne (by omega) (by omega)), neg_one_smul]
  · have hd : dl (M : ℤ) (e 1 - e (2 * (M : ℤ))) = e 1 + e (2 * (M : ℤ)) := by
      funext t; simp only [dl, Pi.add_apply, Pi.sub_apply, e]; split_ifs <;> omega
    rw [twist_eq, sig_U1m hM', tsign_of_ne _ (by rw [hd]; exact posp_ne (by omega) (by omega)), neg_one_smul]
  · have hd : dl (M : ℤ) (e 1 + e (2 * (M : ℤ))) = e 1 - e (2 * (M : ℤ)) := by
      funext t; simp only [dl, Pi.add_apply, Pi.sub_apply, e]; split_ifs <;> omega
    rw [twist_eq, sig_U1p hM', tsign_of_ne _ (by rw [hd]; exact posm_ne (by omega) (by omega)), neg_one_smul]
  · intro a b h1 h2 h3
    have hda : dl (M : ℤ) (e (max 1 (2 * a - 2)) - e (2 * b)) = e (max 1 (2 * a - 2)) - e (2 * b) :=
      dl_fix _ (by simp only [Pi.sub_apply, e]; split_ifs <;> omega)
    have hdb : dl (M : ℤ) (e (2 * a - 1) - e (2 * b + 1)) = e (2 * a - 1) - e (2 * b + 1) :=
      dl_fix _ (by simp only [Pi.sub_apply, e]; split_ifs <;> omega)
    refine ⟨?_, ?_⟩
    · rw [twist_eq, sig_Pa hM' a b h1 h2 h3, tsign_of_ne _ (by rw [hda]; exact posm_ne (by omega) (by omega)),
        neg_one_smul]
    · rw [twist_eq, sig_Pb hM' a b h1 h2 h3, tsign_of_ne _ (by rw [hdb]; exact posm_ne (by omega) (by omega)),
        neg_one_smul]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

lemma spAct_apply {n : ℕ} (p : SPerm n) (y : QVec) (t : ℤ) :
    spAct p y t = ∑ i : Fin n, if t = (p.1 i : ℤ) + 1 then y ((i : ℤ) + 1) * tsgn (p.2 i) else 0 := by
  unfold spAct
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, eQ]
  split_ifs <;> ring

/-- The image of axis `i + 1` is `t_i` times the coordinate at `i + 1`, placed at `π i + 1`. -/
lemma spAct_at {n : ℕ} (p : SPerm n) (y : QVec) (i : Fin n) :
    spAct p y ((p.1 i : ℤ) + 1) = y ((i : ℤ) + 1) * tsgn (p.2 i) := by
  rw [spAct_apply, sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg]
    intro h
    have : (p.1 i : ℕ) = (p.1 j : ℕ) := by omega
    exact hj (p.1.injective (Fin.ext this)).symm
  · intro h; exact absurd (mem_univ i) h

lemma spAct_out {n : ℕ} (p : SPerm n) (y : QVec) (t : ℤ) (ht : ¬ (1 ≤ t ∧ t ≤ n)) : spAct p y t = 0 := by
  rw [spAct_apply]
  apply sum_eq_zero
  intro i _
  rw [if_neg]
  intro h
  have := (p.1 i).isLt
  omega

lemma spAct_add {n : ℕ} (p : SPerm n) (y z : QVec) : spAct p (y + z) = spAct p y + spAct p z := by
  unfold spAct
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_mul, add_smul]

lemma spAct_smul {n : ℕ} (p : SPerm n) (c : ℚ) (y : QVec) : spAct p (c • y) = c • spAct p y := by
  unfold spAct
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul]

lemma spAct_neg {n : ℕ} (p : SPerm n) (y : QVec) : spAct p (- y) = - spAct p y := by
  rw [show - y = (-1 : ℚ) • y by rw [neg_one_smul], spAct_smul, neg_one_smul]

lemma spAct_sub {n : ℕ} (p : SPerm n) (y z : QVec) : spAct p (y - z) = spAct p y - spAct p z := by
  rw [sub_eq_add_neg, spAct_add, spAct_neg, ← sub_eq_add_neg]

/-- Two vectors supported on the axes `1..n` agree when they agree at every `π i + 1`. -/
lemma ext_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : QVec) (hu : ∀ t : ℤ, ¬ (1 ≤ t ∧ t ≤ (n : ℤ)) → u t = 0)
    (hv : ∀ t : ℤ, ¬ (1 ≤ t ∧ t ≤ (n : ℤ)) → v t = 0) (h : ∀ i : Fin n, u ((π i : ℤ) + 1) = v ((π i : ℤ) + 1)) : u = v := by
  funext t
  by_cases ht : 1 ≤ t ∧ t ≤ n
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, t = (m : ℤ) + 1 := ⟨(t - 1).toNat, by omega⟩
    have hmn : m < n := by omega
    have := h (π.symm ⟨m, hmn⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [hm]; exact this
  · rw [hu t ht, hv t ht]

/-- `V(π x) = ε t_x V(x)` for every axis `x`. -/
theorem row_eq_iff {n : ℕ} (p : SPerm n) (ε : ℚ) (hε : ε * ε = 1) (V : QVec) (hV : ∀ t : ℤ, ¬ (1 ≤ t ∧ t ≤ (n : ℤ)) → V t = 0) :
    spAct p V = ε • V ↔ ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1) := by
  constructor
  · intro h i
    have := congrFun h ((p.1 i : ℤ) + 1)
    rw [spAct_at, Pi.smul_apply, smul_eq_mul] at this
    linear_combination (-ε) * this - V ((p.1 i : ℤ) + 1) * hε
  · intro h
    apply ext_perm p.1 _ _ (fun t ht => spAct_out p V t ht)
      (fun t ht => by rw [Pi.smul_apply, hV t ht, smul_zero])
    intro i
    rw [spAct_at, Pi.smul_apply, smul_eq_mul, h i]
    linear_combination (-(tsgn (p.2 i) * V ((i : ℤ) + 1))) * hε

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

lemma iter_twist_fst (M : ℕ) (p : SPerm (2 * M)) (v : Vec × QVec) (k : ℕ) :
    ((twist M p)^[k] v).1 = (sig (M : ℤ))^[k] v.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- The roots of a twist orbit are the `σ`-orbit of the root of its base pair. -/
lemma torbit_roots (M : ℕ) (p : SPerm (2 * M)) (v : Vec × QVec) :
    Prod.fst '' torbit M p v = orbit (M : ℤ) v.1 := by
  ext α
  constructor
  · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (iter_twist_fst M p v k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, iter_twist_fst M p v k⟩

/-- The roots of a vertex of `K(p)` form one of the carriers `N_i`, `U_j`, `P_ab`. -/
theorem kvert_carrier {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O : Finset (Vec × QVec)} (hO : IsKVertex M d p O) :
    ∃ L : Lab, LabValid (M : ℤ) L ∧ Prod.fst '' (O : Set (Vec × QVec)) = carrier (M : ℤ) L := by
  obtain ⟨⟨v, hv, hOv⟩, hcpf⟩ := hO
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hR : Prod.fst '' (O : Set (Vec × QVec)) = orbit (M : ℤ) v.1 := by rw [hOv, torbit_roots]
  have hAP : v.1 ∈ AP (M : ℤ) := hcpf.1 v hv
  have hInt : IntComp d (orbit (M : ℤ) v.1) := by
    rw [← hR]
    rintro α ⟨w, hw, rfl⟩ β ⟨u, hu, rfl⟩ hne
    have hwu : w ≠ u := fun h => hne (by rw [h])
    exact (hcpf.2.1 w hw u hu hwu).2.2.2.1
  obtain ⟨L, hL, hS⟩ := (((unitProof_C1 (M : ℤ) hM').2 d hd).1 (orbit (M : ℤ) v.1)).mp ⟨⟨v.1, hAP, rfl⟩, hInt⟩
  exact ⟨L, hL, hR.trans hS⟩

/-- In a CPF face two pairs with the same root are equal, and every attached vector is `g λ_a` for any realiser `g`. -/
lemma cpf_attach {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {F : Finset (Vec × QVec)} (hF : IsCPF M d F) :
    (∀ v ∈ F, ∀ u ∈ F, v.1 = u.1 → v = u) ∧
    ∃ g ∈ WD (2 * M), ∀ v ∈ F, ∀ l : QVec, IsLam (M : ℤ) v.1 l → v.2 = spAct g l := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  refine ⟨fun v hv u hu h => by_contra fun hne => (hF.2.1 v hv u hu hne).1 h, ?_⟩
  obtain ⟨g, hg, hg'⟩ := hF.2.2
  refine ⟨g, hg, fun v hv l hl => ?_⟩
  obtain ⟨l', hl', h⟩ := hg' v hv
  rw [h, lam_unique hM' hl' hl]

/-- A vertex of `K(p)` is closed under the twist. -/
lemma kvert_closed {M : ℕ} {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)} (hO : IsKVertex M d p O) :
    ∀ w ∈ O, twist M p w ∈ O := by
  obtain ⟨⟨v, -, hOv⟩, -⟩ := hO
  intro w hw
  have hw' : w ∈ (O : Set (Vec × QVec)) := hw
  rw [hOv] at hw'
  obtain ⟨k, rfl⟩ := hw'
  have : twist M p ((twist M p)^[k] v) ∈ (O : Set (Vec × QVec)) := by
    rw [hOv]; exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  exact this

/-- In a vertex of `K(p)`, a pair whose twist has the same root, or the root of a second pair, fixes the attachment: -/
lemma kvert_eq {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {w u : Vec × QVec} (hw : w ∈ O) (hu : u ∈ O) (h : (twist M p w).1 = u.1) :
    (twist M p w).2 = u.2 := by
  have := (cpf_attach hM hO.2).1 _ (kvert_closed hO w hw) u hu h
  rw [this]

/-- a left root keeps its attachment under
`p` (`p y = y` on `N_i`, `i < M`; the spin pair is exchanged by `p`), a right or mixed root is negated by `p`
(`p y = -y` on `U_j`, `j > 1`; the pairs of `U_1` and `P_ab` are exchanged by `-p`). -/
def ClosureStatement : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (O : Finset (Vec × QVec)), IsKVertex M d p O →
    (∀ (i : ℤ) (y : QVec), 1 ≤ i → i < M → (- asimp M (2 * i - 1), y) ∈ O → spAct p y = y) ∧
    (∀ y y' : QVec, (- asimp M (2 * M - 1), y) ∈ O → (- asimp M (2 * M), y') ∈ O → spAct p y = y' ∧ spAct p y' = y) ∧
    (∀ (j : ℤ) (y : QVec), 2 ≤ j → j ≤ M → (e (2 * j - 2) + e (2 * j - 1), y) ∈ O → - spAct p y = y) ∧
    (∀ y y' : QVec, (e 1 - e (2 * M), y) ∈ O → (e 1 + e (2 * M), y') ∈ O → - spAct p y = y' ∧ - spAct p y' = y) ∧
    (∀ (a b : ℤ) (y y' : QVec), 1 ≤ a → a ≤ b → b ≤ M - 1 → (e (max 1 (2 * a - 2)) - e (2 * b), y) ∈ O →
      (e (2 * a - 1) - e (2 * b + 1), y') ∈ O → - spAct p y = y' ∧ - spAct p y' = y)

theorem closure : ClosureStatement := by
  intro M hM d p O hO
  have T := twist_carriers M hM p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i y h1 h2 hw
    have := kvert_eq hM hO hw hw (by rw [(T y).1 i h1 h2])
    rwa [(T y).1 i h1 h2] at this
  · intro y y' hw hu
    constructor
    · have := kvert_eq hM hO hw hu (by rw [(T y).2.1])
      rwa [(T y).2.1] at this
    · have := kvert_eq hM hO hu hw (by rw [(T y').2.2.1])
      rwa [(T y').2.2.1] at this
  · intro j y h1 h2 hw
    have := kvert_eq hM hO hw hw (by rw [(T y).2.2.2.1 j h1 h2])
    rwa [(T y).2.2.2.1 j h1 h2] at this
  · intro y y' hw hu
    constructor
    · have := kvert_eq hM hO hw hu (by rw [(T y).2.2.2.2.1])
      rwa [(T y).2.2.2.2.1] at this
    · have := kvert_eq hM hO hu hw (by rw [(T y').2.2.2.2.2.1])
      rwa [(T y').2.2.2.2.2.1] at this
  · intro a b y y' h1 h2 h3 hw hu
    constructor
    · have := kvert_eq hM hO hw hu (by rw [((T y).2.2.2.2.2.2 a b h1 h2 h3).1])
      rwa [((T y).2.2.2.2.2.2 a b h1 h2 h3).1] at this
    · have := kvert_eq hM hO hu hw (by rw [((T y').2.2.2.2.2.2 a b h1 h2 h3).2])
      rwa [((T y').2.2.2.2.2.2 a b h1 h2 h3).2] at this

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

/-- Every vertex of `K(p)` is the set of the pairs `(α, g λ_α)`, `α` running over one valid carrier, for one `g ∈ W(D_n)`. -/
theorem kvert_form {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O : Finset (Vec × QVec)} (hO : IsKVertex M d p O) :
    ∃ L : Lab, LabValid (M : ℤ) L ∧ ∃ g ∈ WD (2 * M),
      (∀ w ∈ O, w.1 ∈ carrier (M : ℤ) L ∧ w.2 = spAct g (lamv (M : ℤ) w.1)) ∧
      (∀ α ∈ carrier (M : ℤ) L, (α, spAct g (lamv (M : ℤ) α)) ∈ O) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨L, hL, hS⟩ := kvert_carrier hM hd hO
  obtain ⟨g, hg, hg'⟩ := hO.2.2.2
  have hatt : ∀ w ∈ O, w.2 = spAct g (lamv (M : ℤ) w.1) := by
    intro w hw
    obtain ⟨l, hl, h⟩ := hg' w hw
    rw [lamv_eq hM' hl]; exact h
  refine ⟨L, hL, g, hg, fun w hw => ⟨?_, hatt w hw⟩, ?_⟩
  · rw [← hS]; exact ⟨w, hw, rfl⟩
  · intro α hα
    rw [← hS] at hα
    obtain ⟨w, hw, rfl⟩ := hα
    have : (w.1, spAct g (lamv (M : ℤ) w.1)) = w := by rw [← hatt w hw]
    rw [this]; exact hw

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K Finset

/-- Along the iterates of `π`, a row with `V(π x) = ε t_x V(x)` is its base value times `ε^k` and the signs passed. -/
lemma prop_iter {n : ℕ} (p : SPerm n) (ε : ℚ) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1)) (x : Fin n) (k : ℕ) :
    V ((((⇑p.1)^[k] x : Fin n) : ℤ) + 1) = ε ^ k * (∏ m ∈ range k, tsgn (p.2 ((⇑p.1)^[m] x))) * V ((x : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', h, ih, prod_range_succ, pow_succ]
    ring

/-- The cycle condition: if `π^k x = x` (`k ≥ 1`) and the row is nonzero at `x`, then `ε^k ∏_(m<k) t_(π^m x) = 1`. -/
lemma prop_close {n : ℕ} (p : SPerm n) (ε : ℚ) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1)) (x : Fin n) (k : ℕ)
    (hk : (⇑p.1)^[k] x = x) (hx : V ((x : ℤ) + 1) ≠ 0) :
    ε ^ k * ∏ m ∈ range k, tsgn (p.2 ((⇑p.1)^[m] x)) = 1 := by
  have := prop_iter p ε V h x k
  rw [hk] at this
  have h2 : (ε ^ k * ∏ m ∈ range k, tsgn (p.2 ((⇑p.1)^[m] x)) - 1) * V ((x : ℤ) + 1) = 0 := by linear_combination -this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linear_combination h3
  · exact absurd h3 hx

lemma tsgn_ne (b : Bool) : tsgn b ≠ 0 := by unfold tsgn; split_ifs <;> norm_num

/-- The support of such a row (`ε ≠ 0`) is closed under `π` and `π⁻¹`: it is a union of cycles. -/
lemma prop_supp {n : ℕ} (p : SPerm n) (ε : ℚ) (hε : ε ≠ 0) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1)) (x : Fin n) :
    V ((p.1 x : ℤ) + 1) ≠ 0 ↔ V ((x : ℤ) + 1) ≠ 0 := by
  rw [h]
  constructor
  · intro h1 h2; exact h1 (by rw [h2, mul_zero])
  · intro h1; exact mul_ne_zero (mul_ne_zero hε (tsgn_ne _)) h1

/-- A row is determined by its base value on every iterate: two such rows (same `ε`) that agree at `x` agree on the whole
forward orbit of `x`. -/
lemma prop_unique {n : ℕ} (p : SPerm n) (ε : ℚ) (V W : QVec)
    (hV : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1))
    (hW : ∀ i : Fin n, W ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * W ((i : ℤ) + 1)) (x : Fin n)
    (h0 : V ((x : ℤ) + 1) = W ((x : ℤ) + 1)) (k : ℕ) :
    V ((((⇑p.1)^[k] x : Fin n) : ℤ) + 1) = W ((((⇑p.1)^[k] x : Fin n) : ℤ) + 1) := by
  rw [prop_iter p ε V hV, prop_iter p ε W hW, h0]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma perm_period_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : 0 < Function.minimalPeriod π x := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  show (⇑π)^[orderOf π] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

lemma orbit_image {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    univ.filter (fun y => ∃ k : ℕ, (⇑π)^[k] x = y) =
      (range (Function.minimalPeriod π x)).image (fun k => (⇑π)^[k] x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % Function.minimalPeriod π x, Nat.mod_lt _ (perm_period_pos π x), Function.iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩

lemma orbit_injOn {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    Set.InjOn (fun k => (⇑π)^[k] x) ↑(range (Function.minimalPeriod π x)) := by
  intro a ha b hb h
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) h

/-- On an enumerated cycle through `x`: `π^|C| x = x`, and a product over the cycle is the product along the iterates. -/
theorem cycle_prod {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (i : Fin t) (x : Fin n) (hx : x ∈ cyc i) (f : Fin n → ℚ) :
    (⇑p.1)^[L i] x = x ∧ ∏ y ∈ cyc i, f y = ∏ m ∈ range (L i), f ((⇑p.1)^[m] x) := by
  have hc := (hE.2.2.1 i).2 x hx
  rw [orbit_image] at hc
  have hL : L i = Function.minimalPeriod p.1 x := by
    rw [hE.2.2.2.1 i, hc, card_image_of_injOn (orbit_injOn p.1 x), card_range]
  refine ⟨by rw [hL]; exact Function.iterate_minimalPeriod, ?_⟩
  rw [hc, prod_image (orbit_injOn p.1 x), hL]

theorem cycle_sign {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1))
    (i : Fin t) (x : Fin n) (hx : x ∈ cyc i) (hV : V ((x : ℤ) + 1) ≠ 0) :
    ε ^ (L i) * ∏ y ∈ cyc i, tsgn (p.2 y) = 1 := by
  obtain ⟨hit, hprod⟩ := cycle_prod hE i x hx (fun y => tsgn (p.2 y))
  rw [hprod]
  exact prop_close p ε V h x (L i) hit hV

lemma tsgn_prod_cases {n : ℕ} (p : SPerm n) (s : Finset (Fin n)) :
    ∏ y ∈ s, tsgn (p.2 y) = 1 ∨ ∏ y ∈ s, tsgn (p.2 y) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> unfold tsgn <;> split_ifs <;> norm_num

/-- The left row (`ε = 1`) lives on positive cycles: a cycle where it is nonzero has `pos = true`. -/
theorem left_cycle_pos {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = 1 * tsgn (p.2 i) * V ((i : ℤ) + 1))
    (i : Fin t) (x : Fin n) (hx : x ∈ cyc i) (hV : V ((x : ℤ) + 1) ≠ 0) : pos i = true := by
  have := cycle_sign hE 1 V h i x hx hV
  rw [one_pow, one_mul] at this
  exact (hE.2.2.2.2 i).mpr this

/-- The right row (`ε = -1`) lives on positive even and negative odd cycles. -/
theorem right_cycle {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = -1 * tsgn (p.2 i) * V ((i : ℤ) + 1))
    (i : Fin t) (x : Fin n) (hx : x ∈ cyc i) (hV : V ((x : ℤ) + 1) ≠ 0) :
    (pos i = true ∧ L i % 2 = 0) ∨ (pos i = false ∧ L i % 2 = 1) := by
  have hs := cycle_sign hE (-1) V h i x hx hV
  have hp := hE.2.2.2.2 i
  rcases Nat.even_or_odd (L i) with he | ho
  · rw [he.neg_one_pow, one_mul] at hs
    exact Or.inl ⟨hp.mpr hs, Nat.even_iff.mp he⟩
  · rw [ho.neg_one_pow] at hs
    right
    refine ⟨?_, Nat.odd_iff.mp ho⟩
    cases hpi : pos i
    · rfl
    · have := hp.mp hpi
      rw [this] at hs; norm_num at hs

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The support of a vector on the axes `1..n` (index `x : Fin n` is axis `x + 1`). -/
def supp (n : ℕ) (V : QVec) : Finset (Fin n) := univ.filter (fun x => V ((x : ℤ) + 1) ≠ 0)

/-- A signed permutation moves the support by its permutation. -/
lemma supp_spAct {n : ℕ} (g : SPerm n) (v : QVec) : supp n (spAct g v) = (supp n v).map g.1.toEmbedding := by
  ext y
  simp only [supp, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    refine ⟨g.1.symm y, ?_, by simp⟩
    intro h0
    apply h
    have := spAct_at g v (g.1.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [this, h0, zero_mul]
  · rintro ⟨x, hx, rfl⟩
    rw [spAct_at]
    exact mul_ne_zero hx (tsgn_ne _)

lemma card_supp_spAct {n : ℕ} (g : SPerm n) (v : QVec) : (supp n (spAct g v)).card = (supp n v).card := by
  rw [supp_spAct, card_map]

/-- The cycles of an enumeration that meet the support of `V`. -/
def cycSupp {n t : ℕ} (cyc : Fin t → Finset (Fin n)) (V : QVec) : Finset (Fin t) :=
  univ.filter (fun i => ∃ x ∈ cyc i, V ((x : ℤ) + 1) ≠ 0)

/-- For a row with `p V = ε V` (`ε ≠ 0`), a cycle that meets the support lies in it. -/
lemma cyc_sub_supp {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (hε : ε ≠ 0) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1)) (i : Fin t) (hi : i ∈ cycSupp cyc V) :
    cyc i ⊆ supp n V := by
  simp only [cycSupp, mem_filter, mem_univ, true_and] at hi
  obtain ⟨x, hx, hV⟩ := hi
  intro y hy
  rw [(hE.2.2.1 i).2 x hx] at hy
  simp only [mem_filter, mem_univ, true_and] at hy
  obtain ⟨k, rfl⟩ := hy
  simp only [supp, mem_filter, mem_univ, true_and]
  rw [prop_iter p ε V h x k]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hε) ?_) hV
  rw [prod_ne_zero_iff]
  intro m _
  exact tsgn_ne _

/-- The support is the union of the supported cycles. -/
lemma supp_eq_biUnion {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (hε : ε ≠ 0) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1)) :
    supp n V = (cycSupp cyc V).biUnion cyc := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hE.2.1 x
    rw [mem_biUnion]
    refine ⟨i, ?_, hi⟩
    simp only [supp, mem_filter, mem_univ, true_and] at hx
    simp only [cycSupp, mem_filter, mem_univ, true_and]
    exact ⟨x, hi, hx⟩
  · intro hx
    rw [mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact cyc_sub_supp hE ε hε V h i hi hxi

/-- The weight of the supported cycles is the size of the support. -/
theorem wt_cycSupp {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (hε : ε ≠ 0) (V : QVec)
    (h : ∀ i : Fin n, V ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * V ((i : ℤ) + 1)) :
    AI.wt L (cycSupp cyc V) = (supp n V).card := by
  rw [supp_eq_biUnion hE ε hε V h, card_biUnion]
  · unfold AI.wt
    apply sum_congr rfl
    intro i _
    exact hE.2.2.2.1 i
  · intro i _ j _ hij
    exact hE.1 i j hij

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma supp_neg (n : ℕ) (V : QVec) : supp n (- V) = supp n V := by
  ext x; simp only [supp, mem_filter, mem_univ, true_and, Pi.neg_apply, neg_ne_zero]

lemma card_supp_prefix (n : ℕ) (m : ℕ) (hm : m ≤ n) (V : QVec)
    (hV : ∀ x : Fin n, V ((x : ℤ) + 1) ≠ 0 ↔ (x : ℕ) < m) : (supp n V).card = m := by
  have : supp n V = univ.filter (fun x : Fin n => (x : ℕ) < m) := by
    ext x; simp only [supp, mem_filter, mem_univ, true_and]; exact hV x
  rw [this, Fin.card_filter_val_lt]
  omega

lemma card_supp_interval (n : ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (V : QVec)
    (hV : ∀ x : Fin n, V ((x : ℤ) + 1) ≠ 0 ↔ a ≤ (x : ℕ) ∧ (x : ℕ) < b) : (supp n V).card = b - a := by
  have h1 : univ.filter (fun x : Fin n => (x : ℕ) < b) =
      univ.filter (fun x : Fin n => (x : ℕ) < a) ∪ supp n V := by
    ext x; simp only [supp, mem_filter, mem_univ, true_and, mem_union, hV x]; omega
  have h2 : Disjoint (univ.filter (fun x : Fin n => (x : ℕ) < a)) (supp n V) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [supp, mem_filter, mem_univ, true_and, hV x] at hx hx'
    omega
  have := congrArg Finset.card h1
  rw [card_union_of_disjoint h2, Fin.card_filter_val_lt, Fin.card_filter_val_lt] at this
  omega

lemma pos_mem {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (C : Fin t) (h : pos C = true) :
    C ∈ AI.setP L pos ∪ AI.setE L pos := by
  simp only [AI.setP, AI.setE, mem_union, mem_filter, mem_univ, true_and, AI.IsP, AI.IsE, h]
  omega

lemma right_mem {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (C : Fin t)
    (h : (pos C = true ∧ L C % 2 = 0) ∨ (pos C = false ∧ L C % 2 = 1)) :
    C ∈ AI.setM L pos ∪ AI.setE L pos := by
  simp only [AI.setM, AI.setE, mem_union, mem_filter, mem_univ, true_and, AI.IsM, AI.IsE]
  tauto

/-- The attachment of a pair of a vertex is `g λ_a` for the vertex's realiser. -/
lemma kvert_realiser {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) : ∃ g ∈ WD (2 * M), ∀ w ∈ O, ∀ l, IsLam (M : ℤ) w.1 l → w.2 = spAct g l :=
  (cpf_attach hM hO.2).2

/-- The left support of an `N_i` vertex (`i < M`): nonempty, of weight `2i - 1`, inside `A ∪ E`. -/
theorem left_N {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M) (y : QVec)
    (hy : (- asimp M (2 * i - 1), y) ∈ O) :
    (cycSupp cyc (- y)).Nonempty ∧ (AI.wt L (cycSupp cyc (- y)) : ℤ) = 2 * i - 1 ∧
      cycSupp cyc (- y) ⊆ AI.setP L pos ∪ AI.setE L pos := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := kvert_realiser hM hO
  have hyg : y = spAct g (rowN i) := hg _ hy _ (lam_N hM' i h1 h2)
  have hcl : spAct p y = y := (closure M hM d p O hO).1 i y h1 h2 hy
  have hX : spAct p (- y) = (1 : ℚ) • (- y) := by rw [spAct_neg, hcl, one_smul]
  have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- y) s = 0 := by
    intro s hs; rw [Pi.neg_apply, hyg, spAct_out g _ s hs, neg_zero]
  have hrow := (row_eq_iff p 1 (by norm_num) (- y) hsup).mp hX
  have hwt := wt_cycSupp hE 1 one_ne_zero (- y) hrow
  have hcard : (supp (2 * M) (- y)).card = (2 * i - 1).toNat := by
    rw [supp_neg, hyg, card_supp_spAct]
    apply card_supp_prefix _ _ (by omega)
    intro x
    simp only [rowN]
    split_ifs with hx <;> simp <;> omega
  refine ⟨?_, by rw [hwt, hcard]; omega, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, hcard] at hwt
    simp [AI.wt] at hwt <;> omega
  · intro C hC
    apply pos_mem
    have hC' := hC
    simp only [cycSupp, mem_filter, mem_univ, true_and] at hC'
    obtain ⟨x, hx, hV⟩ := hC'
    exact left_cycle_pos hE (- y) hrow C x hx hV

/-- The right support of a `U_j` vertex (`j ≥ 2`): nonempty, of weight `n - 2j + 1`, inside `B ∪ E`. -/
theorem right_U {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M) (y : QVec)
    (hy : (e (2 * j - 2) + e (2 * j - 1), y) ∈ O) :
    (cycSupp cyc y).Nonempty ∧ (AI.wt L (cycSupp cyc y) : ℤ) = 2 * M - 2 * j + 1 ∧
      cycSupp cyc y ⊆ AI.setM L pos ∪ AI.setE L pos := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := kvert_realiser hM hO
  have hyg : y = spAct g (rowU M j) := hg _ hy _ (lam_U hM' j h1 h2)
  have hcl : - spAct p y = y := (closure M hM d p O hO).2.2.1 j y h1 h2 hy
  have hY : spAct p y = (-1 : ℚ) • y := by rw [neg_one_smul, ← neg_neg (spAct p y), hcl]
  have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → y s = 0 := by
    intro s hs; rw [hyg, spAct_out g _ s hs]
  have hrow := (row_eq_iff p (-1) (by norm_num) y hsup).mp hY
  have hwt := wt_cycSupp hE (-1) (by norm_num) y hrow
  have hcard : (supp (2 * M) y).card = (2 * (M : ℤ) - 1).toNat - (2 * j - 2).toNat := by
    rw [hyg, card_supp_spAct]
    apply card_supp_interval _ _ _ (by omega) (by omega)
    intro x
    simp only [rowU]
    split_ifs with hx <;> simp <;> omega
  refine ⟨?_, by rw [hwt, hcard]; omega, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, hcard] at hwt
    simp [AI.wt] at hwt <;> omega
  · intro C hC
    apply right_mem
    have hC' := hC
    simp only [cycSupp, mem_filter, mem_univ, true_and] at hC'
    obtain ⟨x, hx, hV⟩ := hC'
    exact right_cycle hE y hrow C x hx hV

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma spAct_ne {n : ℕ} (g : SPerm n) (u : QVec) (x : Fin n) :
    spAct g u ((x : ℤ) + 1) ≠ 0 ↔ u (((g.1.symm x : Fin n) : ℤ) + 1) ≠ 0 := by
  have := spAct_at g u (g.1.symm x)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  constructor
  · intro h h0; exact h (by rw [h0, zero_mul])
  · intro h; exact mul_ne_zero h (tsgn_ne _)

/-- The left support of the spin vertex `N_M`: nonempty, of weight `n - 1`, inside `A ∪ E`. -/
theorem left_NM {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (y y' : QVec)
    (hy : (- asimp M (2 * M - 1), y) ∈ O) (hy' : (- asimp M (2 * M), y') ∈ O) :
    (cycSupp cyc (- (y + y'))).Nonempty ∧ (AI.wt L (cycSupp cyc (- (y + y'))) : ℤ) = 2 * M - 1 ∧
      cycSupp cyc (- (y + y')) ⊆ AI.setP L pos ∪ AI.setE L pos := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := kvert_realiser hM hO
  have hyg : y = spAct g (rowNa M) := hg _ hy _ (lam_Na hM')
  have hyg' : y' = spAct g (rowNb M) := hg _ hy' _ (lam_Nb hM')
  have hcl := (closure M hM d p O hO).2.1 y y' hy hy'
  have hX : spAct p (- (y + y')) = (1 : ℚ) • (- (y + y')) := by
    rw [spAct_neg, spAct_add, hcl.1, hcl.2, one_smul, add_comm]
  have hsum : y + y' = spAct g (rowNa M + rowNb M) := by rw [spAct_add, hyg, hyg']
  have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- (y + y')) s = 0 := by
    intro s hs; rw [Pi.neg_apply, hsum, spAct_out g _ s hs, neg_zero]
  have hrow := (row_eq_iff p 1 (by norm_num) _ hsup).mp hX
  have hwt := wt_cycSupp hE 1 one_ne_zero _ hrow
  have hcard : (supp (2 * M) (- (y + y'))).card = (2 * (M : ℤ) - 1).toNat := by
    rw [supp_neg, hsum, card_supp_spAct]
    apply card_supp_prefix _ _ (by omega)
    intro x
    simp only [rowNa, rowNb, Pi.add_apply]
    split_ifs <;> norm_num <;> omega
  refine ⟨?_, by rw [hwt, hcard]; omega, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, hcard] at hwt
    simp [AI.wt] at hwt <;> omega
  · intro C hC
    apply pos_mem
    have hC' := hC
    simp only [cycSupp, mem_filter, mem_univ, true_and] at hC'
    obtain ⟨x, hx, hV⟩ := hC'
    exact left_cycle_pos hE _ hrow C x hx hV

/-- The right support of the spin vertex `U_1`: nonempty, of weight `n - 1`, inside `B ∪ E`. -/
theorem right_U1 {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (y y' : QVec)
    (hy : (e 1 - e (2 * M), y) ∈ O) (hy' : (e 1 + e (2 * M), y') ∈ O) :
    (cycSupp cyc (y + y')).Nonempty ∧ (AI.wt L (cycSupp cyc (y + y')) : ℤ) = 2 * M - 1 ∧
      cycSupp cyc (y + y') ⊆ AI.setM L pos ∪ AI.setE L pos := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := kvert_realiser hM hO
  have hyg : y = spAct g (rowU1 M (-1)) := hg _ hy _ (lam_U1m hM')
  have hyg' : y' = spAct g (rowU1 M 1) := hg _ hy' _ (lam_U1p hM')
  have hcl := (closure M hM d p O hO).2.2.2.1 y y' hy hy'
  have hY : spAct p (y + y') = (-1 : ℚ) • (y + y') := by
    rw [spAct_add, neg_one_smul, ← neg_neg (spAct p y), ← neg_neg (spAct p y'), hcl.1, hcl.2, neg_add, add_comm]
  have hsum : y + y' = spAct g (rowU1 M (-1) + rowU1 M 1) := by rw [spAct_add, hyg, hyg']
  have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y + y') s = 0 := by
    intro s hs; rw [hsum, spAct_out g _ s hs]
  have hrow := (row_eq_iff p (-1) (by norm_num) _ hsup).mp hY
  have hwt := wt_cycSupp hE (-1) (by norm_num) _ hrow
  have hcard : (supp (2 * M) (y + y')).card = (2 * (M : ℤ) - 1).toNat := by
    rw [hsum, card_supp_spAct]
    apply card_supp_prefix _ _ (by omega)
    intro x
    simp only [rowU1, Pi.add_apply]
    split_ifs <;> norm_num <;> omega
  refine ⟨?_, by rw [hwt, hcard]; omega, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, hcard] at hwt
    simp [AI.wt] at hwt <;> omega
  · intro C hC
    apply right_mem
    have hC' := hC
    simp only [cycSupp, mem_filter, mem_univ, true_and] at hC'
    obtain ⟨x, hx, hV⟩ := hC'
    exact right_cycle hE _ hrow C x hx hV

/-- The mixed support of a `P_ab` vertex: the rows `X = y_α - y_β` and `Y = y_α + y_β` have the same supported cycles; they
are nonempty, of weight `2(b - a + 1)`, inside `E`. -/
theorem mixed_P {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) (y y' : QVec)
    (hy : (e (max 1 (2 * a - 2)) - e (2 * b), y) ∈ O) (hy' : (e (2 * a - 1) - e (2 * b + 1), y') ∈ O) :
    cycSupp cyc (y + y') = cycSupp cyc (y - y') ∧
    (cycSupp cyc (y - y')).Nonempty ∧ (AI.wt L (cycSupp cyc (y - y')) : ℤ) = 2 * (b - a + 1) ∧
      cycSupp cyc (y - y') ⊆ AI.setE L pos := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := kvert_realiser hM hO
  have hyg : y = spAct g (rowPa a b) := hg _ hy _ (lam_Pa hM' a b h1 h2 h3)
  have hyg' : y' = spAct g (rowPb a b) := hg _ hy' _ (lam_Pb hM' a b h1 h2 h3)
  have hcl := (closure M hM d p O hO).2.2.2.2 a b y y' h1 h2 h3 hy hy'
  have hX : spAct p (y - y') = (1 : ℚ) • (y - y') := by
    rw [spAct_sub, one_smul, ← neg_neg (spAct p y), ← neg_neg (spAct p y'), hcl.1, hcl.2]; abel
  have hY : spAct p (y + y') = (-1 : ℚ) • (y + y') := by
    rw [spAct_add, neg_one_smul, ← neg_neg (spAct p y), ← neg_neg (spAct p y'), hcl.1, hcl.2]; abel
  have hdif : y - y' = spAct g (rowPa a b - rowPb a b) := by rw [spAct_sub, hyg, hyg']
  have hsum : y + y' = spAct g (rowPa a b + rowPb a b) := by rw [spAct_add, hyg, hyg']
  have hsupX : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y - y') s = 0 := by
    intro s hs; rw [hdif, spAct_out g _ s hs]
  have hsupY : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y + y') s = 0 := by
    intro s hs; rw [hsum, spAct_out g _ s hs]
  have hrowX := (row_eq_iff p 1 (by norm_num) _ hsupX).mp hX
  have hrowY := (row_eq_iff p (-1) (by norm_num) _ hsupY).mp hY
  have hpt : ∀ x : Fin (2 * M), (y + y') ((x : ℤ) + 1) ≠ 0 ↔ (y - y') ((x : ℤ) + 1) ≠ 0 := by
    intro x
    rw [hsum, hdif, spAct_ne, spAct_ne]
    simp only [rowPa, rowPb, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> norm_num <;> omega
  have hS : cycSupp cyc (y + y') = cycSupp cyc (y - y') := by
    ext C; simp only [cycSupp, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hV⟩; exact ⟨x, hx, (hpt x).mp hV⟩
    · rintro ⟨x, hx, hV⟩; exact ⟨x, hx, (hpt x).mpr hV⟩
  have hwt := wt_cycSupp hE 1 one_ne_zero _ hrowX
  have hcard : (supp (2 * M) (y - y')).card = (2 * b).toNat - (2 * a - 2).toNat := by
    rw [hdif, card_supp_spAct]
    apply card_supp_interval _ _ _ (by omega) (by omega)
    intro x
    simp only [rowPa, rowPb, Pi.sub_apply]
    split_ifs <;> norm_num <;> omega
  refine ⟨hS, ?_, by rw [hwt, hcard]; omega, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, hcard] at hwt
    simp [AI.wt] at hwt <;> omega
  · intro C hC
    have hC' := hC
    simp only [cycSupp, mem_filter, mem_univ, true_and] at hC'
    obtain ⟨x, hx, hV⟩ := hC'
    have hp := left_cycle_pos hE _ hrowX C x hx hV
    have hr := right_cycle hE _ hrowY C x hx ((hpt x).mpr hV)
    simp only [AI.setE, mem_filter, mem_univ, true_and, AI.IsE]
    rcases hr with hr | hr
    · exact hr
    · rw [hp] at hr; exact absurd hr.1 (by decide)

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma leftIdx_of {t : ℕ} (L : Fin t → ℕ) (S : Finset (Fin t)) (i : ℤ) (h : (AI.wt L S : ℤ) = 2 * i - 1) :
    (L57J.leftIdx L S : ℤ) = i := by
  unfold L57J.leftIdx; omega

lemma rightIdx_of (M : ℕ) {t : ℕ} (L : Fin t → ℕ) (S : Finset (Fin t)) (j : ℤ) (hj : 1 ≤ j) (hjM : j ≤ M)
    (h : (AI.wt L S : ℤ) = 2 * M - 2 * j + 1) : (L57J.rightIdx (2 * M) L S : ℤ) = j := by
  unfold L57J.rightIdx; omega

/-- An `N_i` vertex (`i < M`) gives a left label of index `i`, for any signs on its support. -/
theorem label_N {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M) (y : QVec)
    (hy : (- asimp M (2 * i - 1), y) ∈ O) (f : Fin t → Option Bool) (hf : AI.dom f = cycSupp cyc (- y)) :
    L57J.IsLeftLabel (2 * M) L pos (cycSupp cyc (- y)) f ∧ (L57J.leftIdx L (cycSupp cyc (- y)) : ℤ) = i := by
  obtain ⟨hne, hw, hsub⟩ := left_N hM hO hE i h1 h2 y hy
  exact ⟨⟨hne, by omega, hsub, by omega, hf⟩, leftIdx_of L _ i hw⟩

/-- The spin vertex `N_M` gives a left label of index `M`. -/
theorem label_NM {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (y y' : QVec)
    (hy : (- asimp M (2 * M - 1), y) ∈ O) (hy' : (- asimp M (2 * M), y') ∈ O)
    (f : Fin t → Option Bool) (hf : AI.dom f = cycSupp cyc (- (y + y'))) :
    L57J.IsLeftLabel (2 * M) L pos (cycSupp cyc (- (y + y'))) f ∧
      (L57J.leftIdx L (cycSupp cyc (- (y + y'))) : ℤ) = M := by
  obtain ⟨hne, hw, hsub⟩ := left_NM hM hO hE y y' hy hy'
  exact ⟨⟨hne, by omega, hsub, by omega, hf⟩, leftIdx_of L _ M hw⟩

/-- A `U_j` vertex (`j ≥ 2`) gives a right label of index `j`. -/
theorem label_U {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M) (y : QVec)
    (hy : (e (2 * j - 2) + e (2 * j - 1), y) ∈ O) (g : Fin t → Option Bool) (hg : AI.dom g = cycSupp cyc y) :
    L57J.IsRightLabel (2 * M) L pos (cycSupp cyc y) g ∧ (L57J.rightIdx (2 * M) L (cycSupp cyc y) : ℤ) = j := by
  obtain ⟨hne, hw, hsub⟩ := right_U hM hO hE j h1 h2 y hy
  exact ⟨⟨hne, by omega, hsub, by omega, hg⟩, rightIdx_of M L _ j (by omega) h2 hw⟩

/-- The spin vertex `U_1` gives a right label of index `1`. -/
theorem label_U1 {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (y y' : QVec)
    (hy : (e 1 - e (2 * M), y) ∈ O) (hy' : (e 1 + e (2 * M), y') ∈ O)
    (g : Fin t → Option Bool) (hg : AI.dom g = cycSupp cyc (y + y')) :
    L57J.IsRightLabel (2 * M) L pos (cycSupp cyc (y + y')) g ∧
      (L57J.rightIdx (2 * M) L (cycSupp cyc (y + y')) : ℤ) = 1 := by
  obtain ⟨hne, hw, hsub⟩ := right_U1 hM hO hE y y' hy hy'
  exact ⟨⟨hne, by omega, hsub, by omega, hg⟩, rightIdx_of M L _ 1 le_rfl (by omega) (by omega)⟩

/-- A `P_ab` vertex gives a mixed label with interval `[a, b]`, for any left and right signs on its support. -/
theorem label_P {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (a b : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) (y y' : QVec)
    (hy : (e (max 1 (2 * (a : ℤ) - 2)) - e (2 * (b : ℤ)), y) ∈ O)
    (hy' : (e (2 * (a : ℤ) - 1) - e (2 * (b : ℤ) + 1), y') ∈ O)
    (f g : Fin t → Option Bool) (hf : AI.dom f = cycSupp cyc (y - y')) (hg : AI.dom g = cycSupp cyc (y - y')) :
    L57J.IsMixedLabel (2 * M) L pos (cycSupp cyc (y - y')) f g a b := by
  obtain ⟨-, hne, hw, hsub⟩ := mixed_P hM hO hE (a : ℤ) (b : ℤ) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by omega) y y' hy hy'
  refine ⟨hne, hsub, hf, hg, h1, h2, by omega, by omega⟩

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- A pair fixed by the twist, with an almost positive root and a realised attachment, is a vertex of `K(p)` (for every `d`). -/
theorem vertex_fixed {M : ℕ} (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (a : Vec) (ha : a ∈ AP (M : ℤ)) (l : QVec)
    (hl : IsLam (M : ℤ) a l) (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M))
    (htw : twist M p (a, spAct g l) = (a, spAct g l)) : IsKVertex M d p {(a, spAct g l)} := by
  refine ⟨⟨(a, spAct g l), mem_singleton_self _, ?_⟩, ?_, ?_, ?_⟩
  · ext w
    simp only [coe_singleton, Set.mem_singleton_iff, torbit, Set.mem_range]
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩; exact Function.iterate_fixed htw k
  · intro v hv; rw [mem_singleton] at hv; subst hv; exact ha
  · intro v hv u hu hne
    rw [mem_singleton] at hv hu; subst hv; subst hu; exact absurd rfl hne
  · refine ⟨g, hg, fun v hv => ⟨l, ?_, ?_⟩⟩
    · rw [mem_singleton] at hv; subst hv; exact hl
    · rw [mem_singleton] at hv; subst hv; rfl

/-- `N_i` (`i < M`): every `g ∈ W(D_n)` with `p (g λ) = g λ` gives the vertex `{(-a_(2i-1), g λ)}`. -/
theorem vertex_N {M : ℕ} (hM : 2 ≤ M) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M)
    (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M)) (h : spAct p (spAct g (rowN i)) = spAct g (rowN i)) :
    IsKVertex M d p {(- asimp M (2 * i - 1), spAct g (rowN i))} := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  apply vertex_fixed d p _ (Or.inr ⟨2 * i - 1, by omega, by omega, rfl⟩) _ (lam_N hM' i h1 h2) g hg
  rw [(twist_carriers M hM p _).1 i h1 h2, h]

/-- `U_j` (`j ≥ 2`): every `g ∈ W(D_n)` with `p (g λ) = -(g λ)` gives the vertex `{(e_(2j-2) + e_(2j-1), g λ)}`. -/
theorem vertex_U {M : ℕ} (hM : 2 ≤ M) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M)
    (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M)) (h : spAct p (spAct g (rowU M j)) = - spAct g (rowU M j)) :
    IsKVertex M d p {(e (2 * j - 2) + e (2 * j - 1), spAct g (rowU M j))} := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  apply vertex_fixed d p _ (Or.inl ⟨2 * j - 2, 2 * j - 1, by omega, by omega, by omega, Or.inr rfl⟩) _
    (lam_U hM' j h1 h2) g hg
  rw [(twist_carriers M hM p _).2.2.2.1 j h1 h2, h, neg_neg]

end L57ID2

end

open Classical

