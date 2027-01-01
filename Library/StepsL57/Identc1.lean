/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Main
public import Library.Base011.Iso

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace AI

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

/-- For each face `s` of the complex `alloc n L pos`: `H~_i(link s; ℤ) = 0` for `-1 ≤ i < D - |s| - 1`, where `D` is the number
of vertices of a facet; for every linear order on the vertices (used only to orient faces). -/
def LinkExact : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AV t (n / 2))], OpenA n L pos →
    ∀ s ∈ alloc n L pos, ∀ i : ℤ, -1 ≤ i → i < (facetCard L pos : ℤ) - (s.card : ℤ) - 1 →
      Subsingleton (homology (link (alloc n L pos) s) i)

/-- **The structure of `Alloc_int(n, T)`** (from the definitions, every `n` and every cycle data): it is a finite simplicial
complex; membership is `IsAllocFace`; `Compatible` is symmetric and irreflexive; the link of a face `s` is the set of faces
disjoint from `s` all of whose vertices are compatible with every vertex of `s` (for every linear order on the vertices, which the
kit's `link` carries and which plays no role here); a valid vertex compatible with a valid vertex on the
left terminal interval `(0, m)` is not a right vertex, and one compatible with a valid vertex on the right terminal interval
`(1, m + 1)` is not a left vertex. -/
def AllocStructure : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AV t (n / 2))],
    IsComplex (alloc n L pos) ∧
    (∀ s : Finset (AV t (n / 2)), s ∈ alloc n L pos ↔ IsAllocFace n L pos s) ∧
    (∀ v u : AV t (n / 2), Compatible v u → Compatible u v) ∧
    (∀ v : AV t (n / 2), ¬ Compatible v v) ∧
    (∀ s ∈ alloc n L pos, link (alloc n L pos) s =
        (alloc n L pos).filter (fun r => Disjoint r s ∧ ∀ v ∈ r, ∀ u ∈ s, Compatible v u)) ∧
    (∀ v u : AV t (n / 2), ValidVertex n L pos v → ValidVertex n L pos u → Compatible v u →
        (IsLeftSpin (n / 2) (lo v) (hi v) → ¬ IsRight (n / 2) (hi u)) ∧
        (IsRightSpin (n / 2) (lo v) (hi v) → ¬ IsLeft (lo u)))

def ALLOCDEF : Prop := AllocStructure

end AI

open Classical

noncomputable section

namespace L57C1

/-- Vectors: integer functions on the axes (only the axes `1..n` are used). -/
abbrev Vec := ℤ → ℤ

/-- The standard coordinate vector at axis `x`. -/
def e (x : ℤ) : Vec := fun t => if t = x then 1 else 0

/-- The simple roots of `D_n`, `n = 2M`: `a_k = e_k - e_(k+1)` for `k < n`, `a_n = e_(n-1) + e_n`. -/
def asimp (M k : ℤ) : Vec := if k < 2 * M then e k - e (k + 1) else e (2 * M - 1) + e (2 * M)

/-- The almost positive roots: `e_x - e_y`, `e_x + e_y` for `1 ≤ x < y ≤ n`, and the negative simples `-a_k`,
`1 ≤ k ≤ n`. -/
def AP (M : ℤ) : Set Vec :=
  {v | ∃ x y : ℤ, 1 ≤ x ∧ x < y ∧ y ≤ 2 * M ∧ (v = e x - e y ∨ v = e x + e y)} ∪
  {v | ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * M ∧ v = - asimp M k}

/-- The standard inner product on the axes `1..n`. -/
def dot (M : ℤ) (v w : Vec) : ℤ := ∑ t ∈ Finset.Icc 1 (2 * M), v t * w t

/-- The orthogonal reflection in the simple root `a_i` (a root of squared length 2): `v ↦ v - ⟨v, a_i⟩ a_i`. -/
def sref (M i : ℤ) (v : Vec) : Vec := v - (dot M v (asimp M i)) • asimp M i

/-- White nodes: the even `i` with `2 ≤ i ≤ n - 2`. -/
def White (M i : ℤ) : Prop := i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * M - 2

/-- Membership of node `i` in colour `U`: `true` = `W` (white), `false` = `B` (black: the other `i` in `1..n`). -/
def InU (M : ℤ) : Bool → ℤ → Prop
  | true, i => White M i
  | false, i => 1 ≤ i ∧ i ≤ 2 * M ∧ ¬ White M i

/-- `prodRefAux M U m v`: the reflections `s_i` for the nodes `i ≤ m` of colour `U`, applied to `v` in increasing
order of `i`. -/
def prodRefAux (M : ℤ) (U : Bool) : ℕ → Vec → Vec
  | 0, v => v
  | m + 1, v => if InU M U ((m : ℤ) + 1) then sref M ((m : ℤ) + 1) (prodRefAux M U m v) else prodRefAux M U m v

/-- The product of the simple reflections of colour `U` (all nodes `1..n`). -/
def prodRef (M : ℤ) (U : Bool) (v : Vec) : Vec := prodRefAux M U (2 * M).toNat v

/-- The colour involution `τ_U`: it fixes the negative simples `-a_k` with `k` not of colour `U`, and otherwise
applies the product of the simple reflections of colour `U`. -/
def tau (M : ℤ) (U : Bool) (α : Vec) : Vec :=
  if ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * M ∧ ¬ InU M U k ∧ α = - asimp M k then α else prodRef M U α

/-- `dl` negates the axis `n`. -/
def dl (M : ℤ) (v : Vec) : Vec := fun t => if t = 2 * M then - v t else v t

/-- `σ = τ_W dl`. -/
def sig (M : ℤ) (v : Vec) : Vec := tau M true (dl M v)

/-- The carrier (the `σ`-orbit) of `α`. -/
def orbit (M : ℤ) (α : Vec) : Set Vec := Set.range (fun m : ℕ => (sig M)^[m] α)

/-- The compatibility degree axioms: invariance under simultaneous `τ_W` and simultaneous `τ_B` on almost positive
roots, and `d(-a_k, β) = max([β : a_k], 0)` for every node `k` and every almost positive `β`, where `c` is any
coefficient function writing `β` in the simple roots. -/
def IsDeg (M : ℤ) (d : Vec → Vec → ℤ) : Prop :=
  (∀ (U : Bool) (α β : Vec), α ∈ AP M → β ∈ AP M → d (tau M U α) (tau M U β) = d α β) ∧
  (∀ (k : ℤ) (β : Vec) (c : ℤ → ℤ), 1 ≤ k → k ≤ 2 * M → β ∈ AP M →
    β = ∑ j ∈ Finset.Icc 1 (2 * M), c j • asimp M j → d (- asimp M k) β = max (c k) 0)

/-- Internal compatibility of a set of roots: every pair of distinct roots in it has degree zero. -/
def IntComp (d : Vec → Vec → ℤ) (S : Set Vec) : Prop := ∀ α ∈ S, ∀ β ∈ S, α ≠ β → d α β = 0

/-- Mutual compatibility of two sets of roots: every pair of distinct roots across them is compatible (degree zero
in both orders). -/
def MutComp (d : Vec → Vec → ℤ) (S T : Set Vec) : Prop :=
  ∀ α ∈ S, ∀ β ∈ T, α ≠ β → d α β = 0 ∧ d β α = 0

/-- Carrier labels: `N i`, `U j`, `P a b`. -/
inductive Lab where
  | N (i : ℤ)
  | U (j : ℤ)
  | P (a b : ℤ)

/-- Index ranges: `1 ≤ i, j ≤ M`, `1 ≤ a ≤ b ≤ M - 1`. -/
def LabValid (M : ℤ) : Lab → Prop
  | .N i => 1 ≤ i ∧ i ≤ M
  | .U j => 1 ≤ j ∧ j ≤ M
  | .P a b => 1 ≤ a ∧ a ≤ b ∧ b ≤ M - 1

/-- The three families: `N_i = {-a_(2i-1)}` (`i < M`), `N_M = {-a_(n-1), -a_n}`;
`U_j = {e_(2j-2) + e_(2j-1)}` (`j > 1`), `U_1 = {e_1 - e_n, e_1 + e_n}`;
`P_ab = {e_(max(1, 2a-2)) - e_(2b), e_(2a-1) - e_(2b+1)}`. -/
def carrier (M : ℤ) : Lab → Set Vec
  | .N i => if i < M then {- asimp M (2 * i - 1)} else {- asimp M (2 * M - 1), - asimp M (2 * M)}
  | .U j => if 1 < j then {e (2 * j - 2) + e (2 * j - 1)} else {e 1 - e (2 * M), e 1 + e (2 * M)}
  | .P a b => {e (max 1 (2 * a - 2)) - e (2 * b), e (2 * a - 1) - e (2 * b + 1)}

/-- The assigned diagonals in the polygon with cyclic vertices `0, ..., M+2`: `N_i ↦ (0, i+1)`, `U_j ↦ (j, M+2)`,
`P_ab ↦ (a, b+2)`. -/
def diag (M : ℤ) : Lab → ℤ × ℤ
  | .N i => (0, i + 1)
  | .U j => (j, M + 2)
  | .P a b => (a, b + 2)

/-- Two diagonals `(p₁, p₂)`, `(q₁, q₂)` (`p₁ < p₂`, `q₁ < q₂`, vertices in cyclic order) cross, i.e. their
relative interiors meet, exactly when their endpoints strictly alternate. -/
def Cross (p q : ℤ × ℤ) : Prop := (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

/-- for every `M ≥ 2` a compatibility degree exists, and for every compatibility degree `d`: the internally
compatible carriers (`σ`-orbits of almost positive roots) are exactly `N_i`, `U_j`, `P_ab`; and two distinct carriers
of these families are mutually compatible if and only if their assigned diagonals do not cross. -/
def C1Statement : Prop :=
  ∀ M : ℤ, 2 ≤ M → (∃ d : Vec → Vec → ℤ, IsDeg M d) ∧
    ∀ d : Vec → Vec → ℤ, IsDeg M d →
      (∀ S : Set Vec, ((∃ α ∈ AP M, S = orbit M α) ∧ IntComp d S) ↔ ∃ L : Lab, LabValid M L ∧ S = carrier M L) ∧
      (∀ L L' : Lab, LabValid M L → LabValid M L' → carrier M L ≠ carrier M L' →
        (MutComp d (carrier M L) (carrier M L') ↔ ¬ Cross (diag M L) (diag M L')))

end L57C1

end

open Classical

noncomputable section

namespace L57K

open L57C1

/-- Rational vectors on the axes (only the axes `1..n` are used). -/
abbrev QVec := ℤ → ℚ

/-- The rational coordinate vector at axis `x`. -/
def eQ (x : ℤ) : QVec := fun t => if t = x then 1 else 0

/-- A signed permutation of `R^n`: `π` a permutation of `Fin n` and signs `t : Fin n → Bool` (`true` = `+1`), acting by
`p e_(i+1) = t_i e_(π i + 1)` (index `i : Fin n` is the axis `i + 1`). -/
abbrev SPerm (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The sign `±1` of a Boolean (`true` = `+1`). -/
def tsgn (b : Bool) : ℚ := if b then 1 else -1

/-- The action of a signed permutation `p = (π, t)` on a rational vector, by linearity from `p e_x = t_x e_(p x)`:
`p y = ∑_x y_x t_x e_(π x)` over the axes `x = 1..n`. -/
def spAct {n : ℕ} (p : SPerm n) (y : QVec) : QVec :=
  ∑ i : Fin n, (y ((i : ℤ) + 1) * tsgn (p.2 i)) • eQ ((p.1 i : ℤ) + 1)

/-- `W(D_n)` := the signed permutations with sign product `+1`. -/
def WD (n : ℕ) : Finset (SPerm n) :=
  Finset.univ.filter (fun g => ∏ i : Fin n, tsgn (g.2 i) = 1)

/-- The fundamental weights of `D_n`, `n = 2M` (dual to the simple roots `asimp`): `ω_i = e_1 + … + e_i` for
`1 ≤ i ≤ n - 2`, `ω_(n-1) = (e_1 + … + e_(n-1) - e_n) / 2`, `ω_n = (e_1 + … + e_(n-1) + e_n) / 2`. -/
def omega (M i : ℤ) : QVec :=
  if i ≤ 2 * M - 2 then ∑ x ∈ Finset.Icc 1 i, eQ x
  else if i = 2 * M - 1 then (1 / 2 : ℚ) • ((∑ x ∈ Finset.Icc 1 (2 * M - 1), eQ x) - eQ (2 * M))
  else (1 / 2 : ℚ) • ((∑ x ∈ Finset.Icc 1 (2 * M - 1), eQ x) + eQ (2 * M))

/-- `y = λ_a`: `λ_a` := the sum of the simple-root coefficients of `a` times the fundamental weights, the white terms
negated: `a = ∑_k c_k a_k` and `y = ∑_k ε_k c_k ω_k` with `ε_k = -1` for white `k`, `+1` otherwise (`k = 1..n`). -/
def IsLam (M : ℤ) (a : Vec) (y : QVec) : Prop :=
  ∃ c : ℤ → ℤ, a = ∑ k ∈ Finset.Icc 1 (2 * M), c k • asimp M k ∧
    y = ∑ k ∈ Finset.Icc 1 (2 * M), ((if White M k then (-1 : ℚ) else 1) * (c k : ℚ)) • omega M k

/-- compatible roots := two roots of `AP` of compatibility degree `0` (in both orders) for the degree `d`. -/
def CompatR (M : ℤ) (d : Vec → Vec → ℤ) (α β : Vec) : Prop :=
  α ∈ AP M ∧ β ∈ AP M ∧ d α β = 0 ∧ d β α = 0

/-- CPF face := a set of pairwise compatible roots `a` with attached vectors `g λ_a` for ONE common `g` in `W(D_n)`:
a finite set `F` of pairs `(a, y)` whose roots are almost positive, two distinct pairs carry distinct compatible roots,
and one `g ∈ W(D_n)` has `y = g λ_a` for every pair. -/
def IsCPF (M : ℕ) (d : Vec → Vec → ℤ) (F : Finset (Vec × QVec)) : Prop :=
  (∀ v ∈ F, v.1 ∈ AP (M : ℤ)) ∧
  (∀ v ∈ F, ∀ u ∈ F, v ≠ u → v.1 ≠ u.1 ∧ CompatR (M : ℤ) d v.1 u.1) ∧
  ∃ g ∈ WD (2 * M), ∀ v ∈ F, ∃ l : QVec, IsLam (M : ℤ) v.1 l ∧ v.2 = spAct g l

/-- `twist` := the map sending `(a, y)` to `(τ_white dl a, s p y)`, `dl` negating `e_n`, `s = +1` if `dl a` is a negative
black simple root and `-1` otherwise. -/
def twist (M : ℕ) (p : SPerm (2 * M)) (v : Vec × QVec) : Vec × QVec :=
  (tau (M : ℤ) true (dl (M : ℤ) v.1),
    (if ∃ k : ℤ, InU (M : ℤ) false k ∧ dl (M : ℤ) v.1 = - asimp (M : ℤ) k then (1 : ℚ) else -1) • spAct p v.2)

/-- The twist orbit of a pair. -/
def torbit (M : ℕ) (p : SPerm (2 * M)) (v : Vec × QVec) : Set (Vec × QVec) :=
  Set.range (fun k : ℕ => (twist M p)^[k] v)

/-- The almost positive roots as a finite list (the same vectors as `AP`): `e_x - e_y`, `e_x + e_y` for
`1 ≤ x < y ≤ n` and `-a_k` for `1 ≤ k ≤ n`. -/
def APfin (M : ℤ) : Finset Vec :=
  (((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * M))).filter (fun xy => xy.1 < xy.2)).biUnion
      (fun xy => {e xy.1 - e xy.2, e xy.1 + e xy.2}) ∪
    (Finset.Icc 1 (2 * M)).image (fun k => - asimp M k)

/-- `λ_a` as a vector (the unique `y` with `IsLam M a y` for an almost positive `a`; `0` if there is none). -/
def lamv (M : ℤ) (a : Vec) : QVec :=
  if h : ∃ y, IsLam M a y then Classical.choose h else 0

/-- The finite set of all pairs `(a, g λ_a)`, `a` almost positive, `g ∈ W(D_n)`: every pair of every CPF face is here. -/
def pairs (M : ℕ) : Finset (Vec × QVec) :=
  ((APfin (M : ℤ)) ×ˢ (WD (2 * M))).image (fun ag => (ag.1, spAct ag.2 (lamv (M : ℤ) ag.1)))

/-- A vertex of `K(p)`: a twist orbit that is a CPF face. -/
def IsKVertex (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (O : Finset (Vec × QVec)) : Prop :=
  (∃ v ∈ O, (O : Set (Vec × QVec)) = torbit M p v) ∧ IsCPF M d O

/-- The vertices of `K(p)` (each is a set of pairs inside `pairs M`). -/
def Kverts (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) : Finset (Finset (Vec × QVec)) :=
  (pairs M).powerset.filter (IsKVertex M d p)

/-- `K(p)` := the simplicial complex whose vertices are the twist orbits that are CPF faces and whose faces are the sets
of vertices whose union is a CPF face (the empty set included). -/
def Kp (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) : Finset (Finset (Finset (Vec × QVec))) :=
  (Kverts M d p).powerset.filter (fun s => IsCPF M d (s.biUnion id))

end L57K

end

namespace L57J

open F1 Classical

/-- The labels of `J_(1,1)` for `t` cycles and rank `n` (`M = n / 2`), as raw data: a left pure label `(S, f)` (support `S`,
signs `f`), a right pure label `(S, g)`, or a mixed label `(S, f, g, a, b)` (support `S`, left signs `f`, right signs `g`,
interval `[a, b]` with `a, b ∈ {0, …, M - 1}`).  Which raw data are labels is `IsLabel`. -/
def Lab (t n : ℕ) : Type :=
  (Finset (Fin t) × (Fin t → Option Bool)) ⊕ (Finset (Fin t) × (Fin t → Option Bool)) ⊕
    (Finset (Fin t) × (Fin t → Option Bool) × (Fin t → Option Bool) × Fin (n / 2) × Fin (n / 2))

noncomputable instance instDecEqLab (t n : ℕ) : DecidableEq (Lab t n) :=
  inferInstanceAs (DecidableEq ((Finset (Fin t) × (Fin t → Option Bool)) ⊕ (Finset (Fin t) × (Fin t → Option Bool)) ⊕
    (Finset (Fin t) × (Fin t → Option Bool) × (Fin t → Option Bool) × Fin (n / 2) × Fin (n / 2))))

noncomputable instance instFintypeLab (t n : ℕ) : Fintype (Lab t n) :=
  inferInstanceAs (Fintype ((Finset (Fin t) × (Fin t → Option Bool)) ⊕ (Finset (Fin t) × (Fin t → Option Bool)) ⊕
    (Finset (Fin t) × (Fin t → Option Bool) × (Fin t → Option Bool) × Fin (n / 2) × Fin (n / 2))))

/-- The index `i := (w + 1) / 2` of a left pure label of weight `w = w(S)`. -/
def leftIdx {t : ℕ} (L : Fin t → ℕ) (S : Finset (Fin t)) : ℕ := (AI.wt L S + 1) / 2

/-- The index `j := M + 1 - (w + 1) / 2` of a right pure label of weight `w = w(S)`, `M = n / 2`. -/
def rightIdx (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (S : Finset (Fin t)) : ℕ := n / 2 + 1 - (AI.wt L S + 1) / 2

/-- left pure label := a nonempty proper set `S` of cycles (proper among all cycles: `w(S) ≤ n - 1`) inside `A ∪ E` of odd
weight `w(S)`, with a sign on each member (`dom f = S`). -/
def IsLeftLabel (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (S : Finset (Fin t)) (f : Fin t → Option Bool) :
    Prop :=
  S.Nonempty ∧ AI.wt L S ≤ n - 1 ∧ S ⊆ AI.setP L pos ∪ AI.setE L pos ∧ AI.wt L S % 2 = 1 ∧ AI.dom f = S

/-- right pure label := a nonempty proper set `S` of cycles (proper among all cycles: `w(S) ≤ n - 1`) inside `B ∪ E` of odd
weight `w(S)`, with a sign on each member (`dom g = S`). -/
def IsRightLabel (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (S : Finset (Fin t)) (g : Fin t → Option Bool) :
    Prop :=
  S.Nonempty ∧ AI.wt L S ≤ n - 1 ∧ S ⊆ AI.setM L pos ∪ AI.setE L pos ∧ AI.wt L S % 2 = 1 ∧ AI.dom g = S

/-- mixed label := a nonempty set `S` of cycles inside `E`, two signs on each member (a left sign `f`, a right sign `g`,
`dom f = dom g = S`), and an interval `[a, b]` of integers with `1 ≤ a ≤ b ≤ M - 1` and `b - a + 1 = w(S) / 2`. -/
def IsMixedLabel (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (S : Finset (Fin t)) (f g : Fin t → Option Bool)
    (a b : ℕ) : Prop :=
  S.Nonempty ∧ S ⊆ AI.setE L pos ∧ AI.dom f = S ∧ AI.dom g = S ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ n / 2 - 1 ∧ b - a + 1 = AI.wt L S / 2

/-- label := a left pure label, a right pure label or a mixed label. -/
def IsLabel (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Lab t n → Prop
  | Sum.inl (S, f) => IsLeftLabel n L pos S f
  | Sum.inr (Sum.inl (S, g)) => IsRightLabel n L pos S g
  | Sum.inr (Sum.inr (S, f, g, a, b)) => IsMixedLabel n L pos S f g a b

/-- label-compatible (for two distinct labels): (same-role pure) the support of one strictly contains the other's and the
signs of the larger restrict to those of the smaller; (a left label of index `i` and a right label of index `j`) the supports
are disjoint and the total weight is `< n`; (two mixed labels) the supports and the intervals are both strictly nested with
both signs restricting, or the supports are disjoint and some integer lies strictly between the two intervals; (a left label of
index `i` and a mixed label `[a, b]`) the supports are disjoint and `i < a`, or the left support contains the mixed support with
matching left signs and `i > b`; (a right label of index `j` and a mixed label `[a, b]`) the right support contains the mixed
support with matching right signs and `j ≤ a`, or the supports are disjoint and `j ≥ b + 2`.  The mixed cases with the pure label
second are the same conditions. -/
def LabCompat (n : ℕ) {t : ℕ} (L : Fin t → ℕ) : Lab t n → Lab t n → Prop
  | Sum.inl (S, f), Sum.inl (S', f') =>
      (S ⊂ S' ∧ ∀ C ∈ S, f' C = f C) ∨ (S' ⊂ S ∧ ∀ C ∈ S', f C = f' C)
  | Sum.inr (Sum.inl (S, g)), Sum.inr (Sum.inl (S', g')) =>
      (S ⊂ S' ∧ ∀ C ∈ S, g' C = g C) ∨ (S' ⊂ S ∧ ∀ C ∈ S', g C = g' C)
  | Sum.inr (Sum.inr (S, f, g, a, b)), Sum.inr (Sum.inr (S', f', g', c, d)) =>
      (S ⊂ S' ∧ (c : ℕ) ≤ a ∧ (b : ℕ) ≤ d ∧ (a, b) ≠ (c, d) ∧ ∀ C ∈ S, f' C = f C ∧ g' C = g C) ∨
      (S' ⊂ S ∧ (a : ℕ) ≤ c ∧ (d : ℕ) ≤ b ∧ (a, b) ≠ (c, d) ∧ ∀ C ∈ S', f C = f' C ∧ g C = g' C) ∨
      (Disjoint S S' ∧ ∃ k : ℕ, ((b : ℕ) < k ∧ k < c) ∨ ((d : ℕ) < k ∧ k < a))
  | Sum.inl (S, _), Sum.inr (Sum.inl (U, _)) => Disjoint S U ∧ AI.wt L S + AI.wt L U < n
  | Sum.inr (Sum.inl (U, _)), Sum.inl (S, _) => Disjoint S U ∧ AI.wt L S + AI.wt L U < n
  | Sum.inl (S, f), Sum.inr (Sum.inr (U, f', _, a, b)) =>
      (Disjoint S U ∧ leftIdx L S < (a : ℕ)) ∨ (U ⊆ S ∧ (∀ C ∈ U, f C = f' C) ∧ (b : ℕ) < leftIdx L S)
  | Sum.inr (Sum.inr (U, f', _, a, b)), Sum.inl (S, f) =>
      (Disjoint S U ∧ leftIdx L S < (a : ℕ)) ∨ (U ⊆ S ∧ (∀ C ∈ U, f C = f' C) ∧ (b : ℕ) < leftIdx L S)
  | Sum.inr (Sum.inl (S, g)), Sum.inr (Sum.inr (U, _, g', a, b)) =>
      (U ⊆ S ∧ (∀ C ∈ U, g C = g' C) ∧ rightIdx n L S ≤ (a : ℕ)) ∨ (Disjoint S U ∧ (b : ℕ) + 2 ≤ rightIdx n L S)
  | Sum.inr (Sum.inr (U, _, g', a, b)), Sum.inr (Sum.inl (S, g)) =>
      (U ⊆ S ∧ (∀ C ∈ U, g C = g' C) ∧ rightIdx n L S ≤ (a : ℕ)) ∨ (Disjoint S U ∧ (b : ℕ) + 2 ≤ rightIdx n L S)

/-- The faces of `J_(1,1)`: sets of labels, pairwise label-compatible. -/
def IsJFace (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (s : Finset (Lab t n)) : Prop :=
  (∀ x ∈ s, IsLabel n L pos x) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → LabCompat n L x y

/-- `J_(1,1)(A, B, E, Z)` := the simplicial complex whose faces are the sets of pairwise label-compatible labels, the set with
no label included. -/
noncomputable def J11 (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Finset (Lab t n)) :=
  (Finset.univ : Finset (Finset (Lab t n))).filter (IsJFace n L pos)

/-- `k` as an end point in `{0, …, m + 1}` (the minimum with `m + 1` only makes `lambda` total; for every label `k ≤ m + 1`). -/
def toEnd (m k : ℕ) : Fin (m + 2) := ⟨min k (m + 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.lt_succ_self _)⟩

/-- `lambda` := the map sending a left label of index `i` with support `S` and signs `f` to `([0, i], S, f, nowhere)`, a right
label of index `j` with support `S` and signs `g` to `([j, m + 1], S, nowhere, g)`, and a mixed label `[a, b]` with support
`S`, left signs `f` and right signs `g` to `([a, b + 1], S, f, g)` (`nowhere` = the sign function defined nowhere). -/
def lam (n : ℕ) {t : ℕ} (L : Fin t → ℕ) : Lab t n → AI.AV t (n / 2)
  | Sum.inl (S, f) => (toEnd (n / 2) 0, toEnd (n / 2) (leftIdx L S), S, f, fun _ => none)
  | Sum.inr (Sum.inl (S, g)) => (toEnd (n / 2) (rightIdx n L S), toEnd (n / 2) (n / 2 + 1), S, fun _ => none, g)
  | Sum.inr (Sum.inr (S, f, g, a, b)) => (toEnd (n / 2) a, toEnd (n / 2) ((b : ℕ) + 1), S, f, g)

/-- positive lengths summing to `n`), `lambda` maps labels to valid vertices of `Alloc_int(n, T)`, is injective on
labels and onto the valid vertices, and two distinct labels are label-compatible exactly when their images are
vertex-compatible; hence `lambda` is a simplicial isomorphism `J_(1,1)(A, B, E, Z) ≅ Alloc_int(n, T)` and `J_(1,1)` is
Cohen-Macaulay over `ℤ` exactly when `Alloc_int(n, T)` is (for every linear order on the two vertex types, which only orients
faces). -/
def C3Statement : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), AI.ValidType n L pos →
    (∀ x : Lab t n, IsLabel n L pos x → AI.ValidVertex n L pos (lam n L x)) ∧
    (∀ x y : Lab t n, IsLabel n L pos x → IsLabel n L pos y → lam n L x = lam n L y → x = y) ∧
    (∀ v : AI.AV t (n / 2), AI.ValidVertex n L pos v → ∃ x : Lab t n, IsLabel n L pos x ∧ lam n L x = v) ∧
    (∀ x y : Lab t n, IsLabel n L pos x → IsLabel n L pos y → x ≠ y →
      (LabCompat n L x y ↔ AI.Compatible (lam n L x) (lam n L y))) ∧
    (∀ [LinearOrder (Lab t n)] [LinearOrder (AI.AV t (n / 2))],
      F11.SimpIso (J11 n L pos) (AI.alloc n L pos) ∧ (IsCM (J11 n L pos) ↔ IsCM (AI.alloc n L pos)))

end L57J

open Classical

noncomputable section

namespace L57ID

open L57C1 L57K

/-- `cyc`, `L`, `pos` enumerate the signed cycles of `p`: the `cyc i` are pairwise disjoint, cover the axes, each is the full
cycle of the underlying permutation through each of its points (its forward orbit), `L i` is its length and `pos i` is `true` exactly when the
product of the signs of `p` on it is `+1`. -/
def IsCycleEnum {n t : ℕ} (p : SPerm n) (cyc : Fin t → Finset (Fin n)) (L : Fin t → ℕ) (pos : Fin t → Bool) : Prop :=
  (∀ i j, i ≠ j → Disjoint (cyc i) (cyc j)) ∧
  (∀ x : Fin n, ∃ i, x ∈ cyc i) ∧
  (∀ i, (cyc i).Nonempty ∧ ∀ x ∈ cyc i, cyc i = Finset.univ.filter (fun y => ∃ k : ℕ, (⇑p.1)^[k] x = y)) ∧
  (∀ i, L i = (cyc i).card) ∧
  (∀ i, pos i = true ↔ ∏ x ∈ cyc i, tsgn (p.2 x) = 1)

/-- for every `n = 2M ≥ 4`, every signed permutation `p` of `R^n` with sign product `-1`, every compatibility
degree `d` (the `IsDeg` axioms) and every enumeration of the signed cycles of `p`, the twisted orbit-face complex `K(p)` is
isomorphic, as a simplicial complex, to the even two-ended label complex `J_(1,1)(A, B, E, Z)` of the signed cycle type of `p`
(any linear orders on the two vertex types; they only serve the library's complex conventions). -/
def IdentStatement : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), ∏ i : Fin (2 * M), tsgn (p.2 i) = -1 →
    ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d →
      ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ) (pos : Fin t → Bool), IsCycleEnum p cyc L pos →
        ∀ [LinearOrder (Finset (Vec × QVec))] [LinearOrder (L57J.Lab t (2 * M))],
          F11.SimpIso (Kp M d p) (L57J.J11 (2 * M) L pos)

end L57ID

end

open Classical

namespace L57C3

/-- An object: an interval with integer endpoints `x ≤ y` (one lift), or a tagged radius at the integer position
`v` (one lift) with tag `s` (`true` = `+`, `false` = `-`). -/
inductive Obj where
  | iv (x y : ℤ)
  | rad (v : ℤ) (s : Bool)

/-- Strict interlacing of `[l, r]` and `[x, y]`: `l < x < r < y` or `x < l < y < r`. -/
def Interlace (l r x y : ℤ) : Prop := (l < x ∧ x < r ∧ r < y) ∨ (x < l ∧ l < y ∧ y < r)

/-- Crossing number with period `n`, the first argument held at its fixed lift and the second translated by
`k * n`: interval-interval = number of translates of the second that strictly interlace the first; interval and
radius (either order) = number of lifts `v + k * n` of the radius strictly inside the interval; two radii = `1` when
their positions differ modulo `n` and their tags are opposite, else `0`. -/
noncomputable def cr (n : ℤ) : Obj → Obj → ℕ
  | .iv l r, .iv x y => Set.ncard {k : ℤ | Interlace l r (x + k * n) (y + k * n)}
  | .iv l r, .rad v _ => Set.ncard {k : ℤ | l < v + k * n ∧ v + k * n < r}
  | .rad v _, .iv x y => Set.ncard {k : ℤ | x < v + k * n ∧ v + k * n < y}
  | .rad v s, .rad w t => if (¬ n ∣ w - v) ∧ s ≠ t then 1 else 0

/-- Equality of objects with period `n`: two intervals of the same length whose left ends differ by a multiple of
`n`; two radii with the same tag whose positions differ by a multiple of `n`. -/
def ObjEq (n : ℤ) : Obj → Obj → Prop
  | .iv l r, .iv x y => r - l = y - x ∧ n ∣ x - l
  | .rad v s, .rad w t => s = t ∧ n ∣ w - v
  | _, _ => False

/-- The objects of the model: intervals `[x, y]` with `2 ≤ y - x ≤ n - 1`, and every tagged radius. -/
def Valid (n : ℤ) : Obj → Prop
  | .iv x y => 2 ≤ y - x ∧ y - x ≤ n - 1
  | .rad _ _ => True

/-- The initial objects, `n = 2M`: `I_(2k-1) = [M-k, M+k]`, `I_(2k) = [M-k, M+k+1]` (`1 ≤ k ≤ M-1`),
`I_(n-1) = R_0^+`, `I_n = R_0^-`. -/
def init (M i : ℤ) : Obj :=
  if i = 2 * M - 1 then .rad 0 true
  else if i = 2 * M then .rad 0 false
  else if i % 2 = 1 then .iv (M - (i + 1) / 2) (M + (i + 1) / 2)
  else .iv (M - i / 2) (M + i / 2 + 1)

/-- The signed coordinate `b_i(γ) = cr(I_i, γ) - 1_(γ = I_i)`, period `n = 2M`. -/
noncomputable def b (M i : ℤ) (g : Obj) : ℤ :=
  (cr (2 * M) (init M i) g : ℤ) - (if ObjEq (2 * M) (init M i) g then 1 else 0)

/-- White nodes: the even `i` with `2 ≤ i ≤ n - 2`. -/
def White (M i : ℤ) : Prop := i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * M - 2

/-- Membership of node `i` in colour `U`: `true` = `W` (white), `false` = `B` (black: the other `i` in `1..n`). -/
def InU (M : ℤ) : Bool → ℤ → Prop
  | true, i => White M i
  | false, i => 1 ≤ i ∧ i ≤ 2 * M ∧ ¬ White M i

/-- The two reflections: `F_W` (`true`) maps a position `q` to `-q` and keeps tags; `F_B` (`false`) maps `q` to
`1 - q` and reverses tags; on an interval each reflects both endpoints and puts them in increasing order. -/
def F : Bool → Obj → Obj
  | true, .iv x y => .iv (-y) (-x)
  | true, .rad v s => .rad (-v) s
  | false, .iv x y => .iv (1 - y) (1 - x)
  | false, .rad v s => .rad (1 - v) (!s)

/-- Neighbours in the `D_n` diagram, `n = 2M`, nodes `1..n`: `j = i ± 1` for `i, j ≤ n - 1`, and `n ~ n - 2`. -/
def Adj (M i j : ℤ) : Prop :=
  (1 ≤ i ∧ i ≤ 2 * M - 1 ∧ 1 ≤ j ∧ j ≤ 2 * M - 1 ∧ (j = i + 1 ∨ i = j + 1)) ∨
  (i = 2 * M ∧ j = 2 * M - 2) ∨ (i = 2 * M - 2 ∧ j = 2 * M)

/-- for every object `γ`, each colour `U` and each node `i`: `b_i(F_U γ) = b_i(γ)` when `i ∉ U`, and
`b_i(γ) + b_i(F_U γ) = ∑_(j ~ i) [b_j(γ)]_+` when `i ∈ U`. -/
def C3Statement : Prop :=
  ∀ (M : ℤ), 2 ≤ M → ∀ (g : Obj), Valid (2 * M) g → ∀ (c : Bool) (i : ℤ), 1 ≤ i → i ≤ 2 * M →
    (¬ InU M c i → b M i (F c g) = b M i g) ∧
    (InU M c i → b M i g + b M i (F c g) =
      ∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => Adj M i j), max (b M j g) 0)

section Count

lemma kbound {n a b k : ℤ} (hn : 1 ≤ n) (h1 : a < k * n) (h2 : k * n < b) :
    -(|a| + |b|) ≤ k ∧ k ≤ |a| + |b| := by
  have ha := neg_abs_le a
  have hb := le_abs_self b
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  rcases le_or_gt 0 k with hk | hk
  · have : k ≤ k * n := by nlinarith
    constructor <;> linarith
  · have : k * n ≤ k := by nlinarith
    constructor <;> linarith

lemma cnt_eq_sum (P : ℤ → Prop) [DecidablePred P] (B : ℤ) (h : ∀ k, P k → -B ≤ k ∧ k ≤ B) :
    {k : ℤ | P k}.ncard = ∑ k ∈ Finset.Icc (-B) B, if P k then 1 else 0 := by
  have hs : {k : ℤ | P k} = ↑((Finset.Icc (-B) B).filter P) := by
    ext k
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · intro hk; exact ⟨h k hk, hk⟩
    · intro hk; exact hk.2
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]

lemma cnt_win {n a b : ℤ} (hn : 1 ≤ n) (P : ℤ → Prop) [DecidablePred P]
    (h : ∀ k, k ∈ {k : ℤ | P k} → a < k * n ∧ k * n < b) :
    {k : ℤ | P k}.ncard = ∑ k ∈ Finset.Icc (-(|a| + |b|)) (|a| + |b|), if P k then 1 else 0 :=
  cnt_eq_sum P _ (fun k hk => kbound hn (h k hk).1 (h k hk).2)

lemma cnt_congr {P Q : ℤ → Prop} (h : ∀ k, P k ↔ Q k) : {k : ℤ | P k}.ncard = {k : ℤ | Q k}.ncard := by
  congr 1; ext k; exact h k

lemma cnt_neg (P : ℤ → Prop) : {k : ℤ | P (-k)}.ncard = {k : ℤ | P k}.ncard := by
  have : {k : ℤ | P (-k)} = (fun k => -k) '' {k : ℤ | P k} := by
    ext k; simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hk; exact ⟨-k, hk, neg_neg k⟩
    · rintro ⟨j, hj, rfl⟩; show P (- -j); rw [neg_neg]; exact hj
  rw [this, Set.ncard_image_of_injective _ neg_injective]

lemma cnt_shift (P : ℤ → Prop) (a : ℤ) : {k : ℤ | P (k + a)}.ncard = {k : ℤ | P k}.ncard := by
  have : {k : ℤ | P (k + a)} = (fun k => k - a) '' {k : ℤ | P k} := by
    ext k; simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hk; exact ⟨k + a, hk, by ring⟩
    · rintro ⟨j, hj, rfl⟩; show P (j - a + a); rw [sub_add_cancel]; exact hj
  rw [this, Set.ncard_image_of_injective _ sub_left_injective]

lemma cnt_refl (P : ℤ → Prop) (c : ℤ) : {k : ℤ | P (c - k)}.ncard = {k : ℤ | P k}.ncard := by
  have h1 := cnt_neg (fun k => P (k + c))
  have h2 := cnt_shift P c
  rw [← h2, ← h1]
  apply cnt_congr; intro k; rw [show -k + c = c - k by ring]

lemma cnt_empty {P : ℤ → Prop} (h : ∀ k, k ∈ {k : ℤ | P k} → False) : {k : ℤ | P k}.ncard = 0 := by
  have hs : {k : ℤ | P k} = (∅ : Set ℤ) := by
    ext k; simp only [Set.mem_empty_iff_false, iff_false]; exact h k
  rw [hs, Set.ncard_empty]

lemma mult_zero {n j : ℤ} (hn : 1 ≤ n) (h1 : -n < j * n) (h2 : j * n < n) : j = 0 := by
  rcases lt_trichotomy j 0 with h | h | h
  · have : j ≤ -1 := by omega
    nlinarith
  · exact h
  · have : 1 ≤ j := by omega
    nlinarith

lemma cnt_single {n : ℤ} (hn : 1 ≤ n) (x y l r : ℤ) {inst : Decidable (r - l = y - x ∧ n ∣ x - l)} :
    (({k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard : ℕ) : ℤ) =
      @ite ℤ (r - l = y - x ∧ n ∣ x - l) inst 1 0 := by
  by_cases h : r - l = y - x ∧ n ∣ x - l
  · rw [if_pos h]
    obtain ⟨hlen, c, hc⟩ := h
    have hs : {k : ℤ | x + k * n = l ∧ y + k * n = r} = {-c} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, _⟩
        have h3 : (k + c) * n = 0 := by linear_combination h1 - hc
        rcases mul_eq_zero.mp h3 with h4 | h4
        · linarith
        · omega
      · rintro rfl
        constructor
        · linear_combination hc
        · linear_combination hc - hlen
    rw [hs, Set.ncard_singleton]; simp
  · rw [if_neg h]
    have : {k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard = 0 := by
      apply cnt_empty
      rintro k ⟨h1, h2⟩
      exact h ⟨by linarith, -k, by linear_combination h1⟩
    rw [this]; simp

/-- `#{k : a < w + k n < a + n} = 0` if `n ∣ w - a`, else `1`. -/
lemma cnt_period {n : ℤ} (hn : 1 ≤ n) (a w : ℤ) {inst : Decidable (n ∣ w - a)} :
    (({k : ℤ | a < w + k * n ∧ w + k * n < a + n}.ncard : ℕ) : ℤ) =
      @ite ℤ (n ∣ w - a) inst 0 1 := by
  have hn0 : n ≠ 0 := by omega
  have h1 := Int.mul_ediv_add_emod (w - a) n
  have h2 := Int.emod_nonneg (w - a) hn0
  have h3 := Int.emod_lt_of_pos (w - a) (by omega : 0 < n)
  generalize (w - a) / n = q at h1
  generalize (w - a) % n = r at h1 h2 h3
  by_cases hr : r = 0
  · have hd : n ∣ w - a := ⟨q, by linarith⟩
    rw [if_pos hd]
    have : {k : ℤ | a < w + k * n ∧ w + k * n < a + n}.ncard = 0 := by
      apply cnt_empty
      rintro k ⟨hk1, hk2⟩
      have e : w + k * n = a + (q + k) * n := by linear_combination -h1 + hr
      have e2 : -n < (q + k) * n ∧ (q + k) * n < n := by constructor <;> linarith
      have := mult_zero hn e2.1 e2.2
      rw [this] at e; linarith
    rw [this]; simp
  · have hd : ¬ n ∣ w - a := by
      rintro ⟨c, hc⟩
      have e : r = (c - q) * n := by linear_combination h1 + hc
      have := mult_zero hn (by linarith) (by linarith : (c - q) * n < n)
      rw [this] at e; apply hr; linarith
    rw [if_neg hd]
    have hs : {k : ℤ | a < w + k * n ∧ w + k * n < a + n} = {-q} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      have e : w + k * n = a + r + (q + k) * n := by linear_combination -h1
      constructor
      · rintro ⟨hk1, hk2⟩
        have := mult_zero hn (by linarith) (by linarith : (q + k) * n < n)
        linarith
      · rintro rfl
        have hr0 : 0 < r := lt_of_le_of_ne h2 (Ne.symm hr)
        rw [e, add_neg_cancel, zero_mul, add_zero]; constructor <;> omega
    rw [hs, Set.ncard_singleton]; simp

lemma cnt_pt {n : ℤ} (hn : 1 ≤ n) (w c : ℤ) {inst : Decidable (n ∣ w - c)} :
    (({k : ℤ | w + k * n = c}.ncard : ℕ) : ℤ) = @ite ℤ (n ∣ w - c) inst 1 0 := by
  by_cases h : n ∣ w - c
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := h
    have hs : {k : ℤ | w + k * n = c} = {-m} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h1
        have h3 : (k + m) * n = 0 := by linear_combination h1 - hm
        rcases mul_eq_zero.mp h3 with h4 | h4
        · linarith
        · omega
      · rintro rfl; linear_combination hm
    rw [hs, Set.ncard_singleton]; simp
  · rw [if_neg h]
    have : {k : ℤ | w + k * n = c}.ncard = 0 := by
      apply cnt_empty
      intro k h1
      simp only [Set.mem_setOf_eq] at h1
      exact h ⟨-k, by linear_combination h1⟩
    rw [this]; simp

end Count

section Objects

/-- the equality indicator of `b` -/
noncomputable def e (n : ℤ) (a g : Obj) : ℤ := if ObjEq n a g then 1 else 0

lemma b_eq (M i : ℤ) (g : Obj) : b M i g = (cr (2 * M) (init M i) g : ℤ) - e (2 * M) (init M i) g := rfl

lemma FF (c : Bool) (a : Obj) : F c (F c a) = a := by
  rcases c with _ | _ <;> rcases a with ⟨x, y⟩ | ⟨v, s⟩ <;> simp [F]

lemma e_congr {n : ℤ} {a g a' g' : Obj} (h : ObjEq n a g ↔ ObjEq n a' g') : e n a g = e n a' g' := by
  unfold e
  by_cases h1 : ObjEq n a' g'
  · rw [if_pos (h.mpr h1), if_pos h1]
  · rw [if_neg (fun h2 => h1 (h.mp h2)), if_neg h1]

lemma objEq_F (n : ℤ) (c : Bool) (a g : Obj) : ObjEq n (F c a) (F c g) ↔ ObjEq n a g := by
  rcases c with _ | _ <;> rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g with ⟨x, y⟩ | ⟨w, t⟩ <;>
    simp only [F, ObjEq] <;>
    first
    | exact Iff.rfl
    | (constructor <;> rintro ⟨h1, m, hm⟩ <;>
        exact ⟨by first | omega | (subst h1; rfl) | simpa using h1, -m, by linarith⟩)

lemma cr_F (n : ℤ) (c : Bool) (a g : Obj) : cr n (F c a) (F c g) = cr n a g := by
  rcases c with _ | _ <;> rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g with ⟨x, y⟩ | ⟨w, t⟩ <;>
    simp only [F, cr]
  all_goals first
    | (conv_rhs => rw [← cnt_neg])
      apply cnt_congr; intro k; simp only [Interlace, neg_mul]; generalize k * n = u
      constructor <;> intro h <;> omega
    | (have key1 : n ∣ (1 - w - (1 - v)) ↔ n ∣ (w - v) := by
          rw [show 1 - w - (1 - v) = -(w - v) by ring, dvd_neg]
       have key2 : n ∣ (-w - -v) ↔ n ∣ (w - v) := by
          rw [show -w - -v = -(w - v) by ring, dvd_neg]
       have key3 : n ∣ v - w ↔ n ∣ w - v := dvd_sub_comm
       have key4 : n ∣ -w + v ↔ n ∣ w - v := by
          rw [show -w + v = -(w - v) by ring, dvd_neg]
       by_cases hd : n ∣ w - v <;> cases s <;> cases t <;> simp [hd, key1, key2, key3, key4])

lemma cr_tr {n : ℤ} (l r : ℤ) (g : Obj) : cr n (.iv (l - n) (r - n)) g = cr n (.iv l r) g := by
  cases g with
  | iv x y =>
    simp only [cr]
    conv_rhs => rw [← cnt_shift _ 1]
    apply cnt_congr; intro k; simp only [Interlace, add_mul, one_mul]; generalize k * n = u
    constructor <;> intro h <;> omega
  | rad v s =>
    simp only [cr]
    conv_rhs => rw [← cnt_shift _ 1]
    apply cnt_congr; intro k; simp only [add_mul, one_mul]; generalize k * n = u
    constructor <;> intro h <;> omega

lemma e_tr {n : ℤ} (l r : ℤ) (g : Obj) : e n (.iv (l - n) (r - n)) g = e n (.iv l r) g := by
  apply e_congr
  cases g with
  | rad v s => simp only [ObjEq]
  | iv x y =>
    simp only [ObjEq]
    constructor
    · rintro ⟨h1, m, hm⟩; exact ⟨by omega, m - 1, by linarith⟩
    · rintro ⟨h1, m, hm⟩; exact ⟨by omega, m + 1, by linarith⟩

lemma cr_self_iv {n : ℤ} (hn : 1 ≤ n) {l r : ℤ} (hlr : r - l ≤ n - 1) {g : Obj}
    (h : ObjEq n (.iv l r) g) : cr n (.iv l r) g = 0 := by
  cases g with
  | rad v s => simp only [ObjEq] at h
  | iv x y =>
    obtain ⟨hlen, c, hc⟩ := h
    simp only [cr]
    apply cnt_empty
    intro k hk
    simp only [Set.mem_setOf_eq, Interlace] at hk
    have e1 : x + k * n = l + (c + k) * n := by linear_combination hc
    have e2 : y + k * n = r + (c + k) * n := by linear_combination hc - hlen
    rw [e1, e2] at hk
    have hb : -n < (c + k) * n ∧ (c + k) * n < n ∧ (c + k) * n ≠ 0 := by
      generalize (c + k) * n = d at hk ⊢; omega
    have h0 := mult_zero hn hb.1 hb.2.1
    apply hb.2.2; rw [h0, zero_mul]

lemma cr_self_rad {n v : ℤ} {s : Bool} {g : Obj} (h : ObjEq n (.rad v s) g) : cr n (.rad v s) g = 0 := by
  cases g with
  | iv x y => simp only [ObjEq] at h
  | rad w t =>
    obtain ⟨h1, h2⟩ := h
    simp only [cr]
    rw [if_neg]
    rintro ⟨h3, _⟩; exact h3 h2

lemma bpos (M j : ℤ) (g : Obj) (hz : ObjEq (2 * M) (init M j) g → cr (2 * M) (init M j) g = 0) :
    max (b M j g) 0 = cr (2 * M) (init M j) g := by
  rw [b_eq]; unfold e
  by_cases h : ObjEq (2 * M) (init M j) g
  · rw [if_pos h, hz h]; norm_num
  · rw [if_neg h]; simp

lemma cr_edge {n : ℤ} (u v : ℤ) (huv : v = u + 1) (g : Obj) : cr n (.iv u v) g = 0 := by
  subst huv
  cases g with
  | iv x y =>
    simp only [cr]; apply cnt_empty; intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk
    generalize k * n = t at hk; omega
  | rad w t =>
    simp only [cr]; apply cnt_empty; intro k hk; simp only [Set.mem_setOf_eq] at hk
    generalize k * n = t at hk; omega

lemma four_iv {n l r x y : ℤ} (hn : 1 ≤ n) (hlr : 2 ≤ r - l) (hxy : 2 ≤ y - x) :
    {k : ℤ | Interlace l r (x + k * n) (y + k * n)}.ncard
      + {k : ℤ | Interlace (l + 1) (r + 1) (x + k * n) (y + k * n)}.ncard
    = {k : ℤ | Interlace (l + 1) r (x + k * n) (y + k * n)}.ncard
      + {k : ℤ | Interlace l (r + 1) (x + k * n) (y + k * n)}.ncard
      + {k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard
      + {k : ℤ | x + k * n = l + 1 ∧ y + k * n = r + 1}.ncard := by
  rw [cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn (fun k => Interlace l r (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => Interlace (l + 1) (r + 1) (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => Interlace (l + 1) r (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => Interlace l (r + 1) (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => x + k * n = l ∧ y + k * n = r) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => x + k * n = l + 1 ∧ y + k * n = r + 1) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  beta_reduce
  generalize k * n = t
  split_ifs <;> (try simp only [Interlace, not_and_or, not_lt, not_or] at *) <;> omega

lemma four_rad {n l r v : ℤ} (hn : 1 ≤ n) (hlr : 2 ≤ r - l) :
    {k : ℤ | l < v + k * n ∧ v + k * n < r}.ncard + {k : ℤ | l + 1 < v + k * n ∧ v + k * n < r + 1}.ncard
    = {k : ℤ | l + 1 < v + k * n ∧ v + k * n < r}.ncard
      + {k : ℤ | l < v + k * n ∧ v + k * n < r + 1}.ncard := by
  rw [cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn (fun k => l < v + k * n ∧ v + k * n < r) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn
      (fun k => l + 1 < v + k * n ∧ v + k * n < r + 1) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn (fun k => l + 1 < v + k * n ∧ v + k * n < r) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn (fun k => l < v + k * n ∧ v + k * n < r + 1) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  beta_reduce
  generalize k * n = t
  split_ifs <;> (try simp only [not_and_or, not_lt, not_or] at *) <;> omega

lemma e_iv {n : ℤ} (hn : 1 ≤ n) (l r x y : ℤ) :
    e n (.iv l r) (.iv x y) = (({k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard : ℕ) : ℤ) :=
  (cnt_single hn x y l r).symm

lemma e_mix1 (n l r v : ℤ) (s : Bool) : e n (.iv l r) (.rad v s) = 0 := if_neg id
lemma e_mix2 (n l r v : ℤ) (s : Bool) : e n (.rad v s) (.iv l r) = 0 := if_neg id

lemma e_rad (n v w : ℤ) (s t : Bool) : e n (.rad v s) (.rad w t) = if s = t ∧ n ∣ w - v then 1 else 0 := by
  unfold e
  by_cases h : s = t ∧ n ∣ w - v
  · rw [if_pos (show ObjEq n (.rad v s) (.rad w t) from h), if_pos h]
  · rw [if_neg (show ¬ ObjEq n (.rad v s) (.rad w t) from h), if_neg h]

lemma four {n l r : ℤ} (hn : 1 ≤ n) (hlr : 2 ≤ r - l) (g : Obj) (hg : Valid n g) :
    ((cr n (.iv l r) g : ℤ) - e n (.iv l r) g)
      + ((cr n (.iv (l + 1) (r + 1)) g : ℤ) - e n (.iv (l + 1) (r + 1)) g)
    = (cr n (.iv (l + 1) r) g : ℤ) + cr n (.iv l (r + 1)) g := by
  cases g with
  | iv x y =>
    have h := four_iv (n := n) hn hlr hg.1
    rw [e_iv hn, e_iv hn]
    simp only [cr]
    omega
  | rad v s =>
    have h := four_rad (n := n) (v := v) hn hlr
    rw [e_mix1, e_mix1]
    simp only [cr]
    omega

lemma fork {n : ℤ} (hn : 2 ≤ n) (g : Obj) (hg : Valid n g) :
    cr n (.iv 0 n) g = cr n (.rad 0 true) g + cr n (.rad 0 false) g := by
  cases g with
  | iv x y =>
    obtain ⟨hxy1, hxy2⟩ := hg
    simp only [cr]
    have h1 : {k : ℤ | Interlace 0 n (x + k * n) (y + k * n)}.ncard
        = {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard + {k : ℤ | x < -(k * n) ∧ -(k * n) < y}.ncard := by
      rw [cnt_win (n := n) (a := -y - n - 1) (b := n - x + 1) (by omega)
          (fun k => Interlace 0 n (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 1) (by omega)
          (fun k => x < n - k * n ∧ n - k * n < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 1) (by omega)
          (fun k => x < -(k * n) ∧ -(k * n) < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      beta_reduce
      generalize k * n = t
      split_ifs <;> (try simp only [Interlace, not_and_or, not_lt, not_or] at *) <;> omega
    have h2 : {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard
        = {k : ℤ | x < 0 + k * n ∧ 0 + k * n < y}.ncard := by
      rw [← cnt_refl (fun k => x < 0 + k * n ∧ 0 + k * n < y) 1]
      apply cnt_congr; intro k; simp only [sub_mul, one_mul, zero_add]
    have h3 : {k : ℤ | x < -(k * n) ∧ -(k * n) < y}.ncard
        = {k : ℤ | x < 0 + k * n ∧ 0 + k * n < y}.ncard := by
      rw [← cnt_neg (fun k => x < 0 + k * n ∧ 0 + k * n < y)]
      apply cnt_congr; intro k; simp only [neg_mul, zero_add]
    rw [h1, h2, h3]
  | rad w t =>
    simp only [cr]
    have hc := cnt_period (n := n) (by omega) 0 w (inst := Classical.dec _)
    simp only [zero_add, sub_zero] at hc
    by_cases hd : n ∣ w <;> cases t <;> simp [hd] at hc ⊢ <;> omega

lemma spin {n : ℤ} (hn : 2 ≤ n) (s : Bool) (g : Obj) (hg : Valid n g) :
    ((cr n (.rad 0 s) g : ℤ) - e n (.rad 0 s) g) + ((cr n (.rad 1 (!s)) g : ℤ) - e n (.rad 1 (!s)) g)
      = cr n (.iv 1 n) g := by
  cases g with
  | iv x y =>
    obtain ⟨hxy1, hxy2⟩ := hg
    rw [e_mix2, e_mix2]
    simp only [cr]
    have h1 : {k : ℤ | Interlace 1 n (x + k * n) (y + k * n)}.ncard
        = {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard + {k : ℤ | x < 1 - k * n ∧ 1 - k * n < y}.ncard := by
      rw [cnt_win (n := n) (a := -y - n - 1) (b := n - x + 2) (by omega)
          (fun k => Interlace 1 n (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 2) (by omega)
          (fun k => x < n - k * n ∧ n - k * n < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 2) (by omega)
          (fun k => x < 1 - k * n ∧ 1 - k * n < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      beta_reduce
      generalize k * n = t
      split_ifs <;> (try simp only [Interlace, not_and_or, not_lt, not_or] at *) <;> omega
    have h2 : {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard
        = {k : ℤ | x < 0 + k * n ∧ 0 + k * n < y}.ncard := by
      rw [← cnt_refl (fun k => x < 0 + k * n ∧ 0 + k * n < y) 1]
      apply cnt_congr; intro k; simp only [sub_mul, one_mul, zero_add]
    have h3 : {k : ℤ | x < 1 - k * n ∧ 1 - k * n < y}.ncard
        = {k : ℤ | x < 1 + k * n ∧ 1 + k * n < y}.ncard := by
      rw [← cnt_neg (fun k => x < 1 + k * n ∧ 1 + k * n < y)]
      apply cnt_congr; intro k; simp only [neg_mul, ← sub_eq_add_neg]
    rw [h1, h2, h3]; push_cast; ring
  | rad w t =>
    rw [e_rad, e_rad]
    simp only [cr]
    have hA := cnt_period (n := n) (by omega) 0 w (inst := Classical.dec _)
    have hB := cnt_pt (n := n) (by omega) w 1 (inst := Classical.dec _)
    have hsplit : {k : ℤ | 0 < w + k * n ∧ w + k * n < 0 + n}.ncard
        = {k : ℤ | 1 < w + k * n ∧ w + k * n < n}.ncard + {k : ℤ | w + k * n = 1}.ncard := by
      rw [cnt_win (n := n) (a := -w - 1) (b := n - w + 1) (by omega) (fun k => 0 < w + k * n ∧ w + k * n < 0 + n) (by intro k hk; simp only [Set.mem_setOf_eq] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -w - 1) (b := n - w + 1) (by omega) (fun k => 1 < w + k * n ∧ w + k * n < n) (by intro k hk; simp only [Set.mem_setOf_eq] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -w - 1) (b := n - w + 1) (by omega) (fun k => w + k * n = 1) (by intro k hk; simp only [Set.mem_setOf_eq] at hk; generalize k * n = t at hk ⊢; omega)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      beta_reduce
      generalize k * n = t
      split_ifs <;> (try simp only [not_and_or, not_lt, not_or] at *) <;> omega
    have hnot : ¬ (n ∣ w ∧ n ∣ w - 1) := by
      rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
      have h5 : (a - c) * n = 1 := by linear_combination hc - ha
      have := mult_zero (n := n) (by omega) (by linarith) (by linarith : (a - c) * n < n)
      rw [this] at h5; linarith
    by_cases h0 : n ∣ w <;> by_cases h1 : n ∣ w - 1
    · exact absurd ⟨h0, h1⟩ hnot
    · rw [if_pos (by simpa using h0)] at hA; rw [if_neg h1] at hB
      cases s <;> cases t <;> simp [h0, h1] <;> omega
    · rw [if_neg (by simpa using h0)] at hA; rw [if_pos h1] at hB
      cases s <;> cases t <;> simp [h0, h1] <;> omega
    · rw [if_neg (by simpa using h0)] at hA; rw [if_neg h1] at hB
      cases s <;> cases t <;> simp [h0, h1] <;> omega

end Objects

section Main

lemma b_F (M i : ℤ) (c : Bool) (g : Obj) :
    b M i (F c g) = (cr (2 * M) (F c (init M i)) g : ℤ) - e (2 * M) (F c (init M i)) g := by
  rw [b_eq]
  have h1 := cr_F (2 * M) c (F c (init M i)) g
  rw [FF] at h1
  rw [h1]
  congr 1
  apply e_congr
  have h2 := objEq_F (2 * M) c (F c (init M i)) g
  rw [FF] at h2
  exact h2

lemma init_odd {M i k : ℤ} (hi : i = 2 * k - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ M - 1) :
    init M i = .iv (M - k) (M + k) := by
  unfold init
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1 <;> omega

lemma init_even {M i k : ℤ} (hi : i = 2 * k) (hk1 : 1 ≤ k) (hk2 : k ≤ M - 1) :
    init M i = .iv (M - k) (M + k + 1) := by
  unfold init
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1 <;> omega

lemma init_s1 {M i : ℤ} (hi : i = 2 * M - 1) : init M i = .rad 0 true := by
  unfold init; rw [if_pos hi]

lemma init_s2 {M i : ℤ} (hM : 1 ≤ M) (hi : i = 2 * M) : init M i = .rad 0 false := by
  unfold init; rw [if_neg (by omega), if_pos hi]

lemma pos_iv {M j l r l' r' : ℤ} (hM : 2 ≤ M) (g : Obj) (hj : init M j = .iv l r) (hl : l = l') (hr : r = r')
    (hlr : r - l ≤ 2 * M - 1) : max (b M j g) 0 = cr (2 * M) (.iv l' r') g := by
  subst hl hr
  rw [bpos M j g (fun h => by rw [hj] at h ⊢; exact cr_self_iv (by omega) hlr h), hj]

lemma pos_rad {M j : ℤ} {s : Bool} (g : Obj) (hj : init M j = .rad 0 s) :
    max (b M j g) 0 = cr (2 * M) (.rad 0 s) g := by
  rw [bpos M j g (fun h => by rw [hj] at h ⊢; exact cr_self_rad h), hj]

lemma nb_eq {M i : ℤ} (s : Finset ℤ) (hs : ∀ j, ((1 ≤ j ∧ j ≤ 2 * M) ∧ Adj M i j ↔ j ∈ s)) (f : ℤ → ℤ) :
    ∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => Adj M i j), f j = ∑ j ∈ s, f j := by
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; exact hs j

theorem c3 : C3Statement := by
  intro M hM g hg c i hi1 hi2
  have hn : (1 : ℤ) ≤ 2 * M := by omega
  have inB : InU M false i ↔ (1 ≤ i ∧ i ≤ 2 * M ∧ ¬ White M i) := Iff.rfl
  have inW : InU M true i ↔ White M i := Iff.rfl
  have wh : White M i ↔ (i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * M - 2) := Iff.rfl
  rcases (by omega : i = 2 * M - 1 ∨ i = 2 * M ∨ (i ≤ 2 * M - 2 ∧ i % 2 = 1) ∨ (i ≤ 2 * M - 2 ∧ i % 2 = 0))
    with h | h | ⟨h, hp⟩ | ⟨h, hp⟩
  · -- spin node n - 1
    have hI := init_s1 (M := M) h
    have hfork := init_even (M := M) (i := 2 * M - 2) (k := M - 1) (by ring) (by omega) le_rfl
    cases c
    · refine ⟨fun hn' => absurd (inB.mpr ⟨hi1, hi2, by rw [wh]; omega⟩) hn', fun _ => ?_⟩
      rw [b_F, b_eq, hI,
        nb_eq {2 * M - 2} (by intro j; simp only [Adj, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
        Finset.sum_singleton,
        pos_iv hM g hfork (l' := 1) (r' := 2 * M) (by ring) (by ring) (by omega)]
      have hs := spin (n := 2 * M) (by omega) true g hg
      simp only [F, sub_zero, Bool.not_true] at hs ⊢
      linarith
    · refine ⟨fun _ => ?_, fun hw => absurd (inW.mp hw) (by rw [wh]; omega)⟩
      rw [b_F, b_eq, hI]
      simp only [F, neg_zero]
  · -- spin node n
    have hI := init_s2 (M := M) (by omega) h
    have hfork := init_even (M := M) (i := 2 * M - 2) (k := M - 1) (by ring) (by omega) le_rfl
    cases c
    · refine ⟨fun hn' => absurd (inB.mpr ⟨hi1, hi2, by rw [wh]; omega⟩) hn', fun _ => ?_⟩
      rw [b_F, b_eq, hI,
        nb_eq {2 * M - 2} (by intro j; simp only [Adj, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
        Finset.sum_singleton,
        pos_iv hM g hfork (l' := 1) (r' := 2 * M) (by ring) (by ring) (by omega)]
      have hs := spin (n := 2 * M) (by omega) false g hg
      simp only [F, sub_zero, Bool.not_false] at hs ⊢
      linarith
    · refine ⟨fun _ => ?_, fun hw => absurd (inW.mp hw) (by rw [wh]; omega)⟩
      rw [b_F, b_eq, hI]
      simp only [F, neg_zero]
  · -- odd ordinary node i = 2k - 1 (black)
    obtain ⟨k, hk⟩ : ∃ k, i = 2 * k - 1 := ⟨(i + 1) / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ M - 1 := by omega
    have hI := init_odd (M := M) hk hk1 hk2
    cases c
    · refine ⟨fun hn' => absurd (inB.mpr ⟨hi1, hi2, by rw [wh]; omega⟩) hn', fun _ => ?_⟩
      have h4 := four (n := 2 * M) (l := M - k) (r := M + k) hn (by omega) g hg
      rw [b_F, b_eq, hI,
        show F false (.iv (M - k) (M + k)) = .iv ((M - k + 1) - 2 * M) ((M + k + 1) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
      rcases (by omega : k = 1 ∨ 2 ≤ k) with hk' | hk'
      · rw [nb_eq {2} (by intro j; simp only [Adj, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_singleton,
          pos_iv hM g (init_even (M := M) (i := 2) (k := k) (by omega) hk1 (by omega)) rfl rfl (by omega)]
        have hz := cr_edge (n := 2 * M) (M - k + 1) (M + k) (by omega) g
        rw [hz] at h4
        push_cast at h4
        linarith
      · rw [nb_eq {i - 1, i + 1}
            (by intro j; simp only [Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_pair (by omega),
          pos_iv hM g (init_even (M := M) (i := i - 1) (k := k - 1) (by omega) (by omega) (by omega))
            (l' := M - k + 1) (r' := M + k) (by ring) (by ring) (by omega),
          pos_iv hM g (init_even (M := M) (i := i + 1) (k := k) (by omega) hk1 hk2) rfl rfl (by omega)]
        linarith
    · refine ⟨fun _ => ?_, fun hw => absurd (inW.mp hw) (by rw [wh]; omega)⟩
      rw [b_F, b_eq, hI,
        show F true (.iv (M - k) (M + k)) = .iv ((M - k) - 2 * M) ((M + k) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
  · -- even ordinary node i = 2k (white)
    obtain ⟨k, hk⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ M - 1 := by omega
    have hI := init_even (M := M) hk hk1 hk2
    cases c
    · refine ⟨fun _ => ?_, fun hb' => absurd (show White M i by rw [wh]; omega) (inB.mp hb').2.2⟩
      rw [b_F, b_eq, hI,
        show F false (.iv (M - k) (M + k + 1)) = .iv ((M - k) - 2 * M) ((M + k + 1) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
    · refine ⟨fun hn' => absurd (inW.mpr (by rw [wh]; omega)) hn', fun _ => ?_⟩
      have h4 := four (n := 2 * M) (l := M - k - 1) (r := M + k) hn (by omega) g hg
      rw [show M - k - 1 + 1 = M - k by ring] at h4
      rw [b_F, b_eq, hI,
        show F true (.iv (M - k) (M + k + 1)) = .iv ((M - k - 1) - 2 * M) ((M + k) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
      rcases (by omega : k ≤ M - 2 ∨ k = M - 1) with hk' | hk'
      · rw [nb_eq {i - 1, i + 1}
            (by intro j; simp only [Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_pair (by omega),
          pos_iv hM g (init_odd (M := M) (i := i - 1) (k := k) (by omega) hk1 hk2) rfl rfl (by omega),
          pos_iv hM g (init_odd (M := M) (i := i + 1) (k := k + 1) (by omega) (by omega) (by omega))
            (l' := M - k - 1) (r' := M + k + 1) (by ring) (by ring) (by omega)]
        linarith
      · rw [nb_eq {i - 1, i + 1, i + 2}
            (by intro j; simp only [Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_insert
            (by intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega),
          Finset.sum_pair (by omega),
          pos_iv hM g (init_odd (M := M) (i := i - 1) (k := k) (by omega) hk1 hk2) rfl rfl (by omega),
          pos_rad g (init_s1 (M := M) (i := i + 1) (by omega)),
          pos_rad g (init_s2 (M := M) (i := i + 2) (by omega) (by omega))]
        have hf := fork (n := 2 * M) (by omega) g hg
        have hz : Obj.iv (M - k - 1) (M + k + 1) = Obj.iv 0 (2 * M) := by congr 1 <;> omega
        rw [hz] at h4
        have hf' : (cr (2 * M) (.iv 0 (2 * M)) g : ℤ)
            = cr (2 * M) (.rad 0 true) g + cr (2 * M) (.rad 0 false) g := by exact_mod_cast hf
        linarith

end Main

theorem unitProof_C3 : C3Statement := c3

end L57C3

open Classical

noncomputable section

namespace L57C1

open Finset

/-- The vector with simple-root coefficients `c` (only `c 1, ..., c n` are used). -/
def lin (M : ℤ) (c : ℤ → ℤ) : Vec := ∑ j ∈ Icc 1 (2 * M), c j • asimp M j

lemma e_apply (x t : ℤ) : e x t = if t = x then 1 else 0 := rfl

lemma asimp_apply (M k t : ℤ) : asimp M k t =
    if k < 2 * M then ((if t = k then 1 else 0) - (if t = k + 1 then 1 else 0))
    else ((if t = 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0)) := by
  unfold asimp
  by_cases h : k < 2 * M <;> simp [h, e]

lemma sum_ite_and (s : Finset ℤ) (f : ℤ → ℤ) (p : ℤ → Prop) [DecidablePred p] (t : ℤ) :
    ∑ j ∈ s, (if p j ∧ t = j then f j else 0) = if t ∈ s ∧ p t then f t else 0 := by
  have : ∀ j, (if p j ∧ t = j then f j else 0) = if t = j then (if p j then f j else 0) else 0 := by
    intro j; by_cases h1 : t = j <;> by_cases h2 : p j <;> simp [h1, h2]
  simp only [this, Finset.sum_ite_eq]
  by_cases h1 : t ∈ s <;> by_cases h2 : p t <;> simp [h1, h2]

/-- The coordinates of `lin M c`. -/
lemma lin_apply (M : ℤ) (c : ℤ → ℤ) (t : ℤ) : lin M c t =
    (if 1 ≤ t ∧ t ≤ 2 * M - 1 then c t else 0) - (if 2 ≤ t ∧ t ≤ 2 * M then c (t - 1) else 0)
    + (if 1 ≤ M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c (2 * M) else 0) := by
  unfold lin
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, asimp_apply]
  have h1 : ∀ j ∈ Icc 1 (2 * M), c j * (if j < 2 * M then ((if t = j then (1:ℤ) else 0) - (if t = j + 1 then 1 else 0))
      else ((if t = 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0))) =
      (if j < 2 * M ∧ t = j then c j else 0) - (if j < 2 * M ∧ t - 1 = j then c j else 0)
      + (if j = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hj2 : j < 2 * M
    · have : ¬ j = 2 * M := by omega
      by_cases ht1 : t = j
      · have : ¬ t = j + 1 := by omega
        have : ¬ t - 1 = j := by omega
        simp [hj2, ht1, *]
      · by_cases ht2 : t = j + 1
        · have : t - 1 = j := by omega
          simp [hj2, ht1, ht2, *]
        · have : ¬ t - 1 = j := by omega
          simp [hj2, ht1, ht2, *]
    · have hj3 : j = 2 * M := by omega
      rw [hj3]
      have n0 : ¬ (2 * M < 2 * M) := lt_irrefl _
      have n1 : ¬ (2 * M < 2 * M ∧ t = 2 * M) := fun h => n0 h.1
      have n2 : ¬ (2 * M < 2 * M ∧ t - 1 = 2 * M) := fun h => n0 h.1
      rw [if_neg n0, if_neg n1, if_neg n2]
      by_cases ha : t = 2 * M - 1
      · have hb : ¬ t = 2 * M := by omega
        have hc : 2 * M = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) := ⟨rfl, Or.inl ha⟩
        rw [if_pos ha, if_neg hb, if_pos hc]; ring
      · by_cases hb : t = 2 * M
        · have hc : 2 * M = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) := ⟨rfl, Or.inr hb⟩
          rw [if_neg ha, if_pos hb, if_pos hc]; ring
        · have hc : ¬ (2 * M = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M)) := by omega
          rw [if_neg ha, if_neg hb, if_neg hc]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_and _ _ (fun x => x < 2 * M), sum_ite_and _ _ (fun x => x < 2 * M)]
  have h2 : ∑ j ∈ Icc 1 (2 * M), (if j = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) =
      if 1 ≤ M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c (2 * M) else 0 := by
    have : ∀ j, (if j = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) =
        if 2 * M = j then (if (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) else 0 := by
      intro j; by_cases h1 : 2 * M = j <;> by_cases h2 : (t = 2 * M - 1 ∨ t = 2 * M) <;> simp [h1, h2] <;> omega
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_eq]
    by_cases hM : 1 ≤ M
    · have : 2 * M ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; omega
      simp [this, hM]
    · have : 2 * M ∉ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; omega
      simp [this, hM]
  rw [h2]
  simp only [Finset.mem_Icc]
  have e1 : (1 ≤ t ∧ t ≤ 2 * M) ∧ t < 2 * M ↔ 1 ≤ t ∧ t ≤ 2 * M - 1 := by omega
  have e2 : (1 ≤ t - 1 ∧ t - 1 ≤ 2 * M) ∧ t - 1 < 2 * M ↔ 2 ≤ t ∧ t ≤ 2 * M := by omega
  simp only [e1, e2]

/-- Coefficients are unique: `lin M c = lin M c'` forces `c k = c' k` for `1 ≤ k ≤ n`. -/
lemma lin_inj {M : ℤ} (hM : 2 ≤ M) {c c' : ℤ → ℤ} (h : lin M c = lin M c') :
    ∀ k, 1 ≤ k → k ≤ 2 * M → c k = c' k := by
  have ht : ∀ t, lin M c t = lin M c' t := fun t => congrFun h t
  have hlowN : ∀ m : ℕ, (1 + (m : ℤ)) ≤ 2 * M - 2 → c (1 + (m : ℤ)) = c' (1 + (m : ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have := ht 1
      rw [lin_apply, lin_apply] at this
      have a1 : (1:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 2 * M - 1 := by omega
      have a2 : ¬ ((2:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 2 * M) := by omega
      have a3 : ¬ (1 ≤ M ∧ ((1:ℤ) = 2 * M - 1 ∨ (1:ℤ) = 2 * M)) := by omega
      rw [if_pos a1, if_pos a1, if_neg a2, if_neg a2, if_neg a3, if_neg a3] at this
      simp only [Nat.cast_zero, add_zero]
      linarith
    | succ m ih =>
      intro hm2
      push_cast at hm2 ⊢
      rw [← add_assoc]
      have := ht (1 + (m : ℤ) + 1)
      rw [lin_apply, lin_apply] at this
      have a1 : 1 ≤ 1 + (m : ℤ) + 1 ∧ 1 + (m : ℤ) + 1 ≤ 2 * M - 1 := by omega
      have a2 : 2 ≤ 1 + (m : ℤ) + 1 ∧ 1 + (m : ℤ) + 1 ≤ 2 * M := by omega
      have a3 : ¬ (1 ≤ M ∧ (1 + (m : ℤ) + 1 = 2 * M - 1 ∨ 1 + (m : ℤ) + 1 = 2 * M)) := by omega
      rw [if_pos a1, if_pos a1, if_pos a2, if_pos a2, if_neg a3, if_neg a3, add_sub_cancel_right] at this
      have := ih (by omega)
      linarith
  have hlow : ∀ k, 1 ≤ k → k ≤ 2 * M - 2 → c k = c' k := by
    intro k hk1 hk2
    have := hlowN (k - 1).toNat (by omega)
    have e : 1 + ((k - 1).toNat : ℤ) = k := by omega
    rw [e] at this; exact this
  have hA := ht (2 * M - 1)
  have hB := ht (2 * M)
  rw [lin_apply, lin_apply] at hA hB
  have a1 : 1 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M - 1 := by omega
  have a2 : 2 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M := by omega
  have a3 : 1 ≤ M ∧ (2 * M - 1 = 2 * M - 1 ∨ 2 * M - 1 = 2 * M) := by omega
  have b1 : ¬ (1 ≤ 2 * M ∧ 2 * M ≤ 2 * M - 1) := by omega
  have b2 : 2 ≤ 2 * M ∧ 2 * M ≤ 2 * M := by omega
  have b3 : 1 ≤ M ∧ (2 * M = 2 * M - 1 ∨ 2 * M = 2 * M) := by omega
  rw [if_pos a1, if_pos a1, if_pos a2, if_pos a2, if_pos a3, if_pos a3] at hA
  rw [if_neg b1, if_neg b1, if_pos b2, if_pos b2, if_pos b3, if_pos b3] at hB
  have h22 : c (2 * M - 1 - 1) = c' (2 * M - 1 - 1) := hlow _ (by omega) (by omega)
  have hn : c (2 * M) = c' (2 * M) := by linarith
  have hn1 : c (2 * M - 1) = c' (2 * M - 1) := by linarith
  intro k hk1 hk2
  by_cases hk : k ≤ 2 * M - 2
  · exact hlow k hk1 hk
  · by_cases hk' : k = 2 * M
    · rw [hk']; exact hn
    · have : k = 2 * M - 1 := by omega
      rw [this]; exact hn1

/-- `lin` depends only on the coefficients `1..n`. -/
lemma lin_congr {M : ℤ} {c c' : ℤ → ℤ} (h : ∀ k, 1 ≤ k → k ≤ 2 * M → c k = c' k) : lin M c = lin M c' := by
  unfold lin
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [h j hj.1 hj.2]

/-- Adding a multiple of one simple root. -/
lemma lin_upd (M i D : ℤ) (c : ℤ → ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    lin M (fun j => c j + if j = i then D else 0) = lin M c + D • asimp M i := by
  unfold lin
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  congr 1
  rw [Finset.sum_ite_eq']
  have : i ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; exact ⟨hi1, hi2⟩
  simp [this]

lemma dot_apply_e (M : ℤ) (v : Vec) (x : ℤ) :
    dot M v (e x) = if 1 ≤ x ∧ x ≤ 2 * M then v x else 0 := by
  unfold dot e
  have : ∀ t, v t * (if t = x then (1:ℤ) else 0) = if x = t then v t else 0 := by
    intro t; by_cases h : t = x
    · subst h; simp
    · have : ¬ x = t := fun h' => h h'.symm
      simp [h, this]
  simp only [this, Finset.sum_ite_eq, Finset.mem_Icc]

lemma dot_sub (M : ℤ) (v w w' : Vec) : dot M v (w - w') = dot M v w - dot M v w' := by
  unfold dot; simp [mul_sub, Finset.sum_sub_distrib]

lemma dot_add (M : ℤ) (v w w' : Vec) : dot M v (w + w') = dot M v w + dot M v w' := by
  unfold dot; simp [mul_add, Finset.sum_add_distrib]

lemma dot_asimp (M : ℤ) (v : Vec) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    dot M v (asimp M i) = if i < 2 * M then v i - v (i + 1) else v (2 * M - 1) + v (2 * M) := by
  unfold asimp
  by_cases h : i < 2 * M
  · simp only [h, if_true, dot_sub, dot_apply_e]
    have a : 1 ≤ i ∧ i ≤ 2 * M := ⟨hi1, hi2⟩
    have b : 1 ≤ i + 1 ∧ i + 1 ≤ 2 * M := by omega
    simp [a, b]
  · simp only [h, if_false, dot_add, dot_apply_e]
    have a : 1 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M := by omega
    have b : 1 ≤ 2 * M ∧ 2 * M ≤ 2 * M := by omega
    simp [a, b]

/-- The sum over the neighbours of node `i` in the `D_n` diagram, written out. -/
def nb (M i : ℤ) (c : ℤ → ℤ) : ℤ :=
  (if 2 ≤ i ∧ i ≤ 2 * M - 1 then c (i - 1) else 0) + (if 1 ≤ i ∧ i ≤ 2 * M - 2 then c (i + 1) else 0)
  + (if i = 2 * M - 2 then c (2 * M) else 0) + (if i = 2 * M then c (2 * M - 2) else 0)

lemma dot_lin (M : ℤ) (hM : 2 ≤ M) (c : ℤ → ℤ) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    dot M (lin M c) (asimp M i) = 2 * c i - nb M i c := by
  rw [dot_asimp M _ i hi1 hi2]
  unfold nb
  rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ 2 * M - 3) ∨ i = 2 * M - 2 ∨ i = 2 * M - 1 ∨ i = 2 * M by omega)
    with h | h | h | h | h
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf

/-- Neighbours of a node of colour `U` are not of colour `U`. -/
lemma nb_congr_U {M : ℤ} (hM : 2 ≤ M) {U : Bool} {i : ℤ} (hi : InU M U i) {f g : ℤ → ℤ}
    (h : ∀ l, 1 ≤ l → l ≤ 2 * M → ¬ InU M U l → f l = g l) : nb M i f = nb M i g := by
  have hU : ∀ l, 1 ≤ l → l ≤ 2 * M → ((2 ≤ i ∧ i ≤ 2 * M - 1 ∧ l = i - 1) ∨ (1 ≤ i ∧ i ≤ 2 * M - 2 ∧ l = i + 1) ∨
      (i = 2 * M - 2 ∧ l = 2 * M) ∨ (i = 2 * M ∧ l = 2 * M - 2))
      → ¬ InU M U l := by
    intro l hl1 hl2 hl
    cases U <;> simp only [InU, White] at hi ⊢ <;> omega
  unfold nb
  have k1 : (if 2 ≤ i ∧ i ≤ 2 * M - 1 then f (i - 1) else 0) = (if 2 ≤ i ∧ i ≤ 2 * M - 1 then g (i - 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  have k2 : (if 1 ≤ i ∧ i ≤ 2 * M - 2 then f (i + 1) else 0) = (if 1 ≤ i ∧ i ≤ 2 * M - 2 then g (i + 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  have k3 : (if i = 2 * M - 2 then f (2 * M) else 0) = (if i = 2 * M - 2 then g (2 * M) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  have k4 : (if i = 2 * M then f (2 * M - 2) else 0) = (if i = 2 * M then g (2 * M - 2) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  rw [k1, k2, k3, k4]

/-- `nb` reads only the coefficients `1..n`. -/
lemma nb_congr {M : ℤ} (hM : 2 ≤ M) {i : ℤ} {f g : ℤ → ℤ}
    (h : ∀ l, 1 ≤ l → l ≤ 2 * M → f l = g l) : nb M i f = nb M i g := by
  unfold nb
  have k1 : (if 2 ≤ i ∧ i ≤ 2 * M - 1 then f (i - 1) else 0) = (if 2 ≤ i ∧ i ≤ 2 * M - 1 then g (i - 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  have k2 : (if 1 ≤ i ∧ i ≤ 2 * M - 2 then f (i + 1) else 0) = (if 1 ≤ i ∧ i ≤ 2 * M - 2 then g (i + 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  have k3 : (if i = 2 * M - 2 then f (2 * M) else 0) = (if i = 2 * M - 2 then g (2 * M) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  have k4 : (if i = 2 * M then f (2 * M - 2) else 0) = (if i = 2 * M then g (2 * M - 2) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  rw [k1, k2, k3, k4]

lemma sref_lin (M : ℤ) (hM : 2 ≤ M) (c : ℤ → ℤ) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    sref M i (lin M c) = lin M (fun j => c j + if j = i then (-2 * c i + nb M i c) else 0) := by
  unfold sref
  rw [dot_lin M hM c i hi1 hi2, lin_upd M i _ c hi1 hi2, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The coefficients after the reflections of the nodes `≤ m` of colour `U`. -/
def upd (M : ℤ) (U : Bool) (m : ℤ) (c : ℤ → ℤ) : ℤ → ℤ :=
  fun j => if 1 ≤ j ∧ j ≤ m ∧ InU M U j then -c j + nb M j c else c j

lemma prodRefAux_lin (M : ℤ) (hM : 2 ≤ M) (U : Bool) (c : ℤ → ℤ) :
    ∀ m : ℕ, (m : ℤ) ≤ 2 * M → prodRefAux M U m (lin M c) = lin M (upd M U m c) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [prodRefAux]
    apply lin_congr
    intro k hk1 _
    simp only [upd]
    rw [if_neg (by push_cast; omega)]
  | succ m ih =>
    intro hm
    push_cast at hm
    have ih' := ih (by omega)
    simp only [prodRefAux]
    by_cases hU : InU M U ((m : ℤ) + 1)
    · rw [if_pos hU, ih', sref_lin M hM _ _ (by omega) hm]
      apply lin_congr
      intro k hk1 hk2
      have hnb : nb M ((m : ℤ) + 1) (upd M U m c) = nb M ((m : ℤ) + 1) c := by
        apply nb_congr_U hM hU
        intro l _ _ hl
        simp only [upd]
        rw [if_neg (by tauto)]
      have hc : upd M U m c ((m : ℤ) + 1) = c ((m : ℤ) + 1) := by
        simp only [upd]; rw [if_neg (fun h => absurd h.2.1 (by omega))]
      rw [hnb, hc]
      by_cases hk : k = (m : ℤ) + 1
      · subst hk
        simp only [upd, ite_true, if_true]
        rw [if_neg (fun h => absurd h.2.1 (by omega)), if_pos ⟨hk1, by push_cast; omega, hU⟩]
        ring
      · simp only [upd]
        rw [if_neg hk, add_zero]
        by_cases hk' : InU M U k
        · by_cases hkm : k ≤ (m : ℤ)
          · rw [if_pos ⟨hk1, hkm, hk'⟩, if_pos ⟨hk1, by push_cast; omega, hk'⟩]
          · rw [if_neg (by tauto), if_neg (by push_cast; omega)]
        · rw [if_neg (by tauto), if_neg (by tauto)]
    · rw [if_neg hU, ih']
      apply lin_congr
      intro k _ _
      simp only [upd]
      by_cases hk : k = (m : ℤ) + 1
      · subst hk
        rw [if_neg (by tauto), if_neg (by tauto)]
      · by_cases hk' : 1 ≤ k ∧ k ≤ (m : ℤ) ∧ InU M U k
        · rw [if_pos hk', if_pos ⟨hk'.1, by push_cast; omega, hk'.2.2⟩]
        · rw [if_neg hk', if_neg (by push_cast; intro h; exact hk' ⟨h.1, by omega, h.2.2⟩)]

lemma prodRef_lin (M : ℤ) (hM : 2 ≤ M) (U : Bool) (c : ℤ → ℤ) :
    prodRef M U (lin M c) = lin M (upd M U (2 * M) c) := by
  unfold prodRef
  have h := prodRefAux_lin M hM U c (2 * M).toNat (by omega)
  rw [h]
  congr 2
  omega

end L57C1

end

/-! Layer R, part 2: coefficients of the almost positive roots and `τ_U` on coefficients (the recursion). -/

open Classical

noncomputable section

namespace L57C1

open Finset

macro "ifs_omega" : tactic =>
  `(tactic| (simp (disch := omega) only [if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true,
      Pi.add_apply, Pi.sub_apply, e_apply]
             first | done | omega | (split_ifs <;> omega)))

lemma lin_neg_simple (M k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    lin M (fun j => if j = k then -1 else 0) = - asimp M k := by
  unfold lin
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  have : k ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩
  simp [this]

lemma lin_add (M : ℤ) (f g : ℤ → ℤ) : lin M (fun j => f j + g j) = lin M f + lin M g := by
  unfold lin
  simp [add_smul, Finset.sum_add_distrib]

/-- Coefficients of `e_x - e_y`. -/
def cm (x y : ℤ) : ℤ → ℤ := fun j => if x ≤ j ∧ j < y then 1 else 0

/-- Coefficients of `e_y + e_n`. -/
def cq (M y : ℤ) : ℤ → ℤ := fun j => (if y ≤ j ∧ j ≤ 2 * M - 2 then 1 else 0) + (if j = 2 * M then 1 else 0)

lemma lin_cm (M : ℤ) (hM : 2 ≤ M) (x y : ℤ) (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 2 * M) :
    lin M (cm x y) = e x - e y := by
  funext t
  rw [lin_apply]
  simp only [cm, Pi.sub_apply, e_apply]
  rcases (show t ≤ 0 ∨ t = 1 ∨ (2 ≤ t ∧ t < x) ∨ t = x ∨ (x < t ∧ t < y) ∨ t = y ∨ (y < t ∧ t ≤ 2 * M - 2) ∨
    t = 2 * M - 1 ∨ t = 2 * M ∨ 2 * M < t by omega) with h | h | h | h | h | h | h | h | h | h <;> ifs_omega

lemma lin_cq (M : ℤ) (hM : 2 ≤ M) (y : ℤ) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * M - 1) :
    lin M (cq M y) = e y + e (2 * M) := by
  funext t
  rw [lin_apply]
  simp only [cq, Pi.add_apply, e_apply]
  rcases (show t ≤ 0 ∨ t = 1 ∨ (2 ≤ t ∧ t < y) ∨ t = y ∨ (y < t ∧ t ≤ 2 * M - 2) ∨
    t = 2 * M - 1 ∨ t = 2 * M ∨ 2 * M < t by omega) with h | h | h | h | h | h | h | h <;> ifs_omega

/-- Every almost positive root is a negative simple, or has a nonnegative coefficient vector. -/
lemma ap_coef {M : ℤ} (hM : 2 ≤ M) {α : Vec} (h : α ∈ AP M) :
    (∃ c : ℤ → ℤ, α = lin M c ∧ ∀ k, 0 ≤ c k) ∨ (∃ k, 1 ≤ k ∧ k ≤ 2 * M ∧ α = - asimp M k) := by
  rcases h with ⟨x, y, hx, hxy, hy, h | h⟩ | ⟨k, hk1, hk2, h⟩
  · left
    refine ⟨cm x y, by rw [h, lin_cm M hM x y hx hxy hy], ?_⟩
    intro k; simp only [cm]; split_ifs <;> omega
  · left
    by_cases hy' : y = 2 * M
    · refine ⟨cq M x, by rw [h, hy', lin_cq M hM x hx (by omega)], ?_⟩
      intro k; simp only [cq]; split_ifs <;> omega
    · refine ⟨fun j => cm x (2 * M) j + cq M y j, ?_, ?_⟩
      · rw [lin_add, lin_cm M hM x (2 * M) hx (by omega) le_rfl, lin_cq M hM y (by omega) (by omega), h]
        funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
      · intro k; simp only [cm, cq]; split_ifs <;> omega
  · right; exact ⟨k, hk1, hk2, h⟩

/-- off `U` unchanged; on `U`, `c_i ↦ -c_i + Σ_(j ~ i) [c_j]_+`. -/
def recU (M : ℤ) (U : Bool) (c : ℤ → ℤ) : ℤ → ℤ :=
  fun j => if InU M U j then -c j + nb M j (fun k => max (c k) 0) else c j

lemma neg_simple_inj {M : ℤ} (hM : 2 ≤ M) {k k' : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) (hk1' : 1 ≤ k')
    (hk2' : k' ≤ 2 * M) (h : - asimp M k' = - asimp M k) : k' = k := by
  rw [← lin_neg_simple M k hk1 hk2, ← lin_neg_simple M k' hk1' hk2'] at h
  have := lin_inj hM h k' hk1' hk2'
  by_contra hne
  rw [if_pos rfl, if_neg hne] at this
  omega

/-- `τ_U` acts on the coefficients of an almost positive root by the recursion. -/
lemma tau_lin {M : ℤ} (hM : 2 ≤ M) (U : Bool) (c : ℤ → ℤ) (h : lin M c ∈ AP M) :
    tau M U (lin M c) = lin M (recU M U c) := by
  rcases ap_coef hM h with ⟨c0, hc0, hpos⟩ | ⟨k, hk1, hk2, hk⟩
  · have hcc := lin_inj hM hc0
    have hnot : ¬ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * M ∧ ¬ InU M U k ∧ lin M c = - asimp M k := by
      rintro ⟨k, hk1, hk2, _, hk⟩
      rw [← lin_neg_simple M k hk1 hk2] at hk
      have h1 := lin_inj hM hk k hk1 hk2
      rw [if_pos rfl] at h1
      have h2 := hpos k
      rw [← hcc k hk1 hk2] at h2
      omega
    unfold tau
    rw [if_neg hnot, prodRef_lin M hM]
    apply lin_congr
    intro j hj1 hj2
    simp only [upd, recU]
    by_cases hU : InU M U j
    · rw [if_pos ⟨hj1, hj2, hU⟩, if_pos hU]
      congr 1
      apply nb_congr hM
      intro l hl1 hl2
      rw [hcc l hl1 hl2]
      exact (max_eq_left (hpos l)).symm
    · rw [if_neg (fun h => hU h.2.2), if_neg hU]
  · have hcc := lin_inj hM (hk.trans (lin_neg_simple M k hk1 hk2).symm)
    by_cases hkU : InU M U k
    · have hnot : ¬ ∃ k' : ℤ, 1 ≤ k' ∧ k' ≤ 2 * M ∧ ¬ InU M U k' ∧ lin M c = - asimp M k' := by
        rintro ⟨k', hk1', hk2', hnU, hk'⟩
        have := neg_simple_inj hM hk1 hk2 hk1' hk2' (hk'.symm.trans hk)
        subst this
        exact hnU hkU
      unfold tau
      rw [if_neg hnot, prodRef_lin M hM]
      apply lin_congr
      intro j hj1 hj2
      simp only [upd, recU]
      by_cases hU : InU M U j
      · rw [if_pos ⟨hj1, hj2, hU⟩, if_pos hU]
        congr 1
        apply nb_congr_U hM hU
        intro l hl1 hl2 hlU
        rw [hcc l hl1 hl2]
        have : l ≠ k := fun h => hlU (h ▸ hkU)
        rw [if_neg this]
        simp
      · rw [if_neg (fun h => hU h.2.2), if_neg hU]
    · have hyes : ∃ k' : ℤ, 1 ≤ k' ∧ k' ≤ 2 * M ∧ ¬ InU M U k' ∧ lin M c = - asimp M k' :=
        ⟨k, hk1, hk2, hkU, hk⟩
      unfold tau
      rw [if_pos hyes]
      apply lin_congr
      intro j hj1 hj2
      simp only [recU]
      by_cases hU : InU M U j
      · rw [if_pos hU]
        have hjk : j ≠ k := fun h => hkU (h ▸ hU)
        have hz : nb M j (fun l => max (c l) 0) = nb M j (fun _ => 0) := by
          apply nb_congr hM
          intro l hl1 hl2
          rw [hcc l hl1 hl2]
          split_ifs <;> simp
        rw [hz, hcc j hj1 hj2, if_neg hjk]
        simp [nb]
      · rw [if_neg hU]

end L57C1

end

/-! Layer R, part 3: `τ_U` maps the almost positive roots to themselves (explicit coordinates of the products of
reflections). -/

open Classical

noncomputable section

namespace L57C1

open Finset

lemma sref_lt (M i : ℤ) (hi1 : 1 ≤ i) (hi : i < 2 * M) (v : Vec) :
    sref M i v = fun t => if t = i then v (i + 1) else if t = i + 1 then v i else v t := by
  unfold sref
  rw [dot_asimp M v i hi1 (by omega), if_pos hi]
  funext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, asimp_apply, if_pos hi]
  by_cases h1 : t = i
  · subst h1
    have : ¬ t = t + 1 := by omega
    (try simp [this]) <;> (try ring)
  · by_cases h2 : t = i + 1
    · subst h2
      (try simp [h1]) <;> (try ring)
    · simp only [if_neg h1, if_neg h2]; ring

lemma sref_top (M : ℤ) (hM : 1 ≤ M) (v : Vec) :
    sref M (2 * M) v = fun t => if t = 2 * M - 1 then - v (2 * M) else if t = 2 * M then - v (2 * M - 1) else v t := by
  unfold sref
  rw [dot_asimp M v (2 * M) (by omega) le_rfl, if_neg (lt_irrefl _)]
  funext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, asimp_apply, if_neg (lt_irrefl (2 * M))]
  by_cases h1 : t = 2 * M - 1
  · have : ¬ t = 2 * M := by omega
    simp only [if_pos h1, if_neg this]; rw [h1]; ring
  · by_cases h2 : t = 2 * M
    · simp only [if_neg h1, if_pos h2]; rw [h2]; ring
    · simp only [if_neg h1, if_neg h2]; ring

/-- The permutation of the axes made by `τ_W`: it swaps `2r` and `2r+1` for `1 ≤ r ≤ M - 1`. -/
def piW (M t : ℤ) : ℤ :=
  if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 then t + 1 else if t % 2 = 1 ∧ 3 ≤ t ∧ t ≤ 2 * M - 1 then t - 1 else t

/-- The permutation of the axes made by `τ_B`: it swaps `2r - 1` and `2r` for `1 ≤ r ≤ M - 1`. -/
def piB (M t : ℤ) : ℤ :=
  if t % 2 = 1 ∧ 1 ≤ t ∧ t ≤ 2 * M - 3 then t + 1 else if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 then t - 1 else t

/-- The sign made by `τ_B`: it negates the axes `n - 1` and `n`. -/
def sgB (M t : ℤ) : ℤ := if t = 2 * M - 1 ∨ t = 2 * M then -1 else 1

def PW (M m : ℤ) (v : Vec) : Vec := fun t =>
  if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 ∧ t ≤ m then v (t + 1)
  else if t % 2 = 1 ∧ 3 ≤ t ∧ t ≤ 2 * M - 1 ∧ t - 1 ≤ m then v (t - 1) else v t

def PB (M m : ℤ) (v : Vec) : Vec := fun t =>
  if t % 2 = 1 ∧ 1 ≤ t ∧ t ≤ 2 * M - 3 ∧ t ≤ m then v (t + 1)
  else if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 ∧ t - 1 ≤ m then v (t - 1)
  else if t = 2 * M - 1 ∧ m = 2 * M - 1 then v (2 * M)
  else if t = 2 * M ∧ m = 2 * M - 1 then v (2 * M - 1)
  else if (t = 2 * M - 1 ∨ t = 2 * M) ∧ 2 * M ≤ m then - v t
  else v t

macro "cl_v" : tactic =>
  `(tactic| ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false,
      not_true_eq_false, not_false_eq_true] at *) <;>
    first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega))))

lemma prodRefAux_W (M : ℤ) (hM : 2 ≤ M) (v : Vec) :
    ∀ m : ℕ, (m : ℤ) ≤ 2 * M → prodRefAux M true m v = PW M (m : ℤ) v := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [prodRefAux]
    funext t; simp only [PW, Nat.cast_zero]; split_ifs <;> cl_v
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    simp only [prodRefAux]
    have ih' := ih (by omega)
    by_cases hU : InU M true ((m : ℤ) + 1)
    · have hW : ((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2 := hU
      rw [if_pos hU, ih', sref_lt M _ (by omega) (by omega)]
      funext t
      by_cases h1 : t = (m : ℤ) + 1
      · subst h1; rw [if_pos rfl]; simp only [PW]; split_ifs <;> cl_v
      · rw [if_neg h1]
        by_cases h2 : t = (m : ℤ) + 1 + 1
        · subst h2; rw [if_pos rfl]; simp only [PW]; split_ifs <;> cl_v
        · rw [if_neg h2]; simp only [PW]; split_ifs <;> cl_v
    · have hW : ¬ (((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2) := hU
      rw [if_neg hU, ih']
      funext t; simp only [PW]; split_ifs <;> cl_v

lemma prodRefAux_B (M : ℤ) (hM : 2 ≤ M) (v : Vec) :
    ∀ m : ℕ, (m : ℤ) ≤ 2 * M → prodRefAux M false m v = PB M (m : ℤ) v := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [prodRefAux]
    funext t; simp (disch := omega) only [PB, Nat.cast_zero, if_pos, if_neg]
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    simp only [prodRefAux]
    have ih' := ih (by omega)
    by_cases hU : InU M false ((m : ℤ) + 1)
    · have hW : 1 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M ∧
          ¬ (((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2) := hU
      rw [if_pos hU, ih']
      by_cases htop : (m : ℤ) + 1 = 2 * M
      · rw [htop, sref_top M (by omega)]
        funext t
        by_cases h1 : t = 2 * M - 1
        · subst h1; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v
        · rw [if_neg h1]
          by_cases h2 : t = 2 * M
          · subst h2; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v
          · rw [if_neg h2]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v
      · rw [sref_lt M _ (by omega) (by omega)]
        funext t
        by_cases h1 : t = (m : ℤ) + 1
        · subst h1; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v
        · rw [if_neg h1]
          by_cases h2 : t = (m : ℤ) + 1 + 1
          · subst h2; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v
          · rw [if_neg h2]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v
    · have hW : ¬ (1 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M ∧
          ¬ (((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2)) := hU
      rw [if_neg hU, ih']
      funext t; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> cl_v

lemma prodRef_W (M : ℤ) (hM : 2 ≤ M) (v : Vec) : prodRef M true v = fun t => v (piW M t) := by
  unfold prodRef
  rw [prodRefAux_W M hM v _ (by omega)]
  have h : (((2 * M).toNat : ℕ) : ℤ) = 2 * M := by omega
  rw [h]
  funext t; simp only [PW, piW]; split_ifs <;> cl_v

lemma prodRef_B (M : ℤ) (hM : 2 ≤ M) (v : Vec) : prodRef M false v = fun t => sgB M t * v (piB M t) := by
  unfold prodRef
  rw [prodRefAux_B M hM v _ (by omega)]
  have h : (((2 * M).toNat : ℕ) : ℤ) = 2 * M := by omega
  rw [h]
  funext t; simp only [PB, piB, sgB]; split_ifs <;> first | cl_v | (rw [one_mul]; cl_v) | (rw [neg_one_mul]; cl_v)

lemma piW_eq (M t x : ℤ) : piW M t = x ↔ t = piW M x := by unfold piW; split_ifs <;> omega
lemma piB_eq (M t x : ℤ) : piB M t = x ↔ t = piB M x := by unfold piB; split_ifs <;> omega

lemma ap_minus {M p q : ℤ} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ 2 * M) : e p - e q ∈ AP M :=
  Or.inl ⟨p, q, hp, hpq, hq, Or.inl rfl⟩

lemma ap_plus {M p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hp2 : p ≤ 2 * M) (hq2 : q ≤ 2 * M) (hpq : p ≠ q) :
    e p + e q ∈ AP M := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact Or.inl ⟨p, q, hp, h, hq2, Or.inr rfl⟩
  · exact Or.inl ⟨q, p, hq, h, hp2, Or.inr (add_comm _ _)⟩

lemma ap_neg {M k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) : - asimp M k ∈ AP M := Or.inr ⟨k, hk1, hk2, rfl⟩

lemma ap_flip {M p q : ℤ} (hq : 1 ≤ q) (hpq : p = q + 1) (hp : p ≤ 2 * M) : e p - e q ∈ AP M := by
  have : e p - e q = - asimp M q := by
    unfold asimp; rw [if_pos (by omega), hpq]; abel
  rw [this]; exact ap_neg hq (by omega)

/-- A nonnegative coefficient vector is not a negative simple. -/
lemma pos_ne_neg {M : ℤ} (hM : 2 ≤ M) {c : ℤ → ℤ} (hpos : ∀ k, 0 ≤ c k) {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M)
    (h : lin M c = - asimp M k) : False := by
  rw [← lin_neg_simple M k hk1 hk2] at h
  have h1 := lin_inj hM h k hk1 hk2
  rw [if_pos rfl] at h1
  have := hpos k
  omega

lemma lin_simple (M k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    lin M (fun j => if j = k then 1 else 0) = asimp M k := by
  unfold lin
  simp only [ite_smul, zero_smul, one_smul]
  rw [Finset.sum_ite_eq']
  have : k ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩
  simp [this]

lemma ap_simple {M k : ℤ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) : asimp M k ∈ AP M := by
  unfold asimp
  split_ifs with h
  · exact ap_minus hk1 (by omega) (by omega)
  · exact ap_plus (by omega) (by omega) (by omega) le_rfl (by omega)

/-- `τ_U` maps almost positive roots to almost positive roots. -/
lemma tau_AP {M : ℤ} (hM : 2 ≤ M) (U : Bool) {α : Vec} (h : α ∈ AP M) : tau M U α ∈ AP M := by
  rcases ap_coef hM h with ⟨c, hc, hpos⟩ | ⟨k, hk1, hk2, hk⟩
  · have hnot : ¬ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * M ∧ ¬ InU M U k ∧ α = - asimp M k := by
      rintro ⟨k, hk1, hk2, _, hk⟩
      exact pos_ne_neg hM hpos hk1 hk2 (hc ▸ hk)
    unfold tau
    rw [if_neg hnot]
    rcases h with ⟨x, y, hx, hxy, hy, hα | hα⟩ | ⟨k, hk1, hk2, hα⟩
    · subst hα
      cases U
      · rw [prodRef_B M hM]
        by_cases hy2 : y ≤ 2 * M - 2
        · have : (fun t => sgB M t * (e x - e y) (piB M t)) = e (piB M x) - e (piB M y) := by
            funext t
            have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            have hy' : 1 ≤ piB M y ∧ piB M y ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            simp only [Pi.sub_apply, e_apply, piB_eq, sgB]
            split_ifs <;> omega
          rw [this]
          have hor : piB M x < piB M y ∨ (piB M x = y ∧ piB M y = x ∧ y = x + 1) := by
            unfold piB; split_ifs <;> omega
          rcases hor with hor | ⟨h1, h2, h3⟩
          · exact ap_minus (by unfold piB; split_ifs <;> omega) hor (by unfold piB; split_ifs <;> omega)
          · rw [h1, h2]; exact ap_flip hx h3 hy
        · by_cases hx2 : x ≤ 2 * M - 2
          · have : (fun t => sgB M t * (e x - e y) (piB M t)) = e (piB M x) + e y := by
              funext t
              have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.sub_apply, Pi.add_apply, e_apply, piB_eq, sgB, hy']
              split_ifs <;> omega
            rw [this]
            exact ap_plus (by unfold piB; split_ifs <;> omega) (by omega) (by unfold piB; split_ifs <;> omega) hy
              (by unfold piB; split_ifs <;> omega)
          · have : (fun t => sgB M t * (e x - e y) (piB M t)) = - asimp M x := by
              funext t
              have hx' : piB M x = x := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.sub_apply, Pi.neg_apply, e_apply, piB_eq, sgB, hx', hy', asimp_apply]
              split_ifs <;> omega
            rw [this]; exact ap_neg hx (by omega)
      · rw [prodRef_W M hM]
        have : (fun t => (e x - e y) (piW M t)) = e (piW M x) - e (piW M y) := by
          funext t; simp only [Pi.sub_apply, e_apply, piW_eq]
        rw [this]
        have hor : piW M x < piW M y ∨ (piW M x = y ∧ piW M y = x ∧ y = x + 1) := by
          unfold piW; split_ifs <;> omega
        rcases hor with hor | ⟨h1, h2, h3⟩
        · exact ap_minus (by unfold piW; split_ifs <;> omega) hor (by unfold piW; split_ifs <;> omega)
        · rw [h1, h2]; exact ap_flip hx h3 hy
    · subst hα
      cases U
      · rw [prodRef_B M hM]
        by_cases hy2 : y ≤ 2 * M - 2
        · have : (fun t => sgB M t * (e x + e y) (piB M t)) = e (piB M x) + e (piB M y) := by
            funext t
            have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            have hy' : 1 ≤ piB M y ∧ piB M y ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            simp only [Pi.add_apply, e_apply, piB_eq, sgB]
            split_ifs <;> omega
          rw [this]
          exact ap_plus (by unfold piB; split_ifs <;> omega) (by unfold piB; split_ifs <;> omega)
            (by unfold piB; split_ifs <;> omega) (by unfold piB; split_ifs <;> omega)
            (by unfold piB; split_ifs <;> omega)
        · by_cases hx2 : x ≤ 2 * M - 2
          · have : (fun t => sgB M t * (e x + e y) (piB M t)) = e (piB M x) - e y := by
              funext t
              have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.sub_apply, Pi.add_apply, e_apply, piB_eq, sgB, hy']
              split_ifs <;> omega
            rw [this]
            exact ap_minus (by unfold piB; split_ifs <;> omega) (by unfold piB; split_ifs <;> omega) hy
          · have : (fun t => sgB M t * (e x + e y) (piB M t)) = - asimp M (2 * M) := by
              funext t
              have hx' : piB M x = x := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.add_apply, Pi.neg_apply, e_apply, piB_eq, sgB, hx', hy', asimp_apply]
              split_ifs <;> omega
            rw [this]; exact ap_neg (by omega) le_rfl
      · rw [prodRef_W M hM]
        have : (fun t => (e x + e y) (piW M t)) = e (piW M x) + e (piW M y) := by
          funext t; simp only [Pi.add_apply, e_apply, piW_eq]
        rw [this]
        exact ap_plus (by unfold piW; split_ifs <;> omega) (by unfold piW; split_ifs <;> omega)
          (by unfold piW; split_ifs <;> omega) (by unfold piW; split_ifs <;> omega)
          (by unfold piW; split_ifs <;> omega)
    · exact absurd hα (fun h' => pos_ne_neg hM hpos hk1 hk2 (hc ▸ h'))
  · by_cases hkU : InU M U k
    · have hl : α = lin M (fun j => if j = k then -1 else 0) := hk.trans (lin_neg_simple M k hk1 hk2).symm
      rw [hl, tau_lin hM U _ (hl ▸ h)]
      have : lin M (recU M U (fun j => if j = k then -1 else 0)) = lin M (fun j => if j = k then 1 else 0) := by
        apply lin_congr
        intro j hj1 hj2
        simp only [recU]
        have hz : nb M j (fun l => max (if l = k then (-1 : ℤ) else 0) 0) = nb M j (fun _ => 0) := by
          apply nb_congr hM; intro l _ _; split_ifs <;> simp
        rw [hz]
        have h0 : nb M j (fun _ => (0 : ℤ)) = 0 := by simp [nb]
        rw [h0]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos hkU, if_pos rfl, if_pos rfl]; ring
        · rw [if_neg hjk]
          split_ifs <;> simp
      rw [this, lin_simple M k hk1 hk2]
      exact ap_simple hM hk1 hk2
    · unfold tau
      rw [if_pos ⟨k, hk1, hk2, hkU, hk⟩]
      exact h

end L57C1

end

open Classical

noncomputable section

namespace L57C1

open Finset

lemma inU_iff (M : ℤ) (U : Bool) (i : ℤ) : InU M U i ↔ L57C3.InU M U i := by
  cases U <;> exact Iff.rfl

lemma adjsum_nb {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) (f : ℤ → ℤ) :
    ∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => L57C3.Adj M i j), f j = nb M i f := by
  rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ 2 * M - 3) ∨ i = 2 * M - 2 ∨ i = 2 * M - 1 ∨ i = 2 * M by omega)
    with h | h | h | h | h
  · rw [L57C3.nb_eq {2} (fun j => by simp only [L57C3.Adj, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_singleton]
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    subst h; ring_nf
  · rw [L57C3.nb_eq {i - 1, i + 1}
      (fun j => by simp only [L57C3.Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_pair (by omega)]
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring
  · rw [L57C3.nb_eq {2 * M - 3, 2 * M - 1, 2 * M}
      (fun j => by simp only [L57C3.Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    subst h
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring_nf
  · rw [L57C3.nb_eq {2 * M - 2} (fun j => by simp only [L57C3.Adj, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_singleton]
    subst h
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring_nf
  · rw [L57C3.nb_eq {2 * M - 2} (fun j => by simp only [L57C3.Adj, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_singleton]
    subst h
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring_nf

lemma b_rec {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) (U : Bool) (i : ℤ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    L57C3.b M i (L57C3.F U g) = recU M U (fun j => L57C3.b M j g) i := by
  obtain ⟨h1, h2⟩ := L57C3.c3 M hM g hg U i hi1 hi2
  unfold recU
  by_cases hU : InU M U i
  · rw [if_pos hU]
    have := h2 ((inU_iff M U i).mp hU)
    rw [adjsum_nb hM i hi1 hi2] at this
    linarith
  · rw [if_neg hU]
    exact h1 (fun h => hU ((inU_iff M U i).mpr h))

/-- The model map. -/
def Phi (M : ℤ) (g : L57C3.Obj) : Vec := lin M (fun j => L57C3.b M j g)

lemma valid_F {n : ℤ} (U : Bool) {g : L57C3.Obj} (hg : L57C3.Valid n g) : L57C3.Valid n (L57C3.F U g) := by
  rcases U with _ | _ <;> rcases g with ⟨x, y⟩ | ⟨v, s⟩ <;> simp only [L57C3.F, L57C3.Valid] at hg ⊢ <;>
    first | trivial | omega

lemma Phi_F {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) (U : Bool) (h : Phi M g ∈ AP M) :
    Phi M (L57C3.F U g) = tau M U (Phi M g) := by
  unfold Phi at h ⊢
  rw [tau_lin hM U _ h]
  apply lin_congr
  intro k hk1 hk2
  exact b_rec hM g hg U k hk1 hk2

lemma mul_cases (k M : ℤ) (hM : 1 ≤ M) : k * (2 * M) = 0 ∨ 2 * M ≤ k * (2 * M) ∨ k * (2 * M) ≤ -(2 * M) := by
  rcases lt_trichotomy k 0 with h | h | h
  · right; right; nlinarith
  · left; rw [h, zero_mul]
  · right; left; nlinarith

lemma init_cases {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    (∃ p q : ℤ, 1 ≤ p ∧ p ≤ M - 1 ∧ ((q = p ∧ i = 2 * p - 1) ∨ (q = p + 1 ∧ i = 2 * p)) ∧
      L57C3.init M i = .iv (M - p) (M + q)) ∨
    (i = 2 * M - 1 ∧ L57C3.init M i = .rad 0 true) ∨ (i = 2 * M ∧ L57C3.init M i = .rad 0 false) := by
  by_cases h1 : i = 2 * M - 1
  · right; left; exact ⟨h1, L57C3.init_s1 h1⟩
  by_cases h2 : i = 2 * M
  · right; right; exact ⟨h2, L57C3.init_s2 (by omega) h2⟩
  left
  by_cases h3 : i % 2 = 1
  · refine ⟨(i + 1) / 2, (i + 1) / 2, by omega, by omega, Or.inl ⟨rfl, by omega⟩, ?_⟩
    exact L57C3.init_odd (by omega) (by omega) (by omega)
  · refine ⟨i / 2, i / 2 + 1, by omega, by omega, Or.inr ⟨rfl, by omega⟩, ?_⟩
    rw [L57C3.init_even (k := i / 2) (by omega) (by omega) (by omega)]
    congr 1; ring

lemma init_valid {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    L57C3.Valid (2 * M) (L57C3.init M i) := by
  rcases init_cases hM i hi1 hi2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;>
    simp only [L57C3.Valid] <;> first | trivial | omega

/-- The initial objects are pairwise noncrossing and distinct: `b_i(I_k) = -δ_ik`. -/
lemma b_init {M : ℤ} (hM : 2 ≤ M) (i k : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    L57C3.b M i (L57C3.init M k) = if i = k then -1 else 0 := by
  rw [L57C3.b_eq]
  have hrad : ∀ (a b : ℤ), 1 ≤ a → b ≤ 2 * M →
      {j : ℤ | a < 0 + j * (2 * M) ∧ 0 + j * (2 * M) < b}.ncard = 0 := by
    intro a b ha hb
    apply L57C3.cnt_empty
    intro j hj
    simp only [Set.mem_setOf_eq] at hj
    have hm := mul_cases j M (by omega)
    generalize j * (2 * M) = u at hj hm
    omega
  rcases init_cases hM i hi1 hi2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨hi, he⟩ | ⟨hi, he⟩ <;>
  rcases init_cases hM k hk1 hk2 with ⟨p', q', hp1', hp2', hpq', he'⟩ | ⟨hk, he'⟩ | ⟨hk, he'⟩ <;>
  rw [he, he']
  · have hc : L57C3.cr (2 * M) (.iv (M - p) (M + q)) (.iv (M - p') (M + q')) = 0 := by
      simp only [L57C3.cr]
      apply L57C3.cnt_empty
      intro j hj
      simp only [Set.mem_setOf_eq, L57C3.Interlace] at hj
      have hm := mul_cases j M (by omega)
      generalize j * (2 * M) = u at hj hm
      omega
    rw [hc]
    unfold L57C3.e
    by_cases hik : i = k
    · have hO : L57C3.ObjEq (2 * M) (.iv (M - p) (M + q)) (.iv (M - p') (M + q')) := by
        have : p = p' := by omega
        subst this
        exact ⟨by omega, by simp⟩
      rw [if_pos hO, if_pos hik]; norm_num
    · have hO : ¬ L57C3.ObjEq (2 * M) (.iv (M - p) (M + q)) (.iv (M - p') (M + q')) := by
        rintro ⟨h1, c, hc⟩
        have h0 := L57C3.mult_zero (n := 2 * M) (j := c) (by omega) (by rw [mul_comm]; omega) (by rw [mul_comm]; omega)
        subst h0
        omega
      rw [if_neg hO, if_neg hik]; norm_num
  all_goals first
    | (rw [L57C3.e_mix1]; simp only [L57C3.cr]; rw [hrad _ _ (by omega) (by omega), if_neg (by omega)]; simp)
    | (rw [L57C3.e_mix2]; simp only [L57C3.cr]; rw [hrad _ _ (by omega) (by omega), if_neg (by omega)]; simp)
    | (subst hi; subst hk
       have hd : (2 * M) ∣ (0 : ℤ) - 0 := by simp
       rw [L57C3.e_rad]
       simp only [L57C3.cr]
       simp (disch := omega) [hd, if_pos, if_neg])

lemma Phi_init {M : ℤ} (hM : 2 ≤ M) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    Phi M (L57C3.init M k) = - asimp M k := by
  unfold Phi
  rw [← lin_neg_simple M k hk1 hk2]
  apply lin_congr
  intro j hj1 hj2
  exact b_init hM j k hj1 hj2 hk1 hk2

/-- Objects reachable from an initial object by the two reflections. -/
inductive Reach (M : ℤ) : L57C3.Obj → Prop
  | init (k : ℤ) : 1 ≤ k → k ≤ 2 * M → Reach M (L57C3.init M k)
  | refl (U : Bool) (g : L57C3.Obj) : Reach M g → Reach M (L57C3.F U g)

lemma reach_valid {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (h : Reach M g) : L57C3.Valid (2 * M) g := by
  induction h with
  | init k hk1 hk2 => exact init_valid hM k hk1 hk2
  | refl U g _ ih => exact valid_F U ih

lemma reach_AP {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (h : Reach M g) : Phi M g ∈ AP M := by
  induction h with
  | init k hk1 hk2 => rw [Phi_init hM k hk1 hk2]; exact ap_neg hk1 hk2
  | refl U g hg ih =>
    rw [Phi_F hM g (reach_valid hM hg) U ih]
    exact tau_AP hM U ih

lemma rho_iv (x y : ℤ) : L57C3.F false (L57C3.F true (.iv x y)) = .iv (x + 1) (y + 1) := by
  simp only [L57C3.F]; congr 1 <;> ring
lemma rhoi_iv (x y : ℤ) : L57C3.F true (L57C3.F false (.iv x y)) = .iv (x - 1) (y - 1) := by
  simp only [L57C3.F]; congr 1 <;> ring
lemma rho_rad (v : ℤ) (s : Bool) : L57C3.F false (L57C3.F true (.rad v s)) = .rad (v + 1) (!s) := by
  simp only [L57C3.F]; congr 1; ring
lemma rhoi_rad (v : ℤ) (s : Bool) : L57C3.F true (L57C3.F false (.rad v s)) = .rad (v - 1) (!s) := by
  simp only [L57C3.F]; congr 1; ring

lemma reach_shift {M : ℤ} {x y : ℤ} (h : Reach M (.iv x y)) :
    ∀ m : ℕ, Reach M (.iv (x + m) (y + m)) ∧ Reach M (.iv (x - m) (y - m)) := by
  intro m
  induction m with
  | zero => simp only [Nat.cast_zero, add_zero, sub_zero]; exact ⟨h, h⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · have := Reach.refl false _ (Reach.refl true _ h1)
      rw [rho_iv] at this
      push_cast; rw [← add_assoc, ← add_assoc]; exact this
    · have := Reach.refl true _ (Reach.refl false _ h2)
      rw [rhoi_iv] at this
      push_cast; rw [← sub_sub, ← sub_sub]; exact this

lemma reach_rad {M : ℤ} (hM : 2 ≤ M) : ∀ m : ℕ, ∀ s : Bool, Reach M (.rad m s) ∧ Reach M (.rad (-m) s) := by
  have h0 : ∀ s : Bool, Reach M (.rad 0 s) := by
    intro s
    cases s
    · have := Reach.init (M := M) (2 * M) (by omega) le_rfl
      rw [L57C3.init_s2 (by omega) rfl] at this; exact this
    · have := Reach.init (M := M) (2 * M - 1) (by omega) (by omega)
      rw [L57C3.init_s1 rfl] at this; exact this
  intro m
  induction m with
  | zero => intro s; simp only [Nat.cast_zero, neg_zero]; exact ⟨h0 s, h0 s⟩
  | succ m ih =>
    intro s
    constructor
    · have := Reach.refl false _ (Reach.refl true _ (ih (!s)).1)
      rw [rho_rad, Bool.not_not] at this
      push_cast; exact this
    · have := Reach.refl true _ (Reach.refl false _ (ih (!s)).2)
      rw [rhoi_rad, Bool.not_not] at this
      push_cast; rw [neg_add, ← sub_eq_add_neg]; exact this

/-- Every object is reachable from an initial object. -/
lemma reach_all {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) : Reach M g := by
  cases g with
  | rad v s =>
    rcases le_or_gt 0 v with hv | hv
    · have := (reach_rad hM v.toNat s).1
      rwa [Int.toNat_of_nonneg hv] at this
    · have := (reach_rad hM (-v).toNat s).2
      rwa [Int.toNat_of_nonneg (by omega), neg_neg] at this
  | iv x y =>
    simp only [L57C3.Valid] at hg
    have hI : ∃ l, Reach M (.iv l (l + (y - x))) := by
      by_cases hpar : (y - x) % 2 = 0
      · refine ⟨M - (y - x) / 2, ?_⟩
        have := Reach.init (M := M) (2 * ((y - x) / 2) - 1) (by omega) (by omega)
        rw [L57C3.init_odd (k := (y - x) / 2) rfl (by omega) (by omega)] at this
        convert this using 2; omega
      · refine ⟨M - (y - x) / 2, ?_⟩
        have := Reach.init (M := M) (2 * ((y - x) / 2)) (by omega) (by omega)
        rw [L57C3.init_even (k := (y - x) / 2) rfl (by omega) (by omega)] at this
        convert this using 2; omega
    obtain ⟨l, hl⟩ := hI
    rcases le_or_gt l x with hlx | hlx
    · have := (reach_shift hl (x - l).toNat).1
      rw [Int.toNat_of_nonneg (by omega)] at this
      convert this using 2 <;> ring
    · have := (reach_shift hl (l - x).toNat).2
      rw [Int.toNat_of_nonneg (by omega)] at this
      convert this using 2 <;> ring

lemma Phi_AP {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) : Phi M g ∈ AP M :=
  reach_AP hM (reach_all hM g hg)

/-- Equivariance: `Φ(F_U γ) = τ_U Φ(γ)` for every object. -/
lemma Phi_F' {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) (U : Bool) :
    Phi M (L57C3.F U g) = tau M U (Phi M g) := Phi_F hM g hg U (Phi_AP hM g hg)

/-- Injectivity modulo object equality. -/
lemma Phi_inj {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hr : Reach M g) :
    ∀ g' : L57C3.Obj, L57C3.Valid (2 * M) g' → Phi M g = Phi M g' → L57C3.ObjEq (2 * M) g g' := by
  induction hr with
  | init k hk1 hk2 =>
    intro g' hg' h
    rw [Phi_init hM k hk1 hk2, ← lin_neg_simple M k hk1 hk2] at h
    have h1 := lin_inj hM h k hk1 hk2
    rw [if_pos rfl, L57C3.b_eq] at h1
    unfold L57C3.e at h1
    by_contra hne
    rw [if_neg hne] at h1
    omega
  | refl U g hg ih =>
    intro g' hg' h
    have hv := reach_valid hM hg
    have e1 : Phi M (L57C3.F U g') = tau M U (Phi M g') := Phi_F' hM g' hg' U
    have e2 := Phi_F' hM (L57C3.F U g) (valid_F U hv) U
    rw [L57C3.FF] at e2
    have h2 : Phi M g = Phi M (L57C3.F U g') := by rw [e1, ← h]; exact e2
    have := ih _ (valid_F U hg') h2
    have h3 := (L57C3.objEq_F (2 * M) U g (L57C3.F U g')).mpr this
    rwa [L57C3.FF] at h3

end L57C1

end

/-! Layer M, part 2: `Φ` is onto `AP` (count `n^2 = n^2`); crossing numbers respect object equality.
Layer D: the compatibility degree exists and equals the crossing number of the model. -/

open Classical

noncomputable section

namespace L57C1

open Finset

/-- The objects with a normal lift: intervals `[a, a + ℓ]`, `0 ≤ a ≤ n - 1`, `2 ≤ ℓ ≤ n - 1`; radii at `0..n-1`. -/
def objs (M : ℤ) : Finset L57C3.Obj :=
  ((Icc 0 (2 * M - 1)) ×ˢ (Icc 2 (2 * M - 1))).image (fun p => L57C3.Obj.iv p.1 (p.1 + p.2)) ∪
  ((Icc 0 (2 * M - 1)) ×ˢ (Finset.univ : Finset Bool)).image (fun p => L57C3.Obj.rad p.1 p.2)

/-- A finite set containing `AP`. -/
def APfin (M : ℤ) : Finset Vec :=
  (Icc 1 (2 * M)).offDiag.image (fun p => if p.1 < p.2 then e p.1 - e p.2 else e p.2 + e p.1) ∪
  (Icc 1 (2 * M)).image (fun k => - asimp M k)

lemma AP_sub {M : ℤ} {α : Vec} (h : α ∈ AP M) : α ∈ APfin M := by
  unfold APfin
  rw [Finset.mem_union]
  rcases h with ⟨x, y, hx, hxy, hy, hα | hα⟩ | ⟨k, hk1, hk2, hα⟩
  · left
    rw [Finset.mem_image]
    refine ⟨(x, y), ?_, ?_⟩
    · rw [Finset.mem_offDiag]; simp only [Finset.mem_Icc]; omega
    · simp only [if_pos hxy, hα]
  · left
    rw [Finset.mem_image]
    refine ⟨(y, x), ?_, ?_⟩
    · rw [Finset.mem_offDiag]; simp only [Finset.mem_Icc]; omega
    · simp only [if_neg (show ¬ y < x by omega), hα]
  · right
    rw [Finset.mem_image]
    exact ⟨k, by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩, hα.symm⟩

lemma objs_valid {M : ℤ} {g : L57C3.Obj} (h : g ∈ objs M) : L57C3.Valid (2 * M) g := by
  unfold objs at h
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
  rcases h with ⟨⟨a, l⟩, hp, rfl⟩ | ⟨⟨a, s⟩, _, rfl⟩
  · simp only [Finset.mem_product, Finset.mem_Icc] at hp
    simp only [L57C3.Valid]; omega
  · simp only [L57C3.Valid]

lemma card_Icc' (a b : ℤ) : (Icc a b).card = (b + 1 - a).toNat := Int.card_Icc a b

lemma objs_card {M : ℤ} (hM : 2 ≤ M) : (objs M).card = (2 * M).toNat * (2 * M).toNat := by
  unfold objs
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_product, Finset.card_product,
      card_Icc', card_Icc', Finset.card_univ, Fintype.card_bool]
    · have h1 : (2 * M - 1 + 1 - 0).toNat = (2 * M).toNat := by congr 1; ring
      have h2 : (2 * M - 1 + 1 - 2).toNat = (2 * M).toNat - 2 := by omega
      rw [h1, h2]
      obtain ⟨K, hK⟩ : ∃ K : ℕ, (2 * M).toNat = K + 2 := ⟨(2 * M).toNat - 2, by omega⟩
      rw [hK]
      simp only [Nat.add_sub_cancel]
      ring
    · intro p q h
      simp only [L57C3.Obj.rad.injEq] at h
      exact Prod.ext h.1 h.2
    · intro p q h
      simp only [L57C3.Obj.iv.injEq] at h
      exact Prod.ext h.1 (by omega)
  · rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨p, _, rfl⟩ := h1
    obtain ⟨q, _, hq⟩ := h2
    cases hq

lemma APfin_card {M : ℤ} (hM : 2 ≤ M) : (APfin M).card ≤ (2 * M).toNat * (2 * M).toNat := by
  unfold APfin
  have h1 := Finset.card_union_le ((Icc 1 (2 * M)).offDiag.image
    (fun p => if p.1 < p.2 then e p.1 - e p.2 else e p.2 + e p.1)) ((Icc 1 (2 * M)).image (fun k => - asimp M k))
  have h2 := Finset.card_image_le (s := (Icc 1 (2 * M)).offDiag)
    (f := fun p => if p.1 < p.2 then e p.1 - e p.2 else e p.2 + e p.1)
  have h3 := Finset.card_image_le (s := Icc 1 (2 * M)) (f := fun k => - asimp M k)
  rw [Finset.offDiag_card, card_Icc'] at h2
  rw [card_Icc'] at h3
  have h4 : (2 * M + 1 - 1).toNat = (2 * M).toNat := by congr 1; ring
  rw [h4] at h2 h3
  have h5 : (2 * M).toNat ≤ (2 * M).toNat * (2 * M).toNat := Nat.le_mul_self _
  omega

lemma objEq_norm {M : ℤ} (hM : 2 ≤ M) {g g' : L57C3.Obj} (hg : g ∈ objs M) (hg' : g' ∈ objs M)
    (h : L57C3.ObjEq (2 * M) g g') : g = g' := by
  unfold objs at hg hg'
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hg hg'
  rcases hg with ⟨⟨a, l⟩, hp, rfl⟩ | ⟨⟨a, s⟩, hp, rfl⟩ <;>
  rcases hg' with ⟨⟨a', l'⟩, hp', rfl⟩ | ⟨⟨a', s'⟩, hp', rfl⟩ <;>
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ] at hp hp' <;> simp only [L57C3.ObjEq] at h
  · obtain ⟨h1, c, hc⟩ := h
    have h0 := L57C3.mult_zero (n := 2 * M) (j := c) (by omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega)
    subst h0
    simp only [L57C3.Obj.iv.injEq]; omega
  · obtain ⟨h1, c, hc⟩ := h
    have h0 := L57C3.mult_zero (n := 2 * M) (j := c) (by omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega)
    subst h0
    simp only [L57C3.Obj.rad.injEq]; exact ⟨by omega, h1⟩

/-- `Φ` is onto `AP`. -/
lemma Phi_surj {M : ℤ} (hM : 2 ≤ M) {α : Vec} (h : α ∈ AP M) : ∃ g, L57C3.Valid (2 * M) g ∧ Phi M g = α := by
  have hsub : (objs M).image (Phi M) ⊆ APfin M := by
    intro β hβ
    rw [Finset.mem_image] at hβ
    obtain ⟨g, hg, rfl⟩ := hβ
    exact AP_sub (Phi_AP hM g (objs_valid hg))
  have hcard : (APfin M).card ≤ ((objs M).image (Phi M)).card := by
    rw [Finset.card_image_of_injOn]
    · rw [objs_card hM]; exact APfin_card hM
    · intro g hg g' hg' hgg
      apply objEq_norm hM hg hg'
      exact Phi_inj hM (reach_all hM g (objs_valid hg)) g' (objs_valid hg') hgg
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hα : α ∈ (objs M).image (Phi M) := by rw [heq]; exact AP_sub h
  rw [Finset.mem_image] at hα
  obtain ⟨g, hg, hgα⟩ := hα
  exact ⟨g, objs_valid hg, hgα⟩

/-- Crossing numbers respect object equality (first argument). -/
lemma cr_congr_left {n : ℤ} {a a' : L57C3.Obj} (h : L57C3.ObjEq n a a') (g : L57C3.Obj) :
    L57C3.cr n a g = L57C3.cr n a' g := by
  rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases a' with ⟨x, y⟩ | ⟨w, t⟩ <;> simp only [L57C3.ObjEq] at h
  · obtain ⟨h1, c, hc⟩ := h
    rcases g with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ (-c)]
      apply L57C3.cnt_congr; intro k
      simp only [L57C3.Interlace]
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      rw [neg_mul]
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · conv_lhs => rw [← L57C3.cnt_shift _ (-c)]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      rw [neg_mul]
      generalize c * n = B at *
      constructor <;> intro h <;> omega
  · obtain ⟨h1, c, hc⟩ := h
    subst h1
    rcases g with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ c]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · have hd : n ∣ u - v ↔ n ∣ u - w := by
        constructor
        · rintro ⟨d, hd⟩; exact ⟨d - c, by rw [mul_sub]; linarith⟩
        · rintro ⟨d, hd⟩; exact ⟨d + c, by rw [mul_add]; linarith⟩
      simp only [hd]

/-- Crossing numbers respect object equality (second argument). -/
lemma cr_congr_right {n : ℤ} {g g' : L57C3.Obj} (h : L57C3.ObjEq n g g') (a : L57C3.Obj) :
    L57C3.cr n a g = L57C3.cr n a g' := by
  rcases g with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g' with ⟨x, y⟩ | ⟨w, t⟩ <;> simp only [L57C3.ObjEq] at h
  · obtain ⟨h1, c, hc⟩ := h
    rcases a with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ c]
      apply L57C3.cnt_congr; intro k
      simp only [L57C3.Interlace]
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · conv_lhs => rw [← L57C3.cnt_shift _ (-c)]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      rw [neg_mul]
      generalize c * n = B at *
      constructor <;> intro h <;> omega
  · obtain ⟨h1, c, hc⟩ := h
    subst h1
    rcases a with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ c]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · have hd : n ∣ v - u ↔ n ∣ w - u := by
        constructor
        · rintro ⟨d, hd⟩; exact ⟨d + c, by rw [mul_add]; linarith⟩
        · rintro ⟨d, hd⟩; exact ⟨d - c, by rw [mul_sub]; linarith⟩
      simp only [hd]

/-- A preimage of `α` under `Φ` (any one, for `α ∈ AP`). -/
def Inv (M : ℤ) (α : Vec) : L57C3.Obj :=
  if h : ∃ g, L57C3.Valid (2 * M) g ∧ Phi M g = α then h.choose else .rad 0 true

lemma Inv_spec {M : ℤ} (hM : 2 ≤ M) {α : Vec} (h : α ∈ AP M) :
    L57C3.Valid (2 * M) (Inv M α) ∧ Phi M (Inv M α) = α := by
  have hex := Phi_surj hM h
  unfold Inv
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The model degree: the crossing number of the preimages. -/
def deg0 (M : ℤ) (α β : Vec) : ℤ := (L57C3.cr (2 * M) (Inv M α) (Inv M β) : ℤ)

lemma init_self {M : ℤ} (hM : 2 ≤ M) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) (g : L57C3.Obj) :
    max (L57C3.b M k g) 0 = L57C3.cr (2 * M) (L57C3.init M k) g := by
  apply L57C3.bpos
  intro h
  rcases init_cases hM k hk1 hk2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] at h ⊢
  · exact L57C3.cr_self_iv (by omega) (by omega) h
  · exact L57C3.cr_self_rad h
  · exact L57C3.cr_self_rad h

/-- Existence: the model degree satisfies the two axioms. -/
lemma deg0_isDeg {M : ℤ} (hM : 2 ≤ M) : IsDeg M (deg0 M) := by
  constructor
  · intro U α β hα hβ
    obtain ⟨hv1, hp1⟩ := Inv_spec hM hα
    obtain ⟨hv2, hp2⟩ := Inv_spec hM hβ
    obtain ⟨hv3, hp3⟩ := Inv_spec hM (tau_AP hM U hα)
    obtain ⟨hv4, hp4⟩ := Inv_spec hM (tau_AP hM U hβ)
    have e1 : L57C3.ObjEq (2 * M) (Inv M (tau M U α)) (L57C3.F U (Inv M α)) := by
      apply Phi_inj hM (reach_all hM _ hv3) _ (valid_F U hv1)
      rw [hp3, Phi_F' hM _ hv1 U, hp1]
    have e2 : L57C3.ObjEq (2 * M) (Inv M (tau M U β)) (L57C3.F U (Inv M β)) := by
      apply Phi_inj hM (reach_all hM _ hv4) _ (valid_F U hv2)
      rw [hp4, Phi_F' hM _ hv2 U, hp2]
    unfold deg0
    rw [cr_congr_left e1, cr_congr_right e2, L57C3.cr_F]
  · intro k β c hk1 hk2 hβ hc
    obtain ⟨hv1, hp1⟩ := Inv_spec hM (ap_neg (M := M) hk1 hk2)
    obtain ⟨hv2, hp2⟩ := Inv_spec hM hβ
    have e1 : L57C3.ObjEq (2 * M) (L57C3.init M k) (Inv M (- asimp M k)) := by
      apply Phi_inj hM (Reach.init k hk1 hk2) _ hv1
      rw [hp1, Phi_init hM k hk1 hk2]
    unfold deg0
    rw [← cr_congr_left e1, ← init_self hM k hk1 hk2]
    have hl : lin M (fun j => L57C3.b M j (Inv M β)) = lin M c := by
      have : Phi M (Inv M β) = lin M c := hp2.trans hc
      exact this
    rw [lin_inj hM hl k hk1 hk2]

/-- Uniqueness: every degree equals the crossing number of the model. -/
lemma deg_cr {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {g : L57C3.Obj} (hr : Reach M g) :
    ∀ g' : L57C3.Obj, L57C3.Valid (2 * M) g' → d (Phi M g) (Phi M g') = L57C3.cr (2 * M) g g' := by
  induction hr with
  | init k hk1 hk2 =>
    intro g' hg'
    rw [Phi_init hM k hk1 hk2, hd.2 k (Phi M g') (fun j => L57C3.b M j g') hk1 hk2 (Phi_AP hM g' hg') rfl,
      init_self hM k hk1 hk2]
  | refl U g hg ih =>
    intro g' hg'
    have hv := reach_valid hM hg
    have e1 : Phi M g' = tau M U (Phi M (L57C3.F U g')) := by
      rw [← Phi_F' hM _ (valid_F U hg') U, L57C3.FF]
    rw [e1, Phi_F' hM g hv U, hd.1 U _ _ (Phi_AP hM g hv) (Phi_AP hM _ (valid_F U hg')),
      ih _ (valid_F U hg'), ← L57C3.cr_F (2 * M) U, L57C3.FF]

lemma deg_eq {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {α β : Vec} (hα : α ∈ AP M)
    (hβ : β ∈ AP M) : d α β = L57C3.cr (2 * M) (Inv M α) (Inv M β) := by
  obtain ⟨hv1, hp1⟩ := Inv_spec hM hα
  obtain ⟨hv2, hp2⟩ := Inv_spec hM hβ
  have := deg_cr hM hd (reach_all hM _ hv1) _ hv2
  rwa [hp1, hp2] at this

/-- Every degree, evaluated on images of objects. -/
lemma deg_Phi {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {g g' : L57C3.Obj}
    (hg : L57C3.Valid (2 * M) g) (hg' : L57C3.Valid (2 * M) g') :
    d (Phi M g) (Phi M g') = L57C3.cr (2 * M) g g' := deg_cr hM hd (reach_all hM g hg) g' hg'

end L57C1

end

open Classical

noncomputable section

namespace L57C1

open Finset

syntax "prune_ifs" : tactic
macro_rules
  | `(tactic| prune_ifs) => `(tactic| ((try simp (disch := omega) only [if_pos, if_neg]) <;>
      first | omega | (split <;> prune_ifs)))

lemma Icc5 : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

lemma cnt5 (P : ℤ → Prop) (h : ∀ k, P k → -2 ≤ k ∧ k ≤ 2) :
    ({k : ℤ | P k}.ncard : ℤ) = (if P (-2) then 1 else 0) + (if P (-1) then 1 else 0) + (if P 0 then 1 else 0)
      + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [L57C3.cnt_eq_sum P 2 h]
  rw [show (-(2 : ℤ)) = -2 from rfl, Icc5]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  push_cast
  ring

lemma kwin {M k : ℤ} (hM : 1 ≤ M) (h1 : -(6 * M) < k * (2 * M)) (h2 : k * (2 * M) < 6 * M) :
    -2 ≤ k ∧ k ≤ 2 := by
  constructor
  · by_contra hk
    have : k * (2 * M) ≤ -(6 * M) := by nlinarith
    omega
  · by_contra hk
    have : 6 * M ≤ k * (2 * M) := by nlinarith
    omega

/-- Interval against interval (positions in `[-3M, 3M]`). -/
lemma cr_ii5 {M : ℤ} (hM : 1 ≤ M) {l r x y : ℤ} (hl : -(3 * M) ≤ l) (hr : r ≤ 3 * M) (hlr : l < r)
    (hx : -(3 * M) ≤ x) (hy : y ≤ 3 * M) (hxy : x < y) :
    (L57C3.cr (2 * M) (.iv l r) (.iv x y) : ℤ) =
      (if L57C3.Interlace l r (x + (-2) * (2 * M)) (y + (-2) * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace l r (x + (-1) * (2 * M)) (y + (-1) * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace l r (x + 0 * (2 * M)) (y + 0 * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace l r (x + 1 * (2 * M)) (y + 1 * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace l r (x + 2 * (2 * M)) (y + 2 * (2 * M)) then 1 else 0) := by
  simp only [L57C3.cr]
  apply cnt5
  intro k hk
  simp only [L57C3.Interlace] at hk
  rcases hk with hk | hk
  · exact kwin hM (by omega) (by omega)
  · exact kwin hM (by omega) (by omega)

/-- Interval against radius. -/
lemma cr_ir5 {M : ℤ} (hM : 1 ≤ M) {l r v : ℤ} (s : Bool) (hl : -(3 * M) ≤ l) (hr : r ≤ 3 * M) (hv : -(3 * M) ≤ v)
    (hv' : v ≤ 3 * M) :
    (L57C3.cr (2 * M) (.iv l r) (.rad v s) : ℤ) =
      (if l < v + (-2) * (2 * M) ∧ v + (-2) * (2 * M) < r then 1 else 0)
      + (if l < v + (-1) * (2 * M) ∧ v + (-1) * (2 * M) < r then 1 else 0)
      + (if l < v + 0 * (2 * M) ∧ v + 0 * (2 * M) < r then 1 else 0)
      + (if l < v + 1 * (2 * M) ∧ v + 1 * (2 * M) < r then 1 else 0)
      + (if l < v + 2 * (2 * M) ∧ v + 2 * (2 * M) < r then 1 else 0) := by
  simp only [L57C3.cr]
  rw [cnt5 (fun k => l < v + k * (2 * M) ∧ v + k * (2 * M) < r)
    (fun k hk => by (try dsimp only at hk); exact kwin hM (by omega) (by omega))]
  congr

/-- Radius against interval. -/
lemma cr_ri5 {M : ℤ} (hM : 1 ≤ M) {x y v : ℤ} (s : Bool) (hx : -(3 * M) ≤ x) (hy : y ≤ 3 * M) (hv : -(3 * M) ≤ v)
    (hv' : v ≤ 3 * M) :
    (L57C3.cr (2 * M) (.rad v s) (.iv x y) : ℤ) =
      (if x < v + (-2) * (2 * M) ∧ v + (-2) * (2 * M) < y then 1 else 0)
      + (if x < v + (-1) * (2 * M) ∧ v + (-1) * (2 * M) < y then 1 else 0)
      + (if x < v + 0 * (2 * M) ∧ v + 0 * (2 * M) < y then 1 else 0)
      + (if x < v + 1 * (2 * M) ∧ v + 1 * (2 * M) < y then 1 else 0)
      + (if x < v + 2 * (2 * M) ∧ v + 2 * (2 * M) < y then 1 else 0) := by
  simp only [L57C3.cr]
  rw [cnt5 (fun k => x < v + k * (2 * M) ∧ v + k * (2 * M) < y)
    (fun k hk => by (try dsimp only at hk); exact kwin hM (by omega) (by omega))]
  congr

lemma dvd_small {M z : ℤ} (hM : 1 ≤ M) (h1 : -(4 * M) < z) (h2 : z < 4 * M) :
    (2 * M) ∣ z ↔ (z = -(2 * M) ∨ z = 0 ∨ z = 2 * M) := by
  constructor
  · rintro ⟨c, hc⟩
    subst hc
    have : -2 < c ∧ c < 2 := by
      constructor
      · by_contra hc; have : 2 * M * c ≤ -(4 * M) := by nlinarith
        omega
      · by_contra hc; have : 4 * M ≤ 2 * M * c := by nlinarith
        omega
    have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases this with h | h | h <;> subst h <;> simp
  · rintro (h | h | h)
    · exact ⟨-1, by rw [h]; ring⟩
    · exact ⟨0, by rw [h]; ring⟩
    · exact ⟨1, by rw [h]; ring⟩

/-- `b_t` of an interval at a chain node. -/
lemma b_chain_iv {M : ℤ} (hM : 2 ≤ M) {t p q x y : ℤ} (he : L57C3.init M t = .iv (M - p) (M + q))
    (hp1 : 1 ≤ p) (hp2 : p ≤ M - 1) (hq1 : p ≤ q) (hq2 : q ≤ p + 1)
    (hx : -(3 * M) ≤ x) (hy : y ≤ 3 * M) (hxy : x < y) :
    L57C3.b M t (.iv x y) =
      (if L57C3.Interlace (M - p) (M + q) (x + (-2) * (2 * M)) (y + (-2) * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace (M - p) (M + q) (x + (-1) * (2 * M)) (y + (-1) * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace (M - p) (M + q) (x + 0 * (2 * M)) (y + 0 * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace (M - p) (M + q) (x + 1 * (2 * M)) (y + 1 * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace (M - p) (M + q) (x + 2 * (2 * M)) (y + 2 * (2 * M)) then 1 else 0)
      - (if p + q = y - x ∧ (x - (M - p) = -(2 * M) ∨ x - (M - p) = 0 ∨ x - (M - p) = 2 * M) then 1 else 0) := by
  rw [L57C3.b_eq, he, cr_ii5 (by omega) (by omega) (by omega) (by omega) hx hy hxy]
  congr 1
  unfold L57C3.e
  have hiff : L57C3.ObjEq (2 * M) (.iv (M - p) (M + q)) (.iv x y) ↔
      (p + q = y - x ∧ (x - (M - p) = -(2 * M) ∨ x - (M - p) = 0 ∨ x - (M - p) = 2 * M)) := by
    simp only [L57C3.ObjEq]
    rw [dvd_small (by omega) (by omega) (by omega)]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  by_cases h : p + q = y - x ∧ (x - (M - p) = -(2 * M) ∨ x - (M - p) = 0 ∨ x - (M - p) = 2 * M)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- `b_t` of an interval at a spin node. -/
lemma b_spin_iv {M : ℤ} (hM : 2 ≤ M) {t x y : ℤ} {s : Bool} (he : L57C3.init M t = .rad 0 s)
    (hx : -(3 * M) ≤ x) (hy : y ≤ 3 * M) :
    L57C3.b M t (.iv x y) =
      (if x < 0 + (-2) * (2 * M) ∧ 0 + (-2) * (2 * M) < y then 1 else 0)
      + (if x < 0 + (-1) * (2 * M) ∧ 0 + (-1) * (2 * M) < y then 1 else 0)
      + (if x < 0 + 0 * (2 * M) ∧ 0 + 0 * (2 * M) < y then 1 else 0)
      + (if x < 0 + 1 * (2 * M) ∧ 0 + 1 * (2 * M) < y then 1 else 0)
      + (if x < 0 + 2 * (2 * M) ∧ 0 + 2 * (2 * M) < y then 1 else 0) := by
  rw [L57C3.b_eq, he, cr_ri5 (by omega) s hx hy (by omega) (by omega), L57C3.e_mix2, sub_zero]

/-- `b_t` of a radius at a chain node. -/
lemma b_chain_rad {M : ℤ} (hM : 2 ≤ M) {t p q v : ℤ} (s : Bool) (he : L57C3.init M t = .iv (M - p) (M + q))
    (hp1 : 1 ≤ p) (hp2 : p ≤ M - 1) (hq1 : p ≤ q) (hq2 : q ≤ p + 1) (hv : -(3 * M) ≤ v) (hv' : v ≤ 3 * M) :
    L57C3.b M t (.rad v s) =
      (if M - p < v + (-2) * (2 * M) ∧ v + (-2) * (2 * M) < M + q then 1 else 0)
      + (if M - p < v + (-1) * (2 * M) ∧ v + (-1) * (2 * M) < M + q then 1 else 0)
      + (if M - p < v + 0 * (2 * M) ∧ v + 0 * (2 * M) < M + q then 1 else 0)
      + (if M - p < v + 1 * (2 * M) ∧ v + 1 * (2 * M) < M + q then 1 else 0)
      + (if M - p < v + 2 * (2 * M) ∧ v + 2 * (2 * M) < M + q then 1 else 0) := by
  rw [L57C3.b_eq, he, cr_ir5 (by omega) s (by omega) (by omega) hv hv', L57C3.e_mix1, sub_zero]

set_option maxHeartbeats 1000000 in
/-- Image of the interval centred at `0` of radius `k`: `e_(2M-2k) + e_(2M-2k+1)` (the carrier `U_j`, `j = M+1-k`). -/
lemma Phi_C {M : ℤ} (hM : 2 ≤ M) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ M - 1) :
    Phi M (.iv (-k) k) = e (2 * M - 2 * k) + e (2 * M - 2 * k + 1) := by
  have ht : e (2 * M - 2 * k) + e (2 * M - 2 * k + 1) =
      lin M (fun t => cm (2 * M - 2 * k) (2 * M) t + cq M (2 * M - 2 * k + 1) t) := by
    rw [lin_add, lin_cm M hM _ _ (by omega) (by omega) le_rfl, lin_cq M hM _ (by omega) (by omega)]
    funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [ht]
  unfold Phi
  apply lin_congr
  intro t ht1 ht2
  show L57C3.b M t (.iv (-k) (k)) = _
  rcases init_cases hM t ht1 ht2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨htt, he⟩ | ⟨htt, he⟩
  · rw [b_chain_iv (x := -k) (y := k) hM he hp1 hp2 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [cm, cq, L57C3.Interlace]
    prune_ifs
  · rw [b_spin_iv (x := -k) (y := k) hM he (by omega) (by omega)]
    simp only [cm, cq]
    prune_ifs
  · rw [b_spin_iv (x := -k) (y := k) hM he (by omega) (by omega)]
    simp only [cm, cq]
    prune_ifs

set_option maxHeartbeats 1000000 in
/-- Image of the first half interval of `P_ab`: `e_(2a-1) - e_(2b+1)`. -/
lemma Phi_P1 {M : ℤ} (hM : 2 ≤ M) (a b : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M - 1) :
    Phi M (.iv (M - b - 1) (M - a + 1)) = e (2 * a - 1) - e (2 * b + 1) := by
  rw [← lin_cm M hM _ _ (by omega) (by omega) (by omega)]
  unfold Phi
  apply lin_congr
  intro t ht1 ht2
  show L57C3.b M t (.iv (M - b - 1) (M - a + 1)) = _
  rcases init_cases hM t ht1 ht2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨htt, he⟩ | ⟨htt, he⟩
  · rw [b_chain_iv (x := M - b - 1) (y := M - a + 1) hM he hp1 hp2 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [cm, L57C3.Interlace]
    prune_ifs
  · rw [b_spin_iv (x := M - b - 1) (y := M - a + 1) hM he (by omega) (by omega)]
    simp only [cm]
    prune_ifs
  · rw [b_spin_iv (x := M - b - 1) (y := M - a + 1) hM he (by omega) (by omega)]
    simp only [cm]
    prune_ifs

set_option maxHeartbeats 1000000 in
/-- Image of the second half interval of `P_ab`: `e_(max(1, 2a-2)) - e_(2b)`. -/
lemma Phi_P2 {M : ℤ} (hM : 2 ≤ M) (a b : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M - 1) :
    Phi M (.iv (a - 1 - M) (b + 1 - M)) = e (max 1 (2 * a - 2)) - e (2 * b) := by
  rw [← lin_cm M hM _ _ (by omega) (by omega) (by omega)]
  unfold Phi
  apply lin_congr
  intro t ht1 ht2
  show L57C3.b M t (.iv (a - 1 - M) (b + 1 - M)) = _
  rcases init_cases hM t ht1 ht2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨htt, he⟩ | ⟨htt, he⟩
  · rw [b_chain_iv (x := a - 1 - M) (y := b + 1 - M) hM he hp1 hp2 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [cm, L57C3.Interlace]
    prune_ifs
  · rw [b_spin_iv (x := a - 1 - M) (y := b + 1 - M) hM he (by omega) (by omega)]
    simp only [cm]
    prune_ifs
  · rw [b_spin_iv (x := a - 1 - M) (y := b + 1 - M) hM he (by omega) (by omega)]
    simp only [cm]
    prune_ifs

set_option maxHeartbeats 1000000 in
/-- Images of the radii at `M`: `e_1 + e_n` (tag `+`) and `e_1 - e_n` (tag `-`). -/
lemma Phi_RM {M : ℤ} (hM : 2 ≤ M) (s : Bool) :
    Phi M (.rad M s) = if s then e 1 + e (2 * M) else e 1 - e (2 * M) := by
  have ht : (if s then e 1 + e (2 * M) else e 1 - e (2 * M)) =
      lin M (fun t => if s then cq M 1 t else cm 1 (2 * M) t) := by
    cases s
    · simp only [Bool.false_eq_true, if_false]; rw [lin_cm M hM _ _ le_rfl (by omega) le_rfl]
    · simp only [if_true]; rw [lin_cq M hM _ le_rfl (by omega)]
  rw [ht]
  unfold Phi
  apply lin_congr
  intro t ht1 ht2
  show L57C3.b M t (.rad M s) = _
  rcases init_cases hM t ht1 ht2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨htt, he⟩ | ⟨htt, he⟩
  · rw [b_chain_rad (v := M) hM s he hp1 hp2 (by omega) (by omega) (by omega) (by omega)]
    simp only [cm, cq]
    prune_ifs
  · rw [L57C3.b_eq, he, L57C3.e_rad]
    simp only [L57C3.cr]
    have hd' : ¬ (2 * M) ∣ M := by
      rintro ⟨c, hc⟩
      rcases le_or_gt c 0 with h | h <;> nlinarith
    have hd : ¬ (2 * M) ∣ M - 0 := by rw [sub_zero]; exact hd'
    subst htt
    cases s <;> simp [hd, hd', cm, cq] <;> prune_ifs
  · rw [L57C3.b_eq, he, L57C3.e_rad]
    simp only [L57C3.cr]
    have hd' : ¬ (2 * M) ∣ M := by
      rintro ⟨c, hc⟩
      rcases le_or_gt c 0 with h | h <;> nlinarith
    have hd : ¬ (2 * M) ∣ M - 0 := by rw [sub_zero]; exact hd'
    subst htt
    cases s <;> simp [hd, hd', cm, cq] <;> prune_ifs

end L57C1

end

open Classical

noncomputable section

namespace L57C1

open Finset

lemma Icc3 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

lemma cnt3 (P : ℤ → Prop) (h : ∀ k, P k → -1 ≤ k ∧ k ≤ 1) :
    ({k : ℤ | P k}.ncard : ℤ) = (if P (-1) then 1 else 0) + (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := by
  rw [L57C3.cnt_eq_sum P 1 h]
  rw [Icc3]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  push_cast
  ring

lemma kwin3 {M k : ℤ} (hM : 1 ≤ M) (h1 : -(3 * M) < k * (2 * M)) (h2 : k * (2 * M) < 3 * M) :
    -1 ≤ k ∧ k ≤ 1 := by
  constructor
  · by_contra hk
    have : k * (2 * M) ≤ -(4 * M) := by nlinarith
    omega
  · by_contra hk
    have : 4 * M ≤ k * (2 * M) := by nlinarith
    omega

lemma cr_ii3 {M : ℤ} (hM : 1 ≤ M) {l r x y : ℤ} (hl : -M ≤ l) (hr : r ≤ 2 * M) (hlr : l < r)
    (hx : -M ≤ x) (hy : y ≤ 2 * M) (hxy : x < y) :
    (L57C3.cr (2 * M) (.iv l r) (.iv x y) : ℤ) =
      (if L57C3.Interlace l r (x + (-1) * (2 * M)) (y + (-1) * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace l r (x + 0 * (2 * M)) (y + 0 * (2 * M)) then 1 else 0)
      + (if L57C3.Interlace l r (x + 1 * (2 * M)) (y + 1 * (2 * M)) then 1 else 0) := by
  simp only [L57C3.cr]
  apply cnt3
  intro k hk
  simp only [L57C3.Interlace] at hk
  rcases hk with hk | hk
  · exact kwin3 hM (by omega) (by omega)
  · exact kwin3 hM (by omega) (by omega)

lemma cr_ir3 {M : ℤ} (hM : 1 ≤ M) {l r v : ℤ} (s : Bool) (hl : -M ≤ l) (hr : r ≤ 2 * M) (hv : -M ≤ v)
    (hv' : v ≤ 2 * M) :
    (L57C3.cr (2 * M) (.iv l r) (.rad v s) : ℤ) =
      (if l < v + (-1) * (2 * M) ∧ v + (-1) * (2 * M) < r then 1 else 0)
      + (if l < v + 0 * (2 * M) ∧ v + 0 * (2 * M) < r then 1 else 0)
      + (if l < v + 1 * (2 * M) ∧ v + 1 * (2 * M) < r then 1 else 0) := by
  simp only [L57C3.cr]
  rw [cnt3 (fun k => l < v + k * (2 * M) ∧ v + k * (2 * M) < r)
    (fun k hk => by (try dsimp only at hk); exact kwin3 hM (by omega) (by omega))]
  congr

lemma cr_ri3 {M : ℤ} (hM : 1 ≤ M) {x y v : ℤ} (s : Bool) (hx : -M ≤ x) (hy : y ≤ 2 * M) (hv : -M ≤ v)
    (hv' : v ≤ 2 * M) :
    (L57C3.cr (2 * M) (.rad v s) (.iv x y) : ℤ) =
      (if x < v + (-1) * (2 * M) ∧ v + (-1) * (2 * M) < y then 1 else 0)
      + (if x < v + 0 * (2 * M) ∧ v + 0 * (2 * M) < y then 1 else 0)
      + (if x < v + 1 * (2 * M) ∧ v + 1 * (2 * M) < y then 1 else 0) := by
  simp only [L57C3.cr]
  rw [cnt3 (fun k => x < v + k * (2 * M) ∧ v + k * (2 * M) < y)
    (fun k hk => by (try dsimp only at hk); exact kwin3 hM (by omega) (by omega))]
  congr

lemma cr_ii1 {M : ℤ} (hM : 1 ≤ M) {l r x y : ℤ} (hl : -M ≤ l) (hr : r ≤ M) (hlr : l < r)
    (hx : -M ≤ x) (hy : y ≤ M) (hxy : x < y) :
    (L57C3.cr (2 * M) (.iv l r) (.iv x y) : ℤ) = if L57C3.Interlace l r x y then 1 else 0 := by
  rw [cr_ii3 hM (by omega) (by omega) hlr (by omega) (by omega) hxy]
  simp only [L57C3.Interlace]
  prune_ifs

lemma cr_ir1 {M : ℤ} (hM : 1 ≤ M) {l r v : ℤ} (s : Bool) (hl : -M ≤ l) (hr : r ≤ M) (hv : -M ≤ v)
    (hv' : v ≤ M) :
    (L57C3.cr (2 * M) (.iv l r) (.rad v s) : ℤ) = if l < v ∧ v < r then 1 else 0 := by
  rw [cr_ir3 hM s (by omega) (by omega) hv (by omega)]
  prune_ifs

lemma cr_ri1 {M : ℤ} (hM : 1 ≤ M) {x y v : ℤ} (s : Bool) (hx : -M ≤ x) (hy : y ≤ M) (hv : -M ≤ v)
    (hv' : v ≤ M) :
    (L57C3.cr (2 * M) (.rad v s) (.iv x y) : ℤ) = if x < v ∧ v < y then 1 else 0 := by
  rw [cr_ri3 hM s (by omega) (by omega) hv (by omega)]
  prune_ifs

lemma cr_sh (n c l r x y : ℤ) :
    L57C3.cr n (.iv l r) (.iv x y) = L57C3.cr n (.iv (l - c) (r - c)) (.iv (x - c) (y - c)) := by
  simp only [L57C3.cr]
  apply L57C3.cnt_congr
  intro k
  simp only [L57C3.Interlace]
  constructor <;> intro h <;> omega

lemma crN_P1 (M i a b : ℤ) :
    L57C3.cr (2 * M) (.iv (M - i) (M + i)) (.iv (a - 1 - M) (b + 1 - M)) =
      L57C3.cr (2 * M) (.iv (-i) i) (.iv (a - 1) (b + 1)) := by
  rw [cr_sh _ M, show M - i - M = -i by ring, show M + i - M = i by ring]
  exact cr_congr_right (by simp only [L57C3.ObjEq]; exact ⟨by ring, 1, by ring⟩) _

lemma crN_P2 (M i a b : ℤ) :
    L57C3.cr (2 * M) (.iv (M - i) (M + i)) (.iv (M - b - 1) (M - a + 1)) =
      L57C3.cr (2 * M) (.iv (-i) i) (.iv (-b - 1) (-a + 1)) := by
  rw [cr_sh _ M, show M - i - M = -i by ring, show M + i - M = i by ring, show M - b - 1 - M = -b - 1 by ring,
    show M - a + 1 - M = -a + 1 by ring]

lemma crP1_N (M i a b : ℤ) :
    L57C3.cr (2 * M) (.iv (a - 1 - M) (b + 1 - M)) (.iv (M - i) (M + i)) =
      L57C3.cr (2 * M) (.iv (a - 1) (b + 1)) (.iv (-i) i) := by
  rw [cr_sh _ M, show M - i - M = -i by ring, show M + i - M = i by ring]
  exact cr_congr_left (by simp only [L57C3.ObjEq]; exact ⟨by ring, 1, by ring⟩) _

lemma crP2_N (M i a b : ℤ) :
    L57C3.cr (2 * M) (.iv (M - b - 1) (M - a + 1)) (.iv (M - i) (M + i)) =
      L57C3.cr (2 * M) (.iv (-b - 1) (-a + 1)) (.iv (-i) i) := by
  rw [cr_sh _ M, show M - i - M = -i by ring, show M + i - M = i by ring, show M - b - 1 - M = -b - 1 by ring,
    show M - a + 1 - M = -a + 1 by ring]

/-- First model object of a carrier. -/
def cobj (M : ℤ) : Lab → L57C3.Obj
  | .N i => if i < M then .iv (M - i) (M + i) else .rad 0 true
  | .U j => if 1 < j then .iv (-(M + 1 - j)) (M + 1 - j) else .rad M false
  | .P a b => .iv (a - 1 - M) (b + 1 - M)

/-- Second model object of a carrier (equal to the first for one-element carriers). -/
def cobj2 (M : ℤ) : Lab → L57C3.Obj
  | .N i => if i < M then .iv (M - i) (M + i) else .rad 0 false
  | .U j => if 1 < j then .iv (-(M + 1 - j)) (M + 1 - j) else .rad M true
  | .P a b => .iv (M - b - 1) (M - a + 1)

/-- The eight crossing numbers between the objects of two carriers, summed. -/
def crAll (M : ℤ) (L L' : Lab) : ℤ :=
  (L57C3.cr (2 * M) (cobj M L) (cobj M L') : ℤ) + (L57C3.cr (2 * M) (cobj M L) (cobj2 M L') : ℤ)
  + (L57C3.cr (2 * M) (cobj2 M L) (cobj M L') : ℤ) + (L57C3.cr (2 * M) (cobj2 M L) (cobj2 M L') : ℤ)
  + (L57C3.cr (2 * M) (cobj M L') (cobj M L) : ℤ) + (L57C3.cr (2 * M) (cobj M L') (cobj2 M L) : ℤ)
  + (L57C3.cr (2 * M) (cobj2 M L') (cobj M L) : ℤ) + (L57C3.cr (2 * M) (cobj2 M L') (cobj2 M L) : ℤ)

lemma crAll_comm (M : ℤ) (L L' : Lab) : crAll M L L' = crAll M L' L := by
  unfold crAll; ring

lemma cross_comm (p q : ℤ × ℤ) : Cross p q ↔ Cross q p := by
  unfold Cross; constructor <;> intro h <;> omega

lemma cr_rr (n v w : ℤ) (s t : Bool) :
    (L57C3.cr n (.rad v s) (.rad w t) : ℤ) = if (¬ n ∣ w - v) ∧ s ≠ t then 1 else 0 := by
  simp only [L57C3.cr]; split_ifs <;> simp

lemma ndvd_M {M : ℤ} (hM : 1 ≤ M) : ¬ (2 * M) ∣ M := by
  rintro ⟨c, hc⟩
  rcases le_or_gt c 0 with h | h <;> nlinarith

lemma ndvd1 {M : ℤ} (hM : 1 ≤ M) : ¬ (2 * M) ∣ M - 0 := by rw [sub_zero]; exact ndvd_M hM

lemma ndvd2 {M : ℤ} (hM : 1 ≤ M) : ¬ (2 * M) ∣ 0 - M := by
  rw [zero_sub, dvd_neg]; exact ndvd_M hM

macro "tab_eval" : tactic => `(tactic| (
  (try simp (disch := omega) only [cr_ii1, cr_ir1, cr_ri1]);
  (try simp (disch := omega) only [cr_ii3, cr_ir3, cr_ri3, cr_rr, L57C3.Interlace, sub_self, dvd_zero, ndvd1, ndvd2,
    not_true_eq_false, not_false_eq_true, false_and, true_and, and_true, and_false, ne_eq, Bool.true_eq_false,
    Bool.false_eq_true, if_false, if_true, ↓reduceIte, Bool.not_true, Bool.not_false]);
  constructor <;> prune_ifs))

set_option maxHeartbeats 400000 in
lemma tab_NN {M : ℤ} (hM : 2 ≤ M) {i i' : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ M) (h1' : 1 ≤ i') (h2' : i' ≤ M) :
    crAll M (.N i) (.N i') = 0 ↔ ¬ Cross (diag M (.N i)) (diag M (.N i')) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  by_cases hi : i < M <;> by_cases hi' : i' < M <;> simp only [hi, hi', if_true, if_false, ↓reduceIte] <;> tab_eval

set_option maxHeartbeats 400000 in
lemma tab_NU {M : ℤ} (hM : 2 ≤ M) {i j : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ M) (h1' : 1 ≤ j) (h2' : j ≤ M) :
    crAll M (.N i) (.U j) = 0 ↔ ¬ Cross (diag M (.N i)) (diag M (.U j)) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  by_cases hi : i < M <;> by_cases hj : 1 < j <;> simp only [hi, hj, if_true, if_false, ↓reduceIte] <;> tab_eval

set_option maxHeartbeats 1000000 in
lemma tab_NP_lo {M : ℤ} (hM : 2 ≤ M) {i a b : ℤ} (h1 : 1 ≤ i) (hi : i < a) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ M - 1) :
    crAll M (.N i) (.P a b) = 0 ↔ ¬ Cross (diag M (.N i)) (diag M (.P a b)) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  simp only [show i < M by omega, if_true, ↓reduceIte]
  rw [crN_P1, crN_P2, crP1_N, crP2_N]
  tab_eval

set_option maxHeartbeats 1000000 in
lemma tab_NP_mid {M : ℤ} (hM : 2 ≤ M) {i a b : ℤ} (h1 : a ≤ i) (hi : i ≤ b) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ M - 1) :
    crAll M (.N i) (.P a b) = 0 ↔ ¬ Cross (diag M (.N i)) (diag M (.P a b)) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  simp only [show i < M by omega, if_true, ↓reduceIte]
  rw [crN_P1, crN_P2, crP1_N, crP2_N]
  tab_eval

set_option maxHeartbeats 1000000 in
lemma tab_NP_hi {M : ℤ} (hM : 2 ≤ M) {i a b : ℤ} (h1 : b < i) (hi : i < M) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ M - 1) :
    crAll M (.N i) (.P a b) = 0 ↔ ¬ Cross (diag M (.N i)) (diag M (.P a b)) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  simp only [hi, if_true, ↓reduceIte]
  rw [crN_P1, crN_P2, crP1_N, crP2_N]
  tab_eval

set_option maxHeartbeats 2000000 in
lemma tab_NP_M {M : ℤ} (hM : 2 ≤ M) {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M - 1) :
    crAll M (.N M) (.P a b) = 0 ↔ ¬ Cross (diag M (.N M)) (diag M (.P a b)) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  simp only [lt_self_iff_false, if_false, ↓reduceIte]
  tab_eval

lemma tab_NP {M : ℤ} (hM : 2 ≤ M) {i a b : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ M) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ M - 1) :
    crAll M (.N i) (.P a b) = 0 ↔ ¬ Cross (diag M (.N i)) (diag M (.P a b)) := by
  rcases (show i < a ∨ (a ≤ i ∧ i ≤ b) ∨ (b < i ∧ i < M) ∨ i = M by omega) with h | h | h | h
  · exact tab_NP_lo hM h1 h ha hab hb
  · exact tab_NP_mid hM h.1 h.2 ha hab hb
  · exact tab_NP_hi hM h.1 h.2 ha hab hb
  · subst h; exact tab_NP_M hM ha hab hb

set_option maxHeartbeats 400000 in
lemma tab_UU {M : ℤ} (hM : 2 ≤ M) {j j' : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ M) (h1' : 1 ≤ j') (h2' : j' ≤ M) :
    crAll M (.U j) (.U j') = 0 ↔ ¬ Cross (diag M (.U j)) (diag M (.U j')) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  by_cases hj : 1 < j <;> by_cases hj' : 1 < j' <;> simp only [hj, hj', if_true, if_false, ↓reduceIte] <;> tab_eval

set_option maxHeartbeats 2000000 in
lemma tab_UP {M : ℤ} (hM : 2 ≤ M) {j a b : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ M) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ M - 1) :
    crAll M (.U j) (.P a b) = 0 ↔ ¬ Cross (diag M (.U j)) (diag M (.P a b)) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  by_cases hj : 1 < j <;> simp only [hj, if_true, if_false, ↓reduceIte] <;> tab_eval

set_option maxHeartbeats 2000000 in
lemma tab_PP {M : ℤ} (hM : 2 ≤ M) {a b a' b' : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M - 1)
    (ha' : 1 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ M - 1) :
    crAll M (.P a b) (.P a' b') = 0 ↔ ¬ Cross (diag M (.P a b)) (diag M (.P a' b')) := by
  simp only [crAll, cobj, cobj2, diag, Cross]
  tab_eval

/-- The crossing table. -/
lemma table {M : ℤ} (hM : 2 ≤ M) (L L' : Lab) (hL : LabValid M L) (hL' : LabValid M L') :
    crAll M L L' = 0 ↔ ¬ Cross (diag M L) (diag M L') := by
  rcases L with i | j | ⟨a, b⟩ <;> rcases L' with i' | j' | ⟨a', b'⟩ <;> simp only [LabValid] at hL hL'
  · exact tab_NN hM hL.1 hL.2 hL'.1 hL'.2
  · exact tab_NU hM hL.1 hL.2 hL'.1 hL'.2
  · exact tab_NP hM hL.1 hL.2 hL'.1 hL'.2.1 hL'.2.2
  · rw [crAll_comm, cross_comm]; exact tab_NU hM hL'.1 hL'.2 hL.1 hL.2
  · exact tab_UU hM hL.1 hL.2 hL'.1 hL'.2
  · exact tab_UP hM hL.1 hL.2 hL'.1 hL'.2.1 hL'.2.2
  · rw [crAll_comm, cross_comm]; exact tab_NP hM hL'.1 hL'.2 hL.1 hL.2.1 hL.2.2
  · rw [crAll_comm, cross_comm]; exact tab_UP hM hL'.1 hL'.2 hL.1 hL.2.1 hL.2.2
  · exact tab_PP hM hL.1 hL.2.1 hL.2.2 hL'.1 hL'.2.1 hL'.2.2

end L57C1

end

open Classical

noncomputable section

namespace L57C1

open Finset

lemma objEq_symm {n : ℤ} {a g : L57C3.Obj} (h : L57C3.ObjEq n a g) : L57C3.ObjEq n g a := by
  rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g with ⟨x, y⟩ | ⟨w, t⟩ <;> simp only [L57C3.ObjEq] at h ⊢
  · exact ⟨by omega, by rw [← neg_sub]; exact (dvd_neg).mpr h.2⟩
  · exact ⟨h.1.symm, by rw [← neg_sub]; exact (dvd_neg).mpr h.2⟩

lemma objEq_trans {n : ℤ} {a b c : L57C3.Obj} (h1 : L57C3.ObjEq n a b) (h2 : L57C3.ObjEq n b c) :
    L57C3.ObjEq n a c := by
  rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases b with ⟨x, y⟩ | ⟨w, t⟩ <;> rcases c with ⟨x', y'⟩ | ⟨w', t'⟩ <;>
    simp only [L57C3.ObjEq] at h1 h2 ⊢
  · refine ⟨by omega, ?_⟩
    have := dvd_add h1.2 h2.2
    rwa [show x - l + (x' - x) = x' - l by ring] at this
  · refine ⟨h1.1.trans h2.1, ?_⟩
    have := dvd_add h1.2 h2.2
    rwa [show w - v + (w' - w) = w' - v by ring] at this

lemma objEq_refl (n : ℤ) (g : L57C3.Obj) : L57C3.ObjEq n g g := by
  rcases g with ⟨l, r⟩ | ⟨v, s⟩ <;> simp [L57C3.ObjEq]

/-- `Φ` respects object equality. -/
lemma Phi_congr {M : ℤ} {g g' : L57C3.Obj} (h : L57C3.ObjEq (2 * M) g g') : Phi M g = Phi M g' := by
  unfold Phi
  apply lin_congr
  intro t _ _
  show L57C3.b M t g = L57C3.b M t g'
  rw [L57C3.b_eq, L57C3.b_eq, cr_congr_right h]
  congr 1
  apply L57C3.e_congr
  exact ⟨fun h1 => objEq_trans h1 h, fun h1 => objEq_trans h1 (objEq_symm h)⟩

/-- `cr g g = 0` for every object of the model. -/
lemma cr_self {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hg : L57C3.Valid (2 * M) g) : L57C3.cr (2 * M) g g = 0 := by
  rcases g with ⟨l, r⟩ | ⟨v, s⟩
  · simp only [L57C3.Valid] at hg
    exact L57C3.cr_self_iv (by omega) (by omega) (objEq_refl _ _)
  · exact L57C3.cr_self_rad (objEq_refl _ _)

/-- The tag swap (the model image of `dl`). -/
def swp : L57C3.Obj → L57C3.Obj
  | .iv x y => .iv x y
  | .rad v s => .rad v (!s)

lemma valid_swp {n : ℤ} {g : L57C3.Obj} (hg : L57C3.Valid n g) : L57C3.Valid n (swp g) := by
  rcases g with ⟨x, y⟩ | ⟨v, s⟩ <;> simpa [swp, L57C3.Valid] using hg

lemma b_swp_o {M t : ℤ} (h1 : t ≠ 2 * M - 1) (h2 : t ≠ 2 * M) (g : L57C3.Obj) :
    L57C3.b M t (swp g) = L57C3.b M t g := by
  rw [L57C3.b_eq, L57C3.b_eq]
  unfold L57C3.init
  rw [if_neg h1, if_neg h2]
  rcases g with ⟨x, y⟩ | ⟨v, s⟩
  · rfl
  · split_ifs <;> simp only [swp, L57C3.e_mix1] <;> rfl

lemma b_swp_s1 {M : ℤ} (hM : 1 ≤ M) (g : L57C3.Obj) : L57C3.b M (2 * M - 1) (swp g) = L57C3.b M (2 * M) g := by
  rw [L57C3.b_eq, L57C3.b_eq, L57C3.init_s1 rfl, L57C3.init_s2 hM rfl]
  rcases g with ⟨x, y⟩ | ⟨v, s⟩
  · simp only [swp, L57C3.e_mix2]; rfl
  · simp only [swp, L57C3.e_rad, L57C3.cr]; cases s <;> simp

lemma b_swp_s2 {M : ℤ} (hM : 1 ≤ M) (g : L57C3.Obj) : L57C3.b M (2 * M) (swp g) = L57C3.b M (2 * M - 1) g := by
  rw [L57C3.b_eq, L57C3.b_eq, L57C3.init_s1 rfl, L57C3.init_s2 hM rfl]
  rcases g with ⟨x, y⟩ | ⟨v, s⟩
  · simp only [swp, L57C3.e_mix2]; rfl
  · simp only [swp, L57C3.e_rad, L57C3.cr]; cases s <;> simp

/-- `dl Φ(g) = Φ(swp g)`. -/
lemma dl_Phi {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) : dl M (Phi M g) = Phi M (swp g) := by
  funext t
  simp only [dl, Phi, lin_apply]
  rcases (show t ≤ 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ 2 * M - 2) ∨ t = 2 * M - 1 ∨ t = 2 * M ∨ 2 * M < t by omega)
    with h | h | h | h | h | h
  · simp (disch := omega) only [if_pos, if_neg]
  · subst h
    rw [b_swp_o (t := 1) (by omega) (by omega)]
    simp (disch := omega) only [if_pos, if_neg]
  · rw [b_swp_o (t := t) (by omega) (by omega), b_swp_o (t := t - 1) (by omega) (by omega)]
    simp (disch := omega) only [if_pos, if_neg]
  · subst h
    rw [b_swp_s1 (by omega), b_swp_o (t := 2 * M - 1 - 1) (by omega) (by omega), b_swp_s2 (by omega)]
    simp (disch := omega) only [if_pos, if_neg, true_or, or_true, and_true, true_and, ↓reduceIte]
    try ring
  · subst h
    rw [b_swp_s2 (by omega), b_swp_s1 (by omega)]
    simp (disch := omega) only [if_pos, if_neg, true_or, or_true, and_true, true_and, ↓reduceIte]
    try ring
  · simp (disch := omega) only [if_pos, if_neg]
    (try simp)

/-- The model `σ`. -/
def sg (g : L57C3.Obj) : L57C3.Obj := L57C3.F true (swp g)

lemma valid_sg {n : ℤ} {g : L57C3.Obj} (hg : L57C3.Valid n g) : L57C3.Valid n (sg g) :=
  valid_F true (valid_swp hg)

lemma sg_sg (g : L57C3.Obj) : sg (sg g) = g := by
  rcases g with ⟨x, y⟩ | ⟨v, s⟩ <;> simp [sg, swp, L57C3.F]

lemma sg_congr {n : ℤ} {g g' : L57C3.Obj} (h : L57C3.ObjEq n g g') : L57C3.ObjEq n (sg g) (sg g') := by
  unfold sg
  rw [L57C3.objEq_F]
  rcases g with ⟨x, y⟩ | ⟨v, s⟩ <;> rcases g' with ⟨x', y'⟩ | ⟨w, t⟩ <;> simp only [swp, L57C3.ObjEq] at h ⊢
  · exact h
  · exact ⟨by rw [h.1], h.2⟩

lemma sig_Phi {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hg : L57C3.Valid (2 * M) g) :
    sig M (Phi M g) = Phi M (sg g) := by
  unfold sig sg
  rw [dl_Phi hM, Phi_F' hM _ (valid_swp hg)]

lemma iter_sig {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hg : L57C3.Valid (2 * M) g) :
    ∀ m : ℕ, (sig M)^[m] (Phi M g) = if m % 2 = 0 then Phi M g else Phi M (sg g) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_neg (by omega), sig_Phi hM hg]
    · rw [if_neg hm, if_pos (by omega), sig_Phi hM (valid_sg hg), sg_sg]

/-- The orbit of `Φ g` is `{Φ g, Φ (σ' g)}`. -/
lemma orbit_Phi {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hg : L57C3.Valid (2 * M) g) :
    orbit M (Phi M g) = {Phi M g, Phi M (sg g)} := by
  ext β
  simp only [orbit, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, rfl⟩
    rw [iter_sig hM hg]
    split_ifs
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [sig_Phi hM hg]⟩

lemma cobj_valid {M : ℤ} (hM : 2 ≤ M) {L : Lab} (hL : LabValid M L) : L57C3.Valid (2 * M) (cobj M L) := by
  rcases L with i | j | ⟨a, b⟩ <;> simp only [LabValid] at hL <;> simp only [cobj]
  · split_ifs <;> simp only [L57C3.Valid] <;> omega
  · split_ifs <;> simp only [L57C3.Valid] <;> omega
  · simp only [L57C3.Valid]; omega

lemma cobj2_valid {M : ℤ} (hM : 2 ≤ M) {L : Lab} (hL : LabValid M L) : L57C3.Valid (2 * M) (cobj2 M L) := by
  rcases L with i | j | ⟨a, b⟩ <;> simp only [LabValid] at hL <;> simp only [cobj2]
  · split_ifs <;> simp only [L57C3.Valid] <;> omega
  · split_ifs <;> simp only [L57C3.Valid] <;> omega
  · simp only [L57C3.Valid]; omega

/-- `σ'` exchanges the two carrier objects. -/
lemma sg_cobj {M : ℤ} (hM : 2 ≤ M) {L : Lab} (hL : LabValid M L) :
    L57C3.ObjEq (2 * M) (sg (cobj M L)) (cobj2 M L) := by
  rcases L with i | j | ⟨a, b⟩ <;> simp only [LabValid] at hL <;> simp only [cobj, cobj2]
  · split_ifs
    · simp only [sg, swp, L57C3.F, L57C3.ObjEq]
      exact ⟨by ring, ⟨1, by ring⟩⟩
    · simp only [sg, swp, L57C3.F, L57C3.ObjEq]
      exact ⟨rfl, 0, by ring⟩
  · split_ifs
    · simp only [sg, swp, L57C3.F, L57C3.ObjEq]
      exact ⟨by ring, ⟨0, by ring⟩⟩
    · simp only [sg, swp, L57C3.F, L57C3.ObjEq]
      exact ⟨rfl, 1, by ring⟩
  · simp only [sg, swp, L57C3.F, L57C3.ObjEq]
    exact ⟨by ring, ⟨0, by ring⟩⟩

lemma init_odd' {M i : ℤ} (h1 : 1 ≤ i) (h2 : i < M) : L57C3.init M (2 * i - 1) = .iv (M - i) (M + i) :=
  L57C3.init_odd rfl h1 (by omega)

/-- The carriers are the images of the carrier objects. -/
lemma carrier_eq {M : ℤ} (hM : 2 ≤ M) (L : Lab) (hL : LabValid M L) :
    carrier M L = {Phi M (cobj M L), Phi M (cobj2 M L)} := by
  rcases L with i | j | ⟨a, b⟩ <;> simp only [LabValid] at hL <;> simp only [carrier, cobj, cobj2]
  · by_cases hi : i < M
    · simp only [hi, ↓reduceIte]
      rw [Set.pair_eq_singleton, ← init_odd' hL.1 hi, Phi_init hM (2 * i - 1) (by omega) (by omega)]
    · simp only [hi, ↓reduceIte]
      rw [← L57C3.init_s1 (M := M) rfl, ← L57C3.init_s2 (M := M) (by omega) rfl,
        Phi_init hM (2 * M - 1) (by omega) (by omega), Phi_init hM (2 * M) (by omega) (by omega)]
  · by_cases hj : 1 < j
    · simp only [hj, ↓reduceIte]
      rw [Set.pair_eq_singleton, Phi_C hM (M + 1 - j) (by omega) (by omega),
        show 2 * M - 2 * (M + 1 - j) = 2 * j - 2 by ring, show 2 * j - 2 + 1 = 2 * j - 1 by ring]
    · simp only [hj, ↓reduceIte]
      rw [Phi_RM hM, Phi_RM hM]
      simp
  · rw [Phi_P2 hM a b hL.1 hL.2.1 hL.2.2, Phi_P1 hM a b hL.1 hL.2.1 hL.2.2]

/-- Normal form of an object up to object equality. -/
lemma norm_obj {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) :
    ∃ g0, L57C3.ObjEq (2 * M) g g0 ∧
      ((∃ x y, g0 = .iv x y ∧ -M ≤ x ∧ x < M ∧ 2 ≤ y - x ∧ y - x ≤ 2 * M - 1) ∨
       (∃ v s, g0 = .rad v s ∧ 0 ≤ v ∧ v < 2 * M)) := by
  rcases g with ⟨x, y⟩ | ⟨v, s⟩
  · simp only [L57C3.Valid] at hg
    have h1 := Int.emod_nonneg (x + M) (show 2 * M ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (x + M) (show 0 < 2 * M by omega)
    have h3 : 2 * M * ((x + M) / (2 * M)) + (x + M) % (2 * M) = (x + M) := by
      first | exact Int.mul_ediv_add_emod _ _ | (have := Int.emod_add_ediv_mul (x + M) (2 * M); linarith) | (have := Int.emod_add_mul_ediv (x + M) (2 * M); linarith)
    refine ⟨.iv ((x + M) % (2 * M) - M) (y - (x + M) / (2 * M) * (2 * M)), ?_, Or.inl ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩⟩
    · simp only [L57C3.ObjEq]
      refine ⟨by linarith, ⟨-((x + M) / (2 * M)), by linarith⟩⟩
    all_goals linarith
  · have h1 := Int.emod_nonneg v (show 2 * M ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos v (show 0 < 2 * M by omega)
    have h3 : 2 * M * (v / (2 * M)) + v % (2 * M) = v := by
      first | exact Int.mul_ediv_add_emod _ _ | (have := Int.emod_add_ediv_mul v (2 * M); linarith) | (have := Int.emod_add_mul_ediv v (2 * M); linarith)
    refine ⟨.rad (v % (2 * M)) s, ?_, Or.inr ⟨_, _, rfl, h1, h2⟩⟩
    simp only [L57C3.ObjEq, true_and]
    exact ⟨-(v / (2 * M)), by linarith⟩

set_option maxHeartbeats 4000000 in
lemma cls_iv {M : ℤ} (hM : 2 ≤ M) {x y : ℤ} (h1 : -M ≤ x) (h2 : x < M) (h3 : 2 ≤ y - x) (h4 : y - x ≤ 2 * M - 1) :
    (L57C3.cr (2 * M) (.iv x y) (.iv (-y) (-x)) : ℤ) + (L57C3.cr (2 * M) (.iv (-y) (-x)) (.iv x y) : ℤ) = 0 →
      (x + y = 0 ∨ x + y = 2 * M ∨ y ≤ 0 ∨ (0 ≤ x ∧ y ≤ M)) := by
  rw [cr_ii5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    cr_ii5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [L57C3.Interlace]
  prune_ifs

/-- Classification: an object with `cr(g, σ' g) = cr(σ' g, g) = 0` is a carrier object up to object equality. -/
lemma classify {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hg : L57C3.Valid (2 * M) g)
    (h1 : L57C3.cr (2 * M) g (sg g) = 0) (h2 : L57C3.cr (2 * M) (sg g) g = 0) :
    ∃ L, LabValid M L ∧ (L57C3.ObjEq (2 * M) g (cobj M L) ∨ L57C3.ObjEq (2 * M) g (cobj2 M L)) := by
  obtain ⟨g0, hg0, hn⟩ := norm_obj hM g hg
  have hs := sg_congr hg0
  have e1 : L57C3.cr (2 * M) g0 (sg g0) = 0 := by rw [← cr_congr_left hg0, ← cr_congr_right hs]; exact h1
  have e2 : L57C3.cr (2 * M) (sg g0) g0 = 0 := by rw [← cr_congr_left hs, ← cr_congr_right hg0]; exact h2
  suffices H : ∃ L, LabValid M L ∧ (g0 = cobj M L ∨ g0 = cobj2 M L) by
    obtain ⟨L, hL, h | h⟩ := H
    · exact ⟨L, hL, Or.inl (h ▸ hg0)⟩
    · exact ⟨L, hL, Or.inr (h ▸ hg0)⟩
  rcases hn with ⟨x, y, rfl, hx1, hx2, hl1, hl2⟩ | ⟨v, s, rfl, hv1, hv2⟩
  · simp only [sg, swp, L57C3.F] at e1 e2
    have hc := cls_iv hM hx1 hx2 hl1 hl2 (by rw [e1, e2]; simp)
    rcases hc with hc | hc | hc | hc
    · refine ⟨.U (M + 1 + x), by simp only [LabValid]; omega, Or.inl ?_⟩
      simp only [cobj, if_pos (show (1 : ℤ) < M + 1 + x by omega)]
      congr 1 <;> omega
    · refine ⟨.N (M - x), by simp only [LabValid]; omega, Or.inl ?_⟩
      simp only [cobj, if_pos (show M - x < M by omega)]
      congr 1 <;> omega
    · refine ⟨.P (x + 1 + M) (y - 1 + M), by simp only [LabValid]; omega, Or.inl ?_⟩
      simp only [cobj]
      congr 1 <;> omega
    · refine ⟨.P (M + 1 - y) (M - 1 - x), by simp only [LabValid]; omega, Or.inr ?_⟩
      simp only [cobj2]
      congr 1 <;> omega
  · simp only [sg, swp, L57C3.F, L57C3.cr] at e1
    have hd : (2 * M) ∣ -v - v := by
      by_contra hd
      rw [if_pos ⟨hd, by cases s <;> simp⟩] at e1
      exact absurd e1 one_ne_zero
    obtain ⟨c, hc⟩ := hd
    have hc0 : c = 0 ∨ c = -1 ∨ c = -2 := by
      have hc1 : -(4 * M) < 2 * M * c := by linarith
      have hc2 : 2 * M * c ≤ 0 := by linarith
      rcases (show c ≤ -3 ∨ c = -2 ∨ c = -1 ∨ c = 0 ∨ 1 ≤ c by omega) with h | h | h | h | h
      · nlinarith
      · right; right; exact h
      · right; left; exact h
      · left; exact h
      · nlinarith
    rcases hc0 with rfl | rfl | rfl
    · have hv : v = 0 := by linarith
      subst hv
      cases s
      · exact ⟨.N M, by simp only [LabValid]; omega, Or.inr (by simp [cobj2])⟩
      · exact ⟨.N M, by simp only [LabValid]; omega, Or.inl (by simp [cobj])⟩
    · have hv : v = M := by linarith
      subst hv
      cases s
      · exact ⟨.U 1, by simp only [LabValid]; omega, Or.inl (by simp [cobj])⟩
      · exact ⟨.U 1, by simp only [LabValid]; omega, Or.inr (by simp [cobj2])⟩
    · exfalso; linarith

end L57C1

end

open Classical

noncomputable section

namespace L57C1

open Finset

/-- Compatibility of one pair of roots, in both orders. -/
def Qc (d : Vec → Vec → ℤ) (x y : Vec) : Prop := x ≠ y → d x y = 0 ∧ d y x = 0

lemma int_pair (d : Vec → Vec → ℤ) (a1 a2 : Vec) : IntComp d {a1, a2} ↔ Qc d a1 a2 := by
  constructor
  · intro H hne
    exact ⟨H a1 (by simp) a2 (by simp) hne, H a2 (by simp) a1 (by simp) (Ne.symm hne)⟩
  · intro H α hα β hβ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact absurd rfl hne
    · exact (H hne).1
    · exact (H (Ne.symm hne)).2
    · exact absurd rfl hne

lemma mut_pair (d : Vec → Vec → ℤ) (a1 a2 b1 b2 : Vec) :
    MutComp d {a1, a2} {b1, b2} ↔ (Qc d a1 b1 ∧ Qc d a1 b2 ∧ Qc d a2 b1 ∧ Qc d a2 b2) := by
  constructor
  · intro H
    exact ⟨H a1 (by simp) b1 (by simp), H a1 (by simp) b2 (by simp), H a2 (by simp) b1 (by simp),
      H a2 (by simp) b2 (by simp)⟩
  · rintro ⟨h1, h2, h3, h4⟩ α hα β hβ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- A pair of model objects: compatibility of their roots is vanishing of both crossing numbers. -/
lemma pairP {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {g h : L57C3.Obj}
    (hg : L57C3.Valid (2 * M) g) (hh : L57C3.Valid (2 * M) h) :
    Qc d (Phi M g) (Phi M h) ↔ ((L57C3.cr (2 * M) g h : ℤ) = 0 ∧ (L57C3.cr (2 * M) h g : ℤ) = 0) := by
  unfold Qc
  rw [deg_Phi hM hd hg hh, deg_Phi hM hd hh hg]
  constructor
  · intro H
    by_cases he : Phi M g = Phi M h
    · have ho := Phi_inj hM (reach_all hM g hg) h hh he
      refine ⟨?_, ?_⟩
      · rw [← cr_congr_right ho g, cr_self hM hg]; simp
      · rw [← cr_congr_left ho g, cr_self hM hg]; simp
    · exact H he
  · rintro ⟨h1, h2⟩ _
    exact ⟨h1, h2⟩

theorem c1 : C1Statement := by
  intro M hM
  refine ⟨⟨deg0 M, deg0_isDeg hM⟩, fun d hd => ⟨fun S => ⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨⟨α, hα, rfl⟩, hI⟩
    obtain ⟨g, hg, rfl⟩ := Phi_surj hM hα
    rw [orbit_Phi hM hg, int_pair, pairP hM hd hg (valid_sg hg)] at hI
    obtain ⟨L, hL, ho | ho⟩ := classify hM hg (by exact_mod_cast hI.1) (by exact_mod_cast hI.2)
    · refine ⟨L, hL, ?_⟩
      rw [orbit_Phi hM hg, carrier_eq hM L hL, Phi_congr ho,
        Phi_congr (objEq_trans (sg_congr ho) (sg_cobj hM hL))]
    · refine ⟨L, hL, ?_⟩
      have h3 := sg_congr (sg_cobj hM hL)
      rw [sg_sg] at h3
      have h2 : L57C3.ObjEq (2 * M) (sg g) (cobj M L) := objEq_trans (sg_congr ho) (objEq_symm h3)
      rw [orbit_Phi hM hg, carrier_eq hM L hL, Phi_congr ho, Phi_congr h2, Set.pair_comm]
  · rintro ⟨L, hL, rfl⟩
    have hc := cobj_valid hM hL
    have hc2 := cobj2_valid hM hL
    have hs : Phi M (sg (cobj M L)) = Phi M (cobj2 M L) := Phi_congr (sg_cobj hM hL)
    refine ⟨⟨Phi M (cobj M L), Phi_AP hM _ hc, ?_⟩, ?_⟩
    · rw [orbit_Phi hM hc, hs, carrier_eq hM L hL]
    · rw [carrier_eq hM L hL, int_pair, pairP hM hd hc hc2]
      have ht := (table hM L L hL hL).mpr (by unfold Cross; omega)
      unfold crAll at ht
      constructor <;> omega
  · intro L L' hL hL' _
    rw [carrier_eq hM L hL, carrier_eq hM L' hL', mut_pair, pairP hM hd (cobj_valid hM hL) (cobj_valid hM hL'),
      pairP hM hd (cobj_valid hM hL) (cobj2_valid hM hL'), pairP hM hd (cobj2_valid hM hL) (cobj_valid hM hL'),
      pairP hM hd (cobj2_valid hM hL) (cobj2_valid hM hL'), ← table hM L L' hL hL']
    unfold crAll
    constructor
    · intro h; omega
    · intro h; omega

theorem unitProof_C1 : C1Statement := c1

end L57C1

end
