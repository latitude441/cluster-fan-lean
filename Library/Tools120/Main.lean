/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT120

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- `g_0 = t+ = c_w = χ.prod false` and `g_(k+1) = g_k ρ_k`, where `ρ_k = χ.prod (decide (k % 2 = 1))`
(`t+ = c_w` for even `k`, `t- = c_b` for odd `k`; `c = c_b c_w = t- t+`, `t+` acting first). -/
noncomputable def gLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod false
  | k + 1 => gLev χ k * χ.prod (decide (k % 2 = 1))

/-- the root at the position `(k, t)` of the word `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)`. -/
noncomputable def posRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (gLev χ k) (simpleRoot t)

open Classical in
/-- the `t` of `blockLetters χ k` with
`posRoot cs χ k t ∉ C` (the positions of `Q` at level `k` that are not in `C`). -/
noncomputable def keptLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (k : ℕ) : List B :=
  (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∉ C))

/-- the kept letters of the levels `i, i + 1, …, j - 1`, level by level (`j - i` is natural
subtraction: the empty word when `j ≤ i`). -/
noncomputable def keptWord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : List B :=
  ((List.range' i (j - i)).map (keptLetters cs χ C)).flatten

noncomputable def keptProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  cs.wordProd (keptWord cs χ C i j)

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- natural subtraction as in `keptWord`. -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  `x ≤ y` iff some reduced word
of `y` has a subword (a `List.Sublist`) whose product is `x`.
"Proposition 1.3.4 (Subword Property). Let v = s1 · · · sr be a reduced expression. Then u ≤ v if and only if there
exists a reduced expression si1 · · · sik of u such that 1 ≤ i1 ≤ · · · ≤ ik ≤ r." -/
def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- `z` has no left descent in `I`. -/
def NoLeftDescent (cs : CoxeterSystem M W) (I : Set B) (z : W) : Prop :=
  ∀ s ∈ I, cs.length z < cs.length (cs.simple s * z)

/-- an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every cluster `C` the kept letters of
`Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` form a reduced word of `w₀` (the clusters are facets of the subword complex `Δ(Q, w₀)`). "Theorem 2.2. The subword complex ∆(cw◦(c), w◦) is
isomorphic to the c-cluster complex. The isomorphism is given by sending the letter ci of c to the negative root
−αci, and the letter wi of w◦(c) to the positive root w1 · · · wi−1(αwi)."  The fork's verdict: exact on 10 crystallographic groups, both bipartitions.  CLS's written proof covers
two-element faces only; clusters in facets: -/
def ClusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    cs.IsReduced (keptWord cs χ C 0 (χ.order + 2)) ∧
      cs.wordProd (keptWord cs χ C 0 (χ.order + 2)) = F16.longest cs Set.univ

/-- Bjorner-Brenti Cor 2.2.5: `x ≤ y ⇒ x⁻¹ ≤ y⁻¹` in the Bruhat order.
"Proposition 1.3.6. Let W be a finite Coxeter group with maximum element w0 . Then the following are equivalent:
(i) u ≤ v; (ii) u−1 ≤ v −1".  The fork's verdict: -/
def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

/-- Bjorner-Brenti Prop 2.3.4: `x ≤ y ⇔ w₀ y ≤ w₀ x`.  Source: -/
def BruhatW0 [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y ↔ bruhatLE cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x)

/-- Bjorner-Brenti Prop 2.5.1: `x ↦ x^J` is order-preserving. -/
def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

/-- a double coset `W_I x W_J`
contains at most one element of `^I W ∩ W^J`. "Proposition 2.7. Let (W, S) be a Coxeter system, and fix I, J ⊆ S. (a) Every parabolic double
coset in WI \W/WJ has a unique minimal element with respect to Bruhat order. As Bruhat order is graded by length,
this element is also the unique element of minimal length. -/
def DCosetMinUnique (cs : CoxeterSystem M W) : Prop :=
  ∀ (I J : Set B) (z z' : W), NoLeftDescent cs I z → NoRightDescent cs J z → NoLeftDescent cs I z' →
    NoRightDescent cs J z' → InDCoset cs I J z z' → z = z'

/-- Steinberg, Bourbaki Lie V par. 6 Ex. not part of the fork's check: for
every `i` the `h` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+h-1)` form a reduced word of `w₀`. -/
def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

/-- Bourbaki Lie V par. 3.3 Prop. not part of the fork's check:
`Stab_W(ω_t) = W_(S - t)`. -/
def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

section TaskProps

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- its statement as a Prop. -/
def TypeLev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  IsIrreducible M → ∀ p : ℕ, p ≤ χ.order + 1 → ∀ b : B →₀ ℝ,
    (b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t)

/-- its statement as a Prop. -/
def TypeEuler [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ p q : ℕ, q ≤ p → ∀ te tf : B, χ.colour te = decide (p % 2 = 1) →
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
      (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

/-- its statement as a Prop. -/
def IntervalUpper [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ), k ≤ j + χ.order →
    bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k)

/-- its statement as a Prop. -/
def DCosetConvex (cs : CoxeterSystem M W) : Prop :=
  BruhatInv cs → ProjMono cs → DCosetMinUnique cs → ∀ (I J : Set B) (x a b y : W), InDCoset cs I J x a →
    InDCoset cs I J x b → bruhatLE cs a y → bruhatLE cs y b → InDCoset cs I J x y

end TaskProps

section N1Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
"2. If δ(T ) = π, then there are two distinct σ ∈ T such that T r σ represents π.": -/
def RidgeDeltaWord [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ (T : List B) (i : ℕ), i < T.length → cs.IsReduced (T.eraseIdx i) →
    cs.wordProd (T.eraseIdx i) = F16.longest cs Set.univ →
      ∃ j < T.length, j ≠ i ∧ cs.IsReduced (T.eraseIdx j) ∧ cs.wordProd (T.eraseIdx j) = F16.longest cs Set.univ

/-- the facets of `Δ(Q, π)` are the
complements of the subwords of `Q` that are reduced words of `π`:
the kept letters of `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` (the positions whose root is not in `D`) form a reduced word of `w₀`.
`ClusterIsFacet` says exactly: every cluster is a `DeltaFacet`. -/
def DeltaFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    Prop :=
  cs.IsReduced (keptWord cs χ D 0 (χ.order + 2)) ∧
    cs.wordProd (keptWord cs χ D 0 (χ.order + 2)) = F16.longest cs Set.univ

open Classical in
/-- every ridge of `Δ(Q, w₀)` lies in a second facet.  If `insert β P`
is a facet (`β ∈ Φ_{≥-1}`, `β ∉ P`), then so is `insert β' P` for some `β' ∈ Φ_{≥-1}`, `β' ∉ P`, `β' ≠ β`. -/
def RidgeDeltaRoots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (P : Finset (B →₀ ℝ)) (β : B →₀ ℝ), β ∈ aPos cs → β ∉ P → DeltaFacet cs χ (insert β P) →
    ∃ β' ∈ aPos cs, β' ∉ P ∧ β' ≠ β ∧ DeltaFacet cs χ (insert β' P)

/-- if the position `(j, tp)` is in `C`, the kept letters of the
levels `j .. k-1` lie below `s_tp ρ_j ⋯ ρ_(k-1)`. -/
def KeptLeTpRho [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ) (tp : B), j < k → k ≤ j + χ.order →
    χ.colour tp = decide (j % 2 = 1) → posRoot cs χ j tp ∈ C →
      bruhatLE cs (keptProd cs χ C j k) (cs.simple tp * rhoProd cs χ j k)

def RhoLeKeptFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ j k : ℕ, j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 2 →
      bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ D j k)

/-- if `D` is a facet of `Δ` and the position `(k, tq)` is in
`D`, then `ρ_(j+2) ⋯ ρ_(k-1) s_tq` lies below the kept letters of the levels `j .. k-1`. -/
def RhoTqLeKept [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ (j k : ℕ) (tq : B), j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 1 → χ.colour tq = decide (k % 2 = 1) →
      posRoot cs χ k tq ∈ D → bruhatLE cs (rhoProd cs χ (j + 2) k * cs.simple tq) (keptProd cs χ D j k)

/-- its statement as a Prop. -/
def EndpointIdentity [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ j k : ℕ, j + 2 ≤ k → ∀ tp : B, χ.colour tp = decide (j % 2 = 1) → ∀ tq : B,
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
        2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq))

/-- every facet of `Δ(Q, w₀)` inside `Φ_{≥-1}` is a face of
the cluster complex (its roots are pairwise compatible). -/
def FacetCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ D : Finset (B →₀ ℝ), D ⊆ aPos cs → DeltaFacet cs χ D → D ∈ gammaC χ

end N1Props

section Ridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- if `u v = w₀` and `s` is
not a right descent of `u`, then `s` is a left descent of `v`.  Hand proof:  From
`u v = w₀`: `v = u⁻¹ w₀`, so `ℓ(v) = ℓ(w₀) - ℓ(u)`; and `s v = (u s)⁻¹ w₀`, so `ℓ(s v) = ℓ(w₀) - ℓ(u s)`.  As `s` is
not a right descent, `cs.length_mul_simple` gives `ℓ(u s) = ℓ(u) + 1` (and `ℓ(u s) ≤ ℓ(w₀)`), so
`ℓ(s v) + 1 = ℓ(v)`: `ℓ(s v) < ℓ(v)` (`omega` on the natural numbers). -/
theorem leftDescent_of_not_rightDescent [Finite W] (cs : CoxeterSystem M W) {u v : W} (s : B)
    (huv : u * v = F16.longest cs Set.univ) (hs : ¬ cs.IsRightDescent u s) : cs.IsLeftDescent v s := by
  set w0 := F16.longest cs Set.univ
  have hself : w0 * w0 = 1 := by
    simpa [F16.Glue.longest_eq_F9, w0] using F9.Glue.longest_mul_self cs
  have hinv : w0⁻¹ = w0 := inv_eq_of_mul_eq_one_right hself
  have hlen (x : W) : cs.length (w0 * x) + cs.length x = cs.length w0 := by
    simpa [F16.Glue.longest_eq_F9, w0] using (F9.Glue.longest_univ_spec cs).1 x
  have hright (x : W) : cs.length (x * w0) + cs.length x = cs.length w0 := by
    have h1 : cs.length (x * w0) = cs.length (w0 * x⁻¹) := by
      calc
        cs.length (x * w0) = cs.length ((x * w0)⁻¹) := by rw [cs.length_inv]
        _ = cs.length (w0⁻¹ * x⁻¹) := by rw [mul_inv_rev]
        _ = cs.length (w0 * x⁻¹) := by rw [hinv]
    rw [h1]
    simpa [cs.length_inv] using hlen x⁻¹
  have hsinv : (cs.simple s)⁻¹ = cs.simple s :=
    inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self s)
  have hv : v = u⁻¹ * w0 := by
    rw [← huv, ← mul_assoc, inv_mul_cancel, one_mul]
  have hsv : cs.simple s * v = (u * cs.simple s)⁻¹ * w0 := by
    rw [hv, ← mul_assoc, mul_inv_rev, hsinv]
  have hvu : cs.length v + cs.length u = cs.length w0 := by
    rw [hv]
    simpa [cs.length_inv] using hright u⁻¹
  have hsvlen : cs.length (cs.simple s * v) + cs.length (u * cs.simple s) = cs.length w0 := by
    rw [hsv, ← cs.length_inv (u * cs.simple s)]
    exact hright ((u * cs.simple s)⁻¹)
  have hus : cs.length (u * cs.simple s) = cs.length u + 1 := by
    rcases cs.length_mul_simple u s with hup | hdown
    · exact hup
    · exfalso
      apply hs
      unfold CoxeterSystem.IsRightDescent
      omega
  unfold CoxeterSystem.IsLeftDescent
  omega

/-- `RidgeDeltaWord cs` for every finite
`W`.  Hand proof: let `T`, `i < T.length` with `T.eraseIdx i` reduced of product `w₀`.  Put `A := T.take i`,
`s := T[i]`, `C := T.drop (i + 1)`: `T = A ++ s :: C` and `T.eraseIdx i = A ++ C` (List.eraseIdx_eq_take_drop_succ),
`A.length = i`.  `A` and `C` are reduced (`CoxeterSystem.IsReduced.take`, `.drop` of the reduced `A ++ C`); put
`u := π A`, `v := π C`, so `u v = w₀` (`cs.wordProd_append`).  Every candidate `T.eraseIdx j` below has length
`T.length - 1 = (T.eraseIdx i).length = ℓ(w₀)` and product `w₀`, hence is reduced (`IsReduced` is
`ℓ(π ω) = ω.length`). some `j < A.length = i` has
`u s = π (A.eraseIdx j)`.  Then `T.eraseIdx j = A.eraseIdx j ++ s :: C` (`List.eraseIdx_append_of_lt_length`), of
product `u s s v = u v = w₀` (`cs.simple_mul_simple_self`); and `j ≠ i` as `j < i`. `leftDescent_of_not_rightDescent` makes `s` a left descent of `v`; some `j' < C.length` has
`s v = π (C.eraseIdx j')`.  Put `j := i + 1 + j' < T.length`: `T.eraseIdx j = A ++ s :: C.eraseIdx j'`
(`List.eraseIdx_append_of_length_le`, then `List.eraseIdx_cons_succ`), of product `u s (s v) = w₀`; `j ≠ i`. -/
theorem ridge_delta [Finite W] (cs : CoxeterSystem M W) : RidgeDeltaWord cs := by
  intro T i hi hred hprod
  set w0 := F16.longest cs Set.univ
  set A := T.take i
  set s := T[i]
  set C := T.drop (i + 1)
  have hT : T = A ++ s :: C := by
    simp [A, s, C]
  have herase : T.eraseIdx i = A ++ C := by
    simpa [A, C] using List.eraseIdx_eq_take_drop_succ T i
  have hAlen : A.length = i := by
    simpa [A] using List.length_take_of_le (Nat.le_of_lt hi)
  have hredAC : cs.IsReduced (A ++ C) := by simpa [herase] using hred
  have hAred : cs.IsReduced A := by
    simpa [List.take_append_length] using hredAC.take A.length
  have hCred : cs.IsReduced C := by
    simpa [List.drop_append_length] using hredAC.drop A.length
  set u := cs.wordProd A
  set v := cs.wordProd C
  have huv : u * v = w0 := by
    rw [← cs.wordProd_append]
    simpa [herase, u, v, w0] using hprod
  have hlen0 : (T.eraseIdx i).length = cs.length w0 := by
    rw [← hred.eq, hprod]
  have hlenk (k : ℕ) (hk : k < T.length) : (T.eraseIdx k).length = cs.length w0 := by
    rw [List.length_eraseIdx_of_lt hk, ← List.length_eraseIdx_of_lt hi, hlen0]
  have hredk (k : ℕ) (hk : k < T.length) (hp : cs.wordProd (T.eraseIdx k) = w0) :
      cs.IsReduced (T.eraseIdx k) := by
    unfold CoxeterSystem.IsReduced
    rw [hp, ← hlenk k hk]
  by_cases hdesc : cs.IsRightDescent u s
  · obtain ⟨j, hj, hje, _⟩ := F2.CoxParabolic.exchangeCondition_right cs hAred hdesc
    have hjT : j < T.length := by rw [hAlen] at hj; omega
    have hne : j ≠ i := by rw [hAlen] at hj; omega
    have herasej : T.eraseIdx j = A.eraseIdx j ++ s :: C := by
      rw [hT, List.eraseIdx_append_of_lt_length (by simpa [hAlen] using hj)]
    have hprodj : cs.wordProd (T.eraseIdx j) = w0 := by
      rw [herasej, cs.wordProd_append, cs.wordProd_cons, ← hje, ← mul_assoc,
        cs.simple_mul_simple_cancel_right]
      simpa [u, v] using huv
    exact ⟨j, hjT, hne, hredk j hjT hprodj, hprodj⟩
  · have hleft : cs.IsLeftDescent v s := leftDescent_of_not_rightDescent cs s huv hdesc
    obtain ⟨j', hj', hje, _⟩ := F2.CoxParabolic.exchangeCondition cs hCred hleft
    set j := i + 1 + j'
    have hjT : j < T.length := by
      have hlenT : T.length = i + 1 + C.length := by
        rw [hT, List.length_append, List.length_cons, hAlen, Nat.add_comm (C.length) 1,
          ← Nat.add_assoc]
      omega
    have hne : j ≠ i := by omega
    have herasej : T.eraseIdx j = A ++ s :: C.eraseIdx j' := by
      have hk : A.length ≤ j := by rw [hAlen]; omega
      rw [hT, List.eraseIdx_append_of_length_le hk]
      have hsub : j - A.length = j' + 1 := by rw [hAlen]; omega
      rw [hsub, List.eraseIdx_cons_succ]
    have hprodj : cs.wordProd (T.eraseIdx j) = w0 := by
      rw [herasej, cs.wordProd_append, cs.wordProd_cons, ← hje,
        cs.simple_mul_simple_cancel_left]
      simpa [u, v] using huv
    exact ⟨j, hjT, hne, hredk j hjT hprodj, hprodj⟩

end Ridge

end HXT120
