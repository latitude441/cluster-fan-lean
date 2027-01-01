/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base016.Glue
public import Library.Base072.Rot
public import Library.Base072.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT121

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

private lemma simpleRoot_injective {B : Type} : Function.Injective (simpleRoot : B → (B →₀ ℝ)) := by
  classical
  intro i j hij
  by_contra hne
  have h := congrArg (fun f : B →₀ ℝ => f j) hij
  simp [simpleRoot, hne] at h

private lemma map_eraseIdx_eq {α β : Type*} (f : α → β) :
    ∀ (l : List α) (j : ℕ), (l.eraseIdx j).map f = (l.map f).eraseIdx j
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: xs, j + 1 => congrArg (f a :: ·) (map_eraseIdx_eq f xs j)

private lemma nodup_getElem_inj {α : Type*} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => nomatch hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: xs, hl, 0, j + 1, _, hj, h => by
    have ha : a ∉ xs := (List.nodup_cons.mp hl).1
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    have h' : a = xs[j]'(Nat.lt_of_succ_lt_succ hj) := h
    rw [← h'] at hmem
    exact False.elim (ha hmem)
  | a :: xs, hl, i + 1, 0, hi, _, h => by
    have ha : a ∉ xs := (List.nodup_cons.mp hl).1
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    have h' : xs[i]'(Nat.lt_of_succ_lt_succ hi) = a := h
    rw [h'] at hmem
    exact False.elim (ha hmem)
  | _ :: xs, hl, i + 1, j + 1, hi, hj, h =>
    congrArg Nat.succ
      (nodup_getElem_inj (List.nodup_cons.mp hl).2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) h)

private lemma exists_getElem_of_mem {α : Type*} :
    ∀ {l : List α} {x : α}, x ∈ l → ∃ (j : ℕ) (hj : j < l.length), l[j] = x
  | [], _, hx => nomatch hx
  | _ :: xs, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := exists_getElem_of_mem hxs
      exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩

private lemma filter_eraseIdx_of_nodup {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → ∀ (j : ℕ) (hj : j < l.length),
      p l[j] = false → (∀ x ∈ l, x ≠ l[j] → p x = true) →
      l.filter p = l.eraseIdx j
  | [], _, _, hj, _, _ => nomatch hj
  | a :: xs, hl, 0, _, hp0, hpos => by
    obtain ⟨ha, -⟩ := List.nodup_cons.mp hl
    have hpa : ¬ (p a = true) := by
      have hp0' : p a = false := hp0
      rw [hp0']
      decide
    rw [List.filter_cons_of_neg hpa]
    exact List.filter_eq_self.mpr fun x hx =>
      hpos x (List.mem_cons_of_mem a hx) (fun hxa => by
        have hxa' : x = a := hxa
        exact ha (hxa' ▸ hx))
  | a :: xs, hl, j + 1, hj, hpj, hpos => by
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hl
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    have hane : a ≠ xs[j] := fun h => ha (h ▸ List.getElem_mem hj')
    have hpa : p a = true := hpos a List.mem_cons_self hane
    rw [List.filter_cons_of_pos hpa]
    exact congrArg (a :: ·)
      (filter_eraseIdx_of_nodup p hxs j hj' hpj
        (fun x hx hne => hpos x (List.mem_cons_of_mem a hx) hne))

private lemma filter_congr_and {α : Type*} (p q r : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = (q x && r x)) → l.filter p = (l.filter r).filter q
  | [], _ => rfl
  | a :: xs, h => by
    have ha := h a List.mem_cons_self
    have ih := filter_congr_and p q r xs (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hr : r a <;> cases hq : q a <;> simp [ha, hr, hq, ih]

private lemma range'_nodup : ∀ (a b : ℕ), (List.range' a b).Nodup
  | _, 0 => List.nodup_nil
  | a, b + 1 => by
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨fun h => ?_, range'_nodup (a + 1) b⟩
    have hle := List.left_le_of_mem_range' h
    omega

private noncomputable def posList {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (l : List ℕ) : List (ℕ × B) :=
  (l.map (fun k => (blockLetters χ k).map (fun t => (k, t)))).flatten

private lemma mem_blockLetters_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) (t : B) :
    t ∈ blockLetters χ k ↔ χ.colour t = decide (k % 2 = 1) := by
  simp [blockLetters, Finset.mem_toList, Finset.mem_filter]

private lemma mem_posList_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ (l : List ℕ) (x : ℕ × B), x ∈ posList χ l ↔ x.1 ∈ l ∧ x.2 ∈ blockLetters χ x.1
  | [], _ => by simp [posList]
  | k :: ks, ⟨k', t'⟩ => by
    simp only [posList, List.map_cons, List.flatten_cons, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨t, ht, hpair⟩ | htail)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨Or.inl rfl, ht⟩
      · obtain ⟨h1, h2⟩ := (mem_posList_iff χ ks (k', t')).1 htail
        exact ⟨Or.inr h1, h2⟩
    · rintro ⟨rfl | hks, ht⟩
      · exact Or.inl ⟨t', ht, rfl⟩
      · exact Or.inr ((mem_posList_iff χ ks (k', t')).2 ⟨hks, ht⟩)

private lemma posList_nodup {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ {l : List ℕ}, l.Nodup → (posList χ l).Nodup
  | [], _ => List.nodup_nil
  | k :: ks, hl => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hl
    simp only [posList, List.map_cons, List.flatten_cons]
    refine List.nodup_append'.2 ⟨(Finset.nodup_toList _).map (fun _ _ h => (Prod.mk.inj h).2),
      posList_nodup χ hks, List.disjoint_left.2 ?_⟩
    intro x hx1 hx2
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx1
    exact hk ((mem_posList_iff χ ks (k, t)).1 hx2).1

private lemma kept_block_gen {B : Type} (p : ℕ × B → Bool) (k : ℕ) :
    ∀ bs : List B,
      bs.filter (fun t => p (k, t)) =
        ((bs.map (fun t => (k, t))).filter p).map Prod.snd
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.filter_cons]
    cases p (k, b) <;> simp [kept_block_gen p k bs]

open Classical in
private lemma kept_block_eq {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (k : ℕ) (bs : List B) :
    bs.filter (fun t => decide (posRoot cs χ k t ∉ C)) =
      ((bs.map (fun t => (k, t))).filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ C))).map Prod.snd :=
  kept_block_gen (fun x => decide (posRoot cs χ x.1 x.2 ∉ C)) k bs

open Classical in
private lemma flat_keptLetters_eq {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) :
    ∀ l : List ℕ,
      (l.map (keptLetters cs χ C)).flatten =
        ((posList χ l).filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ C))).map Prod.snd
  | [] => rfl
  | k :: ks => by
    simp only [posList, List.map_cons, List.flatten_cons, List.filter_append, List.map_append]
    exact congrArg₂ (· ++ ·) (kept_block_eq cs χ C k (blockLetters χ k)) (flat_keptLetters_eq cs χ C ks)

section Roots

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  Hand proof: `TypeLev` at `p = k` (direction `←`, with
`t`) puts `posRoot cs χ k t` in `lev χ k`;
`lev χ p ⊆ aPos cs` for `p ≤ h + 1`. -/
theorem posRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hLev : TypeLev cs χ) {k : ℕ} {t : B} (hk : k ≤ χ.order + 1)
    (ht : χ.colour t = decide (k % 2 = 1)) : posRoot cs χ k t ∈ aPos cs := by
  have hmem : posRoot cs χ k t ∈ lev χ k := (hLev hM k hk (posRoot cs χ k t)).2 ⟨t, ht, rfl⟩
  exact Finset.mem_coe.mp ((F72.Rot.levelsL1_of cs hM χ).1 k hk hmem)

/--  Hand proof: then `σ(gLev χ k)` is
injective (apply `σ((gLev χ k)⁻¹)`, `map_mul`, `map_one`), so `simpleRoot t = simpleRoot t'`, and `t = t'`
(`simpleRoot` is `Finsupp.single _ 1`: `Finsupp.single_left_injective one_ne_zero`). -/
theorem posRoot_inj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hLev : TypeLev cs χ) {k k' : ℕ} {t t' : B} (hk : k ≤ χ.order + 1) (hk' : k' ≤ χ.order + 1)
    (ht : χ.colour t = decide (k % 2 = 1)) (ht' : χ.colour t' = decide (k' % 2 = 1))
    (h : posRoot cs χ k t = posRoot cs χ k' t') : k = k' ∧ t = t' := by
  have h1 : posRoot cs χ k t ∈ lev χ k := (hLev hM k hk (posRoot cs χ k t)).2 ⟨t, ht, rfl⟩
  have h2 : posRoot cs χ k t ∈ lev χ k' := by
    rw [h]
    exact (hLev hM k' hk' (posRoot cs χ k' t')).2 ⟨t', ht', rfl⟩
  have hk_eq : k = k' := F72.Lev.lev_unique cs hM χ h1 h2 hk hk'
  subst hk_eq
  exact ⟨rfl, simpleRoot_injective (F16.Glue.geometricRepresentation_apply_injective cs (gLev χ k) h)⟩

/--  Hand proof: `TypeLev` (direction `→`) gives `t` of the colour of `p` with
`b = posRoot cs χ p t`. -/
theorem exists_posRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hLev : TypeLev cs χ) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    ∃ k t, k ≤ χ.order + 1 ∧ χ.colour t = decide (k % 2 = 1) ∧ posRoot cs χ k t = b := by
  obtain ⟨k, ⟨hk, hbk⟩, -⟩ := (F72.Rot.levelsL1_of cs hM χ).2.1 b hb
  obtain ⟨t, ht, hbt⟩ := (hLev hM k hk b).1 hbk
  exact ⟨k, t, hk, ht, hbt.symm⟩

open Classical in
/--  For any finite set `P`, with
`T := keptWord cs χ P 0 (h + 2)`: there are roots `e j` (`j < T.length`), pairwise distinct, in `Φ_{≥-1}` and not in
`P`, such that adding `e j` to `P` deletes exactly the `j`-th letter of `T`; and every root of `Φ_{≥-1}` not in `P`
is some `e j`.  Hand proof: let `pos := ((List.range' 0 (h + 2)).map (fun k => (blockLetters χ k).map (k, ·))).flatten`,
the positions of `Q` in order (`Nodup`: levels differ, `Finset.nodup_toList`).  For every `C`,
`keptWord cs χ C 0 (h + 2) = (pos.filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ C))).map Prod.snd`
(`List.filter_flatten`, `List.map_flatten`, `List.map_filter` / `List.filter_map`).  Let
`K := pos.filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ P))` (`Nodup`) and `e j :=` the root of `K[j]` (`0` past
the end).  (1) `e` is injective on indices: `K` is `Nodup` (`List.Nodup.getElem_inj_iff`) and `posRoot_inj`.
(2) `e j ∈ aPos` (`posRoot_mem_aPos`) and `e j ∉ P` (`List.of_mem_filter`).  (3) every `β ∈ aPos \ P` is the root
of a position (`exists_posRoot`), which lies in `K`, so `β = e j` with `j` its index (`List.getElem_of_mem` /
`List.mem_iff_getElem`).  (4) For `C := insert (e j) P` the filter keeps exactly the positions of `K` other than
`K[j]` (by `posRoot_inj` no other position has the root `e j`): `K.filter (· ≠ K[j]) = K.erase K[j] = K.eraseIdx j`
(`List.Nodup.erase_eq_filter`, `List.erase_eq_eraseIdx`, `List.Nodup.idxOf_getElem` or its name at the pin), and
the map `Prod.snd` commutes with `eraseIdx` (`List.map_eraseIdx` or its name at the pin). -/
theorem keptWord_index [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hLev : TypeLev cs χ) (P : Finset (B →₀ ℝ)) :
    ∃ e : ℕ → B →₀ ℝ, (∀ j j', j < (keptWord cs χ P 0 (χ.order + 2)).length →
        j' < (keptWord cs χ P 0 (χ.order + 2)).length → e j = e j' → j = j') ∧
      (∀ j < (keptWord cs χ P 0 (χ.order + 2)).length, e j ∈ aPos cs ∧ e j ∉ P ∧
        keptWord cs χ (insert (e j) P) 0 (χ.order + 2) = (keptWord cs χ P 0 (χ.order + 2)).eraseIdx j) ∧
      ∀ β ∈ aPos cs, β ∉ P → ∃ j < (keptWord cs χ P 0 (χ.order + 2)).length, e j = β := by
  let pos := posList χ (List.range' 0 (χ.order + 2))
  let K := pos.filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ P))
  let e : ℕ → B →₀ ℝ := fun j => if hj : j < K.length then posRoot cs χ K[j].1 K[j].2 else 0
  have he : ∀ (j : ℕ) (hj : j < K.length), e j = posRoot cs χ K[j].1 K[j].2 := by
    intro j hj
    dsimp only [e]
    split
    · rfl
    · contradiction
  have hT : keptWord cs χ P 0 (χ.order + 2) = K.map Prod.snd := by
    simpa [keptWord, pos, K] using flat_keptLetters_eq cs χ P (List.range' 0 (χ.order + 2))
  have hlen : (keptWord cs χ P 0 (χ.order + 2)).length = K.length := by rw [hT, List.length_map]
  have hpos_nodup : pos.Nodup := posList_nodup χ (range'_nodup 0 (χ.order + 2))
  have hK_nodup : K.Nodup := hpos_nodup.filter _
  have hpos_valid : ∀ x ∈ pos, x.1 ≤ χ.order + 1 ∧ χ.colour x.2 = decide (x.1 % 2 = 1) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := (mem_posList_iff χ _ x).1 hx
    obtain ⟨i, hi, heq⟩ := List.mem_range'.mp hx1
    exact ⟨by omega, (mem_blockLetters_iff χ x.1 x.2).1 hx2⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro j j' hjT hj'T heq
    have hj : j < K.length := hlen ▸ hjT
    have hj' : j' < K.length := hlen ▸ hj'T
    rw [he j hj, he j' hj'] at heq
    obtain ⟨hk1, ht1⟩ := hpos_valid K[j] (List.mem_filter.mp (List.getElem_mem hj)).1
    obtain ⟨hk2, ht2⟩ := hpos_valid K[j'] (List.mem_filter.mp (List.getElem_mem hj')).1
    obtain ⟨e1, e2⟩ := posRoot_inj cs hM χ hLev hk1 hk2 ht1 ht2 heq
    exact nodup_getElem_inj hK_nodup hj hj' (Prod.ext e1 e2)
  · intro j hjT
    have hj : j < K.length := hlen ▸ hjT
    obtain ⟨hKj_pos, hKj_dec⟩ := List.mem_filter.mp (List.getElem_mem hj)
    obtain ⟨hk, ht⟩ := hpos_valid K[j] hKj_pos
    have hej : e j = posRoot cs χ K[j].1 K[j].2 := he j hj
    refine ⟨hej ▸ posRoot_mem_aPos cs hM χ hLev hk ht, hej ▸ of_decide_eq_true hKj_dec, ?_⟩
    have hins : keptWord cs χ (insert (e j) P) 0 (χ.order + 2) =
        (pos.filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ insert (e j) P))).map Prod.snd := by
      simpa [keptWord, pos] using flat_keptLetters_eq cs χ (insert (e j) P) (List.range' 0 (χ.order + 2))
    rw [hins, hT]
    let q : ℕ × B → Bool := fun x => decide (posRoot cs χ x.1 x.2 ≠ e j)
    have hfilt : pos.filter (fun x => decide (posRoot cs χ x.1 x.2 ∉ insert (e j) P)) = K.filter q := by
      apply filter_congr_and _ q _ pos
      intro x _
      by_cases hreq : posRoot cs χ x.1 x.2 = e j
      · have hm : posRoot cs χ x.1 x.2 ∈ insert (e j) P := Finset.mem_insert.mpr (Or.inl hreq)
        have h1 : decide (posRoot cs χ x.1 x.2 ∉ insert (e j) P) = false :=
          decide_eq_false (fun hn => hn hm)
        have h2 : q x = false := decide_eq_false (fun hn => hn hreq)
        rw [h1, h2, Bool.false_and]
      · have h2 : q x = true := decide_eq_true hreq
        rw [h2, Bool.true_and]
        by_cases hxP : posRoot cs χ x.1 x.2 ∈ P
        · have hm : posRoot cs χ x.1 x.2 ∈ insert (e j) P := Finset.mem_insert.mpr (Or.inr hxP)
          rw [decide_eq_false (fun hn => hn hm), decide_eq_false (fun hn => hn hxP)]
        · have hnm : posRoot cs χ x.1 x.2 ∉ insert (e j) P := by
            rw [Finset.mem_insert]
            rintro (hr | hp)
            · exact hreq hr
            · exact hxP hp
          rw [decide_eq_true hnm, decide_eq_true hxP]
    have hKerase : K.filter q = K.eraseIdx j := by
      apply filter_eraseIdx_of_nodup q hK_nodup j hj
      · exact decide_eq_false (fun hn => hn hej.symm)
      · intro x hxK hne
        obtain ⟨hx_pos, -⟩ := List.mem_filter.mp hxK
        obtain ⟨hxk, hxt⟩ := hpos_valid x hx_pos
        refine decide_eq_true (fun hreq => hne ?_)
        rw [hej] at hreq
        obtain ⟨e1, e2⟩ := posRoot_inj cs hM χ hLev hxk hk hxt ht hreq
        exact Prod.ext e1 e2
    rw [hfilt, hKerase, map_eraseIdx_eq Prod.snd K j]
  · intro β hβ hβP
    obtain ⟨k, t, hk, ht, hkt⟩ := exists_posRoot cs hM χ hLev hβ
    have hkt_pos : (k, t) ∈ pos :=
      (mem_posList_iff χ _ (k, t)).2
        ⟨List.mem_range'.mpr ⟨k, by omega, by omega⟩, (mem_blockLetters_iff χ k t).mpr ht⟩
    have hktK : (k, t) ∈ K := List.mem_filter.mpr ⟨hkt_pos, decide_eq_true (hkt.symm ▸ hβP)⟩
    obtain ⟨j, hj, hKj⟩ := exists_getElem_of_mem hktK
    refine ⟨j, hlen.symm ▸ hj, ?_⟩
    rw [he j hj, hKj]
    exact hkt

/--  Hand proof: let `P` and `β ∈ aPos \ P` with `DeltaFacet cs χ (insert β P)`; take `e` from
`keptWord_index` for `P`, and `j` with `e j = β` (clause 3).  With `T := keptWord cs χ P 0 (h + 2)`, clause 2 makes
`keptWord cs χ (insert β P) 0 (h + 2) = T.eraseIdx j`, reduced of product `w₀` (the hypothesis).  `hRD T j` gives
`j' < T.length`, `j' ≠ j`, with `T.eraseIdx j'` reduced of product `w₀`.  Put `β' := e j'`: `β' ∈ aPos`, `β' ∉ P`
(clause 2), `β' ≠ β` (clause 1, as `j' ≠ j`), and `keptWord cs χ (insert β' P) 0 (h + 2) = T.eraseIdx j'` (clause 2),
i.e. `DeltaFacet cs χ (insert β' P)`. -/
theorem ridgeDelta_roots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hLev : TypeLev cs χ) (hRD : RidgeDeltaWord cs) : RidgeDeltaRoots cs χ := by
  intro P β hβ hβP hfac
  obtain ⟨e, he_inj, he_prop, he_surj⟩ := keptWord_index cs hM χ hLev P
  obtain ⟨j, hj, rfl⟩ := he_surj β hβ hβP
  obtain ⟨-, -, herase⟩ := he_prop j hj
  obtain ⟨hred, hprod⟩ := hfac
  rw [herase] at hred hprod
  obtain ⟨j', hj', hj'ne, hred', hprod'⟩ := hRD (keptWord cs χ P 0 (χ.order + 2)) j hj hred hprod
  obtain ⟨hβ'a, hβ'P, herase'⟩ := he_prop j' hj'
  refine ⟨e j', hβ'a, hβ'P, fun h => hj'ne (he_inj j' j hj' hj h), ?_⟩
  exact ⟨by rwa [herase'], by rwa [herase']⟩

end Roots

end HXT121
