/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base060.Main
public import Library.Base072.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT124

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

section N1End

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/--  Hand proof: the map `i ↦ -α_i` is injective
(`neg_inj`, `Finsupp.single_left_injective one_ne_zero`), so the image has `Fintype.card B` elements
(`Finset.card_image_of_injective`, `Finset.card_univ`). -/
theorem negSimple_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Finset.univ.image (fun i : B => -simpleRoot i) ∈ gammaC χ ∧
      (Finset.univ.image (fun i : B => -simpleRoot i)).card = Fintype.card B := by
  have hmem : ∀ i : B, -simpleRoot i ∈ aPos cs := fun i =>
    (F44.Bridge.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩)
  have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
    intro i j h
    have h' : simpleRoot i = simpleRoot j := neg_inj.mp h
    exact Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) h'
  refine ⟨?_, ?_⟩
  · unfold gammaC
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact hmem i
    · intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
      rw [F72.Rot.compat_neg_simpleRoot cs χ i (hmem j)]
      have hij : i ≠ j := fun h => hab (by rw [h])
      have hji : j ≠ i := fun h => hij h.symm
      simp [simpleRoot, hij]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

open Classical in
/--  Hand proof: let `F₀` be the image.
Level `0`: `posRoot cs χ 0 t ∈ lev χ 0` (`hLev`), which is `{-α_j : j white}` (`lev`'s definition at `0`), so it lies
in `F₀`: nothing kept.  Level `h + 1`: `posRoot cs χ (h + 1) t ∈ lev χ (h + 1) = {-α_j : nothing kept.  Levels `1 ≤ k ≤ h`: `posRoot cs χ k t ∈ lev χ k`
and no `-α_j` lies in such a level (it lies in level `0` or `h + 1`, and levels are unique:  Hence `keptWord cs χ F₀ 0 (h + 2) = [] ++ blockWord χ 1 h ++ []`
(split `List.range' 0 (h + 2)` as `[0] ++ List.range' 1 h ++ [h + 1]`: `List.range'_succ`, `List.range'_concat`). -/
theorem keptWord_negSimple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hLev : TypeLev cs χ) :
    keptWord cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) 0 (χ.order + 2) = blockWord χ 1 χ.order := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have htop := (F44.top_levels cs χ hL).2
  have hposLev : ∀ k, k ≤ χ.order + 1 → ∀ t ∈ blockLetters χ k, posRoot cs χ k t ∈ lev χ k := by
    intro k hk t ht
    have hc : χ.colour t = decide (k % 2 = 1) := by
      unfold blockLetters at ht
      rw [Finset.mem_toList, Finset.mem_filter] at ht
      exact ht.2
    exact (hLev hM k hk _).mpr ⟨t, hc, rfl⟩
  have hin : ∀ j : B, -simpleRoot j ∈ Finset.univ.image (fun i : B => -simpleRoot i) := fun j =>
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hneg0 : ∀ j : B, χ.colour j = false → -simpleRoot j ∈ lev χ 0 := by
    intro j hj
    unfold lev
    rw [if_pos (by norm_num)]
    exact ⟨-simpleRoot j, ⟨j, hj, rfl⟩, rfl⟩
  have h0 : keptLetters cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) 0 = [] := by
    unfold keptLetters
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hl := hposLev 0 (Nat.zero_le _) t ht
    unfold lev at hl
    rw [if_pos (by norm_num)] at hl
    obtain ⟨x, ⟨j, -, rfl⟩, hx⟩ := hl
    have hx' : posRoot cs χ 0 t = -simpleRoot j := by
      rw [← hx]
      rfl
    simp only [decide_eq_true_eq, not_not]
    rw [hx']
    exact hin j
  have htopk : keptLetters cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) (χ.order + 1) = [] := by
    unfold keptLetters
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hl := hposLev (χ.order + 1) le_rfl t ht
    rw [htop] at hl
    obtain ⟨j, -, hj⟩ := hl
    simp only [decide_eq_true_eq, not_not]
    rw [hj]
    exact hin j
  have hmid : ∀ k ∈ List.range' 1 χ.order,
      keptLetters cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) k = blockLetters χ k := by
    intro k hk
    rw [List.mem_range'_1] at hk
    obtain ⟨hk1, hk2⟩ := hk
    unfold keptLetters
    rw [List.filter_eq_self]
    intro t ht
    have hl := hposLev k (by omega) t ht
    simp only [decide_eq_true_eq]
    intro hmemF
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmemF
    rw [← hj] at hl
    cases hcj : χ.colour j with
    | true =>
      have h1 : -simpleRoot j ∈ lev χ (χ.order + 1) := by
        rw [htop]
        exact ⟨j, hcj, rfl⟩
      have := F72.Lev.lev_unique cs hM χ hl h1 (by omega) le_rfl
      omega
    | false =>
      have := F72.Lev.lev_unique cs hM χ hl (hneg0 j hcj) (by omega) (by omega)
      omega
  have hsplit : List.range' 0 (χ.order + 2 - 0) = 0 :: (List.range' 1 χ.order ++ [χ.order + 1]) := by
    rw [Nat.sub_zero, show χ.order + 2 = χ.order + 1 + 1 from rfl, List.range'_succ, List.range'_concat]
    simp only [Nat.zero_add, Nat.one_mul, Nat.add_comm 1 χ.order]
  unfold keptWord
  rw [hsplit]
  simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_cons, List.flatten_append,
    List.flatten_nil, h0, htopk, List.nil_append, List.append_nil]
  unfold blockWord
  rw [List.map_congr_left hmid]

open Classical in
/--  Hand proof: put
`P := g ∩ g'`; as `P.card + 1 = g.card`, `g = insert β P` for the one `β ∈ g \ g'` (`Finset.card_sdiff`,
`Finset.card_eq_one`, `Finset.insert_eq_of_mem`-style: `g = insert β (g ∩ g')`), `β ∈ aPos` (`g ⊆ aPos`:
`Finset.mem_powerset` from `gammaC`'s `Finset.mem_filter`), `β ∉ P`.  `hRR P β` gives `β' ∈ aPos`, `β' ∉ P`,
`β' ≠ β`, `DeltaFacet cs χ (insert β' P)`; `hFC` makes `g'' := insert β' P` a face of `Γ` (`insert β' P ⊆ aPos`), of
`n` elements, containing the ridge `P` (a face of `Γ`: a subset of `g`; `P.card + 1 = n`). exactly two faces of `Γ` with `n` elements contain `P`; `g`
and `g'` are two of them (`g ≠ g'`, else `(g ∩ g').card = n`), so `g'' ∈ {g, g'}` (`Finset.card_eq_two`).
`g'' ≠ g`: else `β' ∈ g`, `β' ∉ g'` (as `β' ∉ P`), so `β' = β`.  Hence `g'' = g'`. -/
theorem deltaFacet_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFC : FacetCompat cs χ) (hRR : RidgeDeltaRoots cs χ) {g g' : Finset (B →₀ ℝ)} (hg : g ∈ gammaC χ)
    (hg' : g' ∈ gammaC χ) (hcard : g.card = Fintype.card B) (hcard' : g'.card = Fintype.card B)
    (hcap : (g ∩ g').card + 1 = Fintype.card B) (hD : DeltaFacet cs χ g) : DeltaFacet cs χ g' := by
  have hsubA : ∀ {f : Finset (B →₀ ℝ)}, f ∈ gammaC χ → f ⊆ aPos cs := by
    intro f hf
    unfold gammaC at hf
    rw [Finset.mem_filter, Finset.mem_powerset] at hf
    exact hf.1
  -- the ridge `P = g ∩ g'` is a face of `Γ`
  have hPg : g ∩ g' ∈ gammaC χ := by
    have hg0 := hg
    unfold gammaC at hg0 ⊢
    rw [Finset.mem_filter, Finset.mem_powerset] at hg0 ⊢
    exact ⟨fun x hx => hg0.1 (Finset.mem_inter.mp hx).1,
      fun a ha b hb hab => hg0.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
  -- `g \ g'` has one element `β`
  have hsd : (g \ g').card = 1 := by
    have := Finset.card_sdiff_add_card_inter g g'
    omega
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp hsd
  have hβmem : β ∈ g \ g' := by
    rw [hβ]
    exact Finset.mem_singleton_self β
  have hβg : β ∈ g := (Finset.mem_sdiff.mp hβmem).1
  have hβg' : β ∉ g' := (Finset.mem_sdiff.mp hβmem).2
  have hgeq : g = insert β (g ∩ g') := by
    ext x
    rw [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hx' : x ∈ g'
      · exact Or.inr ⟨hx, hx'⟩
      · left
        have : x ∈ g \ g' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
        rw [hβ] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | ⟨hx, -⟩)
      · exact hβg
      · exact hx
  have hβA : β ∈ aPos cs := hsubA hg hβg
  have hβP : β ∉ g ∩ g' := fun h => hβg' (Finset.mem_inter.mp h).2
  have hD1 : DeltaFacet cs χ (insert β (g ∩ g')) := by
    rw [← hgeq]
    exact hD
  obtain ⟨β', hβ'A, hβ'P, hne, hD'⟩ := hRR (g ∩ g') β hβA hβP hD1
  have hg''A : insert β' (g ∩ g') ⊆ aPos cs := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hβ'A
    · exact hsubA hg (Finset.mem_inter.mp hx).1
  have hg''Γ : insert β' (g ∩ g') ∈ gammaC χ := hFC _ hg''A hD'
  have hg''card : (insert β' (g ∩ g')).card = Fintype.card B := by
    rw [Finset.card_insert_of_notMem hβ'P]
    exact hcap
  have hgg' : g ≠ g' := by
    intro h
    rw [← h, Finset.inter_self] at hcap
    omega
  have hg''g : insert β' (g ∩ g') ≠ g := by
    intro h
    have h1 : β' ∈ g := h ▸ Finset.mem_insert_self β' (g ∩ g')
    have h2 : β' ∉ g' := fun h2 => hβ'P (Finset.mem_inter.mpr ⟨h1, h2⟩)
    have h3 : β' ∈ g \ g' := Finset.mem_sdiff.mpr ⟨h1, h2⟩
    rw [hβ] at h3
    exact hne (Finset.mem_singleton.mp h3)
  have h2 := F60.gamma_ridge2 cs χ (g ∩ g') hPg hcap
  have hg''g' : insert β' (g ∩ g') = g' := by
    by_contra hc
    obtain ⟨x, y, -, hS⟩ := Finset.card_eq_two.mp h2
    have m1 : g ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
      rw [← hS]
      exact Finset.mem_filter.mpr ⟨hg, fun z hz => (Finset.mem_inter.mp hz).1, hcard⟩
    have m2 : g' ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
      rw [← hS]
      exact Finset.mem_filter.mpr ⟨hg', fun z hz => (Finset.mem_inter.mp hz).2, hcard'⟩
    have m3 : insert β' (g ∩ g') ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
      rw [← hS]
      exact Finset.mem_filter.mpr ⟨hg''Γ, Finset.subset_insert _ _, hg''card⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
    rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;> rcases m3 with e3 | e3 <;>
      first
        | exact hgg' (e1.trans e2.symm)
        | exact hg''g (e3.trans e1.symm)
        | exact hc (e3.trans e2.symm)
  rw [← hg''g']
  exact hD'

/-- for finite
irreducible `W` and every bicolouring, every cluster `C` has kept letters forming a reduced word of `w₀`.  Hand proof:
(1) `C ∈ gammaC χ` with `C.card = n`:  (2) `F₀` (the negative simple roots) is in `Γ` with `n` elements
(`negSimple_mem_gammaC`) and is a facet: `keptWord_negSimple` and `hN3` at `i = 1`. induction on the chain (`Relation.ReflTransGen.head_induction_on` or `.rec`) with
`deltaFacet_step` at each link carries `DeltaFacet` from `F₀` to `C`.  (4) `DeltaFacet cs χ C` is the conclusion. the stager's control), so `hM`. -/
theorem clusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hN3 : SteinbergWord cs χ) (hLev : TypeLev cs χ) (hFC : FacetCompat cs χ) (hRR : RidgeDeltaRoots cs χ) :
    ClusterIsFacet cs χ := by
  unfold ClusterIsFacet
  intro C hC
  obtain ⟨hC1, hC2⟩ := hC
  obtain ⟨hF0, hF0card⟩ := negSimple_mem_gammaC cs χ
  have hkw := keptWord_negSimple cs hM χ hLev
  obtain ⟨-, g, hg, hCg, hgcard⟩ := F60.gamma_pure cs χ C hC1
  have hCcard : C.card = Fintype.card B := by
    rw [hC2 g hg hCg]
    exact hgcard
  have hchain := F60.gamma_strongConn cs χ _ hF0 C hC1 hF0card hCcard
  clear hCcard hCg hg hgcard g hC1 hC2
  show DeltaFacet cs χ C
  induction hchain with
  | refl =>
    unfold DeltaFacet
    rw [hkw]
    exact hN3 1
  | tail _ hr ih =>
    first
      | exact deltaFacet_step cs χ hFC hRR hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2 ih
      | exact deltaFacet_step cs χ hFC hRR hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 (by convert hr.2.2.2.2 using 3) ih

end N1End

end HXT124
