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

namespace HXT108

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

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

section BruhatLib

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (Bjorner-Brenti Def 2.1.1, one step of the Bruhat order): `x = y t` for a reflection `t` with
`ℓ(x) < ℓ(y)`. -/
def bruhatStep (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ x = y * t ∧ cs.length x < cs.length y

/-- the Bruhat order as the reflexive-transitive closure of `bruhatStep` (Bjorner-Brenti's `u ≤ w`). -/
def bruhatT (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen (bruhatStep cs)

/-- (Bjorner-Brenti Thm 2.2.2, subword => order): the product of ANY sublist of a reduced word
of `y` is below `y` in `bruhatT`. -/
def SubwordToChain (cs : CoxeterSystem M W) : Prop :=
  ∀ ws ws' : List B, cs.IsReduced ws → ws'.Sublist ws → bruhatT cs (cs.wordProd ws') (cs.wordProd ws)

/-- (Bjorner-Brenti Thm 2.2.2, order => subword, strong form): -/
def ChainToSubword (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatT cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `bruhatLE` does not depend on the reduced word): -/
def SubwordProperty (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `bruhatLE` is transitive. -/
def BruhatTrans (cs : CoxeterSystem M W) : Prop :=
  ∀ x y z : W, bruhatLE cs x y → bruhatLE cs y z → bruhatLE cs x z

end BruhatLib

section Proj

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem parabolic_eq_F2 {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) :
    parabolic cs J = F2.CoxParabolic.parabolic cs J := by
  rw [F16.Glue.parabolic_eq_F9, F9.Glue.parabolic_eq_F8, F8.Bridge.parabolic_eq_port]

theorem minimal_of_noRight {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) {z : W} (hz : NoRightDescent cs J z) :
    F2.CoxParabolic.IsMinimalCosetRep cs J z := by
  refine (F2.CoxParabolic.isMinimalCosetRep_iff cs).2 ?_
  intro i hi hdesc
  exact lt_asymm (hz i hi) hdesc

theorem noRight_of_minimal {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) {z : W}
    (hz : F2.CoxParabolic.IsMinimalCosetRep cs J z) : NoRightDescent cs J z := by
  intro i hi
  have hnot : ¬ cs.IsRightDescent z i :=
    ((F2.CoxParabolic.isMinimalCosetRep_iff cs).1 hz) i hi
  have hlen : cs.length (z * cs.simple i) = cs.length z + 1 :=
    (cs.not_isRightDescent_iff).1 hnot
  omega

/-- `projR cs J x` lies in `x W_J` and has no right descent in `J`.  Hand
proof: some `z ∈ x W_J` has no right descent in `J` (take `z ∈ x W_J` of least length: if `l(z s) < l(z)` with
`s ∈ J`, then `z s ∈ x W_J` is shorter; `parabolic` is a subgroup containing `cs.simple s`); then
`Classical.epsilon_spec`. -/
theorem projR_spec (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    (∃ v ∈ parabolic cs J, x = projR cs J x * v) ∧ NoRightDescent cs J (projR cs J x) := by
  have hp := parabolic_eq_F2 cs J
  obtain ⟨v, hv, hmin⟩ := F2.CoxParabolic.exists_isMinimalCosetRep cs J x
  have hmem : v⁻¹ ∈ parabolic cs J := by
    rw [hp]
    exact inv_mem hv
  have hmul : x = (x * v) * v⁻¹ := by
    rw [mul_assoc, mul_inv_cancel, mul_one]
  have hnd : NoRightDescent cs J (x * v) := noRight_of_minimal cs J hmin
  have hex : ∃ z, (∃ w ∈ parabolic cs J, x = z * w) ∧ NoRightDescent cs J z :=
    ⟨x * v, ⟨v⁻¹, hmem, hmul⟩, hnd⟩
  simpa [projR] using Classical.epsilon_spec hex

/-- an element `z` of `x W_J` without right descent in `J` is `x^J`.  Hand proof: no right descent in `J`; `¬ (a < b)` from `b < a`) and
`p.2 ∈ W_J`; -/
theorem projR_eq_of_mem (cs : CoxeterSystem M W) (J : Set B) {x z : W}
    (hz : ∃ v ∈ parabolic cs J, x = z * v) (hzJ : NoRightDescent cs J z) : projR cs J x = z := by
  obtain ⟨v, hv, hx⟩ := hz
  obtain ⟨v', hv', hx'⟩ := (projR_spec cs J x).1
  have hp := parabolic_eq_F2 cs J
  have hminz := minimal_of_noRight cs J hzJ
  have hminp := minimal_of_noRight cs J (projR_spec cs J x).2
  have huniq := F2.CoxParabolic.existsUnique_isMinimalCosetRep_mul cs J x
  have hzp : F2.CoxParabolic.IsMinimalCosetRep cs J z ∧
      v ∈ F2.CoxParabolic.parabolic cs J ∧ x = z * v :=
    ⟨hminz, by rw [← hp]; exact hv, hx⟩
  have hpp : F2.CoxParabolic.IsMinimalCosetRep cs J (projR cs J x) ∧
      v' ∈ F2.CoxParabolic.parabolic cs J ∧ x = projR cs J x * v' :=
    ⟨hminp, by rw [← hp]; exact hv', hx'⟩
  have heq : (projR cs J x, v') = (z, v) := by
    apply huniq.unique
    · exact hpp
    · exact hzp
  exact congrArg Prod.fst heq

/-- `x^J ≤ x`.  Hand proof: with reduced words `ζ` of `x^J` and `η` of `v`
(`CoxeterSystem.exists_isReduced`), `ζ ++ η` is a reduced word of `x` (`CoxeterSystem.wordProd_append`; its length
`ℓ(x^J) + ℓ(v) = ℓ(x)`), and `ζ <+ ζ ++ η` (`List.sublist_append_left`). -/
theorem projR_le (cs : CoxeterSystem M W) (J : Set B) (x : W) : bruhatLE cs (projR cs J x) x := by
  obtain ⟨v, hv, hx⟩ := (projR_spec cs J x).1
  have hp := parabolic_eq_F2 cs J
  have hmin := minimal_of_noRight cs J (projR_spec cs J x).2
  have hv2 : v ∈ F2.CoxParabolic.parabolic cs J := by rw [← hp]; exact hv
  have hlen := F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin hv2
  obtain ⟨ζ, hζ, hζp⟩ := cs.exists_isReduced (projR cs J x)
  obtain ⟨η, hη, hηp⟩ := cs.exists_isReduced v
  have hwx : cs.wordProd (ζ ++ η) = x := by
    rw [cs.wordProd_append, ← hζp, ← hηp]
    exact hx.symm
  have hred : cs.IsReduced (ζ ++ η) := by
    unfold CoxeterSystem.IsReduced
    rw [cs.wordProd_append, ← hζp, ← hηp, hlen, hζp, hηp, hζ.eq, hη.eq, List.length_append]
  exact ⟨ζ ++ η, ζ, hred, hwx, List.sublist_append_left ζ η, hζp.symm⟩

/--  Hand proof: let `x ≤ y`. `ζ ++ η` is a reduced word of `y`.  (3) `hSP`
gives `σ <+ ζ ++ η` with `π σ = x`; `σ = σ₁ ++ σ₂`, `σ₁ <+ ζ`, `σ₂ <+ η` (`List.sublist_append_iff`). `x = u₁ (π σ₂)` and, by
`projR_spec` at `u₁` and `projR_eq_of_mem`, `x^J = u₁^J`.  (5) `u₁ ≤ y^J` (the definition, with `ζ` and `σ₁`) and
`u₁^J ≤ u₁` (`projR_le`), so `x^J = u₁^J ≤ y^J` (`hTr`). -/
theorem projMono (cs : CoxeterSystem M W) (hSP : SubwordProperty cs) (hTr : BruhatTrans cs) : ProjMono cs := by
  intro J x y hxy
  obtain ⟨v, hv, hy⟩ := (projR_spec cs J y).1
  have hp := parabolic_eq_F2 cs J
  have hmin := minimal_of_noRight cs J (projR_spec cs J y).2
  have hv2 : v ∈ F2.CoxParabolic.parabolic cs J := by rw [← hp]; exact hv
  have hlen := F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin hv2
  obtain ⟨ζ, hζ, hζp⟩ := cs.exists_isReduced (projR cs J y)
  obtain ⟨η, hη, hηJ, hηp⟩ :=
    F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hv2
  have hηp' : v = cs.wordProd η := hηp.symm
  have hwy : cs.wordProd (ζ ++ η) = y := by
    rw [cs.wordProd_append, ← hζp, ← hηp']
    exact hy.symm
  have hred : cs.IsReduced (ζ ++ η) := by
    unfold CoxeterSystem.IsReduced
    rw [cs.wordProd_append, ← hζp, ← hηp', hlen, hζp, hηp', hζ.eq, hη.eq,
      List.length_append]
  obtain ⟨σ, hσsub, hσx⟩ := hSP x y hxy (ζ ++ η) hred hwy
  obtain ⟨σ1, σ2, rfl, hσ1, hσ2⟩ := List.sublist_append_iff.mp hσsub
  have hσ2J : ∀ i ∈ σ2, i ∈ J := fun i hi => hηJ i (hσ2.subset hi)
  have hmem : cs.wordProd σ2 ∈ parabolic cs J := by
    rw [hp]
    exact F2.CoxParabolic.wordProd_mem_parabolic cs hσ2J
  have hxuv : x = cs.wordProd σ1 * cs.wordProd σ2 := by
    rw [← hσx, cs.wordProd_append]
  obtain ⟨v1, hv1, hu1⟩ := (projR_spec cs J (cs.wordProd σ1)).1
  have hmem2 : v1 * cs.wordProd σ2 ∈ parabolic cs J := mul_mem hv1 hmem
  have hxfac : x = projR cs J (cs.wordProd σ1) * (v1 * cs.wordProd σ2) := by
    rw [← mul_assoc, ← hu1]
    exact hxuv
  have hproj :=
    projR_eq_of_mem cs J ⟨v1 * cs.wordProd σ2, hmem2, hxfac⟩
      (projR_spec cs J (cs.wordProd σ1)).2
  have hle1 : bruhatLE cs (cs.wordProd σ1) (projR cs J y) :=
    ⟨ζ, σ1, hζ, hζp.symm, hσ1, rfl⟩
  have hle0 : bruhatLE cs (projR cs J (cs.wordProd σ1)) (cs.wordProd σ1) :=
    projR_le cs J (cs.wordProd σ1)
  have hle := hTr (projR cs J (cs.wordProd σ1)) (cs.wordProd σ1) (projR cs J y) hle0 hle1
  simpa [← hproj] using hle

end Proj

end HXT108
