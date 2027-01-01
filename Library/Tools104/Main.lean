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

namespace HXT104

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

private lemma right_length_dichotomy {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (r : B) :
    cs.length (w * cs.simple r) + 1 = cs.length w ∨
      cs.length (w * cs.simple r) = cs.length w + 1 := by
  rcases Classical.em (cs.IsRightDescent w r) with hd | hnd
  · exact Or.inl (cs.isRightDescent_iff.mp hd)
  · exact Or.inr (cs.not_isRightDescent_iff.mp hnd)

private lemma left_length_dichotomy {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (s : B) :
    cs.length (cs.simple s * w) + 1 = cs.length w ∨
      cs.length (cs.simple s * w) = cs.length w + 1 := by
  have hsinv : (cs.simple s)⁻¹ = cs.simple s :=
    inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self s)
  have hlen : cs.length (cs.simple s * w) = cs.length (w⁻¹ * cs.simple s) := by
    rw [← cs.length_inv (cs.simple s * w), mul_inv_rev, hsinv]
  rcases right_length_dichotomy cs w⁻¹ s with h | h
  · rw [← hlen, cs.length_inv] at h
    exact Or.inl h
  · rw [← hlen, cs.length_inv] at h
    exact Or.inr h

private lemma isRightDescent_of_lt {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {r : B}
    (h : cs.length (w * cs.simple r) < cs.length w) : cs.IsRightDescent w r := by
  by_contra hnd
  have heq := cs.not_isRightDescent_iff.mp hnd
  omega

private lemma isMinimalCosetRep_of_noRightDescent {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : NoRightDescent cs J w) : F2.CoxParabolic.IsMinimalCosetRep cs J w := by
  rw [F2.CoxParabolic.isMinimalCosetRep_iff]
  intro i hi hd
  have heq := cs.isRightDescent_iff.mp hd
  have hlt := hw i hi
  omega

private lemma forall_not_isLeftDescent_of_noLeftDescent {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {I : Set B} {w : W}
    (hw : NoLeftDescent cs I w) : ∀ i ∈ I, ¬ cs.IsLeftDescent w i := by
  intro i hi hd
  have heq := cs.isLeftDescent_iff.mp hd
  have hlt := hw i hi
  omega

section DCoset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- stripping a left descent keeps `W^J`.  If `z` has no right descent in `J` and
`l(s z) < l(z)`, then `s z` has no right descent in `J`.  Hand proof: otherwise `l(s z s') < l(s z)` for some
`s' ∈ J`, so `l(s z s') = l(z) - 2` while `l(z s') = l(z) + 1`; but `s z s'` and `z s'` differ by one letter
(`CoxeterSystem.length_simple_mul`), so their lengths differ by one: impossible. -/
theorem noRightDescent_simple_mul (cs : CoxeterSystem M W) (J : Set B) {z : W} (s : B)
    (hz : NoRightDescent cs J z) (hs : cs.length (cs.simple s * z) < cs.length z) :
    NoRightDescent cs J (cs.simple s * z) := by
  intro r hr
  have hzr_lt := hz r hr
  have hzr : cs.length (z * cs.simple r) = cs.length z + 1 := by
    rcases right_length_dichotomy cs z r with h | h <;> omega
  have hsz : cs.length (cs.simple s * z) + 1 = cs.length z := by
    rcases left_length_dichotomy cs z s with h | h <;> omega
  rcases right_length_dichotomy cs (cs.simple s * z) r with hszr | hszr
  · exfalso
    rw [mul_assoc] at hszr
    rcases left_length_dichotomy cs (z * cs.simple r) s with h | h <;> omega
  · omega

/-- if `y ∈ W^J`,
`l(s y) > l(y)`, `r ∈ J` and `l(s y r) < l(s y)`, then `s y r = y`.  Hand proof: let `ζ` be a reduced word of `y`
(`CoxeterSystem.exists_reduced_word`); `s :: ζ` is a reduced word of `s y` (its length `l(y) + 1 = l(s y)`). ζ).eraseIdx j)` for some `j ≤ |ζ|`.  If `j = 0` this is `π ζ = y`.  If `j = j' + 1`, then
`s y r = s π(ζ.eraseIdx j')`, so `y r = π(ζ.eraseIdx j')` has length `≤ |ζ| - 1 < l(y)`
(`CoxeterSystem.length_wordProd_le`), against `l(y) < l(y r)` (`y ∈ W^J`, `r ∈ J`). -/
theorem simple_mul_mul_simple_eq (cs : CoxeterSystem M W) (J : Set B) {y : W} (s r : B)
    (hy : NoRightDescent cs J y) (hs : cs.length y < cs.length (cs.simple s * y)) (hr : r ∈ J)
    (hsr : cs.length (cs.simple s * y * cs.simple r) < cs.length (cs.simple s * y)) :
    cs.simple s * y * cs.simple r = y := by
  obtain ⟨ζ, hζred, rfl⟩ := cs.exists_isReduced y
  have hy_len : cs.length (cs.wordProd ζ) = ζ.length := hζred.eq
  have hsy_len : cs.length (cs.simple s * cs.wordProd ζ) = cs.length (cs.wordProd ζ) + 1 := by
    rcases left_length_dichotomy cs (cs.wordProd ζ) s with h | h <;> omega
  have hsζ_prod : cs.wordProd (s :: ζ) = cs.simple s * cs.wordProd ζ := cs.wordProd_cons s ζ
  have hsζ_red : cs.IsReduced (s :: ζ) := by
    show cs.length (cs.wordProd (s :: ζ)) = (s :: ζ).length
    rw [hsζ_prod, hsy_len, hy_len, List.length_cons]
  have hdesc : cs.IsRightDescent (cs.wordProd (s :: ζ)) r := by
    rw [hsζ_prod]
    exact isRightDescent_of_lt cs hsr
  obtain ⟨j, hj, hje, -⟩ := F2.CoxParabolic.exchangeCondition_right cs hsζ_red hdesc
  rw [hsζ_prod] at hje
  cases j with
  | zero =>
    exact hje
  | succ j' =>
    exfalso
    rw [List.length_cons] at hj
    have hj' : j' < ζ.length := by omega
    have hcons : (s :: ζ).eraseIdx (j' + 1) = s :: ζ.eraseIdx j' := rfl
    rw [hcons, cs.wordProd_cons, mul_assoc] at hje
    have hyr : cs.wordProd ζ * cs.simple r = cs.wordProd (ζ.eraseIdx j') := mul_left_cancel hje
    have hle := cs.length_wordProd_le (ζ.eraseIdx j')
    have her := List.length_eraseIdx_add_one hj'
    have hyr_gt := hy r hr
    rw [hyr] at hyr_gt
    omega

/-- for `z ∈ W^J` and a word `ws` in the letters of `I`, `π(ws) z = u z v` with `u ∈ W_I`,
`v ∈ W_J` and `u z ∈ W^J` (so `(π(ws) z)^J = u z`).  No condition on `I`-descents of `z`.  Hand proof: induction
on `ws`.  `[]`: `u = v = 1`.  `s :: ws'` (`s ∈ I`): the induction gives `π(ws') z = u₁ z v₁` with `y := u₁ z ∈ W^J`,
so `π(s :: ws') z = (s y) v₁` (`CoxeterSystem.wordProd_cons`).  (A) `l(s y) < l(y)`: `s y ∈ W^J`
(`noRightDescent_simple_mul`); take `u = s u₁`, `v = v₁`.  (B) `l(s y) > l(y)` and `s y ∈ W^J`: the same `u, v`.
(C) `l(s y) > l(y)` and `l(s y r) < l(s y)` for some `r ∈ J` (lengths of `w` and `w s_r` differ:
`CoxeterSystem.length_mul_simple_ne`): `s y r = y` (`simple_mul_mul_simple_eq`), so `s y = y r`; take `u = u₁`,
`v = r v₁` (`r ∈ J`, so `s_r ∈ W_J`), and `u₁ z ∈ W^J` holds by induction.  (`s ∈ I` gives `s u₁ ∈ W_I`:
`parabolic` is a subgroup containing `cs.simple s`, `Subgroup.subset_closure`.) -/
theorem dcoset_walk (cs : CoxeterSystem M W) (I J : Set B) {z : W} (hz : NoRightDescent cs J z) :
    ∀ ws : List B, (∀ i ∈ ws, i ∈ I) → ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J,
      cs.wordProd ws * z = u * z * v ∧ NoRightDescent cs J (u * z) := by
  intro ws hws
  induction ws with
  | nil =>
    refine ⟨1, one_mem _, 1, one_mem _, ?_, ?_⟩
    · rw [cs.wordProd_nil, one_mul, mul_one]
    · rwa [one_mul]
  | cons s ws' ih =>
    have hsI : s ∈ I := hws s (by simp)
    have hws' : ∀ i ∈ ws', i ∈ I := fun i hi => hws i (List.mem_cons_of_mem s hi)
    obtain ⟨u₁, hu₁, v₁, hv₁, heq, hy⟩ := ih hws'
    have hs_mem : cs.simple s ∈ parabolic cs I := F2.CoxParabolic.simple_mem_parabolic cs hsI
    rcases left_length_dichotomy cs (u₁ * z) s with hlen | hlen
    · have hlt : cs.length (cs.simple s * (u₁ * z)) < cs.length (u₁ * z) := by omega
      have hsy := noRightDescent_simple_mul cs J s hy hlt
      refine ⟨cs.simple s * u₁, mul_mem hs_mem hu₁, v₁, hv₁, ?_, ?_⟩
      · rw [cs.wordProd_cons, mul_assoc, heq]
        simp only [mul_assoc]
      · simpa only [mul_assoc] using hsy
    · rcases Classical.em (NoRightDescent cs J (cs.simple s * (u₁ * z))) with hsy | hnsy
      · refine ⟨cs.simple s * u₁, mul_mem hs_mem hu₁, v₁, hv₁, ?_, ?_⟩
        · rw [cs.wordProd_cons, mul_assoc, heq]
          simp only [mul_assoc]
        · simpa only [mul_assoc] using hsy
      · have hex : ∃ r ∈ J, ¬ cs.length (cs.simple s * (u₁ * z)) <
            cs.length (cs.simple s * (u₁ * z) * cs.simple r) := by
          by_contra hall
          apply hnsy
          intro r hr
          by_contra hnot
          exact hall ⟨r, hr, hnot⟩
        obtain ⟨r, hrJ, hnot_lt⟩ := hex
        have hsr : cs.length (cs.simple s * (u₁ * z) * cs.simple r) <
            cs.length (cs.simple s * (u₁ * z)) := by
          rcases right_length_dichotomy cs (cs.simple s * (u₁ * z)) r with h | h <;> omega
        have hgt : cs.length (u₁ * z) < cs.length (cs.simple s * (u₁ * z)) := by omega
        have hsyr := simple_mul_mul_simple_eq cs J s r hy hgt hrJ hsr
        have hsy_eq : cs.simple s * (u₁ * z) = u₁ * z * cs.simple r := by
          have h := congrArg (· * cs.simple r) hsyr
          simpa only [cs.simple_mul_simple_cancel_right] using h
        have hr_mem : cs.simple r ∈ parabolic cs J := F2.CoxParabolic.simple_mem_parabolic cs hrJ
        refine ⟨u₁, hu₁, cs.simple r * v₁, mul_mem hr_mem hv₁, ?_, hy⟩
        calc
          cs.wordProd (s :: ws') * z
              = cs.simple s * (cs.wordProd ws' * z) := by rw [cs.wordProd_cons, mul_assoc]
          _ = cs.simple s * (u₁ * z * v₁) := by rw [heq]
          _ = cs.simple s * (u₁ * z) * v₁ := by rw [← mul_assoc (cs.simple s) (u₁ * z) v₁]
          _ = u₁ * z * cs.simple r * v₁ := by rw [hsy_eq]
          _ = u₁ * z * (cs.simple r * v₁) := by rw [mul_assoc (u₁ * z) (cs.simple r) v₁]

/-- for every Coxeter system).  Hand proof: let `z, z'` be in `^I W ∩ W^J` with
`z' = u z v`, `u ∈ W_I`, `v ∈ W_J`.  (2) The walk:
`u z = u' z v'` with `u' ∈ W_I`, `v' ∈ W_J`, `u' z ∈ W^J`; so `z' = (u' z)(v' v)`. `l(s_i u') = l(u') - 1`
(`CoxeterSystem.isRightDescent_inv_iff`, `isLeftDescent_iff`); then
`l(s_i z') = l(s_i u') + l(z) = l(z') - 1`, against `z' ∈ ^I W` at `i ∈ I`.  So `u' = 1` and `z' = z`. -/
theorem dcosetMinUnique (cs : CoxeterSystem M W) : DCosetMinUnique cs := by
  intro I J z z' hzL hzR hz'L hz'R ⟨u, huI, v, hvJ, hz'⟩
  obtain ⟨ws, hwsI, hws_prod⟩ := F2.CoxParabolic.exists_wordProd_eq_of_mem_parabolic cs huI
  obtain ⟨u', hu'I, v', hv'J, hwalk, hu'zR⟩ := dcoset_walk cs I J hzR ws hwsI
  rw [hws_prod] at hwalk
  have hz'2 : z' = u' * z * (v' * v) := by
    rw [hz', hwalk, mul_assoc (u' * z) v' v]
  obtain ⟨_, _, huniqR⟩ := F2.CoxParabolic.existsUnique_isMinimalCosetRep_mul cs J z'
  have hR1 := huniqR (z', 1)
    ⟨isMinimalCosetRep_of_noRightDescent cs hz'R, one_mem _, (mul_one z').symm⟩
  have hR2 := huniqR (u' * z, v' * v)
    ⟨isMinimalCosetRep_of_noRightDescent cs hu'zR, mul_mem hv'J hvJ, hz'2⟩
  have hz'_eq : z' = u' * z := congrArg Prod.fst (hR1.trans hR2.symm)
  obtain ⟨_, _, huniqL⟩ := F2.CoxParabolic.existsUnique_mem_parabolic_mul cs I z'
  have hL1 := huniqL (1, z')
    ⟨one_mem _, forall_not_isLeftDescent_of_noLeftDescent cs hz'L, (one_mul z').symm⟩
  have hL2 := huniqL (u', z)
    ⟨hu'I, forall_not_isLeftDescent_of_noLeftDescent cs hzL, hz'_eq⟩
  exact congrArg Prod.snd (hL2.trans hL1.symm)

end DCoset

end HXT104
