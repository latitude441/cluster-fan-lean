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

namespace HXT86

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

section Convex

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `projR cs J x` lies in `x W_J` and has no right descent in `J`.  Hand
proof: some `z ∈ x W_J` has no right descent in `J` (take `z ∈ x W_J` of least length: if `l(z s) < l(z)` with
`s ∈ J`, then `z s ∈ x W_J` is shorter; `parabolic` is a subgroup containing `cs.simple s`); then
`Classical.epsilon_spec`. -/
theorem projR_spec (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    (∃ v ∈ parabolic cs J, x = projR cs J x * v) ∧ NoRightDescent cs J (projR cs J x) := by
  classical
  have hex : ∃ z : W, (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z := by
    have hS : ∃ n, ∃ z : W, (∃ v ∈ parabolic cs J, x = z * v) ∧ cs.length z = n :=
      ⟨cs.length x, x, ⟨1, (parabolic cs J).one_mem, (mul_one x).symm⟩, rfl⟩
    obtain ⟨z, ⟨v, hv, hxz⟩, hzn⟩ := Nat.find_spec hS
    refine ⟨z, ⟨v, hv, hxz⟩, ?_⟩
    intro s hs
    rcases cs.length_mul_simple z s with h | h
    · omega
    · exfalso
      have hmem : cs.simple s ∈ parabolic cs J := Subgroup.subset_closure ⟨s, hs, rfl⟩
      have hle := Nat.find_min' hS ⟨z * cs.simple s, ⟨cs.simple s * v,
        (parabolic cs J).mul_mem hmem hv, by
          rw [hxz, mul_assoc, ← mul_assoc (cs.simple s), cs.simple_mul_simple_self, one_mul]⟩, rfl⟩
      omega
  exact Classical.epsilon_spec hex

/--  Hand proof: `x ≤ y` gives `l(x) ≤ |ws'| ≤ |ws| = l(y)`
(`CoxeterSystem.length_wordProd_le`, `List.Sublist.length_le`, `ws` reduced); with `y ≤ x` all are equal, so
`ws' = ws` (`List.Sublist.eq_of_length`) and `x = y`. -/
theorem bruhatLE_antisymm (cs : CoxeterSystem M W) {x y : W} (hxy : bruhatLE cs x y) (hyx : bruhatLE cs y x) :
    x = y := by
  obtain ⟨ws, ws', hred, hy, hsub, hx⟩ := hxy
  obtain ⟨vs, vs', hred2, hx2, hsub2, hy2⟩ := hyx
  have e1 : cs.length (cs.wordProd ws) = ws.length := hred
  have e2 : cs.length (cs.wordProd vs) = vs.length := hred2
  have l1 := cs.length_wordProd_le ws'
  have l2 := cs.length_wordProd_le vs'
  have s1 := hsub.length_le
  have s2 := hsub2.length_le
  rw [hy] at e1
  rw [hx] at l1
  rw [hx2] at e2
  rw [hy2] at l2
  have heq : ws' = ws := hsub.eq_of_length (by omega)
  rw [← hx, ← hy, heq]

/-- stripping a left descent keeps `W^J`.  If `z` has no right descent in `J` and
`l(s z) < l(z)`, then `s z` has no right descent in `J`.  Hand proof: otherwise `l(s z s') < l(s z)` for some
`s' ∈ J`, so `l(s z s') = l(z) - 2` while `l(z s') = l(z) + 1`; but `s z s'` and `z s'` differ by one letter
(`CoxeterSystem.length_simple_mul`), so their lengths differ by one: impossible. -/
theorem noRightDescent_simple_mul (cs : CoxeterSystem M W) (J : Set B) {z : W} (s : B)
    (hz : NoRightDescent cs J z) (hs : cs.length (cs.simple s * z) < cs.length z) :
    NoRightDescent cs J (cs.simple s * z) := by
  intro s' hs'
  have h1 := hz s' hs'
  rcases cs.length_simple_mul z s with h | h
  · omega
  rcases cs.length_mul_simple z s' with h2 | h2
  · rcases cs.length_mul_simple (cs.simple s * z) s' with h3 | h3
    · omega
    · rcases cs.length_simple_mul (z * cs.simple s') s with h4 | h4 <;>
        (rw [← mul_assoc] at h4; omega)
  · omega

theorem hx86_simple_mem (cs : CoxeterSystem M W) {J : Set B} {s : B} (hs : s ∈ J) :
    cs.simple s ∈ parabolic cs J :=
  Subgroup.subset_closure ⟨s, hs, rfl⟩

theorem hx86_dcoset_symm (cs : CoxeterSystem M W) {I J : Set B} {x y : W} (h : InDCoset cs I J x y) :
    InDCoset cs I J y x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  exact ⟨u⁻¹, inv_mem hu, v⁻¹, inv_mem hv, by group⟩

theorem hx86_dcoset_trans (cs : CoxeterSystem M W) {I J : Set B} {x y z : W} (h1 : InDCoset cs I J x y)
    (h2 : InDCoset cs I J y z) : InDCoset cs I J x z := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h1
  obtain ⟨u', hu', v', hv', rfl⟩ := h2
  exact ⟨u' * u, mul_mem hu' hu, v * v', mul_mem hv hv', by group⟩

theorem hx86_strip (cs : CoxeterSystem M W) (I J : Set B) :
    ∀ (n : ℕ) (w : W), cs.length w = n → NoRightDescent cs J w →
      ∃ w', (∃ u ∈ parabolic cs I, w' = u * w) ∧ NoLeftDescent cs I w' ∧ NoRightDescent cs J w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hwn hw
    by_cases hL : NoLeftDescent cs I w
    · exact ⟨w, ⟨1, one_mem _, (one_mul w).symm⟩, hL, hw⟩
    · simp only [NoLeftDescent, not_forall] at hL
      obtain ⟨s, hs, hlt⟩ := hL
      have hdesc : cs.length (cs.simple s * w) < cs.length w := by
        rcases cs.length_simple_mul w s with h | h <;> omega
      obtain ⟨w', ⟨u, hu, hw'⟩, h1, h2⟩ :=
        ih _ (by omega) _ rfl (noRightDescent_simple_mul cs J s hw hdesc)
      exact ⟨w', ⟨u * cs.simple s, mul_mem hu (hx86_simple_mem cs hs), by rw [hw', mul_assoc]⟩, h1, h2⟩

theorem hx86_mu_spec (cs : CoxeterSystem M W) (hUniq : DCosetMinUnique cs) (I J : Set B) (z : W) :
    InDCoset cs I J z ((projR cs I ((projR cs J z)⁻¹))⁻¹) ∧
    NoLeftDescent cs I ((projR cs I ((projR cs J z)⁻¹))⁻¹) ∧
    NoRightDescent cs J ((projR cs I ((projR cs J z)⁻¹))⁻¹) := by
  obtain ⟨v, hv, hz⟩ := (projR_spec cs J z).1
  have hwJ := (projR_spec cs J z).2
  generalize projR cs J z = w at hz hwJ ⊢
  obtain ⟨u, hu, hwi⟩ := (projR_spec cs I w⁻¹).1
  have hpI := (projR_spec cs I w⁻¹).2
  generalize projR cs I w⁻¹ = p at hwi hpI ⊢
  have hp : p = w⁻¹ * u⁻¹ := by rw [hwi]; group
  have hmuw : p⁻¹ = u * w := by rw [hp]; group
  have hL : NoLeftDescent cs I p⁻¹ := by
    intro s hs
    have h := hpI s hs
    rw [cs.length_inv, ← cs.length_inv (cs.simple s * p⁻¹), mul_inv_rev, inv_inv, cs.inv_simple]
    exact h
  obtain ⟨w', ⟨u', hu', hw'⟩, hL', hR'⟩ := hx86_strip cs I J _ w rfl hwJ
  have heq : w' = p⁻¹ := hUniq I ∅ w' p⁻¹ hL' (fun s hs => by simp at hs) hL (fun s hs => by simp at hs)
    ⟨u * u'⁻¹, mul_mem hu (inv_mem hu'), 1, one_mem _, by rw [hmuw, hw']; group⟩
  refine ⟨⟨u, hu, v⁻¹, inv_mem hv, ?_⟩, hL, heq ▸ hR'⟩
  rw [hmuw, hz]; group

theorem hx86_mu_mono (cs : CoxeterSystem M W) (hInv : BruhatInv cs) (hMono : ProjMono cs) (I J : Set B)
    {x y : W} (h : bruhatLE cs x y) :
    bruhatLE cs ((projR cs I ((projR cs J x)⁻¹))⁻¹) ((projR cs I ((projR cs J y)⁻¹))⁻¹) :=
  hInv _ _ (hMono I _ _ (hInv _ _ (hMono J _ _ h)))

/-- parabolic double cosets are convex in the Bruhat order.  If `a, b ∈ W_I x W_J` and
`a ≤ y ≤ b` then `y ∈ W_I x W_J`.  Hand proof: put `μ(z) := (projR cs I ((projR cs J z)⁻¹))⁻¹` (`^I(z^J)`: strip the
right descents in `J`, then the left descents in `I`).  `μ(z)` has no left
descent in `I` (`projR_spec`) and no right descent in `J`:  `μ(z) ∈ W_I z W_J`.  So `μ(a)`, `μ(b)` are
elements of `^I W ∩ W^J` in the double coset of `x`: m`; monotonicity gives
`m ≤ μ(y) ≤ m`, so `μ(y) = m` (`bruhatLE_antisymm`) and `y ∈ W_I m W_J = W_I x W_J`.  (No finiteness is used.) -/
theorem dcoset_convex (cs : CoxeterSystem M W) (hInv : BruhatInv cs) (hMono : ProjMono cs)
    (hUniq : DCosetMinUnique cs) (I J : Set B) {x a b y : W} (ha : InDCoset cs I J x a) (hb : InDCoset cs I J x b)
    (hay : bruhatLE cs a y) (hyb : bruhatLE cs y b) :
    InDCoset cs I J x y := by
  have hA := hx86_mu_spec cs hUniq I J a
  have hB := hx86_mu_spec cs hUniq I J b
  have hY := hx86_mu_spec cs hUniq I J y
  have hab := hUniq I J _ _ hA.2.1 hA.2.2 hB.2.1 hB.2.2
    (hx86_dcoset_trans cs (hx86_dcoset_symm cs hA.1)
      (hx86_dcoset_trans cs (hx86_dcoset_symm cs ha) (hx86_dcoset_trans cs hb hB.1)))
  have hy1 := hx86_mu_mono cs hInv hMono I J hay
  have hy2 := hx86_mu_mono cs hInv hMono I J hyb
  rw [← hab] at hy2
  have hyeq := bruhatLE_antisymm cs hy1 hy2
  refine hx86_dcoset_trans cs ha (hx86_dcoset_trans cs hA.1 ?_)
  rw [hyeq]
  exact hx86_dcoset_symm cs hY.1

end Convex

end HXT86
