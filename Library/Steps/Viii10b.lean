/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clspace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

namespace VIII10B

open F1 F16 F74 CLJUMP CLSTAB CLCHART
open FANCHAR (Lists lft time)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The vector `l` of weight type of the lift number `n` of the label `v`: `(-γ)^n (1 - γ)⁻¹ v`. -/
noncomputable def wt (χ : Bicolouring cs) (n : ℤ) (v : B →₀ ℝ) : B →₀ ℝ := lft χ n (xv χ v)

/-- The equations of a flip. The lists `a`, `a'` of the clusters `C = E ∪ {x}`, `C' = E ∪ {x'}` differ at `k`; the lift `p` of `x = a k` and the lift `q` of `x' = a' k` are chosen; the next lift of `x` is `p + 1`.
`m e`, `m' e` are the numbers in `l_x + l_x' = ∑ m_e l_e`, over the lifts of labels of `E` with `t_x < t_e < t_x'`, and in `l_x' + l_{sh x} = ∑ m'_e l_e`, over the lifts with `t_x' < t_e < t_{sh x}`; `m_e = 0` or
`m'_e = 0` for a label without a lift in the interval. The value at the index `k`, which is not in `E`, is `0`. -/
def IsExch (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (k : B) (p q : ℤ) (m m' : B → ℝ) : Prop :=
  m k = 0 ∧ m' k = 0 ∧ ∃ n n' : B → ℤ,
    (∀ e, m e ≠ 0 → time χ (a k) p < time χ (a e) (n e) ∧ time χ (a e) (n e) < time χ (a' k) q) ∧
    (∀ e, m' e ≠ 0 → time χ (a' k) q < time χ (a e) (n' e) ∧ time χ (a e) (n' e) < time χ (a k) (p + 1)) ∧
    wt χ p (a k) + wt χ q (a' k) = ∑ e, m e • wt χ (n e) (a e) ∧
    wt χ q (a' k) + wt χ (p + 1) (a k) = ∑ e, m' e • wt χ (n' e) (a e)

/-- The choice of lifts with `t_x < t_x' < t_x + h + 2`. -/
def IsLifts (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (k : B) (p q : ℤ) : Prop :=
  time χ (a k) p < time χ (a' k) q ∧ time χ (a' k) q < time χ (a k) p + ((χ.order : ℤ) + 2)

/-- `X` is the exchange matrix `B^C` of the cluster `C` with the list `a`: `B_xx = 0`, and `B_xe = m'_e - m_e` for the numbers of the flip of `C` at the label `x`. -/
def IsExMat (χ : Bicolouring cs) (a : B → B →₀ ℝ) (X : Matrix B B ℝ) : Prop :=
  ∀ k, X k k = 0 ∧ ∀ (a' : B → B →₀ ℝ) (p q : ℤ) (m m' : B → ℝ), IsFlipAt χ a a' k → IsLifts χ a a' k p q → IsExch χ a a' k p q m m' → ∀ e, e ≠ k → X k e = m' e - m e

/-- The space `𝒯`: the functions `φ ≥ 0` on the set of labels (the almost positive roots) whose support consists of pairwise compatible labels. -/
def TT (χ : Bicolouring cs) : Type :=
  {φ : aPos cs → ℝ // (∀ b, 0 ≤ φ b) ∧ ∀ b b' : aPos cs, φ b ≠ 0 → φ b' ≠ 0 → b ≠ b' → Compat χ (b : B →₀ ℝ) b'}

/-- `𝒯` has the topology of a subspace of the space of all functions on the labels. -/
instance (χ : Bicolouring cs) : TopologicalSpace (TT χ) := inferInstanceAs (TopologicalSpace {φ : aPos cs → ℝ // _})

/-- The number `G_ab` for the label with the index `i` in the list `a` of a cluster and the label `b`. -/
noncomputable def Gab (χ : Bicolouring cs) (a : B → B →₀ ℝ) (i : B) (b : aPos cs) : ℝ := CLSTAB.col cs χ a b i

/-- The tropical coordinates `q_C(φ)_a = ∑_b G_ab φ(b)`. -/
noncomputable def qC (χ : Bicolouring cs) (a : B → B →₀ ℝ) (φ : TT χ) : B → ℝ := fun i => ∑ b : aPos cs, Gab χ a i b * φ.1 b

/-- The list of the cluster `O` of the negative simple roots, with the nodes as index set. -/
noncomputable def OO (B : Type) : B → B →₀ ℝ := fun i => -simpleRoot i

end Defs

/-- A cluster `C` is given by a list `a` of its labels, with the nodes as index set.
(G) The numbers `G_ab` of the tropical coordinates are the coefficients of the root of each lift `b` (time `T`) in the lifts of `C` with times in `[T - h, T + 1]`.
(B) Each label of a cluster has exactly one flip; lifts with `t_x < t_x' < t_x + h + 2` exist, and for each choice the numbers `m_e`, `m'_e` of the two equations exist and are unique; the exchange matrix `B^C`
exists and is unique. (R) `B^C` and `q_C` depend on the cluster, not on the numbering of the list.
Lemma 10.3: for the exchange matrix `X = B^C`, (1) `X` is skew-symmetric; (mm) `m'_e = max(B_xe, 0)` and `m_e = max(-B_xe, 0)`; (2) for a flip at the index `k` the matrix of `C'` is given by the four cases of the
mutation rule (the bijection `ϱ` is the identity of the indices); (3) for the cluster `O` of the negative simple roots `B_ik = Γ_ik` and `B_ki = -Γ_ik` for `i` white and `k` black, and all other entries are `0`; here
`Γ_ik = -⟨α_i, α_k⟩ = 2 cos(π/m_ik)`.
Lemma 10.4: for each exchange graph `A` that belongs to `W` (the matrix at the vertex `s₀` is `B^O` under the bijection `e`), there is a homeomorphism `Θ` from `𝒯` to the tropical cluster space `A.X` whose chart at `s₀`
is `q_O`, and `(Θ φ, Θ ψ)` is in the cluster stability space exactly if for some cluster `C` and all `a ∈ C`, `q_C(ψ)_a > 0`, or `q_C(ψ)_a = 0` and `q_C(φ)_a > 0`.
(E) The sentence before Lemma 10.4: the clusters are the vertices of an exchange graph `A`; the edges at a cluster are its labels, the end of the edge of `x` is the flip at `x`, the edge bijection is `ϱ`, the matrices
are the `B^C`, and the transition maps are `q_C' ∘ q_C⁻¹`. By (3) it belongs to `W`.

Source. Lemma 3.14 of the paper on the doubled cluster fan, a step towards its Proposition 3.15 and towards the flips
in Example 13.6; Lemmas 2.19, 3.1, 3.3 and 7.1 and a step towards Proposition 2.20 of the paper on its geometry.

Hand proof. (Coefficients) For a cluster C the vectors l_z, z in a window [T-h, T+1] of C, form a basis, so the
coefficients G_ab of the expansion of l_b exist and are unique. (Flips) Each label x of a cluster has exactly one
other label x' that completes the remaining labels to a cluster. The lifts can be chosen in one way with t_x < t_x' <
t_x + h + 2. Expanding l_x + l_x' in the remaining labels whose lifts lie strictly between, or on the other side,
gives the two exchange relations with coefficients m_e and m'_e; these are unique because the vectors are independent.
They define the exchange matrix B. (Lemma 3.3) B is skew-symmetric, by the invariance of the form. The coefficients
are the positive and negative parts of the entries: m'_e = max(B_xe, 0) and m_e = max(-B_xe, 0). Comparing the
expansions before and after a flip gives the mutation rule for B, and the initial cluster has the matrix of the
coloured diagram. All data are independent of the numbering of the labels. (Lemma 7.1) The maps q_C from the tropical
space of the cluster graph to the chart of C are homeomorphisms. Put Theta = (chart of the initial cluster)^-1
composed with q_O. The formula for a flip agrees with the change of charts, so by induction along flips Theta agrees
with each cluster chart. (Cluster graph) With these matrices the graph of clusters and flips is an exchange graph in
the sense of the paper.

Fidelity. The exchange relations are stated with the vectors l; for the vectors d apply 1 - gamma, since d = (1 -
gamma) l. That m_e and m'_e are nonnegative follows from the formula with the maximum. The bounds 2 <= t_x' - t_x <= h
of Lemma 3.14 are not a separate clause; the statement has the strict bounds 0 and h + 2. Proposition 3.15, the
relation in the space H, is not stated here. For Example 13.6 only the general facts on flips are given.
-/
def UNIT_VIII10B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    -- (G)
    (∀ a : B → B →₀ ℝ, Lists χ a → ∀ (b : aPos cs) (r : ℤ) (n : B → ℤ),
      (∀ i, time χ (b : B →₀ ℝ) r - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ (b : B →₀ ℝ) r + 1) →
      ∀ g : B → ℝ, lft χ r (b : B →₀ ℝ) = ∑ i, g i • lft χ (n i) (a i) ↔ g = fun i => Gab χ a i b) ∧
    -- (B)
    (∀ a : B → B →₀ ℝ, Lists χ a → (∃! X, IsExMat χ a X) ∧ ∀ k, (∃! a', IsFlipAt χ a a' k) ∧ ∀ a', IsFlipAt χ a a' k →
      (∃ p q, IsLifts χ a a' k p q) ∧ ∀ p q, IsLifts χ a a' k p q → ∃! mm : (B → ℝ) × (B → ℝ), IsExch χ a a' k p q mm.1 mm.2) ∧
    -- (R)
    (∀ (a : B → B →₀ ℝ) (e : B ≃ B), Lists χ a → (∀ X, IsExMat χ a X → IsExMat χ (a ∘ e) (X.submatrix e e)) ∧ ∀ φ i, qC χ (a ∘ e) φ i = qC χ a φ (e i)) ∧
    -- Lemma 10.3 (1), (mm), (2)
    (∀ (a : B → B →₀ ℝ) (X : Matrix B B ℝ), Lists χ a → IsExMat χ a X →
      (∀ i j, X i j = -X j i) ∧
      (∀ (a' : B → B →₀ ℝ) (k : B) (p q : ℤ) (m m' : B → ℝ), IsFlipAt χ a a' k → IsLifts χ a a' k p q → IsExch χ a a' k p q m m' → ∀ e, e ≠ k → m' e = max (X k e) 0 ∧ m e = max (-X k e) 0) ∧
      ∀ (a' : B → B →₀ ℝ) (k : B) (X' : Matrix B B ℝ), IsFlipAt χ a a' k → IsExMat χ a' X' → ∀ i j,
        X' i j = if k = i ∨ k = j then -X i j
          else if 0 ≤ X i k ∧ 0 ≤ X k j then X i j + X i k * X k j
          else if X i k ≤ 0 ∧ X k j ≤ 0 then X i j - X i k * X k j
          else X i j) ∧
    -- Lemma 10.3 (3)
    (Lists χ (OO B) ∧ ∀ X, IsExMat χ (OO B) X →
      (∀ i k, χ.colour i = false → χ.colour k = true → X i k = 2 * Real.cos (Real.pi / M i k) ∧ X k i = -(2 * Real.cos (Real.pi / M i k))) ∧ ∀ i j, χ.colour i = χ.colour j → X i j = 0) ∧
    -- Lemma 10.4
    (∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (X : Matrix B B ℝ), IsExMat χ (OO B) X → (∀ i j, A.v s₀ (e i) (e j) = X i j) →
      ∃ Θ : TT χ ≃ₜ A.X, (∀ φ i, (Θ φ).1 s₀ (e i) = qC χ (OO B) φ i) ∧
        ∀ φ ψ, (Θ φ, Θ ψ) ∈ A.S ↔ ∃ a, Lists χ a ∧ ∀ i, 0 < qC χ a ψ i ∨ qC χ a ψ i = 0 ∧ 0 < qC χ a φ i) ∧
    -- (E)
    ∃ (A : TropAtlas) (cl : A.V ≃ {C : Finset (B →₀ ℝ) // IsCluster χ C}) (lab : ∀ s, A.I s ≃ {y // y ∈ (cl s).1}),
      ∀ (s : A.V) (a : B → B →₀ ℝ) (f : B ≃ A.I s), Lists χ a → (∀ i, (lab s (f i) : B →₀ ℝ) = a i) →
        (∀ X, IsExMat χ a X → ∀ i j, A.v s (f i) (f j) = X i j) ∧
        (∀ (a' : B → B →₀ ℝ) (k : B), IsFlipAt χ a a' k → (cl (A.tgt s (f k))).1 = Finset.univ.image a' ∧ ∀ i, (lab _ (A.ρ s (f k) (f i)) : B →₀ ℝ) = a' i) ∧
        ∀ (t : A.V) (a' : B → B →₀ ℝ) (f' : B ≃ A.I t), Lists χ a' → (∀ i, (lab t (f' i) : B →₀ ℝ) = a' i) →
          ∀ (φ : TT χ) (i : B), A.φ s t (fun x => qC χ a φ (f.symm x)) (f' i) = qC χ a' φ i

end VIII10B

namespace VIII10B

open F1 F16 F74 CLJUMP CLSTAB CLCHART
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Frames
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "γ" => χ.prod true * χ.prod false

theorem lft_add (m n : ℤ) (v : B →₀ ℝ) : lft χ (m + n) v = lft χ m (lft χ n v) := by
  unfold lft
  rw [map_smul, ← CLJUMP.mul_ap, ← zpow_add, smul_smul, ← zpow_add₀ (by norm_num)]

theorem lft_sum (m : ℤ) (g : B → ℝ) (v : B → B →₀ ℝ) : lft χ m (∑ i, g i • v i) = ∑ i, g i • lft χ m (v i) := by
  have := map_sum (FANFLIP.lf cs χ m) (fun i => g i • v i) Finset.univ
  simp only [map_smul] at this
  exact this

theorem lft_neg_one (v : B →₀ ℝ) : lft χ (-1) v = -σ (γ)⁻¹ v := by
  unfold lft; rw [zpow_neg_one, zpow_neg_one]; norm_num

theorem eul_lft (N : ℤ) (x y : B →₀ ℝ) : L73W.eul cs χ (lft χ N x) (lft χ N y) = L73W.eul cs χ x y := by
  unfold lft
  rw [map_smul, map_smul, LinearMap.smul_apply, L73W.eul_cox_zpow, smul_smul, ← mul_zpow]
  norm_num

/-- the weight and the root of a lift: `(1 - γ)` maps the first to the second -/
theorem X_lft (m : ℤ) (v : B →₀ ℝ) : X cs χ (lft χ m v) = lft χ m (xv χ v) := by
  have h : ∀ u : B →₀ ℝ, X cs χ (u - σ (γ) u) = u := fun u => (F44.Bridge.xv_eq_iff cs χ _ _).2 rfl
  have h1 := h (lft χ m (xv χ v))
  rwa [FANFLIP.lft_sub] at h1

theorem X_sum (g : B → ℝ) (v : B → B →₀ ℝ) : X cs χ (∑ i, g i • v i) = ∑ i, g i • X cs χ (v i) := by
  rw [map_sum]; simp only [map_smul]

theorem hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity

theorem lift_uniq {v : B →₀ ℝ} {m n s : ℤ} (h1 : s ≤ time χ v m) (h2 : time χ v m ≤ s + χ.order + 1) (h3 : s ≤ time χ v n) (h4 : time χ v n ≤ s + χ.order + 1) : m = n := by
  unfold time at *
  have := hL cs χ
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h <;> nlinarith

theorem lift_ex (v : B →₀ ℝ) (s : ℤ) : ∃ n : ℤ, s ≤ time χ v n ∧ time χ v n ≤ s + χ.order + 1 := by
  have h0 := hL cs χ
  refine ⟨(s + χ.order + 1 - levIdx χ v) / ((χ.order : ℤ) + 2), ?_, ?_⟩ <;> unfold time
  · have := Int.lt_ediv_add_one_mul_self (s + χ.order + 1 - levIdx χ v) h0
    linarith
  · have := Int.ediv_mul_le (s + χ.order + 1 - levIdx χ v) h0.ne'
    linarith

include hM in
theorem mem_lifted {v : B →₀ ℝ} (hv : v ∈ aPos cs) (m : ℤ) : lft χ m v ∈ L73W.liftedAt cs χ (time χ v m) := by
  have hE := L73W.eulerFrame cs χ hM
  obtain ⟨hp, hl⟩ := HXT41.levIdx_spec cs hM χ hv
  have h0 := L73W.lev_lifted cs χ hM _ v hl hp
  induction m using Int.induction_on with
  | zero => rw [CLJUMP.lft_zero]; exact L73W.lifted_cast cs χ (by unfold time; ring) h0
  | succ n ih =>
    rw [FANFLIP.lft_succ]
    exact L73W.lifted_cast cs χ (by unfold time; ring) (hE.up _ _ ih)
  | pred n ih =>
    have h1 := L73W.liftedAt_zpow cs χ (hE.neg' _ _ ih) (-1)
    rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, lft_add, lft_neg_one]
    rw [zpow_neg_one, map_neg] at h1
    exact L73W.lifted_cast cs χ (by unfold time; ring) h1

include hM in
/-- the lifts of a cluster in one window form a frame, and its exchange matrix does not depend on the window -/
theorem frame_gen {a : B → B →₀ ℝ} (ha : Lists χ a) (n : B → ℤ) (s : ℤ) (h0 : ∀ i, s ≤ time χ (a i) (n i)) (h1 : ∀ i, time χ (a i) (n i) ≤ s + χ.order + 1) :
    L73EF.Frame (L73W.eul cs χ) (χ.order : ℤ) (L73W.liftedAt cs χ) (fun i => lft χ (n i) (a i)) (fun i => time χ (a i) (n i)) ∧
      L73EF.exch (L73W.eul cs χ) (fun i => lft χ (n i) (a i)) = L73W.clExch cs χ a := by
  have hp := hL cs χ
  obtain ⟨N, θ, hN, hθ⟩ : ∃ (N : ℤ) (θ : ℕ), s + χ.order + 1 = θ + N * ((χ.order : ℤ) + 2) ∧ (θ : ℤ) ≤ χ.order + 1 := by
    have e1 := Int.emod_nonneg (s + χ.order + 1) hp.ne'
    have e2 := Int.emod_lt_of_pos (s + χ.order + 1) hp
    have e3 := Int.emod_add_mul_ediv (s + χ.order + 1) ((χ.order : ℤ) + 2)
    refine ⟨(s + χ.order + 1) / ((χ.order : ℤ) + 2), ((s + χ.order + 1) % ((χ.order : ℤ) + 2)).toNat, ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg e1]
    · linarith
    · omega
  have key : ∀ i, lft χ (n i) (a i) = lft χ N (F79.winLift χ θ (a i)) ∧ time χ (a i) (n i) = L73W.winTime χ θ (a i) + N * ((χ.order : ℤ) + 2) := fun i => by
    have hs := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha i)).1
    have h0 := h0 i; have h1 := h1 i
    unfold time at h0 h1 ⊢
    unfold F79.winLift L73W.winTime
    have hs' : (levIdx χ (a i) : ℤ) ≤ χ.order + 1 := by exact_mod_cast hs
    have hs0 : (0 : ℤ) ≤ levIdx χ (a i) := by positivity
    obtain ⟨d, hd⟩ : ∃ d, d = n i - N := ⟨_, rfl⟩
    have hn : n i = N + d := by omega
    rw [hn] at h0 h1 ⊢
    by_cases hc : levIdx χ (a i) ≤ θ
    · have hc' : (levIdx χ (a i) : ℤ) ≤ θ := by exact_mod_cast hc
      have hd0 : d = 0 := by
        rcases lt_trichotomy d 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      rw [ite_eq_left hc, ite_eq_left hc, hd0, add_zero]; exact ⟨rfl, rfl⟩
    · have hc' : (θ : ℤ) < levIdx χ (a i) := by exact_mod_cast not_le.1 hc
      have hd0 : d = -1 := by
        rcases lt_trichotomy d (-1) with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      rw [ite_eq_right hc, ite_eq_right hc, hd0, lft_add, lft_neg_one]; exact ⟨rfl, by ring⟩
  have hf := L73W.frame_of_cluster cs χ hM θ (isEnum cs χ ha)
  constructor
  · refine ⟨fun i => mem_lifted cs χ hM (mem_ap cs χ ha i) _, fun i j hij hle => ?_, fun i j => by have := h0 i; have := h1 j; omega, fun x => ?_⟩
    · have hle : time χ (a i) (n i) ≤ time χ (a j) (n j) := hle
      show L73W.eul cs χ (lft χ (n i) (a i)) (lft χ (n j) (a j)) = 0
      rw [(key i).2, (key j).2] at hle
      rw [(key i).1, (key j).1, eul_lft]
      exact hf.tri i j hij (show L73W.winTime χ θ (a i) ≤ L73W.winTime χ θ (a j) by linarith)
    · obtain ⟨b, hb⟩ := hf.span (lft χ (-N) x)
      refine ⟨b, ?_⟩
      have := congrArg (lft χ N) hb
      rw [← lft_add, add_neg_cancel, CLJUMP.lft_zero, lft_sum] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [(key i).1]
  · rw [← L73W.exch_window cs χ hM θ (isEnum cs χ ha)]
    have : L73EF.gram (L73W.eul cs χ) (fun i => lft χ (n i) (a i)) = L73EF.gram (L73W.eul cs χ) (fun i => F79.winLift χ θ (a i)) := by
      ext i j
      show L73W.eul cs χ (lft χ (n i) (a i)) (lft χ (n j) (a j)) = L73W.eul cs χ (F79.winLift χ θ (a i)) (F79.winLift χ θ (a j))
      rw [(key i).1, (key j).1, eul_lft]
    unfold L73EF.exch
    rw [this]

/-- the two frames of a flip -/
theorem two_frames {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + ((χ.order : ℤ) + 2)) :
    ∃ N N' : B → ℤ, N k = p ∧ N' k = q ∧ (∀ i, i ≠ k → N' i = N i) ∧ (∀ i, time χ (a k) p ≤ time χ (a i) (N i)) ∧ (∀ i, time χ (a i) (N i) ≤ time χ (a k) p + χ.order + 1) ∧
      (∀ i, time χ (a k) p ≤ time χ (a' i) (N' i)) ∧ ∀ i, time χ (a' i) (N' i) ≤ time χ (a k) p + χ.order + 1 := by
  choose N hN hN' using fun i => lift_ex cs χ (a i) (time χ (a k) p)
  have hk : N k = p := lift_uniq cs χ (hN k) (hN' k) le_rfl (by omega)
  refine ⟨N, Function.update N k q, hk, by simp, fun i hi => by simp [hi], hN, hN', fun i => ?_, fun i => ?_⟩ <;>
  · by_cases hi : i = k
    · subst hi; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hi, hf.2.2.1 i hi]; first | exact hN i | exact hN' i

include hM in
/-- the printed equation has a solution with the times in the open interval -/
theorem half_ex {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + ((χ.order : ℤ) + 2)) :
    ∃ (m : B → ℝ) (n : B → ℤ), m k = 0 ∧ (∀ e, m e ≠ 0 → time χ (a k) p < time χ (a e) (n e) ∧ time χ (a e) (n e) < time χ (a' k) q) ∧
      lft χ p (a k) + lft χ q (a' k) = ∑ e, m e • lft χ (n e) (a e) := by
  obtain ⟨N, N', e1, e2, e3, w1, w2, w3, w4⟩ := two_frames cs χ hf h1 h2
  obtain ⟨F1, -⟩ := frame_gen cs χ hM hf.1 N _ w1 w2
  obtain ⟨F2, -⟩ := frame_gen cs χ hM hf.2.1 N' _ w3 w4
  obtain ⟨b, hb⟩ := F1.span (lft χ (N' k) (a' k))
  obtain ⟨g1, -, g3⟩ := L73EF.flip_rel (k := k) (L73W.eulerFrame cs χ hM) F1 F2 (fun i hi => by simp only [e3 i hi, hf.2.2.1 i hi, and_self]) (by simp only [e1, e2]; exact h1)
    (by simp only [e1, e2]; omega) b hb
  refine ⟨fun i => if i = k then 0 else b i, N, ite_eq_left rfl, fun e he => ?_, ?_⟩
  · by_cases hek : e = k
    · exact absurd (ite_eq_left hek) he
    · dsimp only at he; rw [ite_eq_right hek] at he
      have := (g3 e hek).2 he
      simpa only [e1, e2] using this
  · rw [← e2, hb, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), g1, e1, neg_one_smul, add_neg_cancel_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    beta_reduce
    rw [ite_eq_left rfl, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun e he => by rw [ite_eq_right (Finset.ne_of_mem_erase he)]

include hM in
/-- each solution of the printed equation has the entries of the exchange matrix as its values -/
theorem half_val {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + ((χ.order : ℤ) + 2))
    {m : B → ℝ} {n : B → ℤ} (h0 : m k = 0) (ht : ∀ e, m e ≠ 0 → time χ (a k) p < time χ (a e) (n e) ∧ time χ (a e) (n e) < time χ (a' k) q)
    (he : lft χ p (a k) + lft χ q (a' k) = ∑ e, m e • lft χ (n e) (a e)) : ∀ e, e ≠ k → m e = max (-L73W.clExch cs χ a e k) 0 := by
  obtain ⟨N, N', e1, e2, e3, w1, w2, w3, w4⟩ := two_frames cs χ hf h1 h2
  obtain ⟨F1, hB⟩ := frame_gen cs χ hM hf.1 N _ w1 w2
  obtain ⟨F2, -⟩ := frame_gen cs χ hM hf.2.1 N' _ w3 w4
  have hb : lft χ (N' k) (a' k) = ∑ i, (if i = k then (-1 : ℝ) else m i) • lft χ (N i) (a i) := by
    rw [e2, eq_sub_of_add_eq' he, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h0, zero_smul, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl, e1, neg_one_smul,
      sub_eq_neg_add]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase he)]
    by_cases hz : m e = 0
    · rw [hz, zero_smul, zero_smul]
    · obtain ⟨t1, t2⟩ := ht e hz
      rw [lift_uniq cs χ t1.le (by omega) (w1 e) (w2 e)]
  intro e hek
  have := L73EF.flip_coeff (k := k) (L73W.eulerFrame cs χ hM) F1 F2 (fun i hi => by simp only [e3 i hi, hf.2.2.1 i hi, and_self]) (by simp only [e1, e2]; exact h1)
    (by simp only [e1, e2]; omega) _ hb e hek
  rwa [ite_eq_right hek, hB] at this

end Frames
end VIII10B

namespace VIII10B
open F1 F16 F74 CLJUMP CLSTAB CLCHART
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Matrix
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

include hM in
/-- an equation of weights is an equation of roots -/
theorem wt_iff {p q : ℤ} {u v : B →₀ ℝ} {a : B → B →₀ ℝ} {m : B → ℝ} {n : B → ℤ} :
    wt χ p u + wt χ q v = ∑ e, m e • wt χ (n e) (a e) ↔ lft χ p u + lft χ q v = ∑ e, m e • lft χ (n e) (a e) := by
  have h : X cs χ (lft χ p u + lft χ q v) = wt χ p u + wt χ q v := by rw [map_add, X_lft, X_lft]; rfl
  have h' : X cs χ (∑ e, m e • lft χ (n e) (a e)) = ∑ e, m e • wt χ (n e) (a e) := by
    rw [X_sum]; exact Finset.sum_congr rfl fun e _ => by rw [X_lft]; rfl
  rw [← h, ← h']
  exact ⟨fun e => X_inj cs χ hM e, fun e => by rw [e]⟩

theorem lifts_symm {a a' : B → B →₀ ℝ} {k : B} {p q : ℤ} (h : IsLifts χ a a' k p q) : IsLifts χ a' a k q (p + 1) := by
  unfold IsLifts time at *; constructor <;> linarith [h.1, h.2]

include hM in
/-- the numbers of the printed equations are the positive and the negative part of the row -/
theorem exch_val {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (hl : IsLifts χ a a' k p q) {m m' : B → ℝ} (h : IsExch χ a a' k p q m m') (e : B) (he : e ≠ k) :
    m' e = max (L73W.clExch cs χ a e k) 0 ∧ m e = max (-L73W.clExch cs χ a e k) 0 := by
  obtain ⟨h0, h0', n, n', t, t', w, w'⟩ := h
  have hs := lifts_symm cs χ hl
  constructor
  · have h1 := half_val cs χ hM (flip_symm cs χ hf) hs.1 hs.2 (m := m') (n := n') h0' (fun e he => ?_) ?_ e he
    · rw [h1, (L73W.cluster_flip cs χ hM (isEnum cs χ hf.1) (isEnum cs χ hf.2.1) k hf.2.2.1 hf.2.2.2).1 e k, ite_eq_left (Or.inr rfl), neg_neg]
    · have hek : e ≠ k := fun h => he (h ▸ h0')
      rw [hf.2.2.1 e hek]; exact t' e he
    · rw [(wt_iff cs χ hM).1 w']
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hek : e = k
      · rw [hek, h0', zero_smul, zero_smul]
      · rw [hf.2.2.1 e hek]
  · exact half_val cs χ hM hf hl.1 hl.2 h0 t ((wt_iff cs χ hM).1 w) e he

include hM in
theorem exch_ex {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (hl : IsLifts χ a a' k p q) : ∃! mm : (B → ℝ) × (B → ℝ), IsExch χ a a' k p q mm.1 mm.2 := by
  have hs := lifts_symm cs χ hl
  obtain ⟨m, n, h1, h2, h3⟩ := half_ex cs χ hM hf hl.1 hl.2
  obtain ⟨m', n', h1', h2', h3'⟩ := half_ex cs χ hM (flip_symm cs χ hf) hs.1 hs.2
  have hE : IsExch χ a a' k p q m m' := by
    refine ⟨h1, h1', n, n', h2, fun e he => ?_, (wt_iff cs χ hM).2 h3, (wt_iff cs χ hM).2 ?_⟩
    · have hek : e ≠ k := fun h => he (h ▸ h1')
      rw [← hf.2.2.1 e hek]; exact h2' e he
    · rw [h3']
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hek : e = k
      · rw [hek, h1', zero_smul, zero_smul]
      · rw [hf.2.2.1 e hek]
  refine ⟨(m, m'), hE, fun ⟨u, u'⟩ hu => ?_⟩
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> by_cases hek : e = k
  · subst hek; exact hu.1.trans h1.symm
  · exact (exch_val cs χ hM hf hl hu e hek).2.trans (exch_val cs χ hM hf hl hE e hek).2.symm
  · subst hek; exact hu.2.1.trans h1'.symm
  · exact (exch_val cs χ hM hf hl hu e hek).1.trans (exch_val cs χ hM hf hl hE e hek).1.symm

include hM in
theorem lifts_ex0 {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) : ∃ q, IsLifts χ a a' k 0 q := by
  have h := lev_ne cs χ hM hf
  have h1 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ hf.1 k)).1
  have h2 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ hf.2.1 k)).1
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨0, by unfold time; omega, by unfold time; omega⟩
  · exact ⟨1, by unfold time; omega, by unfold time; omega⟩

include hM in
theorem lifts_ex {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) : ∃ p q, IsLifts χ a a' k p q := ⟨0, lifts_ex0 cs χ hM hf⟩

include hM in
/-- a label of a cluster has only one flip -/
theorem flip_uniq {a a' a'' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hf' : IsFlipAt χ a a'' k) : a' = a'' := by
  have hp := hL cs χ
  obtain ⟨q, hl⟩ := lifts_ex0 cs χ hM hf
  obtain ⟨q', hl'⟩ := lifts_ex0 cs χ hM hf'
  choose N hN hN' using fun i => lift_ex cs χ (a i) (time χ (a k) 0)
  have main : ∀ {c : B → B →₀ ℝ} {r : ℤ}, IsFlipAt χ a c k → IsLifts χ a c k 0 r →
      lft χ 0 (a k) + lft χ r (c k) = ∑ e, (if e = k then 0 else max (-L73W.clExch cs χ a e k) 0) • lft χ (N e) (a e) := fun {c r} hc hr => by
    obtain ⟨m, n, h1, h2, h3⟩ := half_ex cs χ hM hc hr.1 hr.2
    have h4 := half_val cs χ hM hc hr.1 hr.2 h1 h2 h3
    rw [h3]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hek : e = k
    · rw [ite_eq_left hek, hek, h1, zero_smul, zero_smul]
    · rw [ite_eq_right hek, ← h4 e hek]
      by_cases hz : m e = 0
      · rw [hz, zero_smul, zero_smul]
      · have := h2 e hz
        have := hr.2
        rw [lift_uniq cs χ (h2 e hz).1.le (by omega) (hN e) (hN' e)]
  have hv : lft χ q (a' k) = lft χ q' (a'' k) := add_left_cancel ((main hf hl).trans (main hf' hl').symm)
  have hE := L73W.eulerFrame cs χ hM
  have m1 := mem_lifted cs χ hM (mem_ap cs χ hf.2.1 k) q
  have m2 := mem_lifted cs χ hM (mem_ap cs χ hf'.2.1 k) q'
  have h1 := hE.self _ _ m1
  have ht : time χ (a' k) q = time χ (a'' k) q' := by
    have b1 := hl.1; have b2 := hl.2; have b3 := hl'.1; have b4 := hl'.2
    rcases lt_trichotomy (time χ (a' k) q) (time χ (a'' k) q') with h | h | h
    · have := hE.nonpos _ _ _ _ m1 m2 h.le (by omega) (by omega)
      rw [← hv] at this; linarith
    · exact h
    · have := hE.nonpos _ _ _ _ m2 m1 h.le (by omega) (by omega)
      rw [← hv] at this; linarith
  have hq : q = q' := by
    have e1 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ hf.2.1 k)).1
    have e2 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ hf'.2.1 k)).1
    have e1' : (levIdx χ (a' k) : ℤ) ≤ χ.order + 1 := by exact_mod_cast e1
    have e2' : (levIdx χ (a'' k) : ℤ) ≤ χ.order + 1 := by exact_mod_cast e2
    have e3 : (0 : ℤ) ≤ levIdx χ (a' k) := by positivity
    have e4 : (0 : ℤ) ≤ levIdx χ (a'' k) := by positivity
    unfold time at ht
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
  have hk : a' k = a'' k := by
    have := congrArg (lft χ (-q)) hv
    rwa [← hq, ← lft_add, ← lft_add, neg_add_cancel, CLJUMP.lft_zero, CLJUMP.lft_zero] at this
  funext i
  by_cases hi : i = k
  · rw [hi, hk]
  · rw [hf.2.2.1 i hi, hf'.2.2.1 i hi]

include hM in
/-- the coefficients `G_ab` for all lifts -/
theorem Gab_iff {a : B → B →₀ ℝ} (ha : Lists χ a) (b : aPos cs) (m' : ℤ) (n : B → ℤ)
    (hn : ∀ i, time χ (b : B →₀ ℝ) m' - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ (b : B →₀ ℝ) m' + 1) (g : B → ℝ) :
    lft χ m' b = ∑ i, g i • lft χ (n i) (a i) ↔ g = fun i => Gab χ a i b := by
  have hface : ({(b : B →₀ ℝ)} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨fun y hy => by rw [Finset.mem_singleton.1 hy]; exact b.2, fun y hy z hz hyz => ?_⟩
    exact absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hyz
  obtain ⟨l, hl, hbl⟩ := list_of_face cs χ hface
  obtain ⟨j, hj⟩ := hbl b (Finset.mem_singleton_self _)
  obtain ⟨G, hG⟩ := window cs χ hM ha hl
  have hGj := hG j
  rw [hj] at hGj
  have hcol : ∀ i, G i j = Gab χ a i b := fun i => by rw [col_win cs χ hM ha hl hG, hj]; rfl
  have hnum : ∀ i, m' + num χ (a i) (b : B →₀ ℝ) = n i := fun i => by
    have e1 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha i)).1
    have e2 := (HXT41.levIdx_spec cs hM χ b.2).1
    have hw : time χ (b : B →₀ ℝ) 0 - χ.order ≤ time χ (a i) (num χ (a i) (b : B →₀ ℝ)) ∧ time χ (a i) (num χ (a i) (b : B →₀ ℝ)) ≤ time χ (b : B →₀ ℝ) 0 + 1 := by
      unfold time num; split_ifs <;> constructor <;> omega
    refine lift_uniq cs χ (v := a i) (s := time χ (b : B →₀ ℝ) m' - χ.order) ?_ ?_ (hn i).1 (by linarith [(hn i).2])
    · have := hw.1; unfold time at this ⊢; linarith
    · have := hw.2; unfold time at this ⊢; linarith
  have hE : lft χ m' b = ∑ i, Gab χ a i b • lft χ (n i) (a i) := by
    have := congrArg (lft χ m') hGj
    rw [lft_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [← lft_add, hnum, hcol]
  constructor
  · intro h
    exact L73EF.coord_unique (L73W.eulerFrame cs χ hM) (frame_gen cs χ hM ha n _ (fun i => (hn i).1) (fun i => by linarith [(hn i).2])).1 _ _ (h.symm.trans hE)
  · rintro rfl; exact hE

include hM in
theorem exMat_iff {a : B → B →₀ ℝ} (ha : Lists χ a) (X : Matrix B B ℝ) : IsExMat χ a X ↔ X = fun i j => L73W.clExch cs χ a j i := by
  constructor
  · intro h
    funext k e
    by_cases he : e = k
    · rw [he, (h k).1]; exact (L73EF.exch_self _ _).symm
    · obtain ⟨a', hf⟩ := flip_exists cs χ hM ha k
      obtain ⟨p, q, hl⟩ := lifts_ex cs χ hM hf
      obtain ⟨⟨m, m'⟩, hE, -⟩ := exch_ex cs χ hM hf hl
      obtain ⟨h1, h2⟩ : m' e = _ ∧ m e = _ := exch_val cs χ hM hf hl hE e he
      rw [(h k).2 a' p q m m' hf hl hE e he, h1, h2]
      rcases le_total 0 (L73W.clExch cs χ a e k) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  · rintro rfl k
    refine ⟨L73EF.exch_self _ _, fun a' p q m m' hf hl hE e he => ?_⟩
    obtain ⟨h1, h2⟩ := exch_val cs χ hM hf hl hE e he
    rw [h1, h2]
    rcases le_total 0 (L73W.clExch cs χ a e k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

theorem clExch_perm (a : B → B →₀ ℝ) (e : B ≃ B) (i j : B) : L73W.clExch cs χ (a ∘ e) i j = L73W.clExch cs χ a (e i) (e j) := by
  unfold L73W.clExch L73EF.exch
  have : L73EF.gram (L73W.eul cs χ) (a ∘ e) = (L73EF.gram (L73W.eul cs χ) a).submatrix e e := rfl
  rw [this, Matrix.inv_submatrix_equiv]; rfl

end Matrix

section Space
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- a point of `𝒯` as a formal combination of labels -/
noncomputable def toF (φ : TT χ) : (B →₀ ℝ) →₀ ℝ := ∑ b : aPos cs, Finsupp.single (b : B →₀ ℝ) (φ.1 b)

theorem toF_apply (φ : TT χ) (b : aPos cs) : toF cs χ φ b = φ.1 b := by
  unfold toF
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; rw [Finsupp.single_apply, ite_eq_right fun h => hc (Subtype.ext h)]
  · simp

theorem toF_out (φ : TT χ) {y : B →₀ ℝ} (hy : y ∉ aPos cs) : toF cs χ φ y = 0 := by
  unfold toF
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun c _ => by rw [Finsupp.single_apply, ite_eq_right fun h : (c : B →₀ ℝ) = y => hy (h ▸ c.2)]

theorem Q_toF (a : B → B →₀ ℝ) (φ : TT χ) : Q cs χ a (toF cs χ φ) = qC χ a φ := by
  funext i
  unfold toF Q qC Gab
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem toF_trop (φ : TT χ) : Trop cs χ (toF cs χ φ) := by
  classical
  have hmem : ∀ y, toF cs χ φ y ≠ 0 → y ∈ aPos cs := fun y hy => by by_contra hc; exact hy (toF_out cs χ φ hc)
  have hface : (toF cs χ φ).support ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨fun y hy => hmem y (Finsupp.mem_support_iff.1 hy), fun y hy z hz hyz => ?_⟩
    have hy := Finsupp.mem_support_iff.1 hy
    have hz := Finsupp.mem_support_iff.1 hz
    have e1 := toF_apply cs χ φ ⟨y, hmem y hy⟩
    have e2 := toF_apply cs χ φ ⟨z, hmem z hz⟩
    exact φ.2.2 ⟨y, hmem y hy⟩ ⟨z, hmem z hz⟩ (e1 ▸ hy) (e2 ▸ hz) fun h => hyz (congrArg Subtype.val h)
  obtain ⟨b, hb, h⟩ := list_of_face cs χ hface
  refine ⟨fun y => ?_, b, hb, fun y hy => h y (Finsupp.mem_support_iff.2 hy)⟩
  by_cases hy : y ∈ aPos cs
  · exact (toF_apply cs χ φ ⟨y, hy⟩).symm ▸ φ.2.1 _
  · rw [toF_out cs χ φ hy]

/-- the point of `𝒯` of a formal combination -/
noncomputable def ofF (ψ : (B →₀ ℝ) →₀ ℝ) (h : Trop cs χ ψ) : TT χ := ⟨fun b => ψ b, fun b => h.1 b, fun b b' hb hb' hne => by
  obtain ⟨-, a, ha, hs⟩ := h
  obtain ⟨i, hi⟩ := hs _ hb
  obtain ⟨j, hj⟩ := hs _ hb'
  rw [← hi, ← hj]
  exact L73W.IsEnum.compat (isEnum cs χ ha) fun hij => hne (Subtype.ext (by rw [← hi, ← hj, hij]))⟩

theorem toF_ofF (ψ : (B →₀ ℝ) →₀ ℝ) (h : Trop cs χ ψ) : toF cs χ (ofF cs χ ψ h) = ψ := by
  ext y
  by_cases hy : y ∈ aPos cs
  · exact toF_apply cs χ _ ⟨y, hy⟩
  · rw [toF_out cs χ _ hy]
    by_contra hc
    obtain ⟨-, a, ha, hs⟩ := h
    obtain ⟨i, rfl⟩ := hs y fun h => hc h.symm
    exact hy (mem_ap cs χ ha i)

include hM in
theorem qC_bij {a : B → B →₀ ℝ} (ha : Lists χ a) : Function.Bijective (qC χ a) := by
  obtain ⟨h1, h2⟩ := bij cs χ hM ha
  refine ⟨fun φ ψ h => ?_, fun t => ?_⟩
  · have := h1 _ _ (toF_trop cs χ φ) (toF_trop cs χ ψ) (by rw [Q_toF, Q_toF, h])
    exact Subtype.ext (funext fun b => by rw [← toF_apply, ← toF_apply, this])
  · obtain ⟨ψ, hψ, h⟩ := h2 t
    exact ⟨ofF cs χ ψ hψ, by rw [← Q_toF, toF_ofF, h]⟩

theorem qC_cont (a : B → B →₀ ℝ) : Continuous (qC χ a) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun b _ => continuous_const.mul ?_
  exact (continuous_apply b).comp continuous_subtype_val

/-- the linear map of the coordinates on the cone of the cluster `b` -/
noncomputable def coL (a b : B → B →₀ ℝ) : (B → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun x := Q cs χ a (vec b x)
  map_add' x y := by funext i; simp only [Q_vec, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp only [Q_vec, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

include hM in
theorem coL_inj {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : Function.Injective (coL cs χ a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x h
  have h : Q cs χ a (vec b x) = 0 := h
  have h1 : vec b x = vec b x⁺ - vec b x⁻ := by
    unfold vec
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finsupp.single_sub, ← Pi.sub_apply, posPart_sub_negPart]
  rw [h1, map_sub, sub_eq_zero] at h
  have h2 := (bij cs χ hM ha).1 _ _ (trop_vec cs χ hb (x := x⁺) fun j => posPart_nonneg x j) (trop_vec cs χ hb (x := x⁻) fun j => negPart_nonneg x j) h
  rw [← posPart_sub_negPart x]
  funext j
  have := DFunLike.congr_fun h2 (b j)
  rw [vec_apply hb.1, vec_apply hb.1] at this
  rw [Pi.sub_apply, this, sub_self]; rfl

include hM in
theorem qC_closed {a : B → B →₀ ℝ} (ha : Lists χ a) : IsClosedMap (qC χ a) := by
  classical
  intro Z hZ
  let J : Type := {b : B → aPos cs // Lists χ fun i => (b i : B →₀ ℝ)}
  let e : (B → aPos cs) → TT χ → (B → ℝ) := fun b φ i => φ.1 (b i)
  -- the part of `Z` on the cone of `b`, in the coordinates of this cone
  let P : J → Set (B → ℝ) := fun b => {x | ∃ φ ∈ Z, toF cs χ φ = vec (fun i => (b.1 i : B →₀ ℝ)) x}
  have hP : ∀ b, IsClosed (P b) := fun b => by
    let g : (B → ℝ) → aPos cs → ℝ := fun x c => vec (fun i => (b.1 i : B →₀ ℝ)) x c
    have hg : Continuous g := continuous_pi fun c => by
      have : (fun x => g x c) = fun x => ∑ j, if (b.1 j : B →₀ ℝ) = c then x j else 0 := funext fun x => by
        show vec _ x c = _
        unfold vec; rw [Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun j _ => Finsupp.single_apply
      rw [this]
      exact continuous_finsetSum _ fun j _ => by split_ifs <;> fun_prop
    obtain ⟨Z', hZ', rfl⟩ := isClosed_induced_iff.1 hZ
    have : P b = {x | ∀ i, 0 ≤ x i} ∩ g ⁻¹' Z' := by
      ext x
      constructor
      · rintro ⟨φ, hφ, h⟩
        have hgx : g x = φ.1 := funext fun c => by show vec _ x c = _; rw [← h, toF_apply]
        refine ⟨fun i => ?_, by rw [Set.mem_preimage, hgx]; exact hφ⟩
        have := φ.2.1 (b.1 i)
        rwa [← toF_apply, h, vec_apply b.2.1] at this
      · rintro ⟨h0, h1⟩
        exact ⟨ofF cs χ _ (trop_vec cs χ b.2 h0), h1, toF_ofF cs χ _ _⟩
    rw [this]
    refine IsClosed.inter ?_ (hZ'.preimage hg)
    exact isClosed_Ici (a := (0 : B → ℝ))
  have hU : qC χ a '' Z = ⋃ b : J, coL cs χ a (fun i => (b.1 i : B →₀ ℝ)) '' P b := by
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨-, b, hb, hs⟩ := toF_trop cs χ φ
      refine ⟨⟨fun i => ⟨b i, mem_ap cs χ hb i⟩, hb⟩, fun j => toF cs χ φ (b j), ⟨φ, hφ, eq_vec hb.1 hs⟩, ?_⟩
      show Q cs χ a (vec b fun j => toF cs χ φ (b j)) = _
      rw [← eq_vec hb.1 hs, Q_toF]
    · rintro ⟨b, x, ⟨φ, hφ, h⟩, rfl⟩
      exact ⟨φ, hφ, by rw [← Q_toF, h]; rfl⟩
  rw [hU]
  have : Finite J := inferInstanceAs (Finite {b : B → aPos cs // _})
  refine isClosed_iUnion_of_finite fun b => ?_
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (coL_inj cs χ hM ha b.2))).isClosedMap _ (hP b)

/-- the tropical coordinates of each cluster are a homeomorphism -/
noncomputable def qH {a : B → B →₀ ℝ} (hM : IsIrreducible M) (ha : Lists χ a) : TT χ ≃ₜ (B → ℝ) :=
  (Equiv.ofBijective _ (qC_bij cs χ hM ha)).toHomeomorphOfContinuousClosed (qC_cont cs χ a) (qC_closed cs χ hM ha)

theorem qH_apply {a : B → B →₀ ℝ} (hM : IsIrreducible M) (ha : Lists χ a) (φ : TT χ) : qH cs χ hM ha φ = qC χ a φ := rfl

/-- the chart of an exchange graph at a vertex, with the labels of a list -/
def chartE (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) : A.X ≃ₜ (B → ℝ) := (chartH A s₀).trans (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm)

theorem chartE_apply (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (x : A.X) (i : B) : chartE A s₀ e x i = x.1 s₀ (e i) := by
  show (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm) (x.1 s₀) i = _
  have := Equiv.piCongrLeft_apply_apply (P := fun _ : B => ℝ) e.symm (x.1 s₀) (e i)
  rw [Equiv.symm_apply_apply] at this
  exact this

include hM in
theorem atlas (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (hA : ∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) :
    ∃ Θ : TT χ ≃ₜ A.X, (∀ φ i, (Θ φ).1 s₀ (e i) = qC χ (OO B) φ i) ∧
      ∀ φ ψ, (Θ φ, Θ ψ) ∈ A.S ↔ ∃ a, Lists χ a ∧ ∀ i, 0 < qC χ a ψ i ∨ qC χ a ψ i = 0 ∧ 0 < qC χ a φ i := by
  let Θ : TT χ ≃ₜ A.X := (qH cs χ hM (lists_O cs χ)).trans (chartE A s₀ e).symm
  have h1 : ∀ φ i, (Θ φ).1 s₀ (e i) = qC χ (OO B) φ i := fun φ i => by
    rw [← chartE_apply]
    exact congrFun ((chartE A s₀ e).apply_symm_apply _) i
  refine ⟨Θ, h1, fun φ ψ => ?_⟩
  rw [(atlas_S A e hA).2]
  have h2 : ∀ φ, (fun i => (Θ φ).1 s₀ (e i)) = Q cs χ O (toF cs χ φ) := fun φ => by
    rw [Q_toF]; exact funext (h1 φ)
  simp only [h2]
  rw [mem_S cs χ hM (toF_trop cs χ φ) (toF_trop cs χ ψ)]
  simp only [Q_toF]

/-! ### the clusters are the vertices of an exchange graph -/

/-- the labels of a list of the cluster `C`, as an equivalence -/
noncomputable def eqv {a : B → B →₀ ℝ} (ha : Lists χ a) {C : Finset (B →₀ ℝ)} (h : Finset.univ.image a = C) : B ≃ {y // y ∈ C} :=
  Equiv.ofBijective (fun i => ⟨a i, h ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩) ⟨fun i j hij => ha.1 (congrArg Subtype.val hij), fun ⟨y, hy⟩ => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h.symm ▸ hy)
    exact ⟨i, Subtype.ext hi⟩⟩

theorem eqv_apply {a : B → B →₀ ℝ} (ha : Lists χ a) {C : Finset (B →₀ ℝ)} (h : Finset.univ.image a = C) (i : B) : ((eqv cs χ ha h i : {y // y ∈ C}) : B →₀ ℝ) = a i := rfl

theorem qC_perm {a : B → B →₀ ℝ} (hM : IsIrreducible M) (ha : Lists χ a) (e : B ≃ B) (φ : TT χ) (i : B) : qC χ (a ∘ e) φ i = qC χ a φ (e i) := by
  rw [← Q_toF, ← Q_toF, Q_perm cs χ hM ha]

theorem flip_perm {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (e : B ≃ B) : IsFlipAt χ (a ∘ e) (a' ∘ e) (e.symm k) :=
  ⟨lists_perm cs χ hf.1 e, lists_perm cs χ hf.2.1 e, fun i hi => hf.2.2.1 (e i) fun h => hi (by rw [← h, Equiv.symm_apply_apply]), by simpa using hf.2.2.2⟩

theorem image_perm (a : B → B →₀ ℝ) (e : B ≃ B) : Finset.univ.image (a ∘ e) = Finset.univ.image a := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

set_option maxHeartbeats 1600000 in
include hM in
/-- the clusters are the vertices of an exchange graph -/
theorem cluster_graph : ∃ (A : TropAtlas) (cl : A.V ≃ {C : Finset (B →₀ ℝ) // IsCluster χ C}) (lab : ∀ s, A.I s ≃ {y // y ∈ (cl s).1}),
    ∀ (s : A.V) (a : B → B →₀ ℝ) (f : B ≃ A.I s), Lists χ a → (∀ i, (lab s (f i) : B →₀ ℝ) = a i) →
      (∀ i j, A.v s (f i) (f j) = L73W.clExch cs χ a j i) ∧
      (∀ (a' : B → B →₀ ℝ) (k : B), IsFlipAt χ a a' k → (cl (A.tgt s (f k))).1 = Finset.univ.image a' ∧ ∀ i, (lab _ (A.ρ s (f k) (f i)) : B →₀ ℝ) = a' i) ∧
      ∀ (t : A.V) (a' : B → B →₀ ℝ) (f' : B ≃ A.I t), Lists χ a' → (∀ i, (lab t (f' i) : B →₀ ℝ) = a' i) →
        ∀ (φ : TT χ) (i : B), A.φ s t (fun x => qC χ a φ (f.symm x)) (f' i) = qC χ a' φ i := by
  classical
  choose L hL hLi using fun C : {C : Finset (B →₀ ℝ) // IsCluster χ C} => list_of_cluster cs χ C.2
  let E : ∀ C : {C : Finset (B →₀ ℝ) // IsCluster χ C}, B ≃ {y // y ∈ C.1} := fun C => eqv cs χ (hL C) (hLi C)
  choose fl hfl using fun (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (k : B) => flip_exists cs χ hM (hL C) k
  let tg : ∀ C : {C : Finset (B →₀ ℝ) // IsCluster χ C}, {y // y ∈ C.1} → {C : Finset (B →₀ ℝ) // IsCluster χ C} := fun C x => ⟨Finset.univ.image (fl C ((E C).symm x)), (hfl C _).2.1.2⟩
  -- a list of a cluster is a renumbering of the chosen list
  have key : ∀ (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (a : B → B →₀ ℝ) (f : B ≃ {y // y ∈ C.1}), (∀ i, (f i : B →₀ ℝ) = a i) → a = L C ∘ (f.trans (E C).symm) := fun C a f h => by
    funext i
    have : E C ((E C).symm (f i)) = f i := (E C).apply_symm_apply _
    have h2 : L C ((E C).symm (f i)) = f i := congrArg Subtype.val this
    rw [Function.comp, Equiv.trans_apply, h2, h]
  have hv : ∀ (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (a : B → B →₀ ℝ) (f : B ≃ {y // y ∈ C.1}), (∀ i, (f i : B →₀ ℝ) = a i) → ∀ i j,
      L73W.clExch cs χ (L C) ((E C).symm (f j)) ((E C).symm (f i)) = L73W.clExch cs χ a j i := fun C a f h i j => by
    conv_rhs => rw [key C a f h]
    rw [clExch_perm]; rfl
  have hq : ∀ (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (a : B → B →₀ ℝ) (f : B ≃ {y // y ∈ C.1}), (∀ i, (f i : B →₀ ℝ) = a i) → ∀ φ i,
      qC χ a φ i = qC χ (L C) φ ((E C).symm (f i)) := fun C a f h φ i => by
    conv_lhs => rw [key C a f h]
    rw [qC_perm cs χ hM (hL C)]; rfl
  -- the flips of an arbitrary list
  have hfl' : ∀ (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (a a' : B → B →₀ ℝ) (f : B ≃ {y // y ∈ C.1}) (k : B), (∀ i, (f i : B →₀ ℝ) = a i) → IsFlipAt χ a a' k →
      a' = fl C ((E C).symm (f k)) ∘ (f.trans (E C).symm) := fun C a a' f k h hf => by
    have h1 := flip_perm cs χ (hfl C ((E C).symm (f k))) (f.trans (E C).symm)
    rw [← key C a f h, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
    exact flip_uniq cs χ hM hf h1
  let rh : ∀ (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (x : {y // y ∈ C.1}), {y // y ∈ C.1} ≃ {y // y ∈ (tg C x).1} := fun C x =>
    (E C).symm.trans (eqv cs χ (hfl C ((E C).symm x)).2.1 rfl)
  let ph : ∀ C D : {C : Finset (B →₀ ℝ) // IsCluster χ C}, ({y // y ∈ C.1} → ℝ) → {y // y ∈ D.1} → ℝ := fun C D u y =>
    qC χ (L D) ((qH cs χ hM (hL C)).symm fun i => u (E C i)) ((E D).symm y)
  have hback : ∀ (C : {C : Finset (B →₀ ℝ) // IsCluster χ C}) (u : B → ℝ), qC χ (L C) ((qH cs χ hM (hL C)).symm u) = u := fun C u => (qH cs χ hM (hL C)).apply_symm_apply u
  let A : TropAtlas :=
    { V := {C : Finset (B →₀ ℝ) // IsCluster χ C}
      I := fun C => {y // y ∈ C.1}
      dec := fun C => inferInstance
      v := fun C x y => L73W.clExch cs χ (L C) ((E C).symm y) ((E C).symm x)
      tgt := tg
      ρ := rh
      φ := ph
      φ_self := fun C u => by
        funext y
        show qC χ (L C) _ _ = _
        rw [hback, Equiv.apply_symm_apply]
      φ_comp := fun C D D' u => by
        funext y
        show qC χ (L D') ((qH cs χ hM (hL D)).symm fun i => qC χ (L D) _ ((E D).symm (E D i))) _ = qC χ (L D') _ _
        simp only [Equiv.symm_apply_apply]
        have h3 : ∀ x : TT χ, (qH cs χ hM (hL D)).symm (fun i => qC χ (L D) x i) = x := fun x => (qH cs χ hM (hL D)).symm_apply_apply x
        rw [h3]
      mut_v := fun C x y z => by
        obtain ⟨k, rfl⟩ := (E C).surjective x
        obtain ⟨i, rfl⟩ := (E C).surjective y
        obtain ⟨j, rfl⟩ := (E C).surjective z
        have h1 := hv (tg C (E C k)) (fl C ((E C).symm (E C k))) (eqv cs χ (hfl C ((E C).symm (E C k))).2.1 rfl) (fun i => rfl) i j
        have h2 : ∀ i, rh C (E C k) (E C i) = eqv cs χ (hfl C ((E C).symm (E C k))).2.1 rfl i := fun i => by
          exact congrArg (eqv cs χ (hfl C ((E C).symm (E C k))).2.1 rfl) ((E C).symm_apply_apply i)
        rw [h2, h2]
        refine h1.trans ?_
        rw [mut_exch cs χ hM (hfl C ((E C).symm (E C k)))]
        rw [Equiv.symm_apply_apply]
        exact (mutM_congr (E C) (fun i j => by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]) k i j).symm
      mut_φ := fun C x u y => by
        obtain ⟨k, rfl⟩ := (E C).surjective x
        obtain ⟨j, rfl⟩ := (E C).surjective y
        have h2 : rh C (E C k) (E C j) = eqv cs χ (hfl C ((E C).symm (E C k))).2.1 rfl j := by
          exact congrArg (eqv cs χ (hfl C ((E C).symm (E C k))).2.1 rfl) ((E C).symm_apply_apply j)
        rw [h2]
        have h1 := hq (tg C (E C k)) (fl C ((E C).symm (E C k))) (eqv cs χ (hfl C ((E C).symm (E C k))).2.1 rfl) (fun i => rfl) ((qH cs χ hM (hL C)).symm fun i => u (E C i)) j
        refine h1.symm.trans ?_
        rw [← Q_toF, mut_Q cs χ hM (hfl C ((E C).symm (E C k))) (toF_trop cs χ _), Q_toF, hback, Equiv.symm_apply_apply]
        exact (mutT_congr (E C) (fun i j => by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]) k (fun i => rfl) j).symm
      conn := fun C D => by
        obtain ⟨w, d, hp, hd⟩ := L73W.enum_path cs χ (isEnum cs χ (hL C)) D.2
        have : ∀ (w : List B) (d : B → B →₀ ℝ), L73SC.FlipPath (L73W.EnumFlip cs χ) (L C) w d → ∃ h : IsCluster χ (Finset.univ.image d), Lists χ d ∧
            Relation.ReflTransGen (fun a b => ∃ i, tg a i = b) C ⟨Finset.univ.image d, h⟩ := fun w d hp => by
          induction hp with
          | nil =>
            refine ⟨(hL C).2, hL C, ?_⟩
            rw [show (⟨Finset.univ.image (L C), (hL C).2⟩ : {C : Finset (B →₀ ℝ) // IsCluster χ C}) = C from Subtype.ext (hLi C)]
          | @snoc w b k c _ h ih =>
            obtain ⟨hb, hbl, hr⟩ := ih
            have hf : IsFlipAt χ b c k := ⟨hbl, ⟨h.2.1.1, h.2.1.2⟩, h.2.2.1, h.2.2.2⟩
            refine ⟨hf.2.1.2, hf.2.1, hr.tail ⟨eqv cs χ hbl rfl k, Subtype.ext ?_⟩⟩
            show Finset.univ.image (fl _ _) = Finset.univ.image c
            rw [hfl' ⟨_, hb⟩ b c (eqv cs χ hbl rfl) k (fun i => rfl) hf, image_perm]
        obtain ⟨h, -, hr⟩ := this w d hp
        rwa [show (⟨Finset.univ.image d, h⟩ : {C : Finset (B →₀ ℝ) // IsCluster χ C}) = D from Subtype.ext hd] at hr }
  refine ⟨A, Equiv.refl _, fun s => Equiv.refl _, fun C a f ha h => ⟨hv C a f h, fun a' k hf => ?_, fun D a' f' ha' h' φ i => ?_⟩⟩
  · have h1 := hfl' C a a' f k h hf
    constructor
    · show Finset.univ.image (fl C ((E C).symm (f k))) = _
      rw [h1, image_perm]
    · intro i
      rw [h1]; rfl
  · show qC χ (L D) ((qH cs χ hM (hL C)).symm fun i => qC χ a φ (f.symm (E C i))) ((E D).symm (f' i)) = _
    rw [hq D a' f' h' φ i]
    congr 1
    congr 1
    refine (Homeomorph.symm_apply_eq _).2 (funext fun i => ?_)
    rw [hq C a f h, Equiv.apply_symm_apply, Equiv.symm_apply_apply]; rfl

end Space
end VIII10B

namespace VIII10B
open F1 F16 F74 CLJUMP CLSTAB CLCHART
open FANCHAR (Lists lft time)

theorem unitProof_VIII10B : UNIT_VIII10B := by
  intro B W _ _ M _ _ cs hM χ
  have hX := fun {a : B → B →₀ ℝ} (ha : Lists χ a) (X : Matrix B B ℝ) => exMat_iff cs χ hM ha X
  refine ⟨fun a ha b r n hn g => Gab_iff cs χ hM ha b r n hn g, fun a ha => ⟨⟨_, (hX ha _).2 rfl, fun Y hY => (hX ha Y).1 hY⟩, fun k => ⟨?_, fun a' hf => ⟨lifts_ex cs χ hM hf, fun p q hl => exch_ex cs χ hM hf hl⟩⟩⟩,
    fun a e ha => ⟨fun X h => ?_, fun φ i => qC_perm cs χ hM ha e φ i⟩, fun a X ha h => ⟨fun i j => ?_, fun a' k p q m m' hf hl hE e he => ?_, fun a' k X' hf h' i j => ?_⟩,
    ⟨lists_O cs χ, fun X h => ⟨fun i k hi hk => ?_, fun i j hij => ?_⟩⟩, fun A s₀ e X h hA => atlas cs χ hM A s₀ e fun i j => ?_, ?_⟩
  · obtain ⟨a', hf⟩ := flip_exists cs χ hM ha k
    exact ⟨a', hf, fun a'' hf' => flip_uniq cs χ hM hf' hf⟩
  · rw [hX (lists_perm cs χ ha e), (hX ha X).1 h]
    funext i j; exact (clExch_perm cs χ a e j i).symm
  · rw [(hX ha X).1 h]; exact L73EF.exch_skew _ _ _
  · rw [(hX ha X).1 h]; exact exch_val cs χ hM hf hl hE e he
  · rw [(hX hf.2.1 X').1 h', (hX ha X).1 h]
    refine (mut_exch cs χ hM hf i j).trans ?_
    unfold mutM
    simp only [eq_comm (a := k)]
  · have h1 : ∀ i j, X i j = v0 χ i j := fun i j => by rw [(hX (lists_O cs χ) X).1 h, v0_eq cs χ]
    rw [h1, h1]; unfold v0
    simp [hi, hk, M.symmetric k i]
  · have h1 : X i j = v0 χ i j := by rw [(hX (lists_O cs χ) X).1 h, v0_eq cs χ]
    rw [h1]; unfold v0
    rw [hij]; cases χ.colour j <;> simp
  · rw [hA, (hX (lists_O cs χ) X).1 h, v0_eq cs χ]
  · obtain ⟨A, cl, lab, h⟩ := cluster_graph cs χ hM
    exact ⟨A, cl, lab, fun s a f ha hf => ⟨fun X hx i j => by rw [(h s a f ha hf).1, (hX ha X).1 hx], (h s a f ha hf).2⟩⟩

end VIII10B
