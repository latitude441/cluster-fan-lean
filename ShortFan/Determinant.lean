/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clcross
public import Library.Steps.Fandet
public import Library.Steps.Clinjframe1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The exact determinant of the window matrix (Theorem 3.15 of the short paper on the doubled cluster fan)
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS
open HXT41 (levIdx)
open FANCHAR (Lists)

section Det
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the window matrix of a flip has the determinant `-1` -/
theorem det_flip (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) : (Gm cs χ c c').det = -1 := by
  -- the row `k` is `-e_k`
  have hk : ∀ j, Gm cs χ c c' k j = if j = k then -1 else 0 := fun j => by
    have h := flip_k hM hf (Pi.single j (1 : ℝ))
    rw [Matrix.mulVec_single_one] at h
    change Gm cs χ c c' k j = _ at h
    rw [h]
    by_cases hj : j = k
    · subst hj; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hj)]; simp [hj]
  -- the columns `j ≠ k` are `e_j`
  have hj : ∀ i j, j ≠ k → Gm cs χ c c' i j = if i = j then 1 else 0 := fun i j hjk => by
    have h := congrFun (congrFun (Gm_self cs χ hM hf.1) i) j
    have h' : Gm cs χ c c' i j = Gm cs χ c c i j := by
      change col cs χ c (c' j) i = col cs χ c (c j) i
      rw [hf.2.2.1 j hjk]
    rw [h', h, Matrix.one_apply]
  have hup : Gm cs χ c c' = Matrix.updateCol 1 k (fun i => Gm cs χ c c' i k) := by
    ext i j
    by_cases h : j = k
    · subst h; simp
    · rw [Matrix.updateCol_ne h, hj i j h, Matrix.one_apply]
  rw [hup, ← Matrix.cramer_apply, Matrix.cramer_one]
  simpa using hk k

/-- the sign of the `k`-th coordinate of a point changes at the flip -/
theorem flip_coord (hM : IsIrreducible M) {a c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) {u : B → ℝ} (hu : ∀ i, 0 < u i) :
    (Gm cs χ c' a).mulVec u k = -(Gm cs χ c a).mulVec u k := by
  obtain ⟨φ, h3, h4⟩ := pt_cone cs χ hM ha fun i => (hu i).le
  have h5 := q_on hM ha h3 (a := c)
  have h6 := q_on hM ha h3 (a := c')
  have h7 : q χ c' φ.1 k = -q χ c φ.1 k := (mutq cs χ hM hf φ.2).1
  rwa [h5, h6, h4] at h7

/-- a flip of the row cluster changes the sign of the determinant and nothing else -/
theorem det_step (hM : IsIrreducible M) {c c' a : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) :
    (Gm cs χ c' a).det = -(Gm cs χ c a).det := by
  -- the row `k` is not zero, and its entries do not have two signs, so its sum with the weights 1 is not zero
  have hs : (Gm cs χ c a).mulVec (fun _ => (1 : ℝ)) k ≠ 0 := by
    intro h0
    have h0' : ∑ j, Gm cs χ c a k j = 0 := by simpa [Matrix.mulVec, dotProduct] using h0
    refine row_ne cs χ hM hf.1 ha k fun j => ?_
    have hrow := row_sign cs χ hM hf ha
    change (∀ j, 0 ≤ ep χ (c k) (c' k) * Gm cs χ c a k j) ∨ ∀ j, ep χ (c k) (c' k) * Gm cs χ c a k j ≤ 0 at hrow
    have hz : ∀ s : Finset B, s = Finset.univ → ∑ j ∈ s, Gm cs χ c a k j = 0 := fun s hs => hs ▸ h0'
    rcases ep_cases cs χ (c k) (c' k) with he | he <;> rw [he] at hrow <;> rcases hrow with hr | hr
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by have := hr j; linarith).1 h0' j (Finset.mem_univ j)
    · exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by have := hr j; linarith).1 h0' j (Finset.mem_univ j)
    · exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by have := hr j; linarith).1 h0' j (Finset.mem_univ j)
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by have := hr j; linarith).1 h0' j (Finset.mem_univ j)
  rcases lt_or_gt_of_ne hs with h | h
  · rw [mat_left hM hf ha (fun _ => one_pos) h, Matrix.det_mul, det_flip hM hf]; ring
  · have h' : (Gm cs χ c' a).mulVec (fun _ => (1 : ℝ)) k < 0 := by
      rw [flip_coord hM hf ha (fun _ => one_pos)]; linarith
    have h1 := mat_left hM (flip_symm cs χ hf) ha (fun _ => one_pos) h'
    rw [h1, Matrix.det_mul, det_flip hM (flip_symm cs χ hf)]; ring

/-- the same list in another order permutes the rows -/
theorem Gm_perm (hM : IsIrreducible M) {c a : B → B →₀ ℝ} (hc : Lists χ c) (e : Equiv.Perm B) :
    Gm cs χ (c ∘ e) a = (Gm cs χ c a).submatrix e id := by
  ext i j
  have h : (fun i => col cs χ c (a j) (e i)) = col cs χ (c ∘ e) (a j) := by
    refine col_unique cs χ hM (lists_perm cs χ hc e) ?_
    refine (col_spec cs χ hM hc (a j)).trans ?_
    exact (Equiv.sum_comp e fun i => col cs χ c (a j) i • F79.winLift χ (levIdx χ (a j) + 1) (c i)).symm
  exact (congrFun h i).symm

theorem abs_step (hM : IsIrreducible M) {c c' a : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) :
    |(Gm cs χ c' a).det| = |(Gm cs χ c a).det| := by rw [det_step hM hf ha, abs_neg]

theorem abs_perm (hM : IsIrreducible M) {c a : B → B →₀ ℝ} (hc : Lists χ c) (e : Equiv.Perm B) :
    |(Gm cs χ (c ∘ e) a).det| = |(Gm cs χ c a).det| := by
  rw [Gm_perm hM hc e, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> rw [h] <;> simp

/-- the absolute value of the determinant is 1 -/
theorem abs_det (hM : IsIrreducible M) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') : |(Gm cs χ a a').det| = 1 := by
  have key : ∀ {D : B → B →₀ ℝ}, Lists χ D → |(Gm cs χ D a').det| = |(Gm cs χ (O (B := B)) a').det| := fun {D} hD => by
    obtain ⟨c, hc, h1, e, he⟩ := walk (cs := cs) (χ := χ) hM (fun c => |(Gm cs χ c a').det| = |(Gm cs χ (O (B := B)) a').det|) rfl
      (fun X Y k hf hX _ => (abs_step hM hf ha').trans hX) hD
    rw [he, abs_perm hM hc e, h1]
  rw [key ha, ← key ha', Gm_self cs χ hM ha', Matrix.det_one, abs_one]

end Det

open FANDET (ori)

/-- **The exact determinant of the window matrix.**

SOURCE: the short paper on the doubled cluster fan, Theorem 3.15 (label `thm:orient`), the first statement: `det G = or(C) or(C')`.
Theorem 3.14 of the long paper has only the sign of `det G` (`ClusterFan.Theorem_3_14`, `FANDET.unitProof_FANDET`).

HAND PROOF. Fix a list `a'` of a cluster. Let `c` and `c'` be two lists of clusters that differ exactly at the index `k`.
(1) Let `G(c, c')` be the window matrix of the two lists. For `j ≠ k` the labels `c_j` and `c'_j` are equal, so the column `j` is `e_j`. The row `k` is `-e_k`. So
`det G(c, c') = -1`.
(2) The row `k` of `G(c, a')` is not zero, because `G(c, a')` is invertible, and its entries do not have two different signs. So the sum `s` of its entries is not zero.
(3) If `s < 0`, the part of the fan near the point with the coordinates `1` in the cone of `a'` is on the negative side of the wall, and there the change of coordinates is linear:
`G(c', a') = G(c, c') G(c, a')`. If `s > 0`, exchange `c` and `c'`: the sum of the row `k` of `G(c', a')` is `-s`. In the two cases `det G(c', a') = -det G(c, a')`.
(4) A new order of the list `c` permutes the rows. So `|det G(c, a')|` does not change along flips and new orders. The flips connect all clusters, and `G(a', a') = 1`.
So `|det G(a, a')| = 1` for all lists `a`, `a'`.
(5) The sign of `det G(a, a')` is `or(a) or(a')` (Theorem 3.14 of the long paper). So `det G = or(a) or(a')`.

FIDELITY. `Lists χ a` : the list `a` gives the labels of a cluster, each label one time. `IsWindow χ a a' G` : `G` is the window matrix, `d_(a'_j) = ∑_i G_ij d_i^(j)`, where `d_i^(j)`
belongs to the lift of `a_i` in the window that ends at `a'_j`. `ori a` is the sign of the determinant of the list `a` in the basis of the simple roots, as an element of `{-1, 0, 1}`;
it is not zero for the list of a cluster. The print has `or(C) or(C')` in `{1, -1}`. The equation is an equation of real numbers. There is no hypothesis other than the setting of the paper
(a finite irreducible Coxeter system and a two-colouring). -/
theorem det_window {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (a a' : B → B →₀ ℝ) (ha : FANDET.Lists χ a) (ha' : FANDET.Lists χ a') (G : Matrix B B ℝ) (hG : FANDET.IsWindow χ a a' G) :
    G.det = ((ori a * ori a' : SignType) : ℝ) ∧ ori a ≠ 0 ∧ ori a' ≠ 0 := by
  have hw : FANDET.IsWindow χ a a' (Gm cs χ a a') := fun j => win cs χ hM ha ha' (CLINJFRAME1.Gm_win cs χ hM ha ha') j
  have hu := FANDET.unitProof_FANDET B W M cs hM χ
  have hGe : G = Gm cs χ a a' := (hu.2.1 a a' ha ha').unique hG hw
  obtain ⟨-, -, -, h1, h2, h3⟩ := hu.2.2.1 a a' ha ha' G hG
  refine ⟨?_, h2, h3⟩
  have h4 : |G.det| = 1 := by rw [hGe]; exact abs_det hM ha ha'
  have h5 := sign_mul_abs G.det
  rw [h4, mul_one] at h5
  rw [← h1]; exact h5.symm

end SHORTFAN
