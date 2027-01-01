/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m
public import Library.Steps.FanPhaseC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! Two m-clusters with condition (1) of Lemma 11.6, `m ≥ 2`: the sign law with a phase, and Proposition 11.8. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.deprecated false

namespace FANPHASE

open F1 F16 FUSSPL VIII11M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "LL" => Lp χ m
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D : Set (ℤ × B)} {x z : B → ℤ × B} {G : ℤ × B → ℤ × B → ℝ}

theorem pq_2 (y : ℤ × B) : (pq hM χ y).2 = ρ cs (χ.prod false) (dv χ y) := by
  rw [dv_eq QQ (χ := χ) rfl, pr_K QQ (χ := χ) rfl]
  exact congrArg Prod.snd (FUSSFAN.pp_eq QQ (χ := χ) rfl y)

include hst in
theorem tw_pq (k : ℤ) (y : ℤ × B) : (FUSSP1.tw cs χ hM m).S k (pq hM χ y).2 = (pq hM χ (shk χ st m k y)).2 := by
  have h : pq hM χ (shk χ st m k y) = FUSSP1.sh cs χ m k (pq hM χ y) := by
    rw [shk_Q hM χ hst]; exact (FUSSFAN.sh_pp QQ (χ := χ) rfl k y).symm
  rw [h]; rfl

include hst hm in
/-- a pair of m-clusters with condition (1), in the form of the gallery -/
theorem pair_gal (hC : IsCl χ st m C) (hD : IsCl χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hx : Enu χ st m C x) (hz : Enu χ st m D z)
    (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) :
    MGAL.LPair (FUSSP1.tw cs χ hM m) (fun i => (pq hM χ (x i)).2) (fun j => (pq hM χ (z j)).2) (fun i => (x i).1) (fun j => (z j).1) (Gm χ st m G x z) := by
  have hper : FUSSP1.per χ m = LL := rfl
  refine ⟨(lst_pq hM χ hm hst hC hx hx0).bs cs χ hM m, (lst_pq hM χ hm hst hD hz hz0).bs cs χ hM m, fun i j k h2 h3 => ?_, fun j => ?_⟩
  · rw [SGINST.gal_h, hper] at h2
    rw [hper] at h3
    rw [tw_pq hM χ hst]
    have pb := hD.1.sh _ (hz.1 j) k
    have p2 := hD.1.pl _ pb
    have e3 := h1 _ (hx.1 i) _ pb (by rw [sh_fst']; linarith) (by rw [sh_fst']; omega)
    have h4 := FUSSFAN.pair_pp QQ (χ := χ) rfl (x := x i) ((Pl_iff QQ (χ := χ) rfl _).1 p2)
    unfold bk at e3
    rw [ip_gf, dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl hm] at e3
    rw [FUSSP1.B_eq, F16.Glue.geometricForm_comm]
    change 2 * M.geometricForm (pq hM χ (x i)).2 (FUSSP1.lw χ (pq hM χ (shk χ st m k (z j)))) = 0
    rw [show M.geometricForm (pq hM χ (x i)).2 (FUSSP1.lw χ (pq hM χ (shk χ st m k (z j)))) = _ from h4]
    exact mul_eq_zero_of_right _ ((mul_eq_zero.1 e3).resolve_left two_ne_zero)
  · rw [pq_2 hM χ, hG _ (hz.1 j), sum_Wn hM χ hst hC.1 hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, tw_pq hM χ hst, pq_2 hM χ, lif_cases hM χ hst (hx0 i) (hz0 j)]
    unfold Gm MGAL.kp
    rw [Matrix.of_apply, lif_cases hM χ hst (hx0 i) (hz0 j)]
    split_ifs
    · rw [sh_zero']
    · rfl

include hM hst in
/-- the elapsed time in the form of the gallery -/
theorem Eab_El (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) (i j : B) :
    Eab χ st m (x i) (z j) = MGAL.El (FUSSP1.per χ m) (x i).1 (z j).1 := by
  have hper : FUSSP1.per χ m = LL := rfl
  unfold Eab MGAL.El MGAL.kp
  rw [lif_cases hM χ hst (hx0 i) (hz0 j), hper]
  split_ifs
  · ring
  · rw [sh_fst']

end

/-- **The sign law with a phase for `m ≥ 2`, on the whole triangle of angles** (it contains Theorem 11.16).

Let `m ≥ 2`, `L = mh + 2`, let `C`, `D` be two m-clusters with condition (1) of Lemma 11.6, and let `(G_ab)` be the matrix of (11.7).
If `θ > 0`, `θ + τ > 0` and `(h+1)θ + τ < π`, then `det(sin(θ E_ab + τ) G_ab)` is not 0 and has the sign of `det(G_ab)`.

Hand proof.
1. Put `k = -sin τ / sin(θ+τ)` and `M = 2 cos θ`. For `j ≥ 1`, `sin(θj + τ) = sin(θ+τ) w_j` with `w_1 = 1`, `w_2 = M + k`, `w_(j+1) = M w_j - w_(j-1)`,
because both sides satisfy the same recurrence. As `sin(θ+τ) > 0`, the claim is the claim for the matrix `(w_(E_ab) G_ab)`.
2. Extend a vector `q` of the kernel of this matrix to all lifts of `D`, with the period `L`. It gives a family `S = (S_t)`, `t ∈ ℤ`, of vectors with `(A + B + k AB) S = (M + k) S`, where
`A` moves a root one step back and removes its part in `C`, and `B` moves it one step forward and removes its part in `D`. If `S = 0`, then `q = 0`.
3. `sin((h+1)x) + k sin(hx)` is `sin θ sin((h+1)θ+τ)/sin(θ+τ) > 0` at `x = θ`, and it is `-sin(π/h) < 0` at `x = π/h`. So it has a zero `η` with `θ < η < π/h`.
Let `p > 0` be the eigenvector of the Coxeter graph. Give a root at the time `s` with the node `i` in the window that starts at `t` the costs `f1 = p_i sin(jη)` and `f2 = p_i (sin(jη) + k sin((j-1)η))`, `j = s - t + 1`.
Both are positive for `1 ≤ j ≤ h`, because `f2 sin(hη) = p_i sin η sin((h+1-j)η)`. Also `f2(t) = f1(t) + k f1(t+1)` and `f2(t) + k f2(t-1) = ν f1(t)` with `ν = 1 + k² + 2k cos η > 0`.
The steps `A` and `B` move a nonnegative combination of admissible roots to such a combination, and its cost is at most the cost of the shifted roots.
4. Case `τ < 0`, so `k > 0`. `(1 + kA)(1 + kB)` multiplies the cost by at most `ν`, and `S` is an eigenvector with the eigenvalue `1 + kM + k² > ν`. The values of `S` are bounded by a multiple of
`r (ν/(1 + kM + k²))^r` for each `r`, so `S = 0`.
5. Case `τ = 0`, so `k = 0`. `f1(t-1) + f1(t+1) = 2 cos η f1(t)`, so `A + B` multiplies the cost by at most `2 cos η < M`, and `S = 0` as before.
6. Case `τ > 0`, so `k = -r < 0`. The formulas of 3 give `ν f1(x) + f2(rAx) ≤ f2(x)` and `f2(x) + f1(rBx) ≤ f1(x)`. Add these over the powers: `Σ (rA)^j` carries the cost `f2` to `f1` with the factor `1/ν`, and `Σ (rB)^j` carries
`f1` to `f2` with the factor 1. `A` and `B` are nilpotent (`A^L = B^L = 0`), so the product of the two sums is the inverse of `P = (1 - rA)(1 - rB)`. `P S = c S` with `c = 1 + kM + k² = (k + cos θ)² + sin² θ > 0`, and `c < ν`, because `k < 0`
and `cos η < cos θ`. So `S` is an eigenvector of `P⁻¹` with the eigenvalue `1/c > 1/ν`, and `S = 0`.
7. So the determinant is not 0 on the triangle. For `τ < 0` its sign is that of `det G`: the weights go through nonzero determinants to `w = (1, 1, 1, ...)`. For `τ ≥ 0` move `τ` to `-θ/2` with `θ` fixed. The segment is in the triangle, and the sign does not change.

Fidelity. `IsCl χ st m C`: `C` is the set of all lifts of an m-cluster. `Ml1 χ m C D`: `⟨d_a, l_b⟩ = 0` for all lifts with `h + 1 ≤ t_b - t_a ≤ L - 1`, which is condition (1) of Lemma 11.6; no linked pair of facets is assumed.
`IsG` is the window expansion `d_b = Σ G_ab d_a`. `Enu` lists the labels, each by any lift; `Gm` and `Eab` are `G_ab` and `E_ab = t_b + 1 - t_a` for the lifts with `0 ≤ t_b - t_a ≤ L - 1`. `st` is `i ↦ i*`; it exists and is unique
(first clause of `UNIT_VIII11M`). `χ.order` is `h`. The group is each finite irreducible Coxeter group, the colouring is each of the two. Theorem 11.16 is `θ = mφ`, `τ = (1-m)φ`, `φ = π/L`. The case `m = 1` is Theorem 4.17 and is not in this statement. -/
def UNIT_PHASEM : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∀ C D, IsCl χ st m C → IsCl χ st m D → Ml1 χ m C D → ∀ G, IsG χ m C D G → ∀ x z, Enu χ st m C x → Enu χ st m D z →
    ∀ θ τ : ℝ, 0 < θ → 0 < θ + τ → ((χ.order : ℝ) + 1) * θ + τ < Real.pi →
      (Matrix.of fun i j => Real.sin (θ * ((Eab χ st m (x i) (z j) : ℤ) : ℝ) + τ) * Gm χ st m G x z i j).det ≠ 0 ∧
      SignType.sign (Matrix.of fun i j => Real.sin (θ * ((Eab χ st m (x i) (z j) : ℤ) : ℝ) + τ) * Gm χ st m G x z i j).det = SignType.sign (Gm χ st m G x z).det

/-- The final theorem for `UNIT_PHASEM`; the hand proof and the fidelity statement are at the definition. -/
theorem unitProof_PHASEM : UNIT_PHASEM := by
  intro B W _ _ _ _ M cs hM χ m hm2 st hst C D hC hD h1 G hG x z hx hz θ τ h0 h2 h3
  have hm : 1 ≤ m := by omega
  rw [Gm_norm hM χ hm hst hC.1 hD.1 hG hx hz]
  simp only [fun i j => Eab_norm hM χ hst (m := m) (x i) (z j)]
  have hx' := enu_lif hM χ hst hC.1 hx 0
  have hz' := enu_lif hM χ hst hD.1 hz 0
  have hx0 : ∀ i, 0 ≤ (lif χ st m 0 (x i)).1 ∧ (lif χ st m 0 (x i)).1 ≤ 0 + Lp χ m - 1 := fun i => lif_win hM χ 0 _
  have hz0 : ∀ i, 0 ≤ (lif χ st m 0 (z i)).1 ∧ (lif χ st m 0 (z i)).1 ≤ 0 + Lp χ m - 1 := fun i => lif_win hM χ 0 _
  have hP := pair_gal hM χ hm hst hC hD h1 hG hx' hz' hx0 hz0
  have e := fun i j => Eab_El hM χ hst (x := fun i => lif χ st m 0 (x i)) (z := fun i => lif χ st m 0 (z i)) hx0 hz0 i j
  beta_reduce at e
  simp only [e]
  exact phase_all cs χ hM m hm2 hP h0 h2 h3

/-- **Proposition 11.8 for two m-clusters with condition (1)** of Lemma 11.6, `m ≥ 2`, linked or not.

For all real `q` and `μ`, `det(([E_ab]_μ + q [E_ab - 1]_μ) G_ab) = det(G_ab) · det(μ + q - Up - Dn - q Up Dn)` on the space `𝒱` of the cut spaces modulo the shift. The projections of `ℋ` to the cut spaces `𝒱_s` exist and are unique,
`𝒱` has finite dimension, and the maps `Up` and `Dn` on `𝒱` exist and are unique.

Hand proof. By condition (1) and `2h + 2 ≤ L`, `G_ab ≠ 0` only for `0 ≤ t_b - t_a ≤ h`, and the same holds for the numbers `K_ba` of the expansion of `d_a` over `D`. So the vectors `b~ = Σ G_ab ã` are a second basis of `ℋ` over the ring of the shift,
with the inverse matrix `K`, and `ℋ = B_(<s) ⊕ 𝒱_s ⊕ A_(≥s)` for each `s`. The maps `Up` and `Dn` come from these decompositions for `s` and `s ± 1`. The matrix of the two bases has the block form of a gallery with nilpotent parts,
and the determinant of the weighted matrix is `det G` times the determinant on `𝒱`. This is the printed proof of 11.8. It uses the linked facets only to get two m-clusters and condition (1), so it holds here. The Lean proof calls the theorems `mchar` and `K_loc` of
`VIII11M`, which have exactly these hypotheses; the numbers `K` exist, because `D` is an m-cluster (`K_ex`).

Fidelity. The conclusion is word for word the clause `S118` of `UNIT_VIII11M` (Proposition 11.8). The hypothesis "`A`, `A'` linked facets over `C`, `D`" is replaced by "`C`, `D` m-clusters (`IsCl`) with condition (1) (`Ml1`)". The first clause says that the
polynomial `S_(k-1)` in the statement is the bracket `[k]_μ`. `m = 1` is not in this statement. -/
def UNIT_CHARCL : Prop :=
  -- `[k]_μ = (z^k - z^(-k))/(z - z⁻¹)` for `μ = z + z⁻¹`
  (∀ (z : ℝ) (k : ℤ), z ≠ 0 → (Polynomial.Chebyshev.S ℝ (k - 1)).eval (z + z⁻¹) * (z - z⁻¹) = z ^ k - z ^ (-k)) ∧
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∀ C D, IsCl χ st m C → IsCl χ st m D → Ml1 χ m C D → ∀ G, IsG χ m C D G → ∀ x z, Enu χ st m C x → Enu χ st m D z →
      -- the projection of `ℋ` to `𝒱_s` along `B_{<s} + A_{≥s}` exists and is unique, and `𝒱` has finite dimension
      (∀ s, ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w, IsPr χ m C D G s u w) ∧ Module.Finite ℝ (CutQ χ st m C D G) ∧
      -- the maps `Up` and `Dn` on `𝒱`
      (∃! U, IsUpp χ st m C D G U) ∧ (∃! D', IsDnn χ st m C D G D') ∧
      -- the identity
      ∀ U D', IsUpp χ st m C D G U → IsDnn χ st m C D G D' → ∀ q μ : ℝ,
        (Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (Eab χ st m (x i) (z j) - 1)).eval μ + q * (Polynomial.Chebyshev.S ℝ (Eab χ st m (x i) (z j) - 1 - 1)).eval μ) * Gm χ st m G x z i j).det =
          (Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (CutQ χ st m C D G)) - U - D' - q • (U * D'))

/-- The final theorem for `UNIT_CHARCL`; the hand proof and the fidelity statement are at the definition. -/
theorem unitProof_CHARCL : UNIT_CHARCL := by
  refine ⟨fun z k hz => FANGAL.S_eval hz k, ?_⟩
  intro B W _ _ _ _ M cs hM χ m hm2 st hst C D hC hD h1 G hG x z hx hz
  have hm : 1 ≤ m := by omega
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hD C
  have r := mchar χ hM hm2 hst hC.1 hD.1 h1 hG hK hx hz
  have r' := K_loc χ hM hm2 hst hC.1 hD.1 h1 hG hK hx hz
  exact ⟨r.1, r.2.1, r'.1, r'.2.1, r'.2.2⟩

end FANPHASE
