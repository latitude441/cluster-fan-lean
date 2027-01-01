/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11c
public import Library.Steps.Viii11m

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace MLWEAK

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Condition (1) of Lemma 11.6 for two sets of places: `⟨d_a, l_b⟩ = 0` for all `a ∈ C` and `b ∈ D` with `h + 1 ≤ t_b - t_a ≤ L - 1`. -/
def Cnd (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ D, χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11C.per χ m - 1 → ip M (dd χ a) (ll χ ω b) = 0

/-- The set of all lifts of the labels of the cluster that `a` lists. -/
def Lfs [DecidableEq B] [Finite W] (χ : Bicolouring cs) (a : B → B →₀ ℝ) : Set (ℤ × B) := {y | Lif χ a y}

/-- The independence of the vectors of the lifts of an `m`-cluster in a window `[s - h, s + h]`, `m ≥ 2`.

Statement. Let `C` be an `m`-cluster, `m ≥ 2`, `s` an integer, and `w` a combination of the vectors `a~`, `a` a lift of `C` with `s - h ≤ t_a ≤ s + h`.
If `X(w) = 0`, where `X(a~) = l_a`, then `w = 0`. If `ϱ(w) = 0`, where `ϱ(a~) = d_a`, then `w = 0`.

Hand proof. The window has `2h + 1` times and `2h + 1 ≤ L`, as `m ≥ 2` and `L = mh + 2`. So its places are lifts of different `m`-labels, one for each label.
By Lemma 11.3 (3) the vectors `l_a` of these places are linearly independent, and also the roots `d_a`. So all coefficients of `w` are `0`.

Fidelity. This is the lemma on the window `[s - h, s + h]` of the inverse matrix for `m ≥ 2`. The second hypothesis `Y(w) = 0` of the text is not needed, so it is left out;
the statement is stronger than the text. `As C I` is the span of the `a~` with `a ∈ C` and `t_a ∈ I`. For `m = 1` the window is longer than `L` and both hypotheses are
needed: that case is clause (4) of `FANTWO.UNIT_FANTWO`. -/
def WINDOW (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ C, VIII11C.MCl χ ω st m C → ∀ (s : ℤ), ∀ w ∈ VIII11C.As C (fun t => s - χ.order ≤ t ∧ t ≤ s + χ.order),
    (Finsupp.linearCombination ℝ (ll χ ω) w = 0 → w = 0) ∧ (VIII11C.Rh χ w = 0 → w = 0)

/-- Equation (11.6) and Lemma 11.7 (1), (3) for two `m`-clusters with condition (1) of Lemma 11.6 only, `m ≥ 2`.

Statement. Let `C`, `D` be `m`-clusters with condition (1). Then `⟨d_b, l_a⟩ = 0` for `1 ≤ t_a - t_b ≤ L - h - 1`. The matrices `G` and `K` of the window expansions
`d_b = ∑ G_ab d_a` and `d_a = ∑ K_ba d_b` exist. If `G_ab ≠ 0` or `K_ba ≠ 0` for a pair with `0 ≤ t_b - t_a ≤ L - 1`, then `t_b - t_a ≤ h`.
`a~ = ∑ K_ba b~`; the `b~` are a basis of the space with the basis `a~`; `G` and `K` do not change under `sh_m`; `(K_ba)` is the inverse of `(G_ab)`; and
`1 ≤ E_ab ≤ h + 1` where an entry is not `0`.

Hand proof. First claim: condition (1) for `a` and `sh_m b` has the time difference `L - (t_a - t_b)`, which is in `[h + 1, L - 1]`, and
`⟨d_a, l_(sh_m b)⟩ = ± ⟨d_b, l_a⟩`. Existence: the lifts of an `m`-cluster in `L` successive times are a basis (Lemma 11.3). Range: take an earliest `a` with `G_ab ≠ 0`; then
`G_ab = ⟨d_a, l_b⟩`, and this is `0` by condition (1) if `t_b - t_a ≥ h + 1`. For `K` take a latest `b`. The identity `a~ = ∑ K_ba b~`: the difference of the two sides is in the
span of the `a'~` with `|t_a' - t_a| ≤ h`, `ϱ` sends it to `0`, and `WINDOW` gives `0`. The rest follows from this identity and from the uniqueness of the expansions.

Fidelity. This is Lemma 11.7 (1) and (3) with the two remarks that follow it, and equation (11.6), with a weaker hypothesis: the text has a linked pair of facets, here
only condition (1) of Lemma 11.6 is used. Part (2) of Lemma 11.7 speaks of the vectors of the facets and is not here. `IsG`, `IsK`, `tb`, `Gm`, `Km`, `Eab` are the definitions of the
theorem on Lemma 11.7. -/
def MATW [DecidableEq B] (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ C D, VIII11C.MCl χ ω st m C → VIII11C.MCl χ ω st m D → Cnd χ ω m C D →
    (∀ a ∈ C, ∀ b ∈ D, 1 ≤ a.1 - b.1 → a.1 - b.1 ≤ VIII11C.per χ m - χ.order - 1 → ip M (dd χ b) (ll χ ω a) = 0) ∧
    (∃ G, VIII11M.IsG χ m C D G) ∧ (∃ K, VIII11M.IsK χ m C D K) ∧
    ∀ G K, VIII11M.IsG χ m C D G → VIII11M.IsK χ m C D K →
      (∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → G a b ≠ 0 ∨ K b a ≠ 0 → b.1 - a.1 ≤ χ.order) ∧
      (∀ a ∈ C, (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ VIII11M.Wn χ m D a.1, K b a • VIII11M.tb χ m C G b) ∧
      LinearIndependent ℝ (fun b : D => VIII11M.tb χ m C G b) ∧ Submodule.span ℝ (Set.range fun b : D => VIII11M.tb χ m C G b) = Finsupp.supported ℝ ℝ C ∧
      (∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → ∀ k : ℤ,
        G (FUSSPL.shk χ st m k a) (FUSSPL.shk χ st m k b) = G a b ∧ K (FUSSPL.shk χ st m k b) (FUSSPL.shk χ st m k a) = K b a) ∧
      ∀ x z, VIII11M.Enu χ st m C x → VIII11M.Enu χ st m D z →
        VIII11M.Gm χ st m G x z * VIII11M.Km χ st m K x z = 1 ∧ ∀ i j, VIII11M.Gm χ st m G x z i j ≠ 0 ∨ VIII11M.Km χ st m K x z j i ≠ 0 →
          1 ≤ VIII11M.Eab χ st m (x i) (z j) ∧ VIII11M.Eab χ st m (x i) (z j) ≤ χ.order + 1

/-- Proposition 11.8 for two `m`-clusters with condition (1) of Lemma 11.6 only, `m ≥ 2`.

Statement. Let `C`, `D` be `m`-clusters with condition (1), `G` the matrix of the window expansion. The projections onto the cut spaces along `B_(<s) + A_(≥s)` exist and are unique;
the quotient `𝒱` has finite dimension; the maps `Up` and `Dn` on it exist and are unique; and for all real `q`, `μ`
`det(([E_ab]_μ + q [E_ab - 1]_μ) G_ab) = det(G_ab) det(μ + q - Up - Dn - q Up Dn)`.

Hand proof. By `MATW` each `b~` is in the span of the `a~` with `t_b - h ≤ t_a ≤ t_b`, each `a~` is in the span of the `b~` with `t_a ≤ t_b ≤ t_a + h`, and the shift `sh_m` maps the two bases to
themselves. The proof of the text uses only these inclusions, the shift, and `(K_ba) = (G_ab)⁻¹`: with `J = π (1 - z Dn)⁻¹ (1 - z Up)⁻¹ Q` one has
`G(z) K(z) = 1 + (z² - 1)(1 + z² J)`, and the matrix on the left is `((1 + q/z) G(z) - (1 + q z) G(1/z)) / (z - 1/z)`; its product with `K(z)` is `z (1 + z (z + q) J)`.
Take determinants, with `det(1 - z Up) = det(1 - z Dn) = 1`.

Fidelity. These are the conclusions of Proposition 11.8, with `[k]_μ` as the Chebyshev polynomial `S_(k-1)`. The hypothesis is weaker than in the text (linked pair of facets). -/
def CHARW [DecidableEq B] (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ C D, VIII11C.MCl χ ω st m C → VIII11C.MCl χ ω st m D → Cnd χ ω m C D →
    ∀ G x z, VIII11M.IsG χ m C D G → VIII11M.Enu χ st m C x → VIII11M.Enu χ st m D z →
      (∀ s, ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w, VIII11M.IsPr χ m C D G s u w) ∧ Module.Finite ℝ (VIII11M.CutQ χ st m C D G) ∧
      (∃! U, VIII11M.IsUpp χ st m C D G U) ∧ (∃! D', VIII11M.IsDnn χ st m C D G D') ∧
      ∀ U D', VIII11M.IsUpp χ st m C D G U → VIII11M.IsDnn χ st m C D G D' → ∀ q μ : ℝ,
        (Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1)).eval μ +
            q * (Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1 - 1)).eval μ) * VIII11M.Gm χ st m G x z i j).det =
          (VIII11M.Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (VIII11M.CutQ χ st m C D G)) - U - D' - q • (U * D'))

/-- Lemma 11.11, Proposition 11.12, Lemma 11.13 and Proposition 11.15 for two `m`-clusters with condition (1) of Lemma 11.6 only, `m ≥ 2`.

Statement. Let `C`, `D` be `m`-clusters with condition (1). Then the setting of the cut spaces (`CUTS`), Lemma 11.11 (1), (2), (3) (`MX`), Proposition 11.12 with its last claim (`MCONES`),
Lemma 11.13 (`MSPAN`) and Proposition 11.15 (`MCONTRACT`) hold for `C`, `D`.

Hand proof. The proofs of the text use of the linked pair only `⟨d_a, l_b⟩ = 0` for `h + 1 ≤ t_b - t_a ≤ L - 1` and `⟨d_b, l_a⟩ = 0` for `1 ≤ t_a - t_b ≤ L - h - 1`. The first is condition (1), and
the second follows from it by one shift (first claim of `MATW`). 11.11 (1): at the end times the inequalities of `X_s` and the signs of `⟨d_x, l_y⟩` are opposite. 11.11 (2): the expansions of `d_x`
over `C` and over `D` have times in `[s - h, s - 1]` and in `[s, s + h - 1]`, and `ϱ` is injective on these `2h ≤ L` times. 11.11 (3): the `m`-label of `x` (of `x[-1]`) is
compatible with `D` (with `C`), and an `m`-cluster is maximal. 11.12: the formulas for `Up` and `Dn`, the signs, and Lemma 11.9. 11.13: each lift `b` of `D` at the time `T` that is not in `C` is in
`X_T`; go down from there with `Dn`. 11.15: the weights and Lemma 11.14.

Fidelity. The five clauses are word for word those of the theorem on Section 11.4, which has a linked pair of facets; here the facets are not needed. -/
def CUTW [DecidableEq B] (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ C D, VIII11C.MCl χ ω st m C → VIII11C.MCl χ ω st m D → Cnd χ ω m C D →
    VIII11C.CUTS χ ω m C D ∧ VIII11C.MX χ ω st m C D ∧ VIII11C.MCONES χ ω st m C D ∧ VIII11C.MSPAN χ ω m C D ∧ VIII11C.MCONTRACT χ ω m C D

/-- Definition 11.10 at `m = 1` is Definition 4.5.

Statement. Let `a`, `a'` list two clusters, and let `C`, `D` be the sets of all lifts of their labels. Then condition (1) of Lemma 11.6 at `m = 1` holds for `C`, `D`; for each `s` the set `X_s` of
Definition 11.10 at `m = 1` is the set `X_s` of Definition 4.5; the cones `K_s` are equal; and the maps `Up` and `Dn` on `V` are equal.

Hand proof. At `m = 1`, `L = h + 2`. The range `h + 1 ≤ t_b - t_a ≤ L - 1` has one time, `h + 1`, and there `⟨d_a, l_b⟩ = 0` for all places, by Lemma 2.1 (3); so condition (1) holds for each pair. (X1) of 11.10 has the one time `t_a = s`,
(X3) is empty, and (X4) is the condition on `D` in 4.5. The shift `sh` maps the lifts of `C` in `[s - h - 1, s - 1]` onto those in `[s + 1, s + h + 1]`, and `l_(sh a) = -l_(a⁺)`. So (X2) is
`⟨d_x, l_a⟩ ≤ 0` for the lifts `a` in `[s + 1, s + h + 1]`. For `t_a = s` we have `⟨d_x, l_a⟩ ≥ 0`, as `0 ≤ t_x - s ≤ h - 1`; so there `≤ 0` and `= 0` are the same. The cones have the same generators, and the
two formulas for `Up` and `Dn` are the same.

Fidelity. `Xm`, `Km`, `upm`, `dnm` are Definition 11.10 and the maps of Section 11.4; `Xs`, `Ks`, `upV`, `dnV` are Definition 4.5 and the maps of Section 4. All finite irreducible groups, both
colourings, all pairs of clusters. -/
def BRIDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, FANCHAR.Lists χ a → FANCHAR.Lists χ a' →
      Cnd χ ω 1 (Lfs χ a) (Lfs χ a') ∧
      ∀ s : ℤ, (∀ x, VIII11C.Xm χ ω 1 (Lfs χ a) (Lfs χ a') s x ↔ Xs χ ω a a' s x) ∧
        (∀ v, VIII11C.Km χ ω 1 (Lfs χ a) (Lfs χ a') s v ↔ Ks χ ω a a' s v) ∧
        ∀ v, VIII11C.upm χ ω (Lfs χ a') s v = upV χ ω a' s v ∧ VIII11C.dnm χ ω (Lfs χ a) s v = dnV χ ω a s v

/-- The `m`-clusters of Section 11 at `m = 1` are the clusters.

Statement. A set `C` of places is the set of all lifts of a `1`-cluster (a maximal set of pairwise compatible `1`-labels) if and only if it is the set of all lifts of the labels of a cluster.

Hand proof. Let `a` list a cluster. Its lifts are closed under the shift `sh_1`, and `⟨d_y, l_x⟩ = 0` for two different lifts with `0 ≤ t_x - t_y ≤ h + 1`, because the labels are compatible. If a place `x`
is compatible with all these lifts and is not one of them, then `⟨d_x, l_y⟩ = 0` for all lifts `y` in `[t_x, t_x + h + 1]`; the `l_y` of these lifts span `V`, so `d_x = 0`, a contradiction. So the set is maximal.
Conversely, let `C` be the set of the lifts of a `1`-cluster. By Lemma 2.4 the places of `C` in `[0, h + 1]` give pairwise compatible labels. A set of pairwise compatible labels is in a cluster. So `C` is
contained in the set of the lifts of this cluster, and it is equal to it because it is maximal.

Fidelity. `MCl` at `m = 1` is the definition of Section 11 with `L = h + 2`; `Lists χ a` says that `a` lists the labels of a cluster of Section 2, each once. With `BRIDGE` this says that Definition 11.10 at `m = 1`
is Definition 4.5 for all pairs of clusters in both readings. -/
def LIFTS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
        ∀ C : Set (ℤ × B), VIII11C.MCl χ ω st 1 C ↔ ∃ a : B → B →₀ ℝ, FANCHAR.Lists χ a ∧ C = Lfs χ a

end Defs

/-- For every finite irreducible Coxeter system, both colourings and every `m ≥ 2`: `WINDOW`, `MATW`, `CHARW`, `CUTW`; and `BRIDGE` and `LIFTS` at `m = 1`.
The hand proof and the fidelity statement stand at each clause. `ω` is the family of the fundamental weights for the form with `⟨α, α⟩ = 1`, and `st` is the
involution `i ↦ i*`, `w_0 α_i = -α_(i*)`. -/
def UNIT_MLWEAK : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
        ∀ m : ℕ, 2 ≤ m → WINDOW χ ω st m ∧ MATW χ ω st m ∧ CHARW χ ω st m ∧ CUTW χ ω st m) ∧
  BRIDGE ∧ LIFTS

end MLWEAK

namespace MLWEAK

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### the two models of Section 11: short copies of the lemmas `om_uniq` to `mcl_cl` of the file on `VIII11J`, so that this file does not import that file -/

section Br
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

noncomputable def om (M : CoxeterMatrix B) (i : B) : B →₀ ℝ := (2 : ℝ) • TWM.fundW M i

theorem om_half (i : B) : (1 / 2 : ℝ) • om M i = TWM.fundW M i := by unfold om; rw [smul_smul]; norm_num

theorem om_uniq (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ω = om M := by
  funext i
  refine FANPLACE.om_ext cs hω fun j => ?_
  have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω i j
  have h := HXE1Aux.weight_pair cs i (simpleRoot j)
  unfold E1.formP at h
  rw [h1]
  unfold om
  rw [map_smul, F16.Glue.geometricForm_comm, smul_eq_mul, h]
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem Fs_Fw (t : ℤ) : FANPLACE.Fs χ t = FUSSPL.Fw χ t := by
  unfold FANPLACE.Fs
  rw [FUSSFAN.gT_F cs χ t, ← mul_assoc, HXT190.colour_prod_sq, one_mul]

theorem dd_dv : FANPLACE.dd χ = FUSSPL.dv χ := by
  funext x; unfold FANPLACE.dd FUSSPL.dv; rw [Fs_Fw]

theorem ll_lv : FANPLACE.ll χ (om M) = FUSSPL.lv χ := by
  funext x; unfold FANPLACE.ll FUSSPL.lv; rw [Fs_Fw, om_half]

include hM in
theorem lon_Fw : F16.longest cs Set.univ = FUSSPL.Fw χ χ.order := by
  have h := FANPLACE.Fs_h cs χ hM 0
  rw [zero_add, Fs_Fw, Fs_Fw] at h
  have h0 : FUSSPL.Fw χ 0 = 1 := by unfold FUSSPL.Fw; simp
  rw [h0, one_mul] at h
  exact h.symm

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem comp_pc (hm : 1 ≤ m) (C : Set (ℤ × B)) : VIII11C.Comp χ (om M) st m C ↔ VIII11M.IsPC χ st m C := by
  have hL := VIII11M.L_pos hM χ (m := m)
  unfold VIII11C.Comp
  rw [ll_lv, dd_dv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2, fun x hx y hy hne x' y' hx' hy' h3 h4 => ?_⟩
    obtain ⟨k, rfl⟩ := hx'
    obtain ⟨l, rfl⟩ := hy'
    refine h2 _ ((h1 x hx).2 k) _ ((h1 y hy).2 l) (fun e => hne ?_) h3 h4
    exact VIII11M.SL_trans hM χ hst ⟨k, rfl⟩ (e ▸ VIII11M.SL_symm hM χ hst ⟨l, rfl⟩)
  · intro h
    refine ⟨fun x hx => ⟨h.pl x hx, h.sh x hx⟩, fun x hx y hy hne h3 h4 => ?_⟩
    refine h.cp x hx y hy (fun e => hne ?_) x y (VIII11M.SL_refl χ x) (VIII11M.SL_refl χ y) h3 h4
    have h4' : x.1 - y.1 ≤ VIII11M.Lp χ m - 1 := h4
    exact VIII11M.SL_win hM χ e (by omega) (by omega)

include hM hst in
theorem mcl_cl (hm : 1 ≤ m) (C : Set (ℤ × B)) : VIII11C.MCl χ (om M) st m C ↔ VIII11M.IsCl χ st m C := by
  unfold VIII11C.MCl VIII11M.IsCl
  rw [maximal_iff, comp_pc hM χ hst hm]
  refine and_congr_right fun _ => ⟨fun h C' h1 h2 => (h C' ((comp_pc hM χ hst hm C').2 h1) h2).symm, fun h C' h1 h2 => (h ((comp_pc hM χ hst hm C').1 h1) h2).symm⟩

end Br

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω hst in
/-- the second range of times, by one shift -/
theorem cnd3 {C D : Set (ℤ × B)} (hC : VIII11C.Comp χ ω st m C) (hD : VIII11C.Comp χ ω st m D) (h : Cnd χ ω m C D) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D)
    (h0 : 1 ≤ a.1 - b.1) (h1 : a.1 - b.1 ≤ VIII11C.per χ m - χ.order - 1) : ip M (dd χ b) (ll χ ω a) = 0 := by
  rw [← VIII11C.e4z (m := m) cs χ hM hω hst (hC.1 a ha).1 (hD.1 b hb).1]
  refine h a ha _ ((hD.1 b hb).2 1) ?_ ?_ <;> rw [VIII11C.shk_fst] <;> omega

include hM hω hst in
theorem cnd_ml {C D : Set (ℤ × B)} (hC : VIII11C.Comp χ ω st m C) (hD : VIII11C.Comp χ ω st m D) (h : Cnd χ ω m C D) : VIII11C.ML χ ω m C D :=
  fun a ha b hb => ⟨h a ha b hb, cnd3 cs χ hM hω hst hC hD h ha hb⟩

include hM hω hst in
theorem p_cutw (hm : 2 ≤ m) : CUTW χ ω st m := fun C D hC hD h => by
  have hl := cnd_ml cs χ hM hω hst hC.1 hD.1 h
  exact ⟨VIII11C.c_cuts cs χ hM hω hst hm hC hD hl, VIII11C.c_mx cs χ hM hω hst hm hC hD hl, VIII11C.c_mcones cs χ hM hω hst hm hC hD hl, VIII11C.c_mspan cs χ hM hω hst hm hC hD hl,
    VIII11C.c_mcontract cs χ hM hω hst hm hC hD hl⟩

include hM in
theorem st_w (hst : ∀ i, ρ (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) : ∀ i, ρ (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i) := by
  rw [← lon_Fw hM χ]; exact hst

include hM hω hst in
theorem p_window (hm : 2 ≤ m) : WINDOW χ ω st m := fun C hC s w hw => by
  obtain rfl := om_uniq cs hω
  have hst' := st_w cs χ hM hst
  have hP : VIII11M.IsPC χ st m C := ((mcl_cl hM χ hst' (by omega) C).1 hC).1
  have hh := VIII11M.two_h hM χ hm
  have hZ := VIII11M.Wn_Cmp hM χ hP (s - χ.order)
  have hs : w.support ⊆ VIII11M.Wn χ m C (s - χ.order) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := VIII11C.mem_As.1 hw x (Finsupp.mem_support_iff.1 hx)
    exact (VIII11M.mem_Wn χ).2 ⟨h1, h2, by omega⟩
  have key : (∀ z ∈ VIII11M.Wn χ m C (s - χ.order), w z = 0) → w = 0 := fun h => by
    ext x
    by_cases hx : w x = 0
    · exact hx
    · exact h x (hs (Finsupp.mem_support_iff.2 hx))
  constructor
  · intro h
    refine key (VIII11M.l_zero hM χ hZ (fun z => w z) ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by intro i _; exact zero_smul ℝ _), ll_lv] at h
    exact h
  · intro h
    refine key (VIII11M.d_zero hM χ hZ (fun z => w z) ?_)
    unfold VIII11C.Rh at h
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by intro i _; exact zero_smul ℝ _), dd_dv] at h
    exact h

/-- the condition in the words of the file on Lemma 11.7 -/
theorem cnd_m {C D : Set (ℤ × B)} (h : Cnd χ (om M) m C D) : VIII11M.Ml1 χ m C D := fun a ha b hb h0 h1 => by
  have h2 := h a ha b hb h0 h1
  rw [ll_lv, dd_dv] at h2
  exact h2

include hM hω hst in
theorem p_matw (hm2 : 2 ≤ m) : MATW χ ω st m := fun C D hC hD h => by
  refine ⟨fun a ha b hb => cnd3 cs χ hM hω hst hC.1 hD.1 h ha hb, ?_⟩
  obtain rfl := om_uniq cs hω
  have hst' := st_w cs χ hM hst
  have hm : 1 ≤ m := by omega
  have cC := (mcl_cl hM χ hst' hm C).1 hC
  have cD := (mcl_cl hM χ hst' hm D).1 hD
  have h1 := cnd_m cs χ h
  refine ⟨VIII11M.G_ex hM χ hm hst' cC D, VIII11M.K_ex hM χ hm hst' cD C, fun G K hG hK => ?_⟩
  obtain ⟨li, sp⟩ := VIII11M.tb_basis χ hM hm2 cC.1 cD.1 h1 hG hK
  refine ⟨fun a ha b hb h0 h2 h3 => ?_, fun a ha => VIII11M.K_inv χ hM hm2 cC.1 cD.1 h1 hG hK ha, li, sp,
    fun a ha b hb h0 h2 k => ⟨VIII11M.G_sh hM χ hm hst' cC.1 cD.1 hG k hb ((VIII11M.mem_Wn χ).2 ⟨ha, by omega, by omega⟩),
      VIII11M.K_sh hM χ hm hst' cC.1 cD.1 hK k ha ((VIII11M.mem_Wn χ).2 ⟨hb, by omega, by omega⟩)⟩,
    fun x z hx hz => ⟨VIII11M.GK_one χ hM hst' hm2 cC.1 cD.1 h1 hG hK hx hz, fun i j hne => ?_⟩⟩
  · rcases h3 with h3 | h3
    · exact (VIII11M.G_rng hM χ cC.1 h1 cD.1.pl hG hb ((VIII11M.mem_Wn χ).2 ⟨ha, by omega, by omega⟩) h3).2
    · exact (VIII11M.K_rng hM χ cD.1 h1 hK ha ((VIII11M.mem_Wn χ).2 ⟨hb, by omega, by omega⟩) h3).2
  · rcases hne with hne | hne
    swap
    · exact VIII11M.Km_rng hM χ hm hst' cC.1 cD.1 h1 hK (hx.1 i) (hz.1 j) hne
    unfold VIII11M.Gm at hne; rw [Matrix.of_apply] at hne
    have := VIII11M.G_rng hM χ cC.1 h1 cD.1.pl hG (hz.1 j) (VIII11M.lif_mem hM χ cC.1 _ (hx.1 i)) hne
    unfold VIII11M.Eab; constructor <;> linarith [this.1, this.2]

include hM hω hst in
theorem p_charw (hm2 : 2 ≤ m) : CHARW χ ω st m := fun C D hC hD h G x z hG hx hz => by
  obtain rfl := om_uniq cs hω
  have hst' := st_w cs χ hM hst
  have hm : 1 ≤ m := by omega
  have cC := (mcl_cl hM χ hst' hm C).1 hC
  have cD := (mcl_cl hM χ hst' hm D).1 hD
  have h1 := cnd_m cs χ h
  obtain ⟨K, hK⟩ := VIII11M.K_ex hM χ hm hst' cD C
  have r := VIII11M.mchar χ hM hm2 hst' cC.1 cD.1 h1 hG hK hx hz
  have r' := VIII11M.K_loc χ hM hm2 hst' cC.1 cD.1 h1 hG hK hx hz
  exact ⟨r.1, r.2.1, r'.1, r'.2.1, r'.2.2⟩

/-! ### `m = 1` -/

theorem lft_succ (n : ℤ) (v : B →₀ ℝ) : ρ (χ.prod false) (FANCHAR.lft χ (n + 1) v) = -ρ (gam χ) (ρ (χ.prod false) (FANCHAR.lft χ n v)) := by
  unfold FANCHAR.lft
  rw [add_comm n 1, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, zpow_one_add, mulA, map_smul, map_smul, map_smul, gam_c0, neg_one_mul, neg_smul]

include hM hω hst in
theorem dd1 (x : ℤ × B) : dd χ (FUSSPL.shk χ st 1 1 x) = -ρ (gam χ) (dd χ x) := by
  rw [VIII11C.shk_dd (m := 1) cs χ hM hω hst, zpow_one, FUSSPL.sgv_odd (by decide)]

include hM hω hst in
theorem ll1 (x : ℤ × B) : ll χ ω (FUSSPL.shk χ st 1 1 x) = -ll χ ω (x.1 + 2, x.2) := by
  rw [VIII11C.shk_ll (m := 1) cs χ hM hω hst, zpow_one, FUSSPL.sgv_odd (by decide), ll_2]

theorem time_succ (v : B →₀ ℝ) (n : ℤ) : FANCHAR.time χ v (n + 1) = FANCHAR.time χ v n + VIII11C.per χ 1 := by
  unfold FANCHAR.time VIII11C.per; push_cast; ring

include hM hω hst in
/-- the lifts of a cluster are closed under the shift, in both directions -/
theorem lif_sh (a : B → B →₀ ℝ) (x : ℤ × B) : Lif χ a (FUSSPL.shk χ st 1 1 x) ↔ Lif χ a x := by
  unfold Lif
  refine and_congr ⟨fun h => ?_, fun h => VIII11C.shk_pl (m := 1) cs χ hM hω hst h 1⟩ (exists_congr fun i => ?_)
  · have := VIII11C.shk_pl (m := 1) cs χ hM hω hst h (-1)
    rwa [VIII11C.shk_shk cs χ hst, neg_add_cancel, VIII11C.shk_zero] at this
  · constructor
    · rintro ⟨n, h1, h2⟩
      refine ⟨n - 1, ?_, ?_⟩
      · have := time_succ cs χ (a i) (n - 1)
        rw [sub_add_cancel] at this
        rw [VIII11C.shk_fst] at h1; omega
      · have := lft_succ cs χ (n - 1) (a i)
        rw [sub_add_cancel] at this
        rw [dd1 cs χ hM hω hst, this] at h2
        exact F16.Glue.geometricRepresentation_apply_injective cs _ (neg_injective h2)
    · rintro ⟨n, h1, h2⟩
      refine ⟨n + 1, ?_, ?_⟩
      · rw [time_succ, VIII11C.shk_fst, h1, one_mul]
      · rw [dd1 cs χ hM hω hst, lft_succ, h2]

include hM hω in
theorem xm_xs (a a' : B → B →₀ ℝ) (s : ℤ) (x : ℤ × B) : VIII11C.Xm χ ω 1 (Lfs χ a) (Lfs χ a') s x ↔ Xs χ ω a a' s x := by
  obtain ⟨st, hst⟩ := ex_st cs
  have hp : VIII11C.per χ 1 = χ.order + 2 := by unfold VIII11C.per; push_cast; ring
  unfold VIII11C.Xm Xs Lfs
  simp only [Set.mem_ofPred_eq, hp]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, x1, x2, -, x4⟩
    refine ⟨h0, h1, h2, fun y hy h3 h4 => ?_, x4⟩
    rcases eq_or_lt_of_le h3 with h5 | h5
    · exact (x1 y hy h3 (by omega)).le
    · have e : FUSSPL.shk χ st 1 1 (FUSSPL.shk χ st 1 (-1) y) = y := by rw [VIII11C.shk_shk cs χ hst, add_neg_cancel, VIII11C.shk_zero]
      have hy' : Lif χ a (FUSSPL.shk χ st 1 (-1) y) := by rw [← lif_sh cs χ hM hω hst, e]; exact hy
      have ht : (FUSSPL.shk χ st 1 (-1) y).1 = y.1 - (χ.order + 2) := by rw [VIII11C.shk_fst, hp]; ring
      have h6 := x2 _ hy' (by rw [ht]; omega) (by rw [ht]; omega)
      have h7 := ll1 cs χ hM hω hst (FUSSPL.shk χ st 1 (-1) y)
      rw [e] at h7
      rw [h7, FANPLACE.ip_neg']; linarith
  · rintro ⟨h0, h1, h2, x1, x4⟩
    refine ⟨⟨h0, h1, h2⟩, fun y hy h3 h4 => ?_, fun y hy h3 h4 => ?_, fun b hb h3 h4 => by omega, x4⟩
    · exact le_antisymm (x1 y hy h3 (by omega)) (n1 cs χ hM hω h0 hy.1 (by omega) (by omega))
    · have h5 := x1 _ ((lif_sh cs χ hM hω hst a y).2 hy) (by rw [VIII11C.shk_fst, hp]; omega) (by rw [VIII11C.shk_fst, hp]; omega)
      rw [ll1 cs χ hM hω hst, FANPLACE.ip_neg'] at h5; linarith

theorem p_bridge : BRIDGE := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha'
  have hp : VIII11C.per χ 1 = χ.order + 2 := by unfold VIII11C.per; push_cast; ring
  refine ⟨fun x hx y hy h0 h1 => n3 cs χ hM hω hx.1 hy.1 (by rw [hp] at h1; omega), fun s => ⟨xm_xs cs χ hM hω a a' s, fun v => ⟨?_, ?_⟩, fun v => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨c, h1, h2, rfl⟩
    refine ⟨c, h1, fun x hx => (xm_xs cs χ hM hω a a' s x).1 (h2 x (Finsupp.mem_support_iff.2 hx)), ?_⟩
    unfold VIII11C.Rh
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ (fun x hx => (mem_Win cs χ).2 (h2 x hx).1) _ (by intro i _; exact zero_smul ℝ _)
  · rintro ⟨c, h1, h2, rfl⟩
    have hs : ∀ x, c x ≠ 0 → x ∈ Win χ s := fun x hx => (mem_Win cs χ).2 ⟨(h2 x hx).1, (h2 x hx).2.1, (h2 x hx).2.2.1⟩
    refine ⟨Finsupp.onFinset (Win χ s) c hs, h1, fun x hx => (xm_xs cs χ hM hω a a' s x).2 (h2 x (Finsupp.mem_support_iff.1 hx)), ?_⟩
    unfold VIII11C.Rh
    rw [Finsupp.linearCombination_apply]
    exact (Finsupp.onFinset_sum hs (g := fun i r => r • dd χ i) (fun i => zero_smul ℝ (dd χ i))).symm

include hM hω hst in
theorem lif_shk (a : B → B →₀ ℝ) (k : ℤ) (x : ℤ × B) : Lif χ a (FUSSPL.shk χ st 1 k x) ↔ Lif χ a x := by
  induction k using Int.induction_on with
  | zero => rw [VIII11C.shk_zero]
  | succ n ih => rw [add_comm, ← VIII11C.shk_shk cs χ hst, lif_sh cs χ hM hω hst, ih]
  | pred n ih => rw [← ih, ← lif_sh cs χ hM hω hst a (FUSSPL.shk χ st 1 (-(n : ℤ) - 1) x), VIII11C.shk_shk cs χ hst, add_sub_cancel]

include hM hω in
/-- the products of two lifts of one cluster -/
theorem lif_van {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {x y : ℤ × B} (hx : Lif χ a x) (hy : Lif χ a y) (hne : x ≠ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ χ.order + 1) :
    ip M (dd χ y) (ll χ ω x) = 0 := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [n1e cs χ hM hω hy.1 hx.1 (by omega), ite_eq_right hne.symm]
  · rw [ipdl cs χ hM hω hx.1]
    exact (clu cs χ hM ha).van y.1 x.1 _ _ ((mem_lif cs χ hM ha y).1 hy).2 ((mem_lif cs χ hM ha x).1 hx).2 (by omega) (by rw [SGINST.gal_h]; omega)

include hM hω hst in
theorem lif_mcl {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) : VIII11C.MCl χ ω st 1 (Lfs χ a) := by
  have hp : VIII11C.per χ 1 = χ.order + 2 := by unfold VIII11C.per; push_cast; ring
  refine ⟨⟨fun x hx => ⟨hx.1, fun k => (lif_shk cs χ hM hω hst a k x).2 hx⟩, fun x hx y hy hne h0 h1 => lif_van cs χ hM hω ha hx hy hne h0 (by omega)⟩, fun C' hC' hs => ?_⟩
  refine Set.Subset.antisymm (fun x hx => ?_) hs
  by_contra hn
  have hxp := (hC'.1 x hx).1
  have h0 : SGINST.rt cs χ x.1 x.2 = 0 := (clu cs χ hM ha).span x.1 _ fun s h1 h2 v hv => by
    obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp ((clu cs χ hM ha).sub _ hv)
    have hl : Lif χ a (s, i) := (mem_lif cs χ hM ha (s, i)).2 ⟨hi, hv⟩
    rw [SGINST.gal_h] at h2
    have h3 := hC'.2 (s, i) (hs hl) x hx (fun e => hn (e ▸ hl)) (by dsimp only; omega) (by dsimp only; omega)
    rw [ipdl cs χ hM hω hl.1] at h3
    exact h3
  have h1 := n1e cs χ hM hω hxp hxp rfl
  rw [ite_eq_left rfl, dd_rt, h0, map_zero] at h1
  simp [ip] at h1

theorem p_lifts : LIFTS := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst C
  have hp : VIII11C.per χ 1 = χ.order + 2 := by unfold VIII11C.per; push_cast; ring
  constructor
  swap
  · rintro ⟨a, ha, rfl⟩; exact lif_mcl cs χ hM hω hst ha
  intro hC
  classical
  have hb : ∀ x : ℤ × B, SGINST.rt cs χ x.1 x.2 = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ x) := fun x => (kd cs χ x).symm
  obtain ⟨R1, R2, R3⟩ := roots B W M cs hM χ ω hω st hst (fun x => SGINST.rt cs χ x.1 x.2) hb
  let f : Finset (B →₀ ℝ) := (aPos cs).filter fun b => ∃ x ∈ C, 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 ∧ SGINST.rt cs χ x.1 x.2 = b
  have hf : f ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ f).2 ⟨Finset.filter_subset _ _, fun u hu v hv hne => ?_⟩
    obtain ⟨hu0, x, hx, x0, x1, rfl⟩ := Finset.mem_filter.1 hu
    obtain ⟨hv0, y, hy, y0, y1, rfl⟩ := Finset.mem_filter.1 hv
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rcases le_total y.1 x.1 with h | h
    · exact (R3 x y (hC.1.1 x hx).1 (hC.1.1 y hy).1 y0 h x1 hxy).2 (hC.1.2 x hx y hy hxy (by omega) (by omega))
    · rw [(F49.C1Api.compat_c1 cs χ).1 _ hu0 _ hv0]
      exact (R3 y x (hC.1.1 y hy).1 (hC.1.1 x hx).1 x0 h y1 hxy.symm).2 (hC.1.2 y hy x hx hxy.symm (by omega) (by omega))
  obtain ⟨g, hg, hfg, hc⟩ := (F60.gamma_pure cs χ f hf).2
  have e : B ≃ g := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
  have him : Finset.univ.image (fun i => (e i : B →₀ ℝ)) = g := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have ha : FANCHAR.Lists χ fun i => (e i : B →₀ ℝ) := by
    refine ⟨fun i j h => e.injective (Subtype.ext h), ?_⟩
    rw [him]
    exact ⟨hg, fun E hE h => Finset.eq_of_subset_of_card_le h (by rw [hc]; exact (F60.gamma_pure cs χ E hE).1)⟩
  have hsub : C ⊆ Lfs χ fun i => (e i : B →₀ ℝ) := fun x hx => by
    obtain ⟨k, k0, k1⟩ := VIII11M.win_ex hM χ (st := st) (m := 1) 0 x
    have hL : VIII11M.Lp χ 1 = χ.order + 2 := hp
    rw [hL] at k1
    have hx' := (hC.1.1 x hx).2 k
    have hpl := (hC.1.1 _ hx').1
    refine (lif_shk cs χ hM hω hst _ k x).1 ?_
    generalize FUSSPL.shk χ st 1 k x = z at *
    have hz : SGINST.rt cs χ z.1 z.2 ∈ g := hfg (Finset.mem_filter.2 ⟨R1.mapsTo ⟨hpl, k0, by omega⟩, z, hx', k0, by omega, rfl⟩)
    refine ⟨hpl, e.symm ⟨_, hz⟩, 0, ?_, ?_⟩
    · have := (R2 z hpl k0 (by omega)).1
      simp only [Equiv.apply_symm_apply, FANCHAR.time]
      rw [zero_mul, add_zero]; exact this.symm
    · simp only [Equiv.apply_symm_apply, FANCHAR.lft]
      rw [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply, dd_rt]
  exact ⟨_, ha, (hC.2 _ (lif_mcl cs χ hM hω hst ha).1 hsub).symm⟩

theorem unitProof_MLWEAK : UNIT_MLWEAK :=
  ⟨fun B W _ _ M _ _ cs hM χ ω hω st hst m hm => ⟨p_window cs χ hM hω hst hm, p_matw cs χ hM hω hst hm, p_charw cs χ hM hω hst hm, p_cutw cs χ hM hω hst hm⟩, p_bridge, p_lifts⟩

end MLWEAK
