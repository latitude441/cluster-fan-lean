/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintPhase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The steps of Sections 4 and 5 that the first release stated for `m ≥ 2` only, for every `m ≥ 1`

Source: "Cluster parking functions and the doubled cluster fan", Proposition 4.4 (second equation), Lemma 4.6, Proposition 4.7, Lemma 4.8 and Lemma 5.6.
-/

namespace PRINTSTEPS

open F1 F16 F74
open FANCHAR (Lists)
open FANPLACE FANWEIGHT FANCONE VIII11C

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs)
  {st : B → B} {m : ℕ} (hm : 1 ≤ m)

include hM in
/-- the two ways to define `i ↦ i*` agree -/
theorem st_u (hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by
  rw [MLWEAK.lon_Fw hM χ]; exact hst'

include hM in
/-- condition (3.6) holds for every two clusters if `m = 1` (Lemma 2.1 (3)) -/
theorem ml1_one {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {C D : Set (ℤ × B)} (hC : VIII11M.IsPC χ st 1 C) (hD : VIII11M.IsPC χ st 1 D) : VIII11M.Ml1 χ 1 C D := by
  obtain rfl := MLWEAK.om_uniq cs hω
  have hL : VIII11M.Lp χ 1 = (χ.order : ℤ) + 2 := PRINTONE.per_one cs χ
  refine fun a ha b hb h1 h2 => ?_
  rw [hL] at h2
  have h := n3 cs χ hM hω (hC.pl a ha) (hD.pl b hb) (by omega)
  rw [MLWEAK.ll_lv, MLWEAK.dd_dv] at h
  exact h

end

/-- **Proposition 4.4, Lemma 4.6, Proposition 4.7, Lemma 4.8 and Lemma 5.6 for every `m ≥ 1`.** For every finite irreducible Coxeter system, both colourings, every `m ≥ 1`, and the map `st : i ↦ i*`:

(0) If `m = 1`, the lifts of the labels of a cluster are an `m`-cluster in the sense of the other clauses, each `m`-cluster arises so, and condition (3.6) holds for every two clusters.
(1) Proposition 4.4, second equation: let `C`, `D` be `m`-clusters with condition (3.6). The maps `Up` and `Dn` on `𝒱` exist and are unique, and for all real `q` and `μ`,
`det(([E_ab]_μ + q [E_ab - 1]_μ) G_ab) = det(G_ab) det(μ + q - Up - Dn - q Up Dn)`.
(2) Each lift `b` of `D` has one vector `b̃`; `ϱ` is injective on `𝒱_s`; the projections of `𝒱_s` to `𝒱_{s+1}` and `𝒱_{s-1}` exist and are unique, and on `ϱ(𝒱_s) ⊂ V` they are the maps `v + ∑ ⟨v, l_{b⁺}⟩ d_b` and `v - ∑ ⟨v, l_a⟩ d_a` of (4.5).
Lemma 4.6 (1), (2), (3): for `x ∈ X_s`: `d_x ∈ 𝒱_s`; if `t_x = s`, then `x ∈ D` and `Up d_x = 0`; if `t_x = s + h - 1`, then `x[-1] ∈ C` and `Dn d_x = 0`; and `⟨d_x, l_{a⁺}⟩ = 0` for the lifts `a` of `C` with `t_a = s - h - 1`,
`⟨d_x, l_b⟩ = 0` for the lifts `b` of `D` with `t_b ∈ {s + h, s + h + 1}`.
(3) Proposition 4.7 (1), (3): for `x ∈ X_s` with `t_x ≥ s + 1`, `Up d_x = d_x + ∑ n_b d_b` over the `b ∈ D` with `t_b = s`, `n_b ≥ 0`, and the places `z` of its canonical decomposition in the window of frame `s` are in `X_{s+1}` and satisfy
`⟨d_z, l_{b⁺}⟩ = 0`; for `t_x ≤ s + h - 2`, `Dn d_x = d_x + ∑ n_a d_{a[1]}` over the `a ∈ C` with `t_a = s - 1`, `n_a ≥ 0`, and the places are in `X_{s-1}`; and `Up 𝒦_s ⊂ 𝒦_{s+1}`, `Dn 𝒦_s ⊂ 𝒦_{s-1}`.
(4) Lemma 4.8: the cone `𝒦_s` spans `𝒱_s`.
(5) Lemma 5.6: a facet is linked to itself; the pair `(A, A')` is linked if and only if (3.6) holds and `y'_b = f_{t_b - L + 1} l_b` for all lifts `b` of `D`; and then the products `⟨y_a, y'_b⟩` are as printed.

Source: Proposition 4.4, Lemmas 4.6, 4.8 and 5.6, Proposition 4.7 of "Cluster parking functions and the doubled cluster fan"; the print shows them for all `m ≥ 1`.

Hand proof: the printed ones.
(0) A cluster has one lift of each label in each window of length `h + 2`; for `h + 1 ≤ t_b - t_a ≤ L - 1 = h + 1` the product `⟨a, b⟩` is `0` by Lemma 2.1 (3).
(1) `PRINTCHAR.mchar`: with `α = π^A_{s-1} w`, `Up Dn = 1 - Qπ`; the operator `J = π (1 - z Dn)⁻¹ (1 - z Up)⁻¹ Q` satisfies `G(z) K(z) = 1 + (z² - 1)(1 + z² J)`; the determinant of `1 + z(z+q) J` is the one of the right side. For `m = 1` the entries
`G`, `K` are inverse to each other by Proposition 3.11 (`PRINTONE.lk1_one`, `PRINTLAW.inv_of`).
(2) `PRINTCUT.X1`: for `t_a = s - h - 1` the place `a⁺[1]` is at the time `s + 1`, so the product is `≤ 0`, and it is `≥ 0` by (X2). For `t_b ∈ {s+h, s+h+1}` it is `≤ 0` by (2.2), and `≥ 0` by (X4). `PRINTCUT.X3`: for `t_x = s` the place `x` is compatible
with all labels of `D`, so it is a lift of `D` by maximality; the case `t_x = s + h - 1` is its reversal in time. Part (1) for `m = 1`: the truncated sums of Proposition 3.4 (`PRINTONE.xv_one`).
(3) `PRINTCUT.up_x`, `dn_x`: `v = Up d_x` is `d_x` plus roots `d_b` with coefficients `⟨d_x, l_{b⁺}⟩ ≥ 0`, it is `≥ 0` in the frames `t_x - h + 1, …, s + 1`, so its canonical decompositions agree there; the conditions (X1) to (X4) for `s + 1` hold for each term
and pass to the places of the canonical decomposition.
(4) `PRINTCUT.span_x`: induction on the lifts.
(5) `VIII11M.lk_ml1`, `ml2`, `lk_of`, `ml3`, `ml4`, `ml5`: for a linked pair the vectors `f l_a`, `a ∈ C` in a window, are a basis, and `y'_b` and `f l_b` have the same products with them.

Fidelity. `IsCl χ st m C` says that `C` is the set of all lifts of the `m`-labels of an `m`-cluster; `Ml1` is condition (3.6); `Xm χ ω m C D s x` is `x ∈ X_s`; `VV` is the space `𝒱_s`, seen in `V` by `ϱ`; `upm` and `dnm` are the formulas (4.5) for `Up` and `Dn`
on this space; `Km` is the cone `𝒦_s`; `Can χ ω s v Z e` is the canonical decomposition of `v` in the window of frame `s`; `Fct χ st m C y f A` says that `A` is the facet over `C` with the vectors `y_a` and the elements `f_s`; `Linked` is Definition 5.4.
In (1), `CutQ` is `𝒱`, the direct sum of the cut spaces modulo the shift, and `IsUpp`, `IsDnn` say that a linear map on it is induced by the projections; `Polynomial.Chebyshev.S ℝ (k - 1)` at `μ` is `[k]_μ`. Part (2) of Proposition 4.7, the bounds for the times,
is not in the clause (3); it is in the theorem `Lemma_4_7_c` of the index. The products in the last line of (5) are (5.2), (5.3) and the vanishing (3.7) of `⟨b, a⟩`. -/
def UNIT_PRINTSTEPS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      -- (0)
      ((∀ C : Set (ℤ × B), VIII11M.IsCl χ st 1 C ↔ ∃ a : B → B →₀ ℝ, Lists χ a ∧ C = MLWEAK.Lfs χ a) ∧
        ∀ C D : Set (ℤ × B), VIII11M.IsCl χ st 1 C → VIII11M.IsCl χ st 1 D → VIII11M.Ml1 χ 1 C D) ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ C D : Set (ℤ × B), VIII11M.IsCl χ st m C → VIII11M.IsCl χ st m D → VIII11M.Ml1 χ m C D →
          -- (1) Proposition 4.4, the second equation for all `q`
          (∃ G, VIII11M.IsG χ m C D G) ∧
          (∀ (G : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B), VIII11M.IsG χ m C D G → VIII11M.Enu χ st m C x → VIII11M.Enu χ st m D z →
            (∀ s, ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w, VIII11M.IsPr χ m C D G s u w) ∧ Module.Finite ℝ (VIII11M.CutQ χ st m C D G) ∧
            (∃! U, VIII11M.IsUpp χ st m C D G U) ∧ (∃! D', VIII11M.IsDnn χ st m C D G D') ∧
            ∀ U D', VIII11M.IsUpp χ st m C D G U → VIII11M.IsDnn χ st m C D G D' → ∀ q μ : ℝ,
              (Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1)).eval μ + q * (Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1 - 1)).eval μ) * VIII11M.Gm χ st m G x z i j).det =
                (VIII11M.Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (VIII11M.CutQ χ st m C D G)) - U - D' - q • (U * D'))) ∧
          -- (2) Lemma 4.6, and the operators in `V`
          VIII11C.CUTS χ ω m C D ∧ VIII11C.MX χ ω st m C D ∧
          -- (3) Proposition 4.7
          VIII11C.MCONES χ ω st m C D ∧
          -- (4) Lemma 4.8
          VIII11C.MSPAN χ ω m C D) ∧
        -- (5) Lemma 5.6
        VIII11M.S116 cs χ st m

/-- Proposition 4.4 (second equation), Lemmas 4.6, 4.8, 5.6 and Proposition 4.7 for every `m ≥ 1`. The hand proof and the fidelity statement are at the definition. -/
theorem unitProof_PRINTSTEPS : UNIT_PRINTSTEPS := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω st hst'
  have hst := st_u hM χ hst'
  obtain rfl := MLWEAK.om_uniq cs hω
  refine ⟨⟨fun C => ?_, fun C D cC cD => ml1_one hM χ hω cC.1 cD.1⟩, fun m hm => ⟨fun C D cC cD h1 => ?_, ?_⟩⟩
  · rw [← MLWEAK.mcl_cl hM χ hst' le_rfl C]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, ha, e⟩ := (PRINTONE.lifts1 B W M cs hM χ _ hω st hst C).1 h
      exact ⟨a, ha, e⟩
    · rintro ⟨a, ha, rfl⟩; exact PRINTONE.lif_mcl1 cs χ hM hω hst ha
  · obtain ⟨θ', κ, L⟩ := PRINTPHASE.lk1_all cs χ hM hst hm hst' cC cD h1 hω
    have mC := L.mC
    have mD := L.mD
    have ml := L.l
    refine ⟨VIII11M.G_ex hM χ hm hst' cC D, fun G x z hG hx hz => ?_, ⟨fun b _ => ⟨_, L.t1 b, fun w hw => tl_uniq cs χ hM hω mC.1 hw (L.t1 b)⟩, fun s => ⟨fun w hw w' hw' e => PRINTLAW.cut_inj cs χ hM hω hm L hw hw' e, fun w hw => ?_⟩⟩, fun s x hx => ⟨PRINTCUT.X1 cs χ hM hω hst hm mC.1 mD.1 hx, L.xv s x hx, PRINTCUT.X3 cs χ hM hω hst hm mC mD hx⟩, ?_, fun s => ?_⟩
    · obtain ⟨K, hK⟩ := VIII11M.K_ex hM χ hm hst' cD C
      obtain ⟨kI, gI⟩ := PRINTLAW.inv_of cs χ hM hω L hG hK
      have r := PRINTCHAR.mchar χ hM hm hst' cC.1 cD.1 h1 kI gI hG hK hx hz
      have r' := PRINTCHAR.K_loc χ hM hm hst' cC.1 cD.1 h1 kI gI hG hK hx hz
      exact ⟨r.1, r.2.1, r'.1, r'.2.1, r'.2.2⟩
    · obtain ⟨⟨u, u1, u2⟩, w', w1, w2⟩ := PRINTCUT.ops cs χ hM hω hst hm L hw
      exact ⟨⟨u, u1, fun v hv => PRINTCUT.prj_uniq cs χ hM hω hm L hv u1⟩, fun v hv => by rw [PRINTCUT.prj_uniq cs χ hM hω hm L hv u1, u2],
        ⟨w', w1, fun v hv => PRINTCUT.prj_uniq cs χ hM hω hm L hv w1⟩, fun v hv => by rw [PRINTCUT.prj_uniq cs χ hM hω hm L hv w1, w2]⟩
    · refine ⟨fun s v => canon_ex cs χ hM hω s v, fun s x hx => ⟨fun h => ?_, fun h => ?_⟩, fun s v hv => PRINTCUT.K_all cs χ hM hω hst hm mC mD ml hv⟩
      · obtain ⟨h1, -, h2⟩ := PRINTCUT.up_x cs χ hM hω hst hm mC mD ml hx h
        refine ⟨⟨fun j => if (s, j) ∈ D then ip M (dd χ x) (ll χ (MLWEAK.om M) (s + 2, j)) else 0, fun j => by dsimp only; split_ifs with h3; exacts [h1 j h3, le_rfl], ?_⟩, fun Z e hZ => (h2 Z e hZ).2⟩
        unfold VIII11C.upm
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h3 : (s, j) ∈ D
        · rw [if_pos h3, if_pos h3]; dsimp only; rw [if_pos h3]
        · rw [if_neg h3, if_neg h3]
      · obtain ⟨h1, -, h2⟩ := PRINTCUT.dn_x cs χ hM hω hst hm mC mD ml hx h
        refine ⟨⟨fun j => if (s - 1, j) ∈ C then ip M (dd χ x) (ll χ (MLWEAK.om M) (s - 1, j)) else 0, fun j => by dsimp only; split_ifs with h3; exacts [h1 j h3, le_rfl], ?_⟩, h2⟩
        unfold VIII11C.dnm
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h3 : (s - 1, j) ∈ C
        · rw [if_pos h3, if_pos h3]; dsimp only; rw [if_pos h3, hk_one, dd_h cs χ hM hst (s - 1, j), smul_neg]
        · rw [if_neg h3, if_neg h3, neg_zero]
    · rw [← PRINTCUT.span_x cs χ hM hω hst hm L s]
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro v ⟨c, h1, h2, rfl⟩
        unfold VIII11C.Rh; rw [Finsupp.linearCombination_apply]
        exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, h2 x hx, rfl⟩)
      · rintro _ ⟨x, hx, rfl⟩; exact Km_root cs χ hx
  · exact ⟨fun C y f A hA => VIII11M.lk_self hM χ hm hst' hA, fun C y f A D y' f' A' hA hA' => ⟨⟨fun h => ⟨VIII11M.lk_ml1 hM χ hm hst' hA hA' h, fun b hb => VIII11M.ml2 hM χ hm hst' hA hA' h hb⟩,
      fun h => VIII11M.lk_of hM χ hm hst' hA hA' h.1 h.2⟩, fun h a ha b hb => ⟨VIII11M.ml3 hM χ hm hst' hA.clu.1 hA'.clu.1 (VIII11M.lk_ml1 hM χ hm hst' hA hA' h) ha hb, VIII11M.ml4 hM χ hm hst' hA hA' h ha hb, VIII11M.ml5 hM χ hm hst' hA hA' h ha hb⟩⟩⟩

end PRINTSTEPS
