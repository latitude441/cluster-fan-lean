/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussi2wall
public import Library.Steps.Fanone
public import Library.Steps.Fussnp
public import Library.Steps.Ftdih
public import Library.Steps.Fanexb
public import Library.Steps.P6dihgen
public import Library.Steps.P4dmex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace FUSSI2P

open F1 F16 F74 FUSS P1OF ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

/-- the set of the ray vectors of the two copies of the vertices of `CPF^(m)(W)` in `V ⊕ iV` -/
def rayset : Set ((B →₀ ℝ) × (B →₀ ℝ)) := {z | ∃ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) ∧ z = FUSSNP.rays χ m a}

/-- **The fan `Φ` is polytopal, with all rays at one height.** `P` is the convex hull of the ray vectors. -/
def PolyAtRays (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  (∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f ∧ ConvexOn ℝ Set.univ f ∧ FUSSNP.StrictlyConvexOnFan (FUSSNP.rays χ m) Φ f ∧
      (∀ z ∈ rayset cs χ m, f z = 1) ∧ convexHull ℝ (rayset cs χ m) = {z | f z ≤ 1}) ∧
    (rayset cs χ m).Finite ∧
    FUSSNP.IsFaceFan (FUSSNP.rays χ m) Φ (convexHull ℝ (rayset cs χ m)) ∧
    (convexHull ℝ (rayset cs χ m)).extremePoints ℝ = rayset cs χ m ∧
    (∃ N : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), N.Finite ∧ FUSSNP.IsNormalFan (FUSSNP.rays χ m) Φ (convexHull ℝ N)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ rayset cs χ m, F16.CoxeterMatrix.geometricForm M z.1 z.1 + F16.CoxeterMatrix.geometricForm M z.2 z.2 = r

end Defs

/--
**The Fuss fan of rank two is polytopal at every level.** Let `W` be a finite irreducible Coxeter group with two nodes, `χ` a two-colouring, `h = χ.order` its Coxeter number (so `W = I_2(h)`,
`h ≥ 3`) and `m ≥ 1`. There is exactly one complete simplicial fan `Φ` in `V ⊕ iV = ℝ⁴` on the ray vectors of the two copies of the vertices of `CPF^(m)(W)` that induces `CPF^(m)(W)` on each copy
(`FANONE.IsFan`). `PolyAtRays`: there is a function `f` on `ℝ⁴` that is linear on each cone of `Φ`, convex, strictly convex on the fan, and equal to `1` at each ray vector. The convex hull `P` of
the finitely many ray vectors is `{f ≤ 1}`; `Φ` is the fan of the faces of `P`; the vertices of `P` are exactly the ray vectors; `Φ` is the normal fan of the convex hull of a finite set of linear
functions; all ray vectors have one length. For `m ≥ 2` the same holds for the fan of all linked pairs of facets (`FUSSNP.IsClusterFan`), the fan of the non-polytopality theorem in rank at least three.

Source. Theorem 5.2 of the geometry paper.

Hand proof. Put `L = mh + 2`, `ψ = π/h`, `φ = π/L`, and let `(T, q)` be the ray vector `ζ^T e_q`, `ζ = exp(πi/L)`, `e_q` the weight at the angle `qψ`. The maximal cones are known (`FUSSI2`): the quads
`{(T,q), (T+1,q), (T+B,q+1), (T+B+1,q+1)}`, `|B| ≤ m`, and the strips `{(T,q), (T+m,q+s), P_k, P_(k+1)}`, `s = ±1`, `1 ≤ k ≤ h-1`, with `P_k = (T+mk+1, q+sk)`.
(1) One line. `(T-1,q) + (T+1,q) = 2 cos φ (T,q)`. So a linear form with the value 1 at `(T,q)` and at one neighbour has the value `2 cos φ - 1 < 1` at the other one.
(2) A strip. Let `δ = π/(hL)`, `σ = (mh+1)δ`; so `ψ = σ + δ`, `mφ = σ - δ`, `hσ < π`. The linear form `l` with the value 1 on the strip has at `P_n` the value `g(2n-k-1-h/2)`,
`g(x) = A cos(δx) + S sin(σx)`, and `g(M-1) = g(M+1) = 1` for `M = k - h/2`, `|M| ≤ h/2 - 1`. If `g(Y-2) = g(Y) = 1` and `|Y| ≤ h/2`, the three term relation gives
`D (1 - g(Y+2)) = 4 sin(2σ) sin²δ cos(δY) cos(σY) + 4 sin(2δ) sin²σ sin(δY) sin(σY) > 0` with `D = cos(δ(Y-2)) sin(σY) - cos(δY) sin(σ(Y-2)) > 0`. So `g(M+3) < 1`, and by the reflection `x ↦ -x` also `g(M-3) < 1`:
`l < 1` at `P_(k-1)` and at `P_(k+2)`.
(3) All walls. The cones that contain `(T,q), (T+m,q+s)` are those on `P_k, P_(k+1)`, `0 ≤ k ≤ h`, and on `P_(h+1), P_0`. The bend at a wall can be read from either of its two cones (Cramer's rule and the
positive determinants of `FUSSI2`), so (1) and (2) give a strict bend at each wall through such a pair. A quad with a wall that is not of this kind has the next quad behind it, and (1) applies. A strip is also a strip
from its other edge, so all its four walls are done.
(4) The general step of `FTDIH`: a complete simplicial fan with a strict bend at each wall is the fan of the faces of the convex hull of its ray vectors, and `f = max_c l_c` is the function. The linear functions `l_c`
are the vertices of the polytope with the normal fan `Φ`: for `z` in the cone of `c`, `l_c(z)` is the largest value, and only on this cone.
(5) `|ζ^T e_q|² = (cos² + sin²)|e_q|²`, and all `e_q` have one length.

Fidelity. The two printed statements are for all `h ≥ 3`, `m ≥ 1` and both colourings, as here; `I_2(h)` is said as "irreducible, two nodes", and the theorem `dihedral` below says it with the Coxeter matrix of `I_2(h)` and
with `χ.order = h`. The fan is the library's own (`FANONE.IsFan`, `FUSSNP.IsClusterFan`), and the convexity notions are those of the non-polytopality theorem `FUSSNP.UNIT_FUSSNP`. The library takes the
simple roots of length 1 in its form and the weights dual to the coroots; another normalization changes all ray vectors, and so the polytope, by one positive factor. Added to the sources: the clause on the normal fan. Not here: the numbers of faces of `P`; the exact range of the two heights
for even `h`; type `A_3`. -/
def UNIT_FUSSI2POLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∃! Φ, FANONE.IsFan cs χ m Φ) ∧ (∀ Φ, FANONE.IsFan cs χ m Φ → PolyAtRays cs χ m Φ) ∧
      (2 ≤ m → (∃! Φ, FUSSNP.IsClusterFan cs χ m Φ) ∧ ∀ Φ, FUSSNP.IsClusterFan cs χ m Φ → PolyAtRays cs χ m Φ)

/--
**For every `h ≥ 3` and `m ≥ 1` the Fuss fan of type `I_2(h)` is polytopal.** Each group `W` with a Coxeter system of the matrix of `I_2(h)` is finite, of order `2h`; it has a two-colouring; for each two-colouring
the Coxeter number is `h`, and for each `m ≥ 1` the fan exists and has all properties of `PolyAtRays`.

Hand proof. A group with two generators of order two and a product of order `h` has the `2h` elements `r^k`, `s r^k`. The matrix is irreducible, as `h ≠ 2`. The rest is `UNIT_FUSSI2POLY`.

Fidelity. `CoxeterMatrix.I (h - 2)` is Mathlib's matrix of `I_2(h)`: off-diagonal entry `(h - 2) + 2 = h`. This is the sentence of the task with no hypothesis left. -/
def DIHEDRAL : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∀ (W : Type) [Group W] (cs : CoxeterSystem (CoxeterMatrix.I (h - 2)) W), ∃ _ : Finite W, Nat.card W = 2 * h ∧ Nonempty (Bicolouring cs) ∧
    ∀ χ : Bicolouring cs, χ.order = h ∧ ∀ m : ℕ, 1 ≤ m → ∃ Φ, FANONE.IsFan cs χ m Φ ∧ PolyAtRays cs χ m Φ

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem facet_over {V : Type} [LinearOrder V] {Φ : Finset (Finset V)} {c : Finset V} (hc : c ∈ Φ) : ∃ d ∈ facets Φ, c ⊆ d := by
  obtain ⟨d, hd, hmax⟩ := (Φ.filter fun d => c ⊆ d).exists_max_image Finset.card ⟨c, Finset.mem_filter.2 ⟨hc, Finset.Subset.refl _⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
  exact ⟨d, Finset.mem_filter.2 ⟨h1, fun t ht hs => Finset.eq_of_subset_of_card_le hs (hmax t (Finset.mem_filter.2 ⟨ht, h2.trans hs⟩))⟩, h2⟩

/-- the fan of `FUSSI2` with the wall inequalities -/
theorem fan_walls (hirr : IsIrreducible M) (hB : Fintype.card B = 2) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) : ∃ Φ, FANONE.IsFan cs χ m Φ ∧
    (∀ c ∈ facets Φ, c.card = 4) ∧
    (∀ c ∈ facets Φ, ∀ v ∈ c, ∃ c' ∈ facets Φ, c.erase v ⊆ c' ∧ ∀ l : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ a ∈ c', l (FUSSNP.rays χ m a) = 1) → l (FUSSNP.rays χ m v) < 1) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ rayset cs χ m, F16.CoxeterMatrix.geometricForm M z.1 z.1 + F16.CoxeterMatrix.geometricForm M z.2 z.2 = r := by
  obtain ⟨k, j, ck, cj', hkj, hall, hM, hh, p1, p2⟩ := FUSSI2.nodes cs hirr hB χ
  obtain ⟨pt, Φ, h1, h2, -, h3, -, -, -, ⟨ρ4, H⟩, h7⟩ := FUSSI2.core cs hirr χ hm ck cj' hkj hall hB hM.symm hh p1 p2
  obtain ⟨f, hf⟩ := FUSSI2.L1_equiv (M := M) cs hkj hh hB
  let F : FUSSI2.E4 ≃ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearEquiv.prodCongr f f
  have hF : ∀ T i, F (FUSSI2.ry (Real.pi / χ.order) (Real.pi / (m * χ.order + 2)) T i) = FUSSI2.rv M k j χ.order m T i := by
    intro T i
    change (f _, f _) = _
    unfold FUSSI2.rv FUSSI2.ev
    rw [rotL_apply, hf, hf]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [smul_zero, sub_zero]; module
    · dsimp only; rw [smul_zero, add_zero]; module
  have hray : ∀ T i, FUSSNP.rays χ m (pt T i) = F (ρ4 (pt T i)) := fun T i => by
    rw [H.ray, hF]; exact (h1 T i).2
  refine ⟨Φ, ⟨h3.1, h3.2.1⟩, fun c hc => FUSSI2.fac_card H hh hm ((h7 c).1 hc), fun c hc v hv => ?_, ?_⟩
  · obtain ⟨c', g1, g2, g3⟩ := wall_all H hh hm ((h7 c).1 hc) hv
    refine ⟨c', (h7 c').2 g1, g2, fun l hl => ?_⟩
    obtain ⟨T, i, rfl⟩ := FUSSI2.fac_pt ((h7 c).1 hc) v hv
    rw [hray]
    refine g3 (l ∘ₗ F.toLinearMap) fun a ha => ?_
    obtain ⟨T', i', rfl⟩ := FUSSI2.fac_pt g1 a ha
    have := hl _ ha
    rwa [hray] at this
  · obtain ⟨β, β0, hβ⟩ := FUSSI2.form_ev cs hkj hall hM.symm hh
    refine ⟨β, β0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, i, rfl⟩ := h2 a ha
    have e := hβ i i
    rw [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at e
    rw [show FUSSNP.rays χ m (pt T i) = FUSSI2.rv M k j χ.order m T i from (h1 T i).2]
    unfold FUSSI2.rv
    rw [rotL_apply]
    simp only [smul_zero, sub_zero, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, e]
    linear_combination β * Real.cos_sq_add_sin_sq (T * (Real.pi / (m * χ.order + 2)))

theorem poly_of (hirr : IsIrreducible M) (hB : Fintype.card B = 2) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) :
    PolyAtRays cs χ m Φ := by
  obtain ⟨Φ', h0, hcard, hwall, hnorm⟩ := fan_walls cs hirr hB χ hm
  obtain rfl : Φ = Φ' := (FANONE.exactlyone B W M cs hirr χ m hm).1.unique hΦ h0
  obtain ⟨hF, hcop⟩ := hΦ
  change F75.IsCompleteFan ⊤ (FUSSNP.rays χ m) Φ at hF
  have hin : ∀ {c}, c ∈ facets Φ → c ∈ Φ := fun h => (Finset.mem_filter.1 h).1
  have hdim : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 4 := by rw [Module.finrank_prod, Module.finrank_finsupp_self, hB]
  have hmono : ∀ c d : Finset (Cop Bool (FussVtx B)), c ⊆ d → F75.coneOf (FUSSNP.rays χ m) c ⊆ F75.coneOf (FUSSNP.rays χ m) d := fun c d h => FTDIH.cone_mono h
  have hpt : ∀ z, ∃ c ∈ facets Φ, z ∈ F75.coneOf (FUSSNP.rays χ m) c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := facet_over hc
    exact ⟨d, hd, hmono c d hcd hz⟩
  have hsing : ∀ a : Cop Bool (FussVtx B), {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m) := fun a => by
    rw [FANUNIQ.vert_iff, ← hcop a.cp {a.vx}, Finset.image_singleton]
  have hne : (facets Φ).Nonempty := by obtain ⟨c, hc, -⟩ := hpt 0; exact ⟨c, hc⟩
  obtain ⟨L, hL, hstrict⟩ := FTDIH.strict_forms (ρ := FUSSNP.rays χ m) hne (fun c hc => hF.2.2.1 c (hin hc)) (fun c hc => by rw [hcard c hc, hdim]) (by rw [hdim]; norm_num)
    (fun c hc c' hc' => hF.2.2.2.1 c (hin hc) c' (hin hc')) hwall
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7⟩ := FTDIH.hull_data (ρ := FUSSNP.rays χ m) hne (fun c hc => Finset.card_pos.1 (by rw [hcard c hc]; norm_num)) (fun c hc => hF.2.2.1 c (hin hc)) hL hstrict hpt
    (R := rayset cs χ m) (fun c hc v hv => ⟨v, (hsing v).1 (hF.1.2 c (hin hc) _ (Finset.singleton_subset_iff.2 hv)), rfl⟩) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, hc, hvc⟩ := facet_over ((hsing v).2 hv)
      exact ⟨c, hc, v, Finset.singleton_subset_iff.1 hvc, rfl⟩)
  have hLf : ∀ c ∈ facets Φ, ∀ z, L c z ≤ f z := fun c hc z => by
    obtain ⟨d, hd, hz⟩ := hpt z
    rw [f1 d hd z hz]; exact (hstrict d hd z hz c hc).1
  refine ⟨⟨f, fun c hc => ?_, ⟨convex_univ, ?_⟩, ⟨f2, fun z z' h => ?_⟩, f4, f5⟩, ?_, fun c hc => ⟨L c, f6 c hc⟩, f7, ⟨L '' (facets Φ : Set _), (Finset.finite_toSet _).image _, fun c hc => ?_⟩, hnorm⟩
  · obtain ⟨d, hd, hcd⟩ := facet_over hc
    exact ⟨L d, fun z hz => f1 d hd z (hmono c d hcd hz)⟩
  · intro x _ y _ a b ha hb _
    obtain ⟨c, hc, hz⟩ := hpt (a • x + b • y)
    rw [f1 c hc _ hz, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hLf c hc x) ha) (mul_le_mul_of_nonneg_left (hLf c hc y) hb)
  · obtain ⟨c, hc, g⟩ := f3 z z' h
    exact ⟨c, hin hc, g⟩
  · have : rayset cs χ m ⊆ ⋃ c ∈ Φ, (FUSSNP.rays χ m) '' (c : Set _) := by
      rintro _ ⟨a, ha, rfl⟩
      exact Set.mem_biUnion ((hsing a).2 ha) ⟨a, by simp, rfl⟩
    exact ((Finset.finite_toSet Φ).biUnion fun c _ => (Finset.finite_toSet c).image _).subset this
  · refine ⟨L c, subset_convexHull ℝ _ ⟨c, hc, rfl⟩, Set.Subset.antisymm (fun z hz q hq => ?_) fun z hz => ?_⟩
    · have hcv : Convex ℝ {q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ | q z ≤ L c z} := by
        intro p hp q hq a b ha hb hab
        change (a • p + b • q) z ≤ L c z
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        have h1 : p z ≤ L c z := hp
        have h2 : q z ≤ L c z := hq
        calc a * p z + b * q z ≤ a * L c z + b * L c z := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
          _ = L c z := by rw [← add_mul, hab, one_mul]
      refine convexHull_min ?_ hcv hq
      rintro _ ⟨d, hd, rfl⟩
      exact (hstrict c hc z hz d hd).1
    · obtain ⟨d, hd, hz'⟩ := hpt z
      exact (hstrict d hd z hz' c hc).2 (le_antisymm (hstrict d hd z hz' c hc).1 (hz _ (subset_convexHull ℝ _ ⟨d, hd, rfl⟩)))

theorem unitProof_FUSSI2POLY : UNIT_FUSSI2POLY := by
  intro B W _ _ M _ _ cs hirr hB χ m hm
  refine ⟨(FANONE.exactlyone B W M cs hirr χ m hm).1, fun Φ h => poly_of cs hirr hB χ hm h, fun hm2 => ?_⟩
  obtain ⟨g1, g2⟩ := (FUSSNP.unitProof_FUSSNP B W M cs hirr χ).2 m hm2
  exact ⟨g1, fun Φ h => poly_of cs hirr hB χ hm ⟨(g2 Φ h).1.1.1, (g2 Φ h).1.1.2.1⟩⟩

/-- a Coxeter group of rank two with a finite entry is finite (copied from the private theorem of the same name in `Library.Steps.P4dmex`) -/
theorem finiteRankTwo {M : CoxeterMatrix (Fin 2)} {k : ℕ} (hk : 0 < k)
    (hm : M 0 1 = k) : Finite M.Group := by
  let cs := M.toCoxeterSystem
  let s := cs.simple 0
  let t := cs.simple 1
  let r := s * t
  have hs : s * s = 1 := cs.simple_mul_simple_self 0
  have hr : orderOf r = k := (F16.Glue.orderOf_simple_mul_simple cs 0 1).trans hm
  have hst : s * r = t := by simp [r, ← mul_assoc, hs]
  have hback : t * s = r ^ (k - 1) := by
    calc
      t * s = r⁻¹ := by simp [r, s, t, mul_inv_rev, cs.inv_simple]
      _ = r ^ (k - 1) := by
        apply inv_eq_of_mul_eq_one_left
        rw [← pow_succ, show k - 1 + 1 = k by omega, ← hr, pow_orderOf_eq_one]
  have hnormal (w : M.Group) : ∃ m : ℕ, w = r ^ m ∨ w = s * r ^ m := by
    refine cs.simple_induction_left (p := fun w => ∃ m : ℕ, w = r ^ m ∨ w = s * r ^ m)
      w ⟨0, Or.inl (pow_zero _).symm⟩ ?_
    intro w i hw
    obtain ⟨m, rfl | rfl⟩ := hw
    · fin_cases i
      · exact ⟨m, Or.inr rfl⟩
      · refine ⟨m + 1, Or.inr ?_⟩
        change t * r ^ m = s * r ^ (m + 1)
        rw [pow_succ', ← mul_assoc, hst]
    · fin_cases i
      · refine ⟨m, Or.inl ?_⟩
        change s * (s * r ^ m) = r ^ m
        rw [← mul_assoc, hs, one_mul]
      · refine ⟨k - 1 + m, Or.inl ?_⟩
        change t * (s * r ^ m) = r ^ (k - 1 + m)
        rw [← mul_assoc, hback, ← pow_add]
  let f : Fin k × Bool → M.Group := fun p => if p.2 then s * r ^ p.1.val else r ^ p.1.val
  refine Finite.of_surjective f ?_
  intro w
  obtain ⟨m, hw⟩ := hnormal w
  let j : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
  have hp : r ^ j.val = r ^ m := by
    change r ^ (m % k) = r ^ m
    rw [← hr, pow_mod_orderOf]
  rcases hw with rfl | rfl
  · exact ⟨(j, false), hp⟩
  · exact ⟨(j, true), congrArg (s * ·) hp⟩

theorem dihedral : DIHEDRAL := by
  intro h hh W _ cs
  have hf : Finite (CoxeterMatrix.I (h - 2)).Group := finiteRankTwo (k := h) (by omega) (by change (if (0 : Fin 2) = 1 then 1 else h - 2 + 2) = h; simp; omega)
  have hW : Finite W := Finite.of_equiv _ cs.mulEquiv.symm.toEquiv
  have χ₀ : Bicolouring cs :=
    { colour := fun i => decide (i = 1)
      comm := fun i j e => by
        have : i = j := by revert e; revert i j; decide
        subst this; exact Commute.refl _ }
  have hc : Nat.card W = 2 * h := by
    obtain ⟨F⟩ := P6DIHBR.exists_frame hh cs χ₀
    exact P6DIHBR.card_W F
  refine ⟨hW, hc, ⟨χ₀⟩, fun χ => ?_⟩
  obtain ⟨g1, g2⟩ := FANEXB.irrm hh cs χ
  refine ⟨g2, fun m hm => ?_⟩
  obtain ⟨⟨Φ, h1, -⟩, h2, -⟩ := unitProof_FUSSI2POLY (Fin 2) W _ cs g1 (by simp) χ m hm
  exact ⟨Φ, h1, h2 Φ h1⟩

end Main

end FUSSI2P
