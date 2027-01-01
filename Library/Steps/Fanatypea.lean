/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ftdih
public import Library.Steps.Viii93u

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## The statement -/

namespace FANATYPEA

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `P` is a convex polytope with `0` in its interior: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`. -/
def IsPolytope0 {U : Type} [AddCommGroup U] [Module ℝ U] (P : Set U) : Prop := (∃ S : Set U, S.Finite ∧ P = convexHull ℝ S) ∧ ∀ z : U, ∃ t : ℝ, 0 < t ∧ t • z ∈ P

/-- the heights for `n ≤ 4`: `1` at the two end nodes; `7/5` at the inner node of `A_3`; `8/5` at the two inner nodes of `A_4` -/
noncomputable def hgt (n j : ℕ) : ℝ := if j = 1 ∨ j = n then 1 else if n = 3 then 7 / 5 else 8 / 5

/-- the doubled cluster fan of type `A_n` is polytopal if and only if `n ≤ 4`.**
For every `n ≥ 1`, every finite Coxeter system with the matrix `A_n`, either colouring, the fundamental weights and every decoration:
(1) if `n ≤ 4`, there is a strictly convex function `f` that is linear on each cone of the fan and has the value `hgt n j` at each ray `ζ^m w (ω_j / 2)`; the set `{f ≤ 1}` is a convex
polytope with `0` in its interior, the fan is the fan of its faces, and the fan is also the normal fan of a convex polytope;
(2) there is a strictly convex function that is linear on each cone if and only if `n ≤ 4`;
(3) the fan is the fan of the faces of a convex polytope if and only if `n ≤ 4`; (4) the fan is the normal fan of a convex polytope if and only if `n ≤ 4`.

Source. A part of Theorems 5.1 and 5.2 and of Question 6.1 of "Convex polytopes and cluster stability spaces from doubled cluster fans": the types A_n.

Hand proof. Let `zeta = exp(pi i/(n+3))`; the Coxeter number of `A_n` is `n+1`.
Case `n >= 5`. Every convex function that is linear on the cones is linear (the rigidity theorem for `A_n`, `n >= 5`), so there is no strictly convex one, and the fan is not
the fan of the faces and not the normal fan of a convex polytope.
Case `1 <= n <= 4`. We write a strictly convex function.
(1) Model. Take `n+1` letters. The weights and their images under `W` are the vectors `e_S` of the proper nonempty letter sets `S`; each ray of the fan is a power of `zeta` times such a
vector. So a function that is linear on the cones is given by its heights on the rays.
(2) Criterion. A complete simplicial fan carries a strictly convex function with the given heights if, for each two rays that are not in one cone, the sum of the two ray vectors is also a
nonnegative combination of rays with a strictly smaller sum of heights. For then the function `f` with the heights is the least cost over all nonnegative expressions of a vector, and
the least cost is reached only on the expression in the cone of the vector.
(3) Exchange. Let two rays, moved to the angles `0` and `k pi/(n+3)`, belong to the letter sets `S` and `T`. The four blocks `S and T`, `S not T`, `T not S`, neither, have sizes that add
to `n+1`. If the two rays are not in one cone, then an identity between the vectors of these blocks with the coefficients `sin(k pi/(n+3))` replaces the two rays by others.
(4) Heights. Let the height of a ray of `S` depend on `j = |S|` only: `H = (1)` for `n = 1`, `(1, 1)` for `n = 2`, `(1, 7/5, 1)` for `n = 3`, `(1, 8/5, 8/5, 1)` for `n = 4`. For
each block size and each `k` the cost of the new expression is strictly smaller; this is a finite list of inequalities between the numbers `sin(k pi/(n+3))`, `n <= 4`.
(5) Polytopes. `P = {f <= 1}` is a convex polytope with `0` in its interior; its faces span the cones, so the fan is the face fan of `P`, and it is the normal fan of the polar polytope.

Fidelity. Only the types `A_n`, `n >= 1`, are here: the fan is polytopal (each of the three senses) if and only if `n <= 4`. Theorem 5.1 also has the other types and the
criterion with a spectral radius; these are not in this statement. For Question 6.1 this gives the answer yes for `A_1`, ..., `A_4` and no for `A_n`, `n >= 5`. The
heights for `A_3` and `A_4` are the printed ones. The print goes from the heights to convexity by `N y < 2y` and Proposition 5.3; the formal proof checks the exchange
inequalities directly, and it uses the rigidity theorem VIII93U for `n >= 5`. -/
def UNIT_FANATYPEA : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs) (ω : Fin n → Fin n →₀ ℝ),
    IsFundamentalWeights (_root_.CoxeterMatrix.A n) ω → ∀ k, IsDecoration cs χ k →
    (n ≤ 4 → ∃ f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f ∧
      (∀ (m : ℤ) (w : W) (i : Fin n), f (zpw χ m (wmul cs w ((1 / 2 : ℝ) • ω i, 0))) = hgt n ((i : ℕ) + 1)) ∧
      IsPolytope0 {z | f z ≤ 1} ∧ IsFaceFanOf cs χ ω k {z | f z ≤ 1} ∧
      ∃ Q : Set (((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ), Q.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ Q)) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ n ≤ 4) ∧
    ((∃ P, IsPolytope0 P ∧ IsFaceFanOf cs χ ω k P) ↔ n ≤ 4) ∧
    ((∃ Q : Set (((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ), Q.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ Q)) ↔ n ≤ 4)

end FANATYPEA

/-! ## 2. A criterion for strictly convex heights on a complete simplicial fan -/

namespace FANATYPEA

open F1 F16 F74

section Crit
variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type} [LinearOrder ι]

/-- a point of the open cone over `c` that is in no proper subspace spanned by rays -/
theorem generic_pt (ρ : ι → U) (G c : Finset ι) (hs : ∀ x, ∃ l : ι → ℝ, x = ∑ a ∈ c, l a • ρ a) :
    ∃ b : ι → ℝ, (∀ a ∈ c, 0 < b a) ∧ ∀ S ⊆ G, (∑ a ∈ c, b a • ρ a) ∈ Submodule.span ℝ (ρ '' (S : Set ι)) → Submodule.span ℝ (ρ '' (S : Set ι)) = ⊤ := by
  classical
  let Hs : Finset (Submodule ℝ U) := (G.powerset.image fun S : Finset ι => Submodule.span ℝ (ρ '' (S : Set ι))).filter (· ≠ ⊤)
  have hne : (⋃ H ∈ Hs, (H : Set U)) ≠ Set.univ :=
    Subspace.biUnion_ne_univ_of_top_notMem fun h => (Finset.mem_filter.1 h).2 rfl
  obtain ⟨p0, hp0⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  have hp0' : ∀ H ∈ Hs, p0 ∉ H := fun H hH h => hp0 (Set.mem_iUnion₂.2 ⟨H, hH, h⟩)
  obtain ⟨l, hl⟩ := hs p0
  set q : U := ∑ a ∈ c, ρ a with hq
  have hfin : (⋃ H ∈ Hs, {t : ℝ | p0 + t • q ∈ H}).Finite := by
    refine Set.Finite.biUnion Hs.finite_toSet fun H hH => Set.Subsingleton.finite ?_
    intro t ht t' ht'
    by_contra hne
    have h1 : (t - t') • q ∈ H := by
      have := H.sub_mem ht ht'
      rwa [show p0 + t • q - (p0 + t' • q) = (t - t') • q by rw [sub_smul]; abel] at this
    have h2 : q ∈ H := (H.smul_mem_iff (sub_ne_zero.2 hne)).1 h1
    have h3 := H.sub_mem ht (H.smul_mem t h2)
    rw [add_sub_cancel_right] at h3
    exact hp0' H hH h3
  obtain ⟨t, ht, ht2⟩ := ((Set.Ioi_infinite (∑ a ∈ c, |l a|)).sdiff hfin).nonempty
  have e : ∑ a ∈ c, (t + l a) • ρ a = p0 + t • q := by
    rw [hl, hq, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [add_smul, add_comm]
  refine ⟨fun a => t + l a, fun a ha => ?_, fun S hS hp => ?_⟩
  · have h1 : |l a| ≤ ∑ a ∈ c, |l a| := Finset.single_le_sum (f := fun a => |l a|) (fun _ _ => abs_nonneg _) ha
    have h2 := neg_abs_le (l a)
    have h3 : (∑ a ∈ c, |l a|) < t := ht
    linarith
  · by_contra hn
    rw [e] at hp
    exact ht2 (Set.mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨S, Finset.mem_powerset.2 hS, rfl⟩, hn⟩, hp⟩)

/-- among the nonnegative combinations of the rays that give `p` one has the least cost -/
theorem exists_min (ρ : ι → U) (G : Finset ι) (h : ι → ℝ) (hpos : ∀ v ∈ G, 0 < h v) (p : U) (b : ι → ℝ) (hb : ∀ v, 0 ≤ b v) (hb0 : ∀ v, v ∉ G → b v = 0)
    (hbp : ∑ v ∈ G, b v • ρ v = p) :
    ∃ a : ι → ℝ, (∀ v, 0 ≤ a v) ∧ (∀ v, v ∉ G → a v = 0) ∧ ∑ v ∈ G, a v • ρ v = p ∧
      ∀ a' : ι → ℝ, (∀ v, 0 ≤ a' v) → (∀ v, v ∉ G → a' v = 0) → ∑ v ∈ G, a' v • ρ v = p → ∑ v ∈ G, a v * h v ≤ ∑ v ∈ G, a' v * h v := by
  classical
  let φ := (Module.finBasis ℝ U).equivFun
  let C : ℝ := ∑ v ∈ G, b v * h v
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun v => Set.Icc 0 (if v ∈ G then C / h v else 0)) ∩
    {a | ∀ i, ∑ v ∈ G, a v * φ (ρ v) i = φ p i}
  have hφ : ∀ a : ι → ℝ, (∀ i, ∑ v ∈ G, a v * φ (ρ v) i = φ p i) ↔ ∑ v ∈ G, a v • ρ v = p := by
    intro a
    rw [← φ.injective.eq_iff, map_sum, funext_iff]
    refine forall_congr' fun i => ?_
    rw [Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun v => isCompact_Icc).inter_right ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const) continuous_const
  have hin : ∀ a : ι → ℝ, (∀ v, 0 ≤ a v) → (∀ v, v ∉ G → a v = 0) → ∑ v ∈ G, a v • ρ v = p → ∑ v ∈ G, a v * h v ≤ C → a ∈ K := by
    intro a h1 h2 h3 h4
    refine ⟨fun v _ => ⟨h1 v, ?_⟩, (hφ a).2 h3⟩
    split_ifs with hv
    · rw [le_div_iff₀ (hpos v hv)]
      exact (Finset.single_le_sum (f := fun v => a v * h v) (fun u hu => mul_nonneg (h1 u) (hpos u hu).le) hv).trans h4
    · exact (h2 v hv).le
  have hbK : b ∈ K := hin b hb hb0 hbp le_rfl
  obtain ⟨a, haK, hmin⟩ := hK.exists_isMinOn ⟨b, hbK⟩ (f := fun a : ι → ℝ => ∑ v ∈ G, a v * h v)
    (continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const).continuousOn
  have ha1 : ∀ v, 0 ≤ a v := fun v => (haK.1 v trivial).1
  have ha2 : ∀ v, v ∉ G → a v = 0 := fun v hv => by
    have := (haK.1 v trivial).2
    rw [ite_eq_right hv] at this
    exact le_antisymm this (ha1 v)
  refine ⟨a, ha1, ha2, (hφ a).1 haK.2, fun a' h1 h2 h3 => ?_⟩
  rcases le_total (∑ v ∈ G, a' v * h v) C with h4 | h4
  · exact hmin (hin a' h1 h2 h3 h4)
  · exact (hmin hbK).trans h4

/-- Let `Φ` be the faces of a complete simplicial fan with the rays `ρ v`, `v ∈ G`, and let `h v > 0`. Suppose that a set of pairwise joined rays has at most `dim U` elements
and is a face if it has `dim U` elements. If for each pair of rays that are not joined the sum is a combination of rays of smaller cost, then the linear form of each facet is
strictly below `h` at each ray that is not in the facet. -/
theorem crit {ρ : ι → U} {Φ : Finset (Finset ι)} {G : Finset ι} {h : ι → ℝ} (hG : ∀ v, v ∈ G ↔ {v} ∈ Φ) (hdown : ∀ s ∈ Φ, ∀ t, t ⊆ s → t ∈ Φ)
    (hpos : ∀ v ∈ G, 0 < h v) (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι))
    (hint : ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c'))
    (hclq : ∀ S ⊆ G, (∀ v ∈ S, ∀ w ∈ S, ({v, w} : Finset ι) ∈ Φ) → S.card ≤ Module.finrank ℝ U ∧ (S.card = Module.finrank ℝ U → S ∈ Φ))
    (hEx : ∀ v ∈ G, ∀ w ∈ G, ({v, w} : Finset ι) ∈ Φ ∨
      ∃ m : ι → ℝ, (∀ x, 0 ≤ m x) ∧ (∀ x, x ∉ G → m x = 0) ∧ ρ v + ρ w = ∑ x ∈ G, m x • ρ x ∧ ∑ x ∈ G, m x * h x < h v + h w)
    {c : Finset ι} (hc : c ∈ Φ) (hcard : c.card = Module.finrank ℝ U) {l : U →ₗ[ℝ] ℝ} (hl : ∀ a ∈ c, l (ρ a) = h a) :
    ∀ v ∈ G, l (ρ v) ≤ h v ∧ (v ∉ c → l (ρ v) < h v) := by
  classical
  have hcG : c ⊆ G := fun v hv => (hG v).2 (hdown c hc _ (Finset.singleton_subset_iff.2 hv))
  have hs : ∀ x, ∃ l : ι → ℝ, x = ∑ a ∈ c, l a • ρ a := by
    intro x
    have h1 : Submodule.span ℝ (Set.range fun a : c => ρ (a : ι)) = ⊤ := (hI c hc).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hcard])
    have h2 : x ∈ Submodule.span ℝ (Set.range fun a : c => ρ (a : ι)) := by rw [h1]; trivial
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h2
    refine ⟨fun a => if ha : a ∈ c then g ⟨a, ha⟩ else 0, ?_⟩
    rw [← hg, ← Finset.sum_coe_sort c]
    exact Finset.sum_congr rfl fun a _ => by
      show g a • ρ (a : ι) = (if ha : (a : ι) ∈ c then g ⟨a, ha⟩ else 0) • ρ (a : ι)
      rw [dite_eq_left a.2]
  obtain ⟨b, hb, hgen⟩ := generic_pt ρ G c hs
  set p := ∑ a ∈ c, b a • ρ a with hp
  -- combinations over `c` as combinations over `G`
  have ext0 : ∀ (g : ι → ℝ), ∑ a ∈ G, (if a ∈ c then g a else 0) • ρ a = ∑ a ∈ c, g a • ρ a := by
    intro g
    rw [← Finset.sum_subset hcG fun a _ ha => by rw [ite_eq_right ha, zero_smul]]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
  have ext1 : ∀ (g : ι → ℝ), ∑ a ∈ G, (if a ∈ c then g a else 0) * h a = l (∑ a ∈ c, g a • ρ a) := by
    intro g
    rw [← Finset.sum_subset hcG fun a _ ha => by rw [ite_eq_right ha, zero_mul], map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha, map_smul, hl a ha, smul_eq_mul]
  obtain ⟨a, ha1, ha2, ha3, hmin⟩ := exists_min ρ G h hpos p (fun v => if v ∈ c then b v else 0)
    (fun v => by split_ifs with hv; exacts [(hb v hv).le, le_rfl]) (fun v hv => ite_eq_right fun hv' => hv (hcG hv')) (ext0 b)
  -- the support of the least combination is a set of pairwise joined rays
  let S := G.filter fun v => 0 < a v
  have hSG : S ⊆ G := Finset.filter_subset _ _
  have haS : ∀ v ∈ G, v ∉ S → a v = 0 := fun v hv hvS => le_antisymm (not_lt.1 fun h => hvS (Finset.mem_filter.2 ⟨hv, h⟩)) (ha1 v)
  have hS : ∀ v ∈ S, ∀ w ∈ S, ({v, w} : Finset ι) ∈ Φ := by
    intro v hv w hw
    obtain ⟨hvG, hv0⟩ := Finset.mem_filter.1 hv
    obtain ⟨hwG, hw0⟩ := Finset.mem_filter.1 hw
    by_contra hn
    have hvw : v ≠ w := fun h => hn (by rw [← h, Finset.pair_eq_singleton]; exact (hG v).1 hvG)
    obtain ⟨m, hm0, hmG, hm1, hm2⟩ := (hEx v hvG w hwG).resolve_left hn
    set t := min (a v) (a w) with ht
    have ht0 : 0 < t := lt_min hv0 hw0
    have hsum : ∀ g : ι → ℝ, ∑ x ∈ G, ((if x = v then t else 0) + (if x = w then t else 0)) * g x = t * (g v + g w) := by
      intro g
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', hvG, hwG, ite_true]
      ring
    have hsum' : ∑ x ∈ G, ((if x = v then t else 0) + (if x = w then t else 0)) • ρ x = t • (ρ v + ρ w) := by
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hvG, hwG, ite_true, smul_add]
    have h5 := hmin (fun x => a x - ((if x = v then t else 0) + (if x = w then t else 0)) + t * m x) (fun x => by
        have h1 := mul_nonneg ht0.le (hm0 x)
        have h2 := ha1 x
        try dsimp only
        by_cases e1 : x = v
        · have e2 : x ≠ w := fun h => hvw (e1.symm.trans h)
          rw [ite_eq_left e1, ite_eq_right e2, e1]
          rw [e1] at h1
          have := min_le_left (a v) (a w); linarith
        · by_cases e2 : x = w
          · rw [ite_eq_right e1, ite_eq_left e2, e2]
            rw [e2] at h1
            have := min_le_right (a v) (a w); linarith
          · rw [ite_eq_right e1, ite_eq_right e2]; linarith)
      (fun x hx => by
        have e1 : x ≠ v := fun h => hx (h ▸ hvG)
        have e2 : x ≠ w := fun h => hx (h ▸ hwG)
        try dsimp only
        rw [ha2 x hx, hmG x hx, ite_eq_right e1, ite_eq_right e2]; ring)
      (by
        simp only [add_smul (a _ - _), sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum', mul_smul, ← Finset.smul_sum, ← hm1, ha3]
        abel)
    simp only [add_mul (a _ - _), sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, mul_assoc, ← Finset.mul_sum] at h5
    have h6 := mul_lt_mul_of_pos_left hm2 ht0
    linarith
  have hpS : p = ∑ x ∈ S, a x • ρ x := by
    rw [← ha3]; exact (Finset.sum_subset hSG fun x hx hxS => by rw [haS x hx hxS, zero_smul]).symm
  have hspan : ∀ T : Finset ι, ∀ g : ι → ℝ, ∑ x ∈ T, g x • ρ x ∈ Submodule.span ℝ (ρ '' (T : Set ι)) := fun T g =>
    Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hdimT : ∀ T ⊆ G, p ∈ Submodule.span ℝ (ρ '' (T : Set ι)) → Module.finrank ℝ U ≤ T.card := by
    intro T hT hpT
    have h1 := hgen T hT hpT
    have h2 := finrank_span_finset_le_card (R := ℝ) (T.image ρ)
    rw [Set.finrank, Finset.coe_image, h1, finrank_top] at h2
    exact h2.trans Finset.card_image_le
  obtain ⟨hS1, hS2⟩ := hclq S hSG hS
  have hScard : S.card = Module.finrank ℝ U := le_antisymm hS1 (hdimT S hSG (by rw [hpS]; exact hspan S a))
  have hSΦ := hS2 hScard
  have hSc : S = c := by
    have h1 : p ∈ coneOf ρ S ∩ coneOf ρ c := ⟨⟨a, fun x _ => ha1 x, hpS⟩, ⟨b, fun x hx => (hb x hx).le, hp⟩⟩
    rw [hint S hSΦ c hc] at h1
    obtain ⟨g, -, hg⟩ := h1
    have h2 := hdimT (S ∩ c) (Finset.inter_subset_left.trans hSG) (by rw [hg]; exact hspan _ g)
    have h3 : S ∩ c = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hScard]; exact h2)
    have h4 : S ∩ c = c := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard]; exact h2)
    rw [← h3, h4]
  have hcost : ∑ v ∈ G, a v * h v = l p := by
    rw [hpS, map_sum, ← Finset.sum_subset hSG fun x hx hxS => by rw [haS x hx hxS, zero_mul]]
    exact Finset.sum_congr rfl fun x hx => by rw [map_smul, smul_eq_mul, hl x (hSc ▸ hx)]
  -- the weak inequality
  have weak : ∀ v ∈ G, l (ρ v) ≤ h v := by
    intro v hv
    obtain ⟨r, hr⟩ := hs (ρ v)
    obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ c, 0 ≤ b u - ε * r u := by
      by_cases hce : c.Nonempty
      · obtain ⟨u0, hu0, hu0m⟩ := c.exists_min_image (fun u => b u / (1 + |r u|)) hce
        have h1 : ∀ u, 0 < 1 + |r u| := fun u => by have := abs_nonneg (r u); linarith
        refine ⟨b u0 / (1 + |r u0|), div_pos (hb u0 hu0) (h1 u0), fun u hu => ?_⟩
        have h2 := hu0m u hu
        rw [le_div_iff₀ (h1 u)] at h2
        have h3 : 0 < b u0 / (1 + |r u0|) := div_pos (hb u0 hu0) (h1 u0)
        have h4 := mul_le_mul_of_nonneg_left ((le_abs_self (r u)).trans (show |r u| ≤ 1 + |r u| by linarith)) h3.le
        linarith
      · exact ⟨1, one_pos, fun u hu => absurd ⟨u, hu⟩ hce⟩
    have h1 : ∑ x ∈ G, (if x = v then ε else 0) • ρ x = ε • ρ v := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', hv, ite_true]
    have h2 : ∑ x ∈ G, (if x = v then ε else 0) * h x = ε * h v := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hv, ite_true]
    have h3 : ∑ u ∈ c, (b u - ε * r u) • ρ u = p - ε • ρ v := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hr, ← hp]
    have h4 := hmin (fun x => (if x ∈ c then b x - ε * r x else 0) + if x = v then ε else 0) (fun x => by
        try dsimp only
        refine add_nonneg ?_ ?_
        · split_ifs with hx; exacts [hεb x hx, le_rfl]
        · split_ifs; exacts [hε.le, le_rfl])
      (fun x hx => by
        try dsimp only
        rw [ite_eq_right fun e => hx (hcG e), ite_eq_right (show x ≠ v from fun e => hx (by rw [e]; exact hv)), add_zero])
      (by simp only [add_smul, Finset.sum_add_distrib]; rw [ext0 fun x => b x - ε * r x, h1, h3, sub_add_cancel])
    simp only [add_mul, Finset.sum_add_distrib] at h4
    rw [ext1 fun x => b x - ε * r x, h2, h3, hcost, map_sub, map_smul, smul_eq_mul] at h4
    have h5 : 0 ≤ ε * (h v - l (ρ v)) := by linarith
    have := nonneg_of_mul_nonneg_right h5 hε
    linarith
  refine fun v hv => ⟨weak v hv, fun hvc => ?_⟩
  obtain ⟨u, hu, hn⟩ : ∃ u ∈ c, ({v, u} : Finset ι) ∉ Φ := by
    by_contra hcon
    push Not at hcon
    have h1 := (hclq (insert v c) (Finset.insert_subset hv hcG) (by
      intro x hx y hy
      rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · rw [Finset.pair_eq_singleton]; exact (hG _).1 hv
      · exact hcon y hy'
      · rw [Finset.pair_comm]; exact hcon x hx'
      · exact hdown c hc _ (Finset.insert_subset hx' (Finset.singleton_subset_iff.2 hy')))).1
    rw [Finset.card_insert_of_notMem hvc, hcard] at h1
    omega
  obtain ⟨m, hm0, -, hm1, hm2⟩ := (hEx v hv u (hcG hu)).resolve_left hn
  have h1 := congrArg l hm1
  rw [map_add, hl u hu, map_sum] at h1
  have h2 : ∑ x ∈ G, l (m x • ρ x) ≤ ∑ x ∈ G, m x * h x := Finset.sum_le_sum fun x hx => by
    rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (weak x hx) (hm0 x)
  linarith

end Crit

end FANATYPEA

namespace FANATYPEA

open F1 F16 F74 FANREAL FANPOLY FANZETA
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Scale
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

theorem cone_scaled {ρ : ι → U} {t : ι → ℝ} (ht : ∀ v, 0 < t v) (c : Finset ι) : coneOf (fun v => t v • ρ v) c = coneOf ρ c := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun a => l a * t a, fun a ha => mul_nonneg (hl a ha) (ht a).le, Finset.sum_congr rfl fun a _ => by rw [smul_smul]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun a => l a * (t a)⁻¹, fun a ha => mul_nonneg (hl a ha) (inv_pos.2 (ht a)).le, Finset.sum_congr rfl fun a _ => by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (ht a).ne', mul_one]⟩

theorem ray_ne' {ρ : ι → U} {v : ι} (h : LinearIndependent ℝ fun a : ({v} : Finset ι) => ρ (a : ι)) : ρ v ≠ 0 :=
  h.ne_zero (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset ι))

theorem ray_in {ρ : ι → U} {Φ : Finset (Finset ι)} (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι))
    (hint : ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) {v : ι} (hv : {v} ∈ Φ) {c : Finset ι} (hc : c ∈ Φ) (h : ρ v ∈ coneOf ρ c) : v ∈ c := by
  by_contra hvc
  have h1 : ρ v ∈ coneOf ρ {v} ∩ coneOf ρ c := ⟨⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩, h⟩
  rw [hint _ hv c hc, Finset.singleton_inter_of_notMem hvc] at h1
  obtain ⟨l, -, e⟩ := h1
  exact ray_ne' (hI _ hv) (by simpa using e)

/-- the linear function with given values on the rays of a maximal cone -/
theorem exists_form [FiniteDimensional ℝ U] {ρ : ι → U} {c : Finset ι} (hI : LinearIndependent ℝ fun a : c => ρ (a : ι)) (hc : c.card = Module.finrank ℝ U) (hne : c.Nonempty)
    (h : ι → ℝ) : ∃ L : U →ₗ[ℝ] ℝ, ∀ a ∈ c, L (ρ a) = h a := by
  have : Nonempty c := hne.to_subtype
  let b := basisOfLinearIndependentOfCardEqFinrank hI (by rw [Fintype.card_coe]; exact hc)
  refine ⟨b.constr ℝ fun a : c => h a, fun a ha => ?_⟩
  have h1 := b.constr_basis ℝ (fun a : c => h a) ⟨a, ha⟩
  rwa [show b ⟨a, ha⟩ = ρ a by simp [b]] at h1

/-- Heights on the rays of a complete simplicial fan with the exchange property give a convex polytope that has the fan as the fan of its faces. -/
theorem heights [FiniteDimensional ℝ U] {ρ : ι → U} {Φ Ft : Finset (Finset ι)} {G : Finset ι} {h : ι → ℝ} (hG : ∀ v, v ∈ G ↔ {v} ∈ Φ) (hdown : ∀ s ∈ Φ, ∀ t, t ⊆ s → t ∈ Φ)
    (hpos : ∀ v, 0 < h v) (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι))
    (hint : ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c'))
    (hclq : ∀ S ⊆ G, (∀ v ∈ S, ∀ w ∈ S, ∃ s ∈ Φ, v ∈ s ∧ w ∈ s) → S.card ≤ Module.finrank ℝ U ∧ (S.card = Module.finrank ℝ U → S ∈ Φ))
    (hEx : ∀ v ∈ G, ∀ w ∈ G, (∃ s ∈ Φ, v ∈ s ∧ w ∈ s) ∨ ∃ m : ι → ℝ, (∀ x, 0 ≤ m x) ∧ (∀ x, x ∉ G → m x = 0) ∧ ρ v + ρ w = ∑ x ∈ G, m x • ρ x ∧
      ∑ x ∈ G, m x * h x < h v + h w)
    (hne : Ft.Nonempty) (hXi : ∀ c ∈ Ft, c ∈ Φ) (hcard : ∀ c ∈ Ft, c.card = Module.finrank ℝ U) (hcne : ∀ c ∈ Ft, c.Nonempty)
    (hcover : ∀ t ∈ Φ, ∃ c ∈ Ft, t ⊆ c) (hpt : ∀ z, ∃ c ∈ Ft, z ∈ coneOf ρ c) :
    ∃ f : U → ℝ, (∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf ρ c, f z = L z) ∧ (∀ z z', f (z + z') ≤ f z + f z') ∧
      (∀ z z', f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ coneOf ρ c ∧ z' ∈ coneOf ρ c) ∧ (∀ v ∈ G, f (ρ v) = h v) ∧
      (∃ S : Set U, S.Finite ∧ {z | f z ≤ 1} = convexHull ℝ S) ∧ (∀ z, ∃ t : ℝ, 0 < t ∧ f (t • z) ≤ 1) ∧
      (∀ c ∈ Ft, ∃ L : U →ₗ[ℝ] ℝ, (∀ p ∈ {z | f z ≤ 1}, L p ≤ 1) ∧ coneOf ρ c = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ {z | f z ≤ 1}, L p = 1 ∧ z = t • p}) ∧
      ∃ Q : Set (U →ₗ[ℝ] ℝ), Q.Finite ∧ ∀ c ∈ Ft, ∃ p ∈ convexHull ℝ Q, coneOf ρ c = {z | ∀ q ∈ convexHull ℝ Q, q z ≤ p z} := by
  classical
  have hGc : ∀ {c}, c ∈ Φ → ∀ {v}, v ∈ c → v ∈ G := fun hc _ hv => (hG _).2 (hdown _ hc _ (Finset.singleton_subset_iff.2 hv))
  have hpair : ∀ v w, (∃ s ∈ Φ, v ∈ s ∧ w ∈ s) ↔ ({v, w} : Finset ι) ∈ Φ := fun v w =>
    ⟨fun ⟨s, hs, h1, h2⟩ => hdown s hs _ (by intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx; exacts [h1, by rwa [Finset.mem_singleton.1 hx]]),
      fun h => ⟨_, h, by simp, by simp⟩⟩
  simp only [hpair] at hclq hEx
  have hforms : ∀ c : Finset ι, ∃ L : U →ₗ[ℝ] ℝ, c ∈ Ft → ∀ a ∈ c, L (ρ a) = h a := fun c => by
    by_cases hc : c ∈ Ft
    · obtain ⟨L, hL⟩ := exists_form (hI c (hXi c hc)) (hcard c hc) (hcne c hc) h
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose L hL using hforms
  have hcrit : ∀ c ∈ Ft, ∀ v ∈ G, L c (ρ v) ≤ h v ∧ (v ∉ c → L c (ρ v) < h v) := fun c hc =>
    crit hG hdown (fun v _ => hpos v) hI hint hclq hEx (hXi c hc) (hcard c hc) (hL c hc)
  -- the rays with the height one
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ι → U, ρ' = fun v => (h v)⁻¹ • ρ v := ⟨_, rfl⟩
  have hinv : ∀ v, 0 < (h v)⁻¹ := fun v => inv_pos.2 (hpos v)
  have hcone : ∀ c, coneOf ρ' c = coneOf ρ c := fun c => by rw [hρ']; exact cone_scaled hinv c
  have hval' : ∀ c v, L c (ρ' v) = (h v)⁻¹ * L c (ρ v) := fun c v => by rw [hρ', map_smul, smul_eq_mul]
  have hL1 : ∀ c ∈ Ft, ∀ a ∈ c, L c (ρ' a) = 1 := fun c hc a ha => by rw [hval', hL c hc a ha, inv_mul_cancel₀ (hpos a).ne']
  have hle : ∀ c ∈ Ft, ∀ v ∈ G, L c (ρ' v) ≤ 1 ∧ (v ∉ c → L c (ρ' v) < 1) := fun c hc v hv => by
    rw [hval', inv_mul_le_iff₀ (hpos v), inv_mul_lt_iff₀ (hpos v), mul_one]
    exact hcrit c hc v hv
  have hstrict : ∀ c0 ∈ Ft, ∀ x ∈ coneOf ρ' c0, ∀ c ∈ Ft, L c x ≤ L c0 x ∧ (L c x = L c0 x → x ∈ coneOf ρ' c) := by
    rintro c0 h0 _ ⟨l, hl, rfl⟩ c hc
    have e0 : L c0 (∑ a ∈ c0, l a • ρ' a) = ∑ a ∈ c0, l a := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hL1 c0 h0 a ha, smul_eq_mul, mul_one]
    have e1 : L c (∑ a ∈ c0, l a • ρ' a) = ∑ a ∈ c0, l a * L c (ρ' a) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul]
    have h1 : ∀ a ∈ c0, l a * L c (ρ' a) ≤ l a := fun a ha => mul_le_of_le_one_right (hl a ha) (hle c hc a (hGc (hXi c0 h0) ha)).1
    rw [e0, e1]
    refine ⟨Finset.sum_le_sum h1, fun h => ?_⟩
    have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 h
    have h3 : ∀ a ∈ c0, a ∉ c → l a = 0 := fun a ha hac => by
      by_contra hla
      have h4 := (hle c hc a (hGc (hXi c0 h0) ha)).2 hac
      have h5 := h2 a ha
      have h6 : L c (ρ' a) = 1 := mul_left_cancel₀ hla (by rw [h5, mul_one])
      exact absurd h6 h4.ne
    refine cone_mono (Finset.inter_subset_right (s₁ := c0)) ⟨l, fun a ha => hl a (Finset.mem_inter.1 ha).1, ?_⟩
    refine (Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_).symm
    rw [h3 a ha fun h => hna (Finset.mem_inter.2 ⟨ha, h⟩), zero_smul]
  have hI' : ∀ c ∈ Ft, LinearIndependent ℝ fun a : c => ρ' (a : ι) := fun c hc => by
    have := (hI c (hXi c hc)).units_smul fun a : c => Units.mk0 _ (hinv (a : ι)).ne'
    rw [hρ']; exact this
  obtain ⟨f, f1, f2, f3, f4, f5, f6, -⟩ := FTDIH.hull_data (ρ := ρ') hne hcne hI' hL1 hstrict
      (fun z => by obtain ⟨c, hc, h⟩ := hpt z; exact ⟨c, hc, by rw [hcone]; exact h⟩) (R := ρ' '' (G : Set ι))
      (fun c hc v hv => ⟨v, hGc (hXi c hc) hv, rfl⟩) (by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨c, hc, hvc⟩ := hcover _ ((hG v).1 hv)
        exact ⟨c, hc, v, Finset.singleton_subset_iff.1 hvc, rfl⟩)
  have hlin : ∀ (t : ℝ) (z), 0 ≤ t → f (t • z) = t * f z := by
    intro t z ht
    obtain ⟨c, hc, h⟩ := hpt z
    have h' : t • z ∈ coneOf ρ c := by
      obtain ⟨l, hl, rfl⟩ := h
      exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [Finset.smul_sum]; simp only [smul_smul]⟩
    rw [f1 c hc z (by rw [hcone]; exact h), f1 c hc (t • z) (by rw [hcone]; exact h'), map_smul, smul_eq_mul]
  refine ⟨f, fun c hc => ?_, f2, fun z z' h => ?_, fun v hv => ?_, ⟨_, G.finite_toSet.image _, f5.symm⟩, fun z => ?_, fun c hc => ⟨L c, ?_⟩, L '' (Ft : Set (Finset ι)), Ft.finite_toSet.image _, fun c hc => ⟨L c, subset_convexHull ℝ _ ⟨c, hc, rfl⟩, ?_⟩⟩
  · obtain ⟨d, hd, hcd⟩ := hcover c hc
    exact ⟨L d, fun z hz => f1 d hd z (by rw [hcone]; exact cone_mono hcd hz)⟩
  · obtain ⟨c, hc, h1, h4⟩ := f3 z z' h
    rw [hcone] at h1 h4
    exact ⟨c, hXi c hc, h1, h4⟩
  · have h1 := f4 _ ⟨v, hv, rfl⟩
    have h2 : ρ v = h v • ρ' v := by rw [hρ', smul_smul, mul_inv_cancel₀ (hpos v).ne', one_smul]
    rw [h2, hlin _ _ (hpos v).le, h1, mul_one]
  · refine ⟨(1 + |f z|)⁻¹, by positivity, ?_⟩
    rw [hlin _ _ (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    linarith [le_abs_self (f z)]
  · have h := f6 c hc
    rw [f5, hcone] at h
    exact h
  · ext z
    constructor
    · intro hz q hq
      have h1 : convexHull ℝ (L '' (Ft : Set (Finset ι))) ⊆ {q : U →ₗ[ℝ] ℝ | q z ≤ L c z} :=
        convexHull_min (by rintro _ ⟨d, hd, rfl⟩; exact (hstrict c hc z (by rw [hcone]; exact hz) d hd).1) (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
      exact h1 hq
    · intro h
      obtain ⟨c0, h0, hz⟩ := hpt z
      have h1 := h _ (subset_convexHull ℝ _ ⟨c0, h0, rfl⟩)
      have h2 := hstrict c0 h0 z (by rw [hcone]; exact hz) c hc
      have h3 := h2.2 (le_antisymm h2.1 h1)
      rwa [hcone] at h3

end Scale

end FANATYPEA

/-! ## Cyclic intervals of letters, and laminar families of sets -/

namespace FANATYPEA

section Cyc

/-- the letter with the residue `r` modulo `n + 1` -/
def xr (b n r : ℕ) : ℕ :=
  if b = 1 then (if 2 * r ≤ n + 1 then 2 * r - 1 else 2 * (n + 1 - r)) else (if 2 * r ≤ n then 2 * r else 2 * (n + 1 - r) - 1)

theorem xr_lt {b n r : ℕ} (h : r < n + 1) : xr b n r < n + 1 := by unfold xr; split_ifs <;> omega

theorem xr_inj {b n r r' : ℕ} (h : r < n + 1) (h' : r' < n + 1) (e : xr b n r = xr b n r') : r = r' := by
  unfold xr at e; split_ifs at e <;> omega

theorem res_lt (n : ℕ) (a : ℤ) : (a % ((n + 1 : ℕ) : ℤ)).toNat < n + 1 := by
  have h1 := Int.emod_nonneg a (show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < ((n + 1 : ℕ) : ℤ) by omega)
  omega

/-- the periodic sequence of letters -/
def xf (b n : ℕ) (a : ℤ) : Fin (n + 1) := ⟨xr b n (a % ((n + 1 : ℕ) : ℤ)).toNat, xr_lt (res_lt n a)⟩

variable {b n : ℕ}

theorem xf_per (a q : ℤ) : xf b n (a + ((n + 1 : ℕ) : ℤ) * q) = xf b n a := by
  unfold xf; simp only [Int.add_mul_emod_self_left]

theorem xf_per1 (a : ℤ) : xf b n (a + ((n + 1 : ℕ) : ℤ)) = xf b n a := by
  have := xf_per (b := b) (n := n) a 1; rwa [mul_one] at this

theorem xf_inj {a a' : ℤ} (e : xf b n a = xf b n a') (h1 : a - a' < n + 1) (h2 : a' - a < n + 1) : a = a' := by
  have h3 := xr_inj (res_lt n a) (res_lt n a') (Fin.mk.inj e)
  have h4 := Int.emod_nonneg a (show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega)
  have h5 := Int.emod_nonneg a' (show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega)
  have h6 : a % ((n + 1 : ℕ) : ℤ) = a' % ((n + 1 : ℕ) : ℤ) := by omega
  have h7 : ((n + 1 : ℕ) : ℤ) ∣ a - a' := Int.ModEq.dvd (Int.ModEq.symm h6)
  have h8 := Int.eq_zero_of_abs_lt_dvd h7 (by rw [abs_lt]; constructor <;> push_cast <;> omega)
  omega

/-- values of the sequence near `0` -/
theorem xf_pos {k : ℕ} (hk : k < n + 1) : (xf b n k : ℕ) = xr b n k := by
  show xr b n ((k : ℤ) % ((n + 1 : ℕ) : ℤ)).toNat = _
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem xf_neg {k : ℕ} (h0 : 0 < k) (hk : k < n + 1) : (xf b n (-(k : ℤ)) : ℕ) = xr b n (n + 1 - k) := by
  rw [← xf_per1]
  have e : -(k : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 1 - k : ℕ) : ℤ) := by omega
  rw [e, xf_pos (by omega)]

/-- a cyclic interval of letters -/
def cy (b n : ℕ) (r : ℤ) (j : ℕ) : Finset (Fin (n + 1)) := (Finset.Ico r (r + j)).image (xf b n)

theorem win_inj {r : ℤ} {j : ℕ} (hj : j ≤ n + 1) : Set.InjOn (xf b n) (Finset.Ico r (r + j) : Set ℤ) := by
  intro a ha a' ha' e
  rw [Finset.mem_coe, Finset.mem_Ico] at ha ha'
  exact xf_inj e (by omega) (by omega)

theorem cy_card {r : ℤ} {j : ℕ} (hj : j ≤ n + 1) : (cy b n r j).card = j := by
  unfold cy; rw [Finset.card_image_of_injOn (win_inj hj), Int.card_Ico]; omega

theorem cy_per (r q : ℤ) (j : ℕ) : cy b n (r + ((n + 1 : ℕ) : ℤ) * q) j = cy b n r j := by
  ext y
  simp only [cy, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a - ((n + 1 : ℕ) : ℤ) * q, by omega, by rw [← xf_per _ q]; congr 1; ring⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + ((n + 1 : ℕ) : ℤ) * q, by omega, xf_per a q⟩

theorem cy_per1 (r : ℤ) (j : ℕ) : cy b n (r + ((n + 1 : ℕ) : ℤ)) j = cy b n r j := by
  have := cy_per (b := b) (n := n) r 1 j; rwa [mul_one] at this

theorem cy_mono {r r' : ℤ} {j j' : ℕ} (h1 : r' ≤ r) (h2 : r + j ≤ r' + j') : cy b n r j ⊆ cy b n r' j' :=
  Finset.image_subset_image fun a ha => by rw [Finset.mem_Ico] at ha ⊢; omega

theorem cy_disj {r r' : ℤ} {j j' : ℕ} (h1 : r + j ≤ r') (h2 : r' + j' ≤ r + (n + 1)) : Disjoint (cy b n r j) (cy b n r' j') := by
  rw [Finset.disjoint_left]
  intro y h3 h4
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h3
  obtain ⟨a', ha', e⟩ := Finset.mem_image.1 h4
  rw [Finset.mem_Ico] at ha ha'
  have := xf_inj e (by omega) (by omega)
  omega

theorem cy_univ (r : ℤ) : cy b n r (n + 1) = Finset.univ := by
  rw [← Finset.card_eq_iff_eq_univ, cy_card le_rfl, Fintype.card_fin]

theorem cy_compl {r : ℤ} {j : ℕ} (hj : j ≤ n + 1) : cy b n (r + j) (n + 1 - j) = (cy b n r j)ᶜ := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.subset_compl_iff_disjoint_left]
    exact cy_disj le_rfl (by omega)
  · rw [Finset.card_compl, cy_card hj, cy_card (by omega), Fintype.card_fin]

/-- the intersection of two intervals in one window -/
theorem cy_inter {r r' : ℤ} {i j : ℕ} (h1 : r ≤ r') (h2 : r' ≤ r + i) (h3 : r + i ≤ r' + j) (h4 : r' + j ≤ r + (n + 1)) :
    ((cy b n r i) ∩ (cy b n r' j)).card = (r + i - r').toNat := by
  have e : (cy b n r i) ∩ (cy b n r' j) = cy b n r' (r + i - r').toNat := by
    ext y
    constructor
    · intro hy
      obtain ⟨h5, h6⟩ := Finset.mem_inter.1 hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h5
      obtain ⟨a', ha', e⟩ := Finset.mem_image.1 h6
      rw [Finset.mem_Ico] at ha ha'
      have := xf_inj e (by omega) (by omega)
      exact Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩
    · intro hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_Ico] at ha
      exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩, Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩⟩
  rw [e, cy_card (by omega)]

theorem mem_cy_win {p r : ℤ} {i j : ℕ} (h0 : 0 ≤ r) (h1 : r < n + 1) (hi : i ≤ n) (hj : j ≤ n + 1) :
    xf b n (p + i) ∈ cy b n (p + r) j ↔ (r ≤ i ∧ (i : ℤ) < r + j) ∨ (i : ℤ) + (n + 1) < r + j := by
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
    rw [Finset.mem_Ico] at ha
    rcases lt_or_ge a (p + i + (n + 1)) with h2 | h2
    · have := xf_inj e (by omega) (by omega)
      left; omega
    · rw [← xf_per1 (p + i)] at e
      have := xf_inj e (by push_cast; omega) (by push_cast; omega)
      push_cast at this
      right; omega
  · rintro (h | h)
    · exact Finset.mem_image.2 ⟨p + i, by rw [Finset.mem_Ico]; omega, rfl⟩
    · exact Finset.mem_image.2 ⟨p + i + ((n + 1 : ℕ) : ℤ), by rw [Finset.mem_Ico]; push_cast; omega, xf_per1 _⟩

/-- two sets are nested, or disjoint, or their union is everything -/
def Lam {X : Type} [Fintype X] [DecidableEq X] (S T : Finset X) : Prop := S ⊆ T ∨ T ⊆ S ∨ Disjoint S T ∨ S ∪ T = Finset.univ

theorem Lam.symm {X : Type} [Fintype X] [DecidableEq X] {S T : Finset X} (h : Lam S T) : Lam T S := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (by rwa [Finset.union_comm])))

/-- two intervals are laminar if the two letters at the ends of the first one are both in the second one or both outside -/
theorem cy_lam {p p' : ℤ} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : xf b n p ∈ cy b n p' j ↔ xf b n (p + i) ∈ cy b n p' j) : Lam (cy b n p i) (cy b n p' j) := by
  obtain ⟨r, q, h0, h1, rfl⟩ : ∃ r q : ℤ, 0 ≤ r ∧ r < n + 1 ∧ p' = p + r + ((n + 1 : ℕ) : ℤ) * q := by
    refine ⟨(p' - p) % ((n + 1 : ℕ) : ℤ), (p' - p) / ((n + 1 : ℕ) : ℤ), Int.emod_nonneg _ (by omega), ?_, ?_⟩
    · have := Int.emod_lt_of_pos (p' - p) (show (0 : ℤ) < ((n + 1 : ℕ) : ℤ) by omega)
      push_cast at this ⊢; omega
    · have := Int.emod_add_mul_ediv (p' - p) ((n + 1 : ℕ) : ℤ)
      linarith
  rw [cy_per] at h ⊢
  have e0 := mem_cy_win (b := b) (n := n) (p := p) (i := 0) (j := j) h0 h1 (by omega) (by omega)
  have e1 := mem_cy_win (b := b) (n := n) (p := p) (i := i) (j := j) h0 h1 (by omega) (by omega)
  rw [Nat.cast_zero, add_zero] at e0
  rw [e0, e1] at h
  by_cases h2 : (r ≤ 0 ∧ (0 : ℤ) < r + j) ∨ (0 : ℤ) + (n + 1) < r + j
  · rcases h.1 h2 with h3 | h3
    · rcases h2 with h2 | h2
      · exact Or.inl (cy_mono (by omega) (by omega))
      · right; right; right
        rw [Finset.eq_univ_iff_forall]
        intro y
        have hy : y ∈ cy b n p (n + 1) := by rw [cy_univ]; exact Finset.mem_univ y
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_Ico] at ha
        push_cast at ha
        rcases lt_or_ge a (p + i) with h4 | h4
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩)
    · left
      rw [← cy_per1 p i]
      exact cy_mono (by push_cast; omega) (by push_cast; omega)
  · have h3 : ¬((r ≤ i ∧ (i : ℤ) < r + j) ∨ (i : ℤ) + (n + 1) < r + j) := fun h3 => h2 (h.2 h3)
    push Not at h2 h3
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · right; left; unfold cy; simp
    · rcases lt_or_ge (i : ℤ) r with h4 | h4
      · right; right; left; exact cy_disj (by omega) (by omega)
      · right; left; exact cy_mono (by omega) (by have := h3.1 h4; omega)

end Cyc

section Conj
variable {X : Type} [Fintype X] [DecidableEq X]

theorem mem_im (σ : Equiv.Perm X) (S : Finset X) (y : X) : y ∈ S.image σ ↔ σ.symm y ∈ S := by
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [Equiv.symm_apply_apply], fun h => ⟨_, h, Equiv.apply_symm_apply _ _⟩⟩

theorem im_compl (σ : Equiv.Perm X) (S : Finset X) : (Sᶜ).image σ = (S.image σ)ᶜ := by
  ext y; rw [mem_im, Finset.mem_compl, Finset.mem_compl, mem_im]

theorem im_mul (σ τ : Equiv.Perm X) (S : Finset X) : S.image (σ * τ) = (S.image τ).image σ := by
  ext y; rw [mem_im, mem_im, mem_im]; rfl

/-- two sets of one size are exchanged by a permutation that fixes all points outside of the two sets -/
theorem exists_move {A B : Finset X} (h : A.card = B.card) : ∃ τ : Equiv.Perm X, A.image τ = B ∧ (∀ y, y ∉ A ∪ B → τ y = y) ∧ ∀ y ∈ A ∪ B, τ y ∈ A ∪ B := by
  let P : {y // y ∈ A ∪ B} → Prop := fun y => y.1 ∈ A
  let Q : {y // y ∈ A ∪ B} → Prop := fun y => y.1 ∈ B
  have hP : Fintype.card {y // P y} = A.card := by
    rw [← Fintype.card_coe A]
    exact Fintype.card_congr ⟨fun y => ⟨y.1.1, y.2⟩, fun y => ⟨⟨y.1, Finset.mem_union_left _ y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hQ : Fintype.card {y // Q y} = B.card := by
    rw [← Fintype.card_coe B]
    exact Fintype.card_congr ⟨fun y => ⟨y.1.1, y.2⟩, fun y => ⟨⟨y.1, Finset.mem_union_right _ y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e : {y // P y} ≃ {y // Q y} := Fintype.equivOfCardEq (by rw [hP, hQ, h])
  have h1 : ∀ y ∈ A, ∃ hy : y ∈ A ∪ B, Equiv.Perm.ofSubtype e.extendSubtype y = (e.extendSubtype ⟨y, hy⟩ : {y // y ∈ A ∪ B}) := fun y hy =>
    ⟨Finset.mem_union_left _ hy, Equiv.Perm.ofSubtype_apply_of_mem _ _⟩
  refine ⟨Equiv.Perm.ofSubtype e.extendSubtype, ?_, fun y hy => Equiv.Perm.ofSubtype_apply_of_not_mem _ hy, fun y hy => ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hx', e1⟩ := h1 x hx
      rw [e1]
      exact e.extendSubtype_mem ⟨x, hx'⟩ hx
    · rw [Finset.card_image_of_injective _ (Equiv.injective _), h]
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hy]; exact (e.extendSubtype ⟨y, hy⟩).2

theorem conj_nest {κ : Type} [DecidableEq κ] (S T : κ → Finset X) (f : Finset κ) (hS : ∀ a ∈ f, ∀ b ∈ f, S a ⊆ S b ∨ S b ⊆ S a ∨ Disjoint (S a) (S b))
    (hT : ∀ a ∈ f, ∀ b ∈ f, ∃ σ : Equiv.Perm X, (S a).image σ = T a ∧ (S b).image σ = T b) : ∃ σ : Equiv.Perm X, ∀ a ∈ f, (S a).image σ = T a := by
  induction f using Finset.induction_on_min_value (fun a => (S a).card) with
  | empty => exact ⟨1, by simp⟩
  | insert a s has hmin ih =>
    obtain ⟨σ, hσ⟩ := ih (fun x hx y hy => hS x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx y hy => hT x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    have ha := Finset.mem_insert_self a s
    obtain ⟨σ0, h0, -⟩ := hT a ha a ha
    have hc : ((S a).image σ).card = (T a).card := by
      rw [← h0, Finset.card_image_of_injective _ σ.injective, Finset.card_image_of_injective _ σ0.injective]
    obtain ⟨τ, t1, t2, t3⟩ := exists_move hc
    refine ⟨τ * σ, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [im_mul, t1]
    · rw [im_mul, hσ x hx]
      obtain ⟨σ', s1, s2⟩ := hT a ha x (Finset.mem_insert_of_mem hx)
      have key : (S a ⊆ S x) ∨ Disjoint (S a) (S x) := by
        rcases hS a ha x (Finset.mem_insert_of_mem hx) with h | h | h
        · exact Or.inl h
        · exact Or.inl (Finset.eq_of_subset_of_card_le h (hmin x hx)).symm.subset
        · exact Or.inr h
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ τ.injective])
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      by_cases hzU : z ∈ (S a).image σ ∪ T a
      · rcases key with h | h
        · have h4 : (S a).image σ ∪ T a ⊆ T x := Finset.union_subset (by rw [← hσ x hx]; exact Finset.image_subset_image h) (by rw [← s1, ← s2]; exact Finset.image_subset_image h)
          exact h4 (t3 z hzU)
        · exfalso
          rcases Finset.mem_union.1 hzU with h4 | h4
          · rw [← hσ x hx] at hz
            rw [mem_im] at hz h4
            exact Finset.disjoint_left.1 h h4 hz
          · rw [← s1, mem_im] at h4
            rw [← s2, mem_im] at hz
            exact Finset.disjoint_left.1 h h4 hz
      · rw [t2 z hzU]; exact hz

/-- **a laminar family of sets**: if a second family is conjugate to it in pairs, then it is conjugate to it by one permutation -/
theorem conj_lam {κ : Type} [DecidableEq κ] [Nonempty X] (S T : κ → Finset X) (f : Finset κ) (hS : ∀ a ∈ f, ∀ b ∈ f, Lam (S a) (S b))
    (hT : ∀ a ∈ f, ∀ b ∈ f, ∃ σ : Equiv.Perm X, (S a).image σ = T a ∧ (S b).image σ = T b) : ∃ σ : Equiv.Perm X, ∀ a ∈ f, (S a).image σ = T a := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨σ, hσ⟩ := conj_nest (fun a => if x0 ∈ S a then (S a)ᶜ else S a) (fun a => if x0 ∈ S a then (T a)ᶜ else T a) f (fun a ha b hb => by
    have h := hS a ha b hb
    unfold Lam at h
    simp only [Finset.subset_iff, Finset.disjoint_left, Finset.eq_univ_iff_forall, Finset.mem_union] at h ⊢
    by_cases h1 : x0 ∈ S a <;> by_cases h2 : x0 ∈ S b <;> simp only [h1, h2, ite_true, ite_false, Finset.mem_compl]
    · rcases h with h | h | h | h
      · right; left; intro x hx hx'; exact hx (h hx')
      · left; intro x hx hx'; exact hx (h hx')
      · exact absurd h2 (h h1)
      · right; right; intro x hx hx'; rcases h x with h | h; exacts [hx h, hx' h]
    · rcases h with h | h | h | h
      · exact absurd (h h1) h2
      · right; right; intro x hx hx'; exact hx (h hx')
      · right; left; intro x hx hx'; exact h hx' hx
      · left; intro x hx; exact (h x).resolve_left hx
    · rcases h with h | h | h | h
      · right; right; intro x hx hx'; exact hx' (h hx)
      · exact absurd (h h2) h1
      · left; intro x hx hx'; exact h hx hx'
      · right; left; intro x hx; exact (h x).resolve_right hx
    · rcases h with h | h | h | h
      · left; exact h
      · right; left; exact h
      · right; right; exact h
      · rcases h x0 with h | h; exacts [absurd h h1, absurd h h2]) (fun a ha b hb => by
    obtain ⟨σ, h1, h2⟩ := hT a ha b hb
    refine ⟨σ, ?_, ?_⟩
    · show (if x0 ∈ S a then (S a)ᶜ else S a).image σ = if x0 ∈ S a then (T a)ᶜ else T a
      split_ifs; exacts [by rw [im_compl, h1], h1]
    · show (if x0 ∈ S b then (S b)ᶜ else S b).image σ = if x0 ∈ S b then (T b)ᶜ else T b
      split_ifs; exacts [by rw [im_compl, h2], h2])
  refine ⟨σ, fun a ha => ?_⟩
  have h := hσ a ha
  by_cases h1 : x0 ∈ S a
  · simp only [h1, ite_true, im_compl] at h; exact compl_injective h
  · simp only [h1, ite_false] at h; exact h

/-- two pairs of sets with equal block sizes are conjugate -/
theorem conj_pair {A B A' B' : Finset X} (h1 : A.card = A'.card) (h2 : B.card = B'.card) (h3 : (A ∩ B).card = (A' ∩ B').card) :
    ∃ σ : Equiv.Perm X, A.image σ = A' ∧ B.image σ = B' := by
  obtain ⟨τ, t1, -, -⟩ := exists_move h1
  -- now `A' = τ A`; move the rest inside and outside of `A'`
  have c1 : (A' ∩ B.image τ).card = (A' ∩ B').card := by
    rw [← h3, ← t1, ← Finset.image_inter _ _ τ.injective, Finset.card_image_of_injective _ τ.injective]
  have c2 : ((B.image τ) \ A').card = (B' \ A').card := by
    have e1 := Finset.card_sdiff_add_card_inter (B.image τ) A'
    have e2 := Finset.card_sdiff_add_card_inter B' A'
    rw [Finset.inter_comm _ A'] at e1 e2
    have e3 : (B.image τ).card = B.card := Finset.card_image_of_injective _ τ.injective
    omega
  obtain ⟨α, a1, a2, a3⟩ := exists_move c1
  obtain ⟨β, b1, b2, b3⟩ := exists_move c2
  have hα : ∀ y, y ∉ A' → α y = y := fun y hy => a2 y fun h => hy (by
    rcases Finset.mem_union.1 h with h | h <;> exact (Finset.mem_inter.1 h).1)
  have hβ : ∀ y, y ∈ A' → β y = y := fun y hy => b2 y fun h => by
    rcases Finset.mem_union.1 h with h | h <;> exact (Finset.mem_sdiff.1 h).2 hy
  have hαA : ∀ y ∈ A', α y ∈ A' := fun y hy => by
    by_contra h
    have := hα _ h
    exact h (by rw [α.injective this]; exact hy)
  have hβA : ∀ y, y ∉ A' → β y ∉ A' := fun y hy h => hy (by
    have := hβ _ h
    rw [← β.injective this]; exact h)
  refine ⟨β * α * τ, ?_, ?_⟩
  · rw [im_mul, t1]
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ (Equiv.injective _)])
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    show β (α z) ∈ A'
    rw [hβ _ (hαA z hz)]; exact hαA z hz
  · rw [im_mul]
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ (Equiv.injective _), Finset.card_image_of_injective _ (Equiv.injective _), h2])
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    show β (α z) ∈ B'
    by_cases h : z ∈ A'
    · rw [hβ _ (hαA z h)]
      have : α z ∈ A' ∩ B' := by rw [← a1]; exact Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨h, hz⟩)
      exact (Finset.mem_inter.1 this).2
    · rw [hα z h]
      have : β z ∈ B' \ A' := by rw [← b1]; exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hz, h⟩)
      exact (Finset.mem_sdiff.1 this).1

end Conj

end FANATYPEA

/-! ## The model of type A_n with n + 1 points, and the labels as cyclic intervals -/

namespace FANATYPEA

open F1 F16 F74 FANREAL FANPOLY FANZETA
open VIII93U (xw cl nd nd_val)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Sums
variable {V : Type} [AddCommGroup V]

/-- the sum of `j` consecutive values from `p` on -/
def ss (f : ℤ → V) (p : ℤ) (j : ℕ) : V := ∑ m ∈ Finset.range j, f (p + m)

theorem ss_zero (f : ℤ → V) (p : ℤ) : ss f p 0 = 0 := by simp [ss]

theorem ss_right (f : ℤ → V) (p : ℤ) (j : ℕ) : ss f p (j + 1) = ss f p j + f (p + j) := Finset.sum_range_succ _ _

theorem ss_left (f : ℤ → V) (p : ℤ) (j : ℕ) : ss f p (j + 1) = f p + ss f (p + 1) j := by
  unfold ss
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun m _ => by congr 1; push_cast; ring

theorem ss_mesh (f : ℤ → V) (p : ℤ) (j : ℕ) : ss f p (j + 1) + ss f (p + 1) (j + 1) = ss f (p + 1) j + ss f p (j + 2) := by
  rw [ss_right f p (j + 1), ss_right f (p + 1) j, show p + 1 + (j : ℤ) = p + ((j + 1 : ℕ) : ℤ) by push_cast; ring]; abel

end Sums

section Irr
variable {n : ℕ}

theorem irr (hn : 0 < n) : F16.IsIrreducible (_root_.CoxeterMatrix.A n) :=
  RowBase.irr_of (⟨0, by omega⟩ : Fin n) (fun i => ⟨(i : ℕ) - 1, by omega⟩) (fun i => i) fun i hi => by
    have h0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h1 : i ≠ ⟨(i : ℕ) - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp only at this; omega
    refine ⟨by show (i : ℕ) - 1 < i; omega, ?_, h1⟩
    rw [VIII93U.TA.ent, ite_eq_right h1, ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega))]; decide

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs)

theorem order (hn : 0 < n) : χ.order = n + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / ((n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have ht' : ((n : ℝ) + 1) * t = Real.pi := by rw [ht]; push_cast; field_simp
  have t0 : 0 < t := by rw [ht]; positivity
  refine RowBase.order_eq cs (irr hn) χ (n + 1) (fun i => Real.sin (((i : ℕ) + 1 : ℝ) * t)) (fun i => ?_) ?_
  · have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← ht']; exact mul_lt_mul_of_pos_right (by linarith) t0)
  · rw [← ht]
    funext i
    have key : ∀ j : Fin n, F9.cosMatrix (_root_.CoxeterMatrix.A n) i j = if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 1 / 2 else 0 := fun j => by
      rw [F9.Plane.cosMatrix_apply, VIII93U.TA.ent]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_right]; subst h; omega
      · rw [ite_eq_right h, ite_eq_right h]
        split_ifs
        · push_cast; rw [Real.cos_pi_div_three]
        · push_cast; rw [Real.cos_pi_div_two]
    have trig : ∀ x : ℝ, Real.sin ((x - 1) * t) + Real.sin ((x + 1) * t) = 2 * Real.cos t * Real.sin (x * t) := fun x => by
      rw [show (x - 1) * t = x * t - t by ring, show (x + 1) * t = x * t + t by ring, Real.sin_sub, Real.sin_add]; ring
    have T := trig ((i : ℕ) + 1)
    show ∑ j, F9.cosMatrix (_root_.CoxeterMatrix.A n) i j * Real.sin (((j : ℕ) + 1 : ℝ) * t) = Real.cos t * Real.sin (((i : ℕ) + 1 : ℝ) * t)
    simp only [key]
    have hi := i.2
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have hz : ((i : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · rw [Fintype.sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin n) (fun j hj => by
          rw [ite_eq_right, zero_mul]; rintro (h | h); exacts [by omega, hj (Fin.ext h.symm)]), ite_eq_left (Or.inr rfl)]
        show 1 / 2 * Real.sin (((((i : ℕ) + 1 : ℕ) : ℝ) + 1) * t) = _
        push_cast
        rw [hz] at T ⊢
        simp only [zero_add, sub_self, zero_mul, Real.sin_zero] at T ⊢
        rw [T]; ring
      · rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by have := j.2; omega), zero_mul]]
        have h2 : (n : ℝ) = 1 := by exact_mod_cast (show n = 1 by omega)
        have h3 : t = Real.pi / 2 := by rw [h2] at ht'; linarith
        rw [h3, Real.cos_pi_div_two, zero_mul]
    · rcases Nat.lt_or_ge ((i : ℕ) + 1) n with h1 | h1
      · rw [Fintype.sum_eq_add (⟨(i : ℕ) - 1, by omega⟩ : Fin n) (⟨(i : ℕ) + 1, h1⟩ : Fin n) (fun h => by have := congrArg Fin.val h; simp only at this; omega) (fun j hj => by
          rw [ite_eq_right, zero_mul]; rintro (h | h); exacts [hj.1 (Fin.ext (by show (j : ℕ) = i - 1; omega)), hj.2 (Fin.ext h.symm)]),
          ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega)), ite_eq_left (Or.inr rfl)]
        push_cast [Nat.cast_sub h0]
        rw [show ((i : ℕ) : ℝ) + 1 - 1 = (i : ℕ) - 1 + 1 by ring] at T
        linarith
      · rw [Fintype.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n) (fun j hj => by
          rw [ite_eq_right, zero_mul]; rintro (h | h); exacts [hj (Fin.ext (by show (j : ℕ) = i - 1; omega)), by omega]), ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega))]
        push_cast [Nat.cast_sub h0]
        rw [show ((i : ℕ) : ℝ) + 1 - 1 = (i : ℕ) - 1 + 1 by ring] at T
        have h2 : ((i : ℕ) : ℝ) + 1 = n := by exact_mod_cast (show (i : ℕ) + 1 = n by omega)
        have h3 : Real.sin ((((i : ℕ) : ℝ) + 1 + 1) * t) = 0 := by rw [h2, ht', Real.sin_pi]
        rw [h3] at T
        linarith

end Irr

section Model
variable {n : ℕ} (hn : 0 < n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "𝔟" => F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.A n)

/-- the points `e_0, …, e_n` with the sum zero: `e_a = (ω_(a+1) - ω_a) / 2`, with `ω_0 = ω_(n+1) = 0` -/
noncomputable def pt (ω : Fin n → Fin n →₀ ℝ) (a : Fin (n + 1)) : Fin n →₀ ℝ := (1 / 2 : ℝ) • (VIII93U.TA.w hn ω ((a : ℕ) + 1) - VIII93U.TA.w hn ω a)

/-- the vector of a set of letters -/
noncomputable def es (ω : Fin n → Fin n →₀ ℝ) (S : Finset (Fin (n + 1))) : Fin n →₀ ℝ := ∑ a ∈ S, pt hn ω a

variable {ω : Fin n → Fin n →₀ ℝ} (hω : IsFundamentalWeights (_root_.CoxeterMatrix.A n) ω)

local notation "ε" => pt hn ω
local notation "wt'" => VIII93U.TA.w hn ω

theorem w_zero : wt' 0 = 0 := ite_eq_right (by omega)
theorem w_last : wt' (n + 1) = 0 := ite_eq_right (by omega)
theorem w_node {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : wt' j = ω (nd hn j) := ite_eq_left ⟨h1, h2⟩

theorem es_univ : es hn ω Finset.univ = 0 := by
  unfold es pt
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun a => wt' (a + 1) - wt' a) (n + 1), Finset.sum_range_sub, w_last, w_zero, sub_zero, smul_zero]

theorem es_compl (S : Finset (Fin (n + 1))) : es hn ω Sᶜ = -es hn ω S := by
  rw [eq_neg_iff_add_eq_zero, ← es_univ hn (ω := ω)]
  unfold es; exact Finset.sum_compl_add_sum S _

theorem es_empty : es hn ω ∅ = 0 := by simp [es]

include hω χ in
theorem al (i : Fin n) : (simpleRoot i : Fin n →₀ ℝ) = ε i.castSucc - ε i.succ := by
  have hb : Nonempty (Bicolouring cs) := ⟨χ⟩
  have h := (VIII93U.TA.arm cs χ hω hn).rt ((i : ℕ) + 1) (by omega) i.2
  rw [show nd hn ((i : ℕ) + 1) = i from Fin.ext (nd_val hn (by omega) i.2), show (i : ℕ) + 1 - 1 = i by omega] at h
  have h2 : (simpleRoot i : Fin n →₀ ℝ) = (1 / 2 : ℝ) • ((2 : ℝ) • simpleRoot i) := by rw [smul_smul]; norm_num
  rw [h2, h]
  unfold pt
  simp only [Fin.val_castSucc, Fin.val_succ]
  module

include hω in
theorem pr (i : Fin n) (a : Fin (n + 1)) : 2 * 𝔟 (simpleRoot i) (ε a) = (if i.castSucc = a then 1 else 0) - if i.succ = a then 1 else 0 := by
  unfold pt
  rw [map_smul, smul_eq_mul, map_sub, VIII93U.TA.gw hω hn, VIII93U.TA.gw hω hn]
  have e1 : ((i : ℕ) + 1 = (a : ℕ) + 1) ↔ i.castSucc = a := by rw [Fin.ext_iff, Fin.val_castSucc]; omega
  have e2 : ((i : ℕ) + 1 = (a : ℕ)) ↔ i.succ = a := by rw [Fin.ext_iff, Fin.val_succ]
  simp only [e1, e2]; ring

theorem rho_mul (g g' : W) (v : Fin n →₀ ℝ) : ϱ (g * g') v = ϱ g (ϱ g' v) := F16.Glue.geometricRepresentation_mul_apply cs g g' v

include hω χ in
/-- a simple reflection exchanges two neighbouring points -/
theorem act_s (i : Fin n) (a : Fin (n + 1)) : ϱ (cs.simple i) (ε a) = ε (Equiv.swap i.castSucc i.succ a) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, pr hn hω, al hn cs χ hω]
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  by_cases h1 : i.castSucc = a
  · subst h1; rw [ite_eq_left rfl, ite_eq_right hne.symm, Equiv.swap_apply_left]; module
  · by_cases h2 : i.succ = a
    · subst h2; rw [ite_eq_right hne, ite_eq_left rfl, Equiv.swap_apply_right]; module
    · rw [ite_eq_right h1, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]; module

include hω χ in
/-- each group element permutes the points -/
theorem act_w (w : W) : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ a, ϱ w (ε a) = ε (σ a) := by
  induction w using cs.simple_induction_left with
  | one => exact ⟨1, fun a => by rw [F16.Glue.geometricRepresentation_one_apply]; rfl⟩
  | mul_simple_left w i ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨Equiv.swap i.castSucc i.succ * σ, fun a => by rw [rho_mul, hσ, act_s hn cs χ hω]; rfl⟩

include hω χ in
/-- each permutation of the points comes from the group -/
theorem act_perm (σ : Equiv.Perm (Fin (n + 1))) : ∃ w : W, ∀ a, ϱ w (ε a) = ε (σ a) := by
  have h : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction h using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨cs.simple i, act_s hn cs χ hω i⟩
  | one => exact ⟨1, fun a => by rw [F16.Glue.geometricRepresentation_one_apply]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨g', hg'⟩ := hy
    exact ⟨g * g', fun a => by rw [rho_mul, hg', hg]; rfl⟩

theorem es_act {g : W} {σ : Equiv.Perm (Fin (n + 1))} (h : ∀ a, ϱ g (ε a) = ε (σ a)) (S : Finset (Fin (n + 1))) : ϱ g (es hn ω S) = es hn ω (S.image σ) := by
  unfold es
  rw [map_sum, Finset.sum_image fun _ _ _ _ e => σ.injective e]
  exact Finset.sum_congr rfl fun a _ => h a

include hω cs χ in
/-- the form on the points -/
theorem form_pt (y a : Fin (n + 1)) : 2 * 𝔟 (ε y) (ε a) = (if y = a then 1 else 0) - 1 / ((n : ℝ) + 1) := by
  have h1 : ∀ a y : Fin (n + 1), 2 * 𝔟 (ε y) (ε a) - (if y = a then 1 else 0) = 2 * 𝔟 (ε 0) (ε a) - if 0 = a then 1 else 0 := by
    intro a y
    induction y using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      have h := pr hn hω i a
      rw [al hn cs χ hω, map_sub, LinearMap.sub_apply] at h
      linarith
  have h2 : ∀ a y : Fin (n + 1), 2 * 𝔟 (ε y) (ε a) - (if y = a then 1 else 0) = 2 * 𝔟 (ε 0) (ε 0) - 1 := by
    intro a y
    rw [h1]
    have h3 := h1 0 a
    rw [F16.Glue.geometricForm_comm (ε a) (ε 0)] at h3
    simp only [ite_true] at h3
    rw [← h3]
    simp only [eq_comm]
  have h4 : ∑ y : Fin (n + 1), (2 * 𝔟 (ε y) (ε a) - (if y = a then 1 else 0)) = (n + 1) * (2 * 𝔟 (ε 0) (ε 0) - 1) := by
    rw [Finset.sum_congr rfl fun y _ => h2 a y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h5 : ∑ y : Fin (n + 1), 𝔟 (ε y) (ε a) = 0 := by
    have h6 := es_univ hn (ω := ω)
    unfold es at h6
    rw [← LinearMap.sum_apply, ← map_sum, h6, map_zero, LinearMap.zero_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h5, Finset.sum_ite_eq' Finset.univ a fun _ => (1 : ℝ)] at h4
  simp only [Finset.mem_univ, ite_true] at h4
  have h7 := h2 a y
  have h8 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h9 : 2 * 𝔟 (ε 0) (ε 0) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; linarith
  rw [h9] at h7; linarith

include hω cs χ in
theorem form_pt_es (y : Fin (n + 1)) (S : Finset (Fin (n + 1))) : 2 * 𝔟 (ε y) (es hn ω S) = (if y ∈ S then 1 else 0) - (S.card : ℝ) / ((n : ℝ) + 1) := by
  unfold es
  rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl fun a _ => form_pt hn cs χ hω y a, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
  ring

include hω cs χ in
theorem form_es (S : Finset (Fin (n + 1))) : 2 * 𝔟 (es hn ω S) (es hn ω S) = (S.card : ℝ) - (S.card : ℝ) ^ 2 / ((n : ℝ) + 1) := by
  conv_lhs => rw [show 𝔟 (es hn ω S) = ∑ a ∈ S, 𝔟 (ε a) by unfold es; rw [map_sum]]
  rw [LinearMap.sum_apply, Finset.mul_sum, Finset.sum_congr rfl fun a ha => (form_pt_es hn cs χ hω a S).trans (by rw [ite_eq_left ha]), Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### The labels -/

/-- the parity of the first node -/
noncomputable def b0 : ℕ := bit χ (nd hn 1)

/-- the first position of the interval of the place `(t, j)` -/
def pa (b : ℕ) (t j : ℕ) : ℤ := ((t : ℤ) - j - 1 + b) / 2

theorem b0_le : b0 hn cs χ ≤ 1 := by unfold b0 bit; split_ifs <;> omega

include hω in
theorem bit_nd {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : bit χ (nd hn j) = (b0 hn cs χ + j + 1) % 2 := (VIII93U.TA.arm cs χ hω hn).bt j h1 h2

theorem es_cy (b : ℕ) (p : ℤ) {j : ℕ} (hj : j ≤ n + 1) : es hn ω (cy b n p j) = ss (fun a => ε (xf b n a)) p j := by
  unfold es cy ss
  rw [Finset.sum_image fun x hx y hy e => win_inj hj hx hy e]
  symm
  refine Finset.sum_bij (fun (m : ℕ) _ => p + (m : ℤ)) (fun m hm => ?_) (fun _ _ _ _ e => by omega) (fun a ha => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_Ico] at ha; exact ⟨(a - p).toNat, by rw [Finset.mem_range]; omega, by omega⟩

theorem ss_full (b : ℕ) (p : ℤ) : ss (fun a => ε (xf b n a)) p (n + 1) = 0 := by rw [← es_cy hn b p le_rfl, cy_univ, es_univ]

theorem xr0 (n r : ℕ) : xr 0 n r = if 2 * r ≤ n then 2 * r else 2 * (n + 1 - r) - 1 := rfl
theorem xr1 (n r : ℕ) : xr 1 n r = if 2 * r ≤ n + 1 then 2 * r - 1 else 2 * (n + 1 - r) := rfl

/-- the intervals of the first two levels are the initial segments -/
theorem ss_base {b : ℕ} (hb : b ≤ 1) (j : ℕ) (hj : j ≤ n + 1) :
    ss (fun a => ε (xf b n a)) (if b = 1 then -((((j - 1) / 2 : ℕ)) : ℤ) else -(((j / 2 : ℕ)) : ℤ)) j = (1 / 2 : ℝ) • wt' j := by
  induction j with
  | zero => rw [ss_zero, w_zero, smul_zero]
  | succ j ih =>
    have ih := ih (by omega)
    have key : ∀ a : ℤ, (xf b n a : ℕ) = j → ε (xf b n a) = (1 / 2 : ℝ) • (wt' (j + 1) - wt' j) := fun a ha => by unfold pt; rw [ha]
    have fin : (1 / 2 : ℝ) • wt' (j + 1) = (1 / 2 : ℝ) • wt' j + (1 / 2 : ℝ) • (wt' (j + 1) - wt' j) := by module
    rw [fin, ← ih]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp only [zero_ne_one, ite_false]
      rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, ss_right]
        refine congrArg₂ _ rfl ?_
        refine key _ ?_
        rw [show -(m : ℤ) + ((2 * m : ℕ) : ℤ) = (m : ℤ) by push_cast; ring, xf_pos (by omega)]
        rw [xr0]; split_ifs <;> omega
      · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, ss_left, add_comm]
        refine congrArg₂ _ ?_ ?_
        · congr 1; push_cast; ring
        · refine key _ ?_
          rw [xf_neg (by omega) (by omega)]
          rw [xr0]; split_ifs <;> omega
    · simp only [ite_true]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ss_right]; refine congrArg₂ _ rfl ?_
        refine key _ ?_
        have := xf_pos (b := 1) (n := n) (k := 0) (by omega)
        simp only [Nat.cast_zero] at this
        simp only [Nat.zero_sub, Nat.zero_div, Nat.sub_self, Nat.cast_zero, neg_zero, add_zero, Nat.zero_add]
        rw [this]; rw [xr1]; split_ifs <;> omega
      · rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
        · rw [show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m - 1) / 2 = m - 1 by omega, ss_left, add_comm]
          congr 1
          · congr 1; omega
          · refine key _ ?_
            rw [xf_neg (by omega) (by omega)]
            rw [xr1]; split_ifs <;> omega
        · rw [show (2 * m + 1 + 1 - 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega, ss_right]
          refine congrArg₂ _ rfl ?_
          refine key _ ?_
          rw [show -(m : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, xf_pos (by omega)]
          rw [xr1]; split_ifs <;> omega

include hω in
/-- the class product of the level `t` fixes the weights of the other parity -/
theorem cl_w {j t : ℕ} (h : (b0 hn cs χ + j + 1) % 2 ≠ t % 2) (hj : j ≤ n + 1) : ϱ (cl cs χ t) (wt' j) = wt' j := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [w_zero, map_zero]
  · rcases Nat.lt_or_ge n j with h1 | h1
    · obtain rfl : j = n + 1 := by omega
      rw [w_last, map_zero]
    · rw [w_node hn h0 h1]
      exact VIII93U.cl_ne cs χ hω (by rw [bit_nd hn cs χ hω h0 h1]; exact h)

include hω in
theorem mesh {j t : ℕ} (h : (b0 hn cs χ + j + 1) % 2 = t % 2) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    ϱ (xw cs χ t) (wt' j) + ϱ (xw cs χ (t + 2)) (wt' j) = ϱ (xw cs χ (t + 1)) (wt' (j - 1)) + ϱ (xw cs χ (t + 1)) (wt' (j + 1)) := by
  have hb : bit χ (nd hn j) = t % 2 := by rw [bit_nd hn cs χ hω h1 h2, h]
  have e1 := VIII93U.two_root cs χ hω hb
  rw [← w_node hn (ω := ω) h1 h2] at e1
  have e2 := (VIII93U.TA.arm cs χ hω hn).rt j h1 h2
  rw [← map_smul, e2, map_sub, map_sub, map_smul] at e1
  have f1 : ϱ (xw cs χ (t + 1)) (wt' (j - 1)) = ϱ (xw cs χ t) (wt' (j - 1)) := by rw [VIII93U.xw_succ, cl_w hn cs χ hω (j := j - 1) (by omega) (by omega)]
  have f2 : ϱ (xw cs χ (t + 1)) (wt' (j + 1)) = ϱ (xw cs χ t) (wt' (j + 1)) := by rw [VIII93U.xw_succ, cl_w hn cs χ hω (j := j + 1) (by omega) (by omega)]
  rw [f1, f2]
  have e3 : ϱ (xw cs χ (t + 2)) (wt' j) = ϱ (xw cs χ t) (wt' j) - ((2 : ℝ) • ϱ (xw cs χ t) (wt' j) - ϱ (xw cs χ t) (wt' (j - 1)) - ϱ (xw cs χ t) (wt' (j + 1))) := by
    rw [e1]; abel
  rw [e3, two_smul]; abel

/-- the vector of the place `(t, j)` is the sum over a cyclic interval -/
def PlaceOk (t j : ℕ) : Prop :=
  ϱ (xw cs χ t) (wt' j) = (2 : ℝ) • ss (fun a => ε (xf (b0 hn cs χ) n a)) (pa (b0 hn cs χ) t j) j

theorem place_ends (t j : ℕ) (h : j = 0 ∨ j = n + 1) : PlaceOk hn cs χ (ω := ω) t j := by
  unfold PlaceOk
  rcases h with rfl | rfl
  · rw [w_zero, map_zero, ss_zero, smul_zero]
  · rw [w_last, map_zero, ss_full, smul_zero]

include hω in
theorem place_low (t : ℕ) (ht : t = 1 ∨ t = 2) (j : ℕ) (hj : j ≤ n + 1) (hp : (b0 hn cs χ + j + 1) % 2 = t % 2) : PlaceOk hn cs χ (ω := ω) t j := by
  have hb := b0_le hn cs χ
  by_cases hj0 : j = 0
  · exact place_ends hn cs χ t j (Or.inl hj0)
  have e1 : ϱ (xw cs χ t) (wt' j) = wt' j := by
    rcases ht with rfl | rfl
    · rw [VIII93U.xw_one, F16.Glue.geometricRepresentation_one_apply]
    · rw [show (2 : ℕ) = 1 + 1 from rfl, VIII93U.xw_succ, cl_w hn cs χ hω (by omega) hj, VIII93U.xw_one, F16.Glue.geometricRepresentation_one_apply]
  have e2 := ss_base hn (ω := ω) hb j hj
  have e3 : (if b0 hn cs χ = 1 then -((((j - 1) / 2 : ℕ)) : ℤ) else -(((j / 2 : ℕ)) : ℤ)) = pa (b0 hn cs χ) t j := by
    unfold pa; split_ifs <;> omega
  unfold PlaceOk
  rw [e1, ← e3, e2, smul_smul]; norm_num

include hω in
theorem place_mesh (t i : ℕ) (h2 : i + 1 ≤ n) (hp : (b0 hn cs χ + (i + 1) + 1) % 2 = t % 2) (h : PlaceOk hn cs χ (ω := ω) (t + 1) i) (h' : PlaceOk hn cs χ (ω := ω) (t + 1) (i + 2)) :
    ϱ (xw cs χ t) (wt' (i + 1)) + ϱ (xw cs χ (t + 2)) (wt' (i + 1)) = (2 : ℝ) • ss (fun a => ε (xf (b0 hn cs χ) n a)) (pa (b0 hn cs χ) t (i + 1)) (i + 1) +
      (2 : ℝ) • ss (fun a => ε (xf (b0 hn cs χ) n a)) (pa (b0 hn cs χ) (t + 2) (i + 1)) (i + 1) := by
  have m := mesh hn cs χ hω hp (by omega) h2
  rw [Nat.add_sub_cancel] at m
  unfold PlaceOk at h h'
  have a1 : pa (b0 hn cs χ) (t + 2) (i + 1) = pa (b0 hn cs χ) t (i + 1) + 1 := by unfold pa; push_cast; omega
  have a2 : pa (b0 hn cs χ) (t + 1) i = pa (b0 hn cs χ) t (i + 1) + 1 := by unfold pa; push_cast; omega
  have a3 : pa (b0 hn cs χ) (t + 1) (i + 2) = pa (b0 hn cs χ) t (i + 1) := by unfold pa; push_cast; omega
  rw [a2] at h
  rw [a3] at h'
  rw [m, h, show i + 1 + 1 = i + 2 from rfl, h', a1, ← smul_add, ← smul_add, ss_mesh]

include hω in
theorem place_ss (t : ℕ) : ∀ j ≤ n + 1, (b0 hn cs χ + j + 1) % 2 = t % 2 → PlaceOk hn cs χ (ω := ω) t j := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro j hj hp
    by_cases hj0 : j = 0 ∨ j = n + 1
    · exact place_ends hn cs χ t j hj0
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rcases t with _ | _ | _ | t
    · have h := place_mesh hn cs χ hω 0 i (by omega) hp (place_low hn cs χ hω 1 (Or.inl rfl) i (by omega) (by omega)) (place_low hn cs χ hω 1 (Or.inl rfl) (i + 2) (by omega) (by omega))
      have h2 := place_low hn cs χ hω 2 (Or.inr rfl) (i + 1) hj (by omega)
      unfold PlaceOk at h2 ⊢
      rw [show 0 + 2 = 2 from rfl, h2] at h
      exact add_right_cancel h
    · exact place_low hn cs χ hω 1 (Or.inl rfl) _ hj hp
    · exact place_low hn cs χ hω 2 (Or.inr rfl) _ hj hp
    · have h := place_mesh hn cs χ hω (t + 1) i (by omega) (by omega) (ih (t + 1 + 1) (by omega) i (by omega) (by omega)) (ih (t + 1 + 1) (by omega) (i + 2) (by omega) (by omega))
      have h2 := ih (t + 1) (by omega) (i + 1) hj (by omega)
      unfold PlaceOk at h2 ⊢
      rw [h2] at h
      exact add_left_cancel h

include hω in
/-- **the vector of the place `(t, j)`** -/
theorem place {t j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) (h : bit χ (nd hn j) = t % 2) :
    ϱ (xw cs χ t) (ω (nd hn j)) = (2 : ℝ) • es hn ω (cy (b0 hn cs χ) n (pa (b0 hn cs χ) t j) j) := by
  rw [bit_nd hn cs χ hω h1 h2] at h
  rw [← w_node hn (ω := ω) h1 h2, (place_ss hn cs χ hω t j (by omega) h : ϱ (xw cs χ t) (wt' j) = _), es_cy hn _ _ (by omega)]

end Model

end FANATYPEA

/-! ## The pairs of rays that lie in one cone -/

namespace FANATYPEA

open F1 F16 F74 FANREAL FANPOLY FANZETA
open VIII93U (xw cl nd nd_val ang zL zL_apply)
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Win
variable {b n : ℕ}

/-- the size of the intersection of two intervals, in the five positions -/
theorem win_card {p r : ℤ} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (r ≤ 0 → (i : ℤ) ≤ r + j → ((cy b n p i) ∩ (cy b n (p + r) j)).card = i) ∧
    (0 ≤ r → r + j ≤ i → ((cy b n p i) ∩ (cy b n (p + r) j)).card = j) ∧
    ((i : ℤ) ≤ r → r + j ≤ n + 1 → ((cy b n p i) ∩ (cy b n (p + r) j)).card = 0) ∧
    (0 ≤ r → r ≤ i → (n : ℤ) + 1 ≤ r + j → (((cy b n p i) ∩ (cy b n (p + r) j)).card : ℤ) = i + j - (n + 1)) ∧
    (0 ≤ r → r ≤ i → (i : ℤ) ≤ r + j → r + j ≤ n + 1 → (((cy b n p i) ∩ (cy b n (p + r) j)).card : ℤ) = i - r) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · rw [Finset.inter_eq_left.2 (cy_mono (by omega) (by omega)), cy_card (by omega)]
  · rw [Finset.inter_eq_right.2 (cy_mono (by omega) (by omega)), cy_card (by omega)]
  · rw [Finset.disjoint_iff_inter_eq_empty.1 (cy_disj (by omega) (by omega)), Finset.card_empty]
  · have hu : (cy b n p i) ∪ (cy b n (p + r) j) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro y
      have hy : y ∈ cy b n p (n + 1) := by rw [cy_univ]; exact Finset.mem_univ y
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_Ico] at ha
      push_cast at ha
      rcases lt_or_ge a (p + i) with h4 | h4
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, by rw [Finset.mem_Ico]; omega, rfl⟩)
    have h := Finset.card_union_add_card_inter (cy b n p i) (cy b n (p + r) j)
    rw [hu, Finset.card_univ, Fintype.card_fin, cy_card (by omega), cy_card (by omega)] at h
    omega
  · rw [cy_inter (by omega) (by omega) (by omega) (by omega)]; omega

theorem mem_cy_of {p r : ℤ} {j : ℕ} {a : ℤ} (h1 : r ≤ a) (h2 : a < r + j) : xf b n (p + a) ∈ cy b n (p + r) j :=
  Finset.mem_image.2 ⟨p + a, by rw [Finset.mem_Ico]; omega, rfl⟩

theorem blocks_same {p q u w d : ℕ} (h1 : 1 ≤ p + u) (par : (d + p + q) % 2 = 0) (hn1 : ¬(1 ≤ p ∧ 1 ≤ q ∧ d ≤ p + q)) (hn2 : ¬(1 ≤ u ∧ 1 ≤ w ∧ p + q + 2 ≤ d)) :
    (p = 0 ∧ d ≤ q) ∨ (q = 0 ∧ d ≤ p) ∨ (u = 0 ∧ p + q + 2 ≤ d) ∨ (w = 0 ∧ p + q + 2 ≤ d) := by
  by_cases h : d ≤ p + q
  · by_cases hp : p = 0
    · left; omega
    · by_cases hq : q = 0
      · right; left; omega
      · exact absurd ⟨by omega, by omega, h⟩ hn1
  · have h' : p + q + 2 ≤ d := by clear hn1 hn2; omega
    by_cases hu : u = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hu, h'⟩))
    · by_cases hw : w = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hw, h'⟩))
      · exact absurd ⟨by omega, by omega, h'⟩ hn2

theorem blocks_cross {p q u w d : ℕ} (hn1 : ¬(1 ≤ p ∧ 1 ≤ q ∧ d ≤ p + q)) (hn2 : ¬(1 ≤ u ∧ 1 ≤ w ∧ p + q + 2 ≤ d)) :
    (d = p + q + 1) ∨ (p = 0 ∧ d ≤ q) ∨ (q = 0 ∧ d ≤ p) ∨ (u = 0 ∧ p + q + 2 ≤ d) ∨ (w = 0 ∧ p + q + 2 ≤ d) := by
  by_cases h0 : d = p + q + 1
  · exact Or.inl h0
  · right
    by_cases h : d ≤ p + q
    · by_cases hp : p = 0
      · left; omega
      · by_cases hq : q = 0
        · right; left; omega
        · exact absurd ⟨by omega, by omega, h⟩ hn1
    · have h' : p + q + 2 ≤ d := by clear hn1 hn2; omega
      by_cases hu : u = 0
      · exact Or.inr (Or.inr (Or.inl ⟨hu, h'⟩))
      · by_cases hw : w = 0
        · exact Or.inr (Or.inr (Or.inr ⟨hw, h'⟩))
        · exact absurd ⟨by omega, by omega, h'⟩ hn2

theorem size_same {x : ℤ} {p q u w d : ℕ} (hw : p + q + u + w = n + 1) (h2 : p + u ≤ n) (h4 : q + u ≤ n) (h1 : 1 ≤ p + u) (h3 : 1 ≤ q + u) (hd : 2 * d ≤ n + 3) (par : (d + p + q) % 2 = 0)
    (hn1 : ¬(1 ≤ p ∧ 1 ≤ q ∧ d ≤ p + q)) (hn2 : ¬(1 ≤ u ∧ 1 ≤ w ∧ p + q + 2 ≤ d)) (h00 : ¬(p = 0 ∧ q = 0 ∧ d = 0)) :
    ((cy b n x (p + u)) ∩ (cy b n (x + ((d : ℤ) + (p + u : ℕ) - (q + u : ℕ)) / 2) (q + u))).card = u := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ((d : ℤ) + (p + u : ℕ) - (q + u : ℕ)) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hr' : 2 * r = d + p - q := by push_cast at hr; omega
  clear hr
  obtain ⟨w1, w2, w3, w4, -⟩ := win_card (b := b) (n := n) (p := x) (r := r) h2 h4
  have h := blocks_same h1 par hn1 hn2
  have h00' : p = 0 → d ≤ q → 1 ≤ q := fun h5 h6 => by by_contra h7; exact h00 ⟨h5, by omega, by omega⟩
  clear hn1 hn2 h00
  push_cast at w1 w2 w3 w4
  rcases h with h | h | h | h
  · rw [w1 (by omega) (by omega)]; omega
  · rw [w2 (by omega) (by omega)]; omega
  · rw [w3 (by omega) (by omega)]; omega
  · have := w4 (by omega) (by omega) (by omega); omega

theorem ends_same {x : ℤ} {p q u w d : ℕ} (hw : p + q + u + w = n + 1) (h2 : p + u ≤ n) (h4 : q + u ≤ n) (h1 : 1 ≤ p + u) (h3 : 1 ≤ q + u) (hd : 2 * d ≤ n + 3) (par : (d + p + q) % 2 = 0)
    (hn1 : ¬(1 ≤ p ∧ 1 ≤ q ∧ d ≤ p + q)) (hn2 : ¬(1 ≤ u ∧ 1 ≤ w ∧ p + q + 2 ≤ d)) (h00 : ¬(p = 0 ∧ q = 0 ∧ d = 0)) :
    xf b n x ∈ cy b n (x + ((d : ℤ) + (p + u : ℕ) - (q + u : ℕ)) / 2) (q + u) ↔ xf b n (x + (p + u : ℕ)) ∈ cy b n (x + ((d : ℤ) + (p + u : ℕ) - (q + u : ℕ)) / 2) (q + u) := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ((d : ℤ) + (p + u : ℕ) - (q + u : ℕ)) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hr' : 2 * r = d + p - q := by push_cast at hr; omega
  clear hr
  have h := blocks_same h1 par hn1 hn2
  have h00' : p = 0 → d ≤ q → 1 ≤ q := fun h5 h6 => by by_contra h7; exact h00 ⟨h5, by omega, by omega⟩
  clear hn1 hn2 h00
  by_cases hp : p = 0 ∧ d ≤ q
  · have h7 := h00' hp.1 hp.2
    clear h h00'
    have m0 := mem_cy_of (b := b) (n := n) (p := x) (r := r) (j := q + u) (a := 0) (by omega) (by push_cast; omega)
    rw [add_zero] at m0
    exact iff_of_true m0 (mem_cy_of (by push_cast; omega) (by push_cast; omega))
  · replace h := h.resolve_left hp
    have hp1 : q = 0 → d ≤ p → 1 ≤ p := fun h5 h6 => by by_contra h7; exact hp ⟨by omega, by omega⟩
    clear h00' hp
    have hr0 : 0 ≤ r ∧ r < n + 1 := by rcases h with h | h | h <;> omega
    have m0 := mem_cy_win (b := b) (n := n) (p := x) (r := r) (i := 0) (j := q + u) hr0.1 hr0.2 (by omega) (by omega)
    have m1 := mem_cy_win (b := b) (n := n) (p := x) (r := r) (i := p + u) (j := q + u) hr0.1 hr0.2 (by omega) (by omega)
    rw [Nat.cast_zero, add_zero] at m0
    rw [m0, m1]
    push_cast
    rcases h with h | h | h
    · have h7 := hp1 h.1 h.2
      exact iff_of_false (by omega) (by omega)
    · exact iff_of_false (by omega) (by omega)
    · exact iff_of_true (by omega) (by omega)

theorem size_cross {x : ℤ} {p q u w d : ℕ} (hw : p + q + u + w = n + 1) (h2 : p + u ≤ n) (h4 : q + u ≤ n) (hd : 2 * d ≤ n + 3) (par : (d + p + q) % 2 = 1)
    (hn1 : ¬(1 ≤ p ∧ 1 ≤ q ∧ d ≤ p + q)) (hn2 : ¬(1 ≤ u ∧ 1 ≤ w ∧ p + q + 2 ≤ d)) :
    ((cy b n x (p + u)) ∩ (cy b n (x + ((d : ℤ) - 1 + (p + u : ℕ) - (q + u : ℕ)) / 2) (q + u))).card = u := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ((d : ℤ) - 1 + (p + u : ℕ) - (q + u : ℕ)) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hr' : 2 * r = d - 1 + p - q := by push_cast at hr; omega
  clear hr
  obtain ⟨w1, w2, w3, w4, w5⟩ := win_card (b := b) (n := n) (p := x) (r := r) h2 h4
  have h := blocks_cross hn1 hn2
  clear hn1 hn2
  push_cast at w1 w2 w3 w4 w5
  rcases h with h | h | h | h | h
  · have := w5 (by omega) (by omega) (by omega) (by omega); omega
  · rw [w1 (by omega) (by omega)]; omega
  · rw [w2 (by omega) (by omega)]; omega
  · rw [w3 (by omega) (by omega)]; omega
  · have := w4 (by omega) (by omega) (by omega); omega

end Win

section Rays
variable {n : ℕ} (hn : 0 < n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs)
variable {ω : Fin n → Fin n →₀ ℝ} (hω : IsFundamentalWeights (_root_.CoxeterMatrix.A n) ω)
variable {k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "𝔟" => F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.A n)
local notation "ε" => pt hn ω
local notation "E" => es hn ω
local notation "Z" => zL χ
local notation "VV" => (Fin n →₀ ℝ) × (Fin n →₀ ℝ)

/-! ### Rotations -/

include hn in
theorem ang_L : ((n : ℝ) + 3) * ang χ = Real.pi := by
  have h := VIII93U.ang_mul χ
  rw [order cs χ hn] at h; push_cast at h; rw [← h]; ring

theorem zpw_ang (m : ℤ) (z : VV) : zpw χ m z = (Real.cos (m * ang χ) • z.1 - Real.sin (m * ang χ) • z.2, Real.sin (m * ang χ) • z.1 + Real.cos (m * ang χ) • z.2) := rfl

theorem zpw_zL (m m' : ℤ) (v : Fin n →₀ ℝ) : zpw χ m (Z m' v) = Z (m + m') v := (zpw_add cs χ m m' (v, 0)).symm

include hn in
theorem zL_half (m : ℤ) (v : Fin n →₀ ℝ) : Z (m + ((n + 3 : ℕ) : ℤ)) v = -Z m v := by
  rw [zL_apply, zL_apply]
  have e : (((m + ((n + 3 : ℕ) : ℤ) : ℤ)) : ℝ) * ang χ = m * ang χ + Real.pi := by rw [← ang_L hn cs χ]; push_cast; ring
  rw [e, Real.cos_add_pi, Real.sin_add_pi]; ext <;> simp

include hn in
theorem zpw_per (m t : ℤ) (z : VV) : zpw χ (m + 2 * ((n + 3 : ℕ) : ℤ) * t) z = zpw χ m z := by
  rw [zpw_ang, zpw_ang]
  have e : (((m + 2 * ((n + 3 : ℕ) : ℤ) * t : ℤ)) : ℝ) * ang χ = m * ang χ + t * (2 * Real.pi) := by rw [← ang_L hn cs χ]; push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

include hn in
theorem rot_nat (m : ℤ) : ∃ m' : ℕ, ∀ z : VV, zpw χ m z = zpw χ (m' : ℤ) z := by
  refine ⟨(m % (2 * ((n + 3 : ℕ) : ℤ))).toNat, fun z => ?_⟩
  have h1 := Int.emod_nonneg m (show (2 * ((n + 3 : ℕ) : ℤ)) ≠ 0 by omega)
  rw [Int.toNat_of_nonneg h1]
  conv_lhs => rw [← Int.emod_add_mul_ediv m (2 * ((n + 3 : ℕ) : ℤ)), zpw_per hn cs χ]

theorem zL_compl (m : ℤ) (S : Finset (Fin (n + 1))) : Z (m + ((n + 3 : ℕ) : ℤ)) (E Sᶜ) = Z m (E S) := by
  rw [zL_half hn, es_compl, map_neg, neg_neg]

/-! ### Two vectors in one cone -/

/-- the vectors `p` and `q` lie in one cone of the fan -/
def CoC (ω : Fin n → Fin n →₀ ℝ) (k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2))) (p q : VV) : Prop :=
  ∃ c ∈ Xi cs χ ω k, p ∈ coneOf (xiRay χ k) c ∧ q ∈ coneOf (xiRay χ k) c

variable {cs χ}

theorem CoC.symm {p q : VV} (h : CoC cs χ ω k p q) : CoC cs χ ω k q p := by obtain ⟨c, hc, h1, h2⟩ := h; exact ⟨c, hc, h2, h1⟩

theorem cone_smul {c : Finset (XiVtx (Fin n))} {p : VV} (h : p ∈ coneOf (xiRay χ k) c) {t : ℝ} (ht : 0 ≤ t) : t • p ∈ coneOf (xiRay χ k) c := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [Finset.smul_sum]; simp only [smul_smul]⟩

theorem CoC.of_two {m m' : ℤ} {v w : Fin n →₀ ℝ} (h : CoC cs χ ω k (Z m ((2 : ℝ) • v)) (Z m' ((2 : ℝ) • w))) : CoC cs χ ω k (Z m v) (Z m' w) := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have e : ∀ (m : ℤ) (v : Fin n →₀ ℝ), Z m v = (1 / 2 : ℝ) • Z m ((2 : ℝ) • v) := fun m v => by rw [map_smul, smul_smul]; norm_num
  exact ⟨c, hc, by rw [e]; exact cone_smul h1 (by norm_num), by rw [e]; exact cone_smul h2 (by norm_num)⟩

theorem CoC.of_cones {L : VV → VV} (hL : ∀ K ∈ cones cs χ ω k, L '' K ∈ cones cs χ ω k) {p q : VV} (h : CoC cs χ ω k p q) : CoC cs χ ω k (L p) (L q) := by
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨c', hc', e⟩ := hL _ ⟨c, hc, rfl⟩
  exact ⟨c', hc', by rw [← e]; exact ⟨p, h1, rfl⟩, by rw [← e]; exact ⟨q, h2, rfl⟩⟩

include hn hω hk in
theorem CoC.rot {p q : VV} (h : CoC cs χ ω k p q) (m : ℤ) : CoC cs χ ω k (zpw χ m p) (zpw χ m q) := by
  obtain ⟨m', hm⟩ := rot_nat hn cs χ m
  rw [hm, hm]
  exact CoC.of_cones (cones_zpw cs χ (irr hn) hω hk m') h

include hn hω hk in
theorem CoC.w {p q : VV} (h : CoC cs χ ω k p q) (g : W) : CoC cs χ ω k (wmul cs g p) (wmul cs g q) := CoC.of_cones (cones_wmul cs χ (irr hn) hω hk g) h

theorem wmul_zL (g : W) (m : ℤ) (v : Fin n →₀ ℝ) : wmul cs g (Z m v) = Z m (ϱ g v) := by rw [zL_apply, zL_apply]; unfold wmul; simp

include hω hk in
/-- a pair in one cone: the sets can be moved by a permutation, and the exponents by a shift -/
theorem CoC.move {A B S S' : Finset (Fin (n + 1))} {e e' : ℤ} (h : CoC cs χ ω k (Z e ((2 : ℝ) • E A)) (Z e' ((2 : ℝ) • E B))) (h1 : A.card = S.card) (h2 : B.card = S'.card)
    (h3 : (A ∩ B).card = (S ∩ S').card) {a d : ℤ} (hd : e' - e = d) : CoC cs χ ω k (Z a (E S)) (Z (a + d) (E S')) := by
  obtain ⟨σ, s1, s2⟩ := conj_pair h1 h2 h3
  obtain ⟨g, hg⟩ := act_perm hn cs χ hω σ
  have h4 := ((CoC.of_two h).w hn hω hk g).rot hn hω hk (a - e)
  rw [wmul_zL, wmul_zL, es_act hn cs hg, es_act hn cs hg, s1, s2, zpw_zL, zpw_zL] at h4
  rwa [show a - e + e = a by ring, show a - e + e' = a + d by rw [← hd]; ring] at h4

variable (cs χ)

include hω hk in
/-- the two rays of a pair of one initial label and one label of the second copy -/
theorem coc_cross {i j d : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (hd : d ≤ n + 2) (par : (d + i + j) % 2 = 1) (h0 : d = 0 → (b0 hn cs χ + i + 1) % 2 = 1)
    {S S' : Finset (Fin (n + 1))} (hS : S.card = i) (hS' : S'.card = j)
    (hI : ∀ p : ℤ, ((cy (b0 hn cs χ) n p i) ∩ (cy (b0 hn cs χ) n (p + ((d : ℤ) - 1 + i - j) / 2) j)).card = (S ∩ S').card) (a : ℤ) :
    CoC cs χ ω k (Z a (E S)) (Z (a + d) (E S')) := by
  have hb := b0_le hn cs χ
  have ho := order cs χ hn
  obtain ⟨e, he⟩ : ∃ e, e = (b0 hn cs χ + i + 1) % 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = e + d := ⟨e + d - 1, by omega⟩
  have bi : bit χ (nd hn i) = e := by rw [bit_nd hn cs χ hω hi.1 hi.2, he]
  have bj : bit χ (nd hn j) = t % 2 := by rw [bit_nd hn cs χ hω hj.1 hj.2]; omega
  have hD : ({lab cs χ (t / 2) (nd hn j)} : Finset (Fin n →₀ ℝ)) ∈ gammaC χ :=
    mem_gam cs χ (by simpa using lab_ap cs χ (irr hn) (t / 2) (nd hn j) (by omega)) (by simp)
  have h1 := VIII93U.mem_c cs χ hω (irr hn) hk {lab cs χ (t / 2) (nd hn j)} (i := nd hn i) (e := e) (by omega) bi
  have h2 := VIII93U.mem_d cs χ hω (irr hn) hk (i := nd hn j) (l := t) (by omega) bj (Finset.mem_singleton_self (lab cs χ (t / 2) (nd hn j)))
  rw [place hn cs χ hω hi.1 hi.2 (by omega)] at h1
  rw [place hn cs χ hω hj.1 hj.2 bj] at h2
  have hp : pa (b0 hn cs χ) t j = pa (b0 hn cs χ) e i + ((d : ℤ) - 1 + i - j) / 2 := by unfold pa; omega
  rw [hp] at h2
  exact CoC.move hn hω hk ⟨_, joint_mem cs χ (irr hn) hω hk hD, h1, h2⟩ (by rw [cy_card (by omega), hS]) (by rw [cy_card (by omega), hS']) (hI _) (by push_cast; omega)

include hω in
/-- the root of a label is the difference of the two letters at the ends of its interval -/
theorem root_ends {t i : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (h : bit χ (nd hn i) = t % 2) :
    ϱ (xw cs χ t) (ω (nd hn i)) - ϱ (xw cs χ (t + 2)) (ω (nd hn i)) =
      (2 : ℝ) • (ε (xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i)) - ε (xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i + i))) := by
  rw [place hn cs χ hω hi.1 hi.2 h, place hn cs χ hω (t := t + 2) hi.1 hi.2 (by omega), es_cy hn _ _ (by omega), es_cy hn _ _ (by omega)]
  have e : pa (b0 hn cs χ) (t + 2) i = pa (b0 hn cs χ) t i + 1 := by unfold pa; push_cast; omega
  have h1 := ss_right (fun a => ε (xf (b0 hn cs χ) n a)) (pa (b0 hn cs χ) t i) i
  have h2 := ss_left (fun a => ε (xf (b0 hn cs χ) n a)) (pa (b0 hn cs χ) t i) i
  rw [e, ← smul_sub]
  congr 1
  rw [h2] at h1
  rw [sub_eq_sub_iff_add_eq_add, ← h1]

include hω in
/-- orthogonality of a root and a weight, on the letters -/
theorem orth_iff {t t' i j : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (h : bit χ (nd hn i) = t % 2) (h' : bit χ (nd hn j) = t' % 2) :
    𝔟 (ϱ (xw cs χ t') (ω (nd hn j))) (ϱ (xw cs χ t) (ω (nd hn i)) - ϱ (xw cs χ (t + 2)) (ω (nd hn i))) = 0 ↔
      (xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i) ∈ cy (b0 hn cs χ) n (pa (b0 hn cs χ) t' j) j ↔
        xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i + i) ∈ cy (b0 hn cs χ) n (pa (b0 hn cs χ) t' j) j) := by
  rw [root_ends hn cs χ hω hi h, place hn cs χ hω hj.1 hj.2 h', F16.Glue.geometricForm_comm]
  have e1 := form_pt_es hn cs χ hω (xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i)) (cy (b0 hn cs χ) n (pa (b0 hn cs χ) t' j) j)
  have e2 := form_pt_es hn cs χ hω (xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i + i)) (cy (b0 hn cs χ) n (pa (b0 hn cs χ) t' j) j)
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  by_cases h1 : xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i) ∈ cy (b0 hn cs χ) n (pa (b0 hn cs χ) t' j) j <;>
    by_cases h2 : xf (b0 hn cs χ) n (pa (b0 hn cs χ) t i + i) ∈ cy (b0 hn cs χ) n (pa (b0 hn cs χ) t' j) j <;>
    simp only [h1, h2, ite_true, ite_false, iff_true, iff_false, not_true_eq_false, not_false_eq_true] at e1 e2 ⊢ <;>
    linarith

include hω hk in
/-- the two rays of a compatible pair of labels of the second copy -/
theorem coc_same {i j d : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (hd : d ≤ n + 1) (par : (d + i + j) % 2 = 0)
    {S S' : Finset (Fin (n + 1))} (hS : S.card = i) (hS' : S'.card = j)
    (hI : ∀ p : ℤ, ((cy (b0 hn cs χ) n p i) ∩ (cy (b0 hn cs χ) n (p + ((d : ℤ) + i - j) / 2) j)).card = (S ∩ S').card)
    (hm : ∀ p : ℤ, xf (b0 hn cs χ) n p ∈ cy (b0 hn cs χ) n (p + ((d : ℤ) + i - j) / 2) j ↔ xf (b0 hn cs χ) n (p + i) ∈ cy (b0 hn cs χ) n (p + ((d : ℤ) + i - j) / 2) j) (a : ℤ) :
    CoC cs χ ω k (Z a (E S)) (Z (a + d) (E S')) := by
  have hb := b0_le hn cs χ
  have ho := order cs χ hn
  obtain ⟨e, he⟩ : ∃ e, e = (b0 hn cs χ + i + 1) % 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = e + d := ⟨_, rfl⟩
  have bi : bit χ (nd hn i) = e % 2 := by rw [bit_nd hn cs χ hω hi.1 hi.2]; omega
  have bj : bit χ (nd hn j) = t % 2 := by rw [bit_nd hn cs χ hω hj.1 hj.2]; omega
  have hp : pa (b0 hn cs χ) t j = pa (b0 hn cs χ) e i + ((d : ℤ) + i - j) / 2 := by unfold pa; omega
  have hc := VIII93U.compat_of cs χ hω (irr hn) bi bj (by omega) (by omega) ((orth_iff hn cs χ hω hi hj bi bj).2 (by rw [hp]; exact hm _))
  have hD := VIII93U.pair_gam cs χ (irr hn) (lab_ap cs χ (irr hn) (e / 2) (nd hn i) (by omega)) (lab_ap cs χ (irr hn) (t / 2) (nd hn j) (by omega)) (Or.inl hc)
  have h1 := VIII93U.mem_d cs χ hω (irr hn) hk (i := nd hn i) (l := e) (by omega) bi (Finset.mem_insert_self (lab cs χ (e / 2) (nd hn i)) {lab cs χ (t / 2) (nd hn j)})
  have h2 := VIII93U.mem_d cs χ hω (irr hn) hk (i := nd hn j) (l := t) (by omega) bj (Finset.mem_insert_of_mem (Finset.mem_singleton_self (lab cs χ (t / 2) (nd hn j))) (b := lab cs χ (e / 2) (nd hn i)))
  rw [place hn cs χ hω hi.1 hi.2 bi] at h1
  rw [place hn cs χ hω hj.1 hj.2 bj, hp] at h2
  exact CoC.move hn hω hk ⟨_, joint_mem cs χ (irr hn) hω hk hD, h1, h2⟩ (by rw [cy_card (by omega), hS]) (by rw [cy_card (by omega), hS']) (hI _) (by push_cast; omega)

include hω hk in
/-- **the pairs in one cone**: the sizes of the four blocks and the difference of the exponents decide -/
theorem joined {S S' : Finset (Fin (n + 1))} {p q u w d : ℕ} (hp : (S \ S').card = p) (hq : (S' \ S).card = q) (hu : (S ∩ S').card = u) (hw : p + q + u + w = n + 1)
    (h1 : 1 ≤ p + u) (h2 : p + u ≤ n) (h3 : 1 ≤ q + u) (h4 : q + u ≤ n) (hd : 2 * d ≤ n + 3) (hn1 : ¬(1 ≤ p ∧ 1 ≤ q ∧ d ≤ p + q)) (hn2 : ¬(1 ≤ u ∧ 1 ≤ w ∧ p + q + 2 ≤ d))
    (h00 : ¬(p = 0 ∧ q = 0 ∧ d = 0)) (a : ℤ) : CoC cs χ ω k (Z a (E S)) (Z (a + d) (E S')) := by
  have hS : S.card = p + u := by rw [← hp, ← hu]; exact (Finset.card_sdiff_add_card_inter S S').symm
  have hS' : S'.card = q + u := by rw [← hq, ← hu, Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter S' S).symm
  rcases Nat.mod_two_eq_zero_or_one (d + p + q) with par | par
  · -- the two labels are in the same copy
    exact coc_same hn cs χ hω hk ⟨h1, h2⟩ ⟨h3, h4⟩ (by omega) (by omega) hS hS' (fun x => by rw [hu]; exact size_same hw h2 h4 h1 h3 hd par hn1 hn2 h00)
      (fun x => ends_same hw h2 h4 h1 h3 hd par hn1 hn2 h00) a
  · -- the two labels are in different copies
    by_cases h0 : d = 0 → (b0 hn cs χ + (p + u) + 1) % 2 = 1
    · exact coc_cross hn cs χ hω hk ⟨h1, h2⟩ ⟨h3, h4⟩ (by omega) (by omega) h0 hS hS' (fun x => by rw [hu]; exact size_cross hw h2 h4 hd par hn1 hn2) a
    · push Not at h0
      obtain ⟨rfl, h5⟩ := h0
      have := coc_cross hn cs χ hω hk ⟨h3, h4⟩ ⟨h1, h2⟩ (d := 0) (by omega) (by omega) (fun _ => by omega) hS' hS
        (fun x => by rw [Finset.inter_comm S' S, hu]; exact size_cross (w := w) (by rw [← hw]; ring) h4 h2 hd (by rw [← par]; congr 1; ring) (fun h => hn1 ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩) (fun h => hn2 ⟨h.1, h.2.1, by rw [add_comm p q]; exact h.2.2⟩)) a
      rw [Nat.cast_zero, add_zero] at this ⊢
      exact this.symm

end Rays

end FANATYPEA

/-! ## The exchange relation, and the pairs of rays that are not in one cone -/

namespace FANATYPEA

open F1 F16 F74 FANREAL FANPOLY FANZETA
open VIII93U (xw cl nd nd_val ang zL zL_apply)
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Cost
variable {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module ℝ U]

/-- `x` is a combination of the rays with coefficients that are not negative, and `c` is the sum of the heights with these coefficients -/
def Cst (G : Finset ι) (ρ : ι → U) (h : ι → ℝ) (x : U) (c : ℝ) : Prop :=
  ∃ m : ι → ℝ, (∀ v, 0 ≤ m v) ∧ (∀ v, v ∉ G → m v = 0) ∧ x = ∑ v ∈ G, m v • ρ v ∧ ∑ v ∈ G, m v * h v = c

variable {G : Finset ι} {ρ : ι → U} {h : ι → ℝ}

theorem Cst.zero : Cst G ρ h 0 0 := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, by simp⟩

theorem Cst.step {x : U} {c r : ℝ} (hx : Cst G ρ h x c) (hr : 0 ≤ r) {u : ι} (hu : u ∈ G) : Cst G ρ h (r • ρ u + x) (r * h u + c) := by
  obtain ⟨m, m1, m2, rfl, rfl⟩ := hx
  refine ⟨fun v => (if v = u then r else 0) + m v, fun v => add_nonneg (by split_ifs <;> simp [hr]) (m1 v), fun v hv => ?_, ?_, ?_⟩
  · show (if v = u then r else 0) + m v = 0
    rw [ite_eq_right (fun h => hv (by rw [h]; exact hu)), m2 v hv, add_zero]
  · show _ = ∑ v ∈ G, ((if v = u then r else 0) + m v) • ρ v
    have e : ∀ v ∈ G, ((if v = u then r else 0) + m v) • ρ v = (if v = u then r • ρ v else 0) + m v • ρ v := fun v _ => by
      by_cases h : v = u
      · rw [ite_eq_left h, ite_eq_left h]; module
      · rw [ite_eq_right h, ite_eq_right h]; module
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hu]
  · show ∑ v ∈ G, ((if v = u then r else 0) + m v) * h v = _
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hu, ite_true]

theorem Cst.smul {x : U} {c r : ℝ} (hx : Cst G ρ h x c) (hr : 0 ≤ r) : Cst G ρ h (r • x) (r * c) := by
  obtain ⟨m, m1, m2, rfl, rfl⟩ := hx
  exact ⟨fun v => r * m v, fun v => mul_nonneg hr (m1 v), fun v hv => by simp [m2 v hv], by rw [Finset.smul_sum]; simp only [smul_smul], by rw [Finset.mul_sum]; simp only [mul_assoc]⟩

/-- from an exchange with coefficients to an exchange of the sum -/
theorem Cst.norm {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) {v w : ι} (hv : v ∈ G) (hw : w ∈ G) (hx : Cst G ρ h (α • ρ v + β • ρ w) c) (hc : c < α * h v + β * h w) :
    ∃ c', c' < h v + h w ∧ Cst G ρ h (ρ v + ρ w) c' := by
  have key : ∀ {α β : ℝ} {v w : ι}, 0 < α → 0 < β → β ≤ α → w ∈ G → Cst G ρ h (α • ρ v + β • ρ w) c → c < α * h v + β * h w → ∃ c', c' < h v + h w ∧ Cst G ρ h (ρ v + ρ w) c' := by
    intro α β v w hα hβ hle hw hx hc
    have h1 := (hx.smul (inv_pos.2 hα).le).step (r := 1 - α⁻¹ * β) (by rw [sub_nonneg, inv_mul_le_iff₀ hα, mul_one]; exact hle) hw
    refine ⟨_, ?_, by
      have e : (1 - α⁻¹ * β) • ρ w + α⁻¹ • (α • ρ v + β • ρ w) = ρ v + ρ w := by
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα.ne']; module
      rwa [e] at h1⟩
    have h2 : α⁻¹ * c < α⁻¹ * (α * h v + β * h w) := mul_lt_mul_of_pos_left hc (inv_pos.2 hα)
    have h3 : α⁻¹ * (α * h v + β * h w) = h v + α⁻¹ * β * h w := by field_simp
    rw [h3] at h2; linarith
  rcases le_total β α with hle | hle
  · exact key hα hβ hle hw hx hc
  · obtain ⟨c', h1, h2⟩ := key hβ hα hle hv (by rwa [add_comm] at hx) (by rwa [add_comm (α * h v)] at hc)
    exact ⟨c', by linarith, by rwa [add_comm] at h2⟩

end Cost

/-- the number `sin (k π / (n + 3))` -/
noncomputable def sg (n k : ℕ) : ℝ := Real.sin (k * (Real.pi / ((n : ℝ) + 3)))

/-- the conditions on the heights: `H j` is the height of a ray over a set of `j` letters; the last condition is the exchange inequality for the four block sizes `p, q, u, w` and the
difference `d` of the exponents -/
structure HOk (n : ℕ) (H : ℕ → ℝ) : Prop where
  h0 : H 0 = 0
  hN : H (n + 1) = 0
  pos : ∀ j, 1 ≤ j → j ≤ n → 0 < H j
  sym : ∀ i j, i + j = n + 1 → H i = H j
  ex : ∀ p q u w d, 1 ≤ p → 1 ≤ q → p + q + u + w = n + 1 → d ≤ p + q → ∃ P Q s, P + Q = d ∧ 1 ≤ s ∧ s + d ≤ n + 2 ∧
    sg n s * H (p + q + u) + (sg n (s + d) * H u + (sg n Q * H p + sg n P * H q)) < sg n (s + Q) * H (p + u) + sg n (s + P) * H (q + u)

theorem sg_nonneg {n k : ℕ} (h : k ≤ n + 3) : 0 ≤ sg n k := by
  have hk : (k : ℝ) ≤ n + 3 := by exact_mod_cast h
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le

theorem sg_pos {n k : ℕ} (h0 : 0 < k) (h : k < n + 3) : 0 < sg n k := by
  have hk : (k : ℝ) < n + 3 := by exact_mod_cast h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
  refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
  exact mul_lt_mul_of_pos_left hk Real.pi_pos

section Rays
variable {n : ℕ} (hn : 0 < n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs)
variable {ω : Fin n → Fin n →₀ ℝ} (hω : IsFundamentalWeights (_root_.CoxeterMatrix.A n) ω)
variable {k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "𝔟" => F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.A n)
local notation "ε" => pt hn ω
local notation "E" => es hn ω
local notation "Z" => zL χ
local notation "VV" => (Fin n →₀ ℝ) × (Fin n →₀ ℝ)

theorem nd_succ (i : Fin n) : nd hn ((i : ℕ) + 1) = i := Fin.ext (nd_val hn (by omega) i.2)

include hω cs χ in
theorem es_inj {S S' : Finset (Fin (n + 1))} (h : S.card = S'.card) (e : E S = E S') : S = S' := by
  ext y
  have h1 := form_pt_es hn cs χ hω y S
  have h2 := form_pt_es hn cs χ hω y S'
  rw [e, h] at h1
  rw [h1] at h2
  by_cases h3 : y ∈ S <;> by_cases h4 : y ∈ S' <;> simp only [h3, h4, ite_true, ite_false] at h2 ⊢ <;> linarith

include hω χ in
theorem om_es (i : Fin n) : ∃ S : Finset (Fin (n + 1)), S.card = (i : ℕ) + 1 ∧ ω i = (2 : ℝ) • E S := by
  have hb : bit χ i ≤ 1 := by unfold bit; split_ifs <;> omega
  have h := place hn cs χ hω (t := bit χ i) (j := (i : ℕ) + 1) (by omega) i.2 (by rw [nd_succ]; omega)
  rw [nd_succ] at h
  obtain ⟨σ, hσ⟩ := act_w hn cs χ hω (xw cs χ (bit χ i))⁻¹
  have h2 := congrArg (ϱ (xw cs χ (bit χ i))⁻¹) h
  rw [← rho_mul, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, map_smul, es_act hn cs hσ] at h2
  exact ⟨_, by rw [Finset.card_image_of_injective _ σ.injective, cy_card (by omega)], h2⟩

variable {cs χ}

theorem xi_down {c : Finset (XiVtx (Fin n))} (hc : c ∈ Xi cs χ ω k) {d} (hd : d ⊆ c) : d ∈ Xi cs χ ω k := by
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 (hd.trans (Finset.mem_powerset.1 hcf))⟩

include hω hk in
/-- each ray of the fan is a power of `ζ` times the vector of a set of letters -/
theorem ray_form {c : Finset (XiVtx (Fin n))} (hc : c ∈ Xi cs χ ω k) {v} (hv : v ∈ c) : ∃ (S : Finset (Fin (n + 1))) (m : ℤ), (1 ≤ S.card ∧ S.card ≤ n) ∧ xiRay χ k v = Z m (E S) := by
  obtain ⟨hr, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v.vtx).1 (F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv)
  have hx : ∃ (i : Fin n) (g : W), xv χ v.vtx.root = (1 / 2 : ℝ) • ϱ g (ω i) := by
    obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cs (irr hn) χ hr
    rcases Nat.even_or_odd' (levIdx χ v.vtx.root) with ⟨q, hq | hq⟩
    · rw [hq] at h1 h2
      obtain ⟨i, -, -, e⟩ := HXT42.lev_even cs (irr hn) χ hω h1 h2; exact ⟨i, _, e⟩
    · rw [hq] at h1 h2
      obtain ⟨i, -, -, e⟩ := HXT42.lev_odd cs (irr hn) χ hω h1 h2; exact ⟨i, _, e⟩
  obtain ⟨i, g, e⟩ := hx
  obtain ⟨S, hS, eS⟩ := om_es hn cs χ hω i
  obtain ⟨σ, hσ⟩ := act_w hn cs χ hω (u * g)
  have hc : (S.image σ).card = (i : ℕ) + 1 := by rw [Finset.card_image_of_injective _ σ.injective, hS]
  refine ⟨S.image σ, (((k v.vtx.root).val + (if v.half then 1 else 0) : ℕ) : ℤ), ⟨by rw [hc]; omega, by rw [hc]; exact i.2⟩, ?_⟩
  have h2 : xiAngle χ k v = (((k v.vtx.root).val + (if v.half then 1 else 0) : ℕ) : ℤ) * ang χ := by
    unfold xiAngle ang
    cases v.half <;> push_cast <;> simp <;> ring
  have h3 : v.vtx.pt = E (S.image σ) := by
    rw [hu, e, map_smul, ← rho_mul, eS, map_smul, smul_smul, es_act hn cs hσ]; norm_num
  unfold xiRay
  rw [h2, h3, zL_apply]

/-- the vector is a ray of the fan -/
def IsR (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs) (ω : Fin n → Fin n →₀ ℝ) (k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2))) (z : VV) : Prop :=
  ∃ v, {v} ∈ Xi cs χ ω k ∧ xiRay χ k v = z

include hn hω hk in
theorem IsR.rot {z : VV} (h : IsR cs χ ω k z) (m : ℤ) : IsR cs χ ω k (zpw χ m z) := by
  have h1 : ∀ {z : VV}, IsR cs χ ω k z → IsR cs χ ω k (zpw χ 1 z) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨Zv χ v, by simpa using Xi_zeta cs (irr hn) χ hω k hk hv, ?_⟩
    rw [zpw_one]
    have h := F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v)
    obtain ⟨b, v⟩ := v
    cases b
    · exact ray_true χ k v
    · exact ray_R0 cs χ k hk h
  obtain ⟨m', hm⟩ := rot_nat hn cs χ m
  rw [hm]
  clear hm
  induction m' with
  | zero => rw [Nat.cast_zero, zpw_zero]; exact h
  | succ m ih => rw [Nat.cast_succ, add_comm, zpw_add]; exact h1 ih

include hn hω hk in
theorem IsR.w {z : VV} (h : IsR cs χ ω k z) (g : W) : IsR cs χ ω k (wmul cs g z) := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨ROTCM.liftXi (act cs g) v, by simpa using ROTCM.Xi_act cs χ ω k g hv, ?_⟩
  have h := F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v)
  exact (((unitProof_FANZETA (Fin n) W _ cs (irr hn) χ ω hω k hk).2 v.vtx h).1 g).2 v.half |>.symm

include hω hk in
/-- each power of `ζ` times the vector of a proper nonempty set of letters is a ray of the fan -/
theorem isR_es (m : ℤ) {S : Finset (Fin (n + 1))} (h1 : 1 ≤ S.card) (h2 : S.card ≤ n) : IsR cs χ ω k (Z m (E S)) := by
  have ho := order cs χ hn
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = S.card := ⟨⟨S.card - 1, by omega⟩, by show S.card - 1 + 1 = _; omega⟩
  have hb : bit χ i ≤ 1 := by unfold bit; split_ifs <;> omega
  have hD : (∅ : Finset (Fin n →₀ ℝ)) ∈ gammaC χ := mem_gam cs χ (by simp) (by simp)
  have h3 := ray_lab cs χ (irr hn) hω hk false 0 i (by omega)
  have hx : (⟨false, ⟨lab cs χ 0 i, xv χ (lab cs χ 0 i)⟩⟩ : XiVtx (Fin n)) ∈ joint cs χ ∅ := by
    unfold joint; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have e1 : wt cs χ ω 0 i = ϱ (xw cs χ (bit χ i)) (ω i) := by
    have := VIII93U.wt_xw cs χ (ω := ω) (i := i) (l := bit χ i) (by omega)
    rwa [show bit χ i / 2 = 0 by omega] at this
  have h := place hn cs χ hω (t := bit χ i) (j := (i : ℕ) + 1) (by omega) i.2 (by rw [nd_succ]; omega)
  rw [nd_succ] at h
  have h4 : IsR cs χ ω k (Z (bit χ i : ℕ) (E (cy (b0 hn cs χ) n (pa (b0 hn cs χ) (bit χ i) ((i : ℕ) + 1)) ((i : ℕ) + 1)))) := by
    refine ⟨_, xi_down (joint_mem cs χ (irr hn) hω hk hD) (Finset.singleton_subset_iff.2 hx), ?_⟩
    rw [h3, e1, h]
    simp only [mul_zero, zero_add, Bool.false_eq_true, ite_false, add_zero]
    show (1 / 2 : ℝ) • Z (bit χ i : ℕ) ((2 : ℝ) • _) = _
    rw [map_smul, smul_smul]; norm_num
  obtain ⟨τ, t1, -, -⟩ := exists_move (A := cy (b0 hn cs χ) n (pa (b0 hn cs χ) (bit χ i) ((i : ℕ) + 1)) ((i : ℕ) + 1)) (B := S) (by rw [cy_card (by omega), hi])
  obtain ⟨g, hg⟩ := act_perm hn cs χ hω τ
  have h5 := (h4.rot hn hω hk (m - (bit χ i : ℕ))).w hn hω hk g
  rwa [zpw_zL, wmul_zL, es_act hn cs hg, t1, sub_add_cancel] at h5

/-! ### The heights -/

variable (cs χ)

open Classical in
/-- the height of a ray, from the size of its set of letters -/
noncomputable def ht (ω : Fin n → Fin n →₀ ℝ) (H : ℕ → ℝ) (z : VV) : ℝ :=
  if h : ∃ (S : Finset (Fin (n + 1))) (m : ℤ), (1 ≤ S.card ∧ S.card ≤ n) ∧ z = zL χ m (es hn ω S) then H h.choose.card else 1

theorem norm_zL (m : ℤ) (v : Fin n →₀ ℝ) : 𝔟 (Z m v).1 (Z m v).1 + 𝔟 (Z m v).2 (Z m v).2 = 𝔟 v v := by
  rw [zL_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination (𝔟 v v) * Real.cos_sq_add_sin_sq (m * ang χ)

include hω in
/-- the size of the set of letters of a ray is determined up to the complement -/
theorem card_of {S S' : Finset (Fin (n + 1))} {m m' : ℤ} (e : Z m (E S) = Z m' (E S')) : S.card = S'.card ∨ S.card + S'.card = n + 1 := by
  have h1 := norm_zL cs χ m (E S)
  rw [e, norm_zL] at h1
  have h2 := form_es hn cs χ hω S
  have h3 := form_es hn cs χ hω S'
  rw [h1] at h3
  have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h5 : ((S.card : ℝ) - S'.card) * ((n : ℝ) + 1 - (S.card + S'.card)) = 0 := by
    have h6 := h2.symm.trans h3
    field_simp at h6
    linarith
  rcases mul_eq_zero.1 h5 with h | h
  · left; exact_mod_cast sub_eq_zero.1 h
  · right; exact_mod_cast (sub_eq_zero.1 h).symm

variable {H : ℕ → ℝ} (hH : HOk n H)

include hω hH in
theorem ht_es (m : ℤ) {S : Finset (Fin (n + 1))} (h1 : 1 ≤ S.card) (h2 : S.card ≤ n) : ht hn cs χ ω H (Z m (E S)) = H S.card := by
  have h : ∃ (S' : Finset (Fin (n + 1))) (m' : ℤ), (1 ≤ S'.card ∧ S'.card ≤ n) ∧ Z m (E S) = Z m' (E S') := ⟨S, m, ⟨h1, h2⟩, rfl⟩
  unfold ht
  rw [dite_eq_left h]
  obtain ⟨m', -, e⟩ := h.choose_spec
  rcases card_of hn cs χ hω e with h3 | h3
  · rw [← h3]
  · exact (hH.sym _ _ h3).symm

include hH in
theorem ht_pos (z : VV) : 0 < ht hn cs χ ω H z := by
  unfold ht
  split_ifs with h
  · obtain ⟨m, h1, -⟩ := h.choose_spec
    exact hH.pos _ h1.1 h1.2
  · exact one_pos

/-! ### The exchange relation -/

include hn in
theorem sg_ang (a : ℕ) : sg n a = Real.sin (a * ang χ) := by
  unfold sg; congr 2
  rw [div_eq_iff (by positivity), mul_comm, ang_L hn cs χ]

include hn in
theorem exch0 (x y z : Fin n →₀ ℝ) {P Q s d : ℕ} (hd : P + Q = d) :
    sg n (s + Q) • Z 0 (x + z) + sg n (s + P) • Z (d : ℕ) (y + z) =
      sg n s • Z (Q : ℕ) (x + y + z) + (sg n (s + d) • Z (P : ℕ) z + (sg n Q • Z (-(s : ℤ)) x + sg n P • Z ((d : ℤ) + s) y)) := by
  subst hd
  simp only [sg_ang hn cs χ, zL_apply]
  push_cast
  obtain ⟨X, hX⟩ : ∃ X, X = (s : ℝ) * ang χ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (P : ℝ) * ang χ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (Q : ℝ) * ang χ := ⟨_, rfl⟩
  simp only [add_mul, neg_mul, zero_mul, ← hX, ← hY, ← hT, Real.cos_zero, Real.sin_zero]
  have py := Real.sin_sq_add_cos_sq Y
  have a1 : Real.sin (X + T) = Real.sin X * Real.cos T + Real.sin T * Real.cos (-X) := by rw [Real.sin_add, Real.cos_neg]; ring
  have a2 : (0 : ℝ) = Real.sin X * Real.sin T + Real.sin T * Real.sin (-X) := by rw [Real.sin_neg]; ring
  have b1 : Real.sin (X + T) + Real.sin (X + Y) * Real.cos (Y + T) = Real.sin X * Real.cos T + Real.sin (X + (Y + T)) * Real.cos Y := by
    simp only [Real.sin_add, Real.cos_add]; linear_combination (-(Real.sin T * Real.cos X)) * py
  have b2 : Real.sin (X + Y) * Real.sin (Y + T) = Real.sin X * Real.sin T + Real.sin (X + (Y + T)) * Real.sin Y := by
    simp only [Real.sin_add, Real.cos_add]; linear_combination (Real.sin T * Real.sin X) * py
  have c1 : Real.sin (X + Y) * Real.cos (Y + T) = Real.sin X * Real.cos T + Real.sin Y * Real.cos (Y + T + X) := by
    simp only [Real.sin_add, Real.cos_add]; linear_combination (Real.sin X * Real.cos T) * py
  have c2 : Real.sin (X + Y) * Real.sin (Y + T) = Real.sin X * Real.sin T + Real.sin Y * Real.sin (Y + T + X) := by
    simp only [Real.sin_add, Real.cos_add]; linear_combination (Real.sin X * Real.sin T) * py
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_mk, Prod.mk_add_mk]
    linear_combination (norm := module) a1 • x + b1 • z + c1 • y
  · simp only [Prod.smul_mk, Prod.mk_add_mk]
    linear_combination (norm := module) a2 • x + b2 • z + c2 • y

theorem es_split (S S' : Finset (Fin (n + 1))) : E S = E (S \ S') + E (S ∩ S') := by
  unfold es; rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S S'), Finset.sdiff_union_inter]

theorem es_union (S S' : Finset (Fin (n + 1))) : E (S ∪ S') = E (S \ S') + E (S' \ S) + E (S ∩ S') := by
  have h1 : E (S ∪ S') = E (S \ S') + E S' := by
    unfold es; rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  rw [h1, es_split hn S' S, Finset.inter_comm S' S, add_assoc]

theorem exch (S S' : Finset (Fin (n + 1))) {P Q s d : ℕ} (hd : P + Q = d) (a : ℤ) :
    sg n (s + Q) • Z a (E S) + sg n (s + P) • Z (a + d) (E S') =
      sg n s • Z (a + Q) (E (S ∪ S')) + (sg n (s + d) • Z (a + P) (E (S ∩ S')) + (sg n Q • Z (a - s) (E (S \ S')) + (sg n P • Z (a + d + s) (E (S' \ S)) + 0))) := by
  have h := congrArg (zpw χ a) (exch0 hn cs χ (E (S \ S')) (E (S' \ S)) (E (S ∩ S')) (s := s) hd)
  simp only [zpw_lin, zpw_smul, zpw_zL] at h
  rw [← es_split hn S S', ← es_union, show E (S' \ S) + E (S ∩ S') = E S' by rw [Finset.inter_comm S S', ← es_split]] at h
  rw [add_zero, ← sub_eq_add_neg, ← add_assoc a] at h
  rw [add_zero]; exact h

variable {G : Finset (XiVtx (Fin n))} (hG : ∀ v, v ∈ G ↔ {v} ∈ Xi cs χ ω k)

/-- the sum of two vectors costs less than the two vectors, or they lie in one cone -/
def Good (ω : Fin n → Fin n →₀ ℝ) (k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : ℕ → ℝ) (G : Finset (XiVtx (Fin n))) (p q : VV) : Prop :=
  CoC cs χ ω k p q ∨ ∃ c, c < ht hn cs χ ω H p + ht hn cs χ ω H q ∧ Cst G (xiRay χ k) (fun v => ht hn cs χ ω H (xiRay χ k v)) (p + q) c

variable {cs χ}

theorem Good.symm {p q : VV} (h : Good hn cs χ ω k H G p q) : Good hn cs χ ω k H G q p := by
  rcases h with h | ⟨c, h1, h2⟩
  · exact Or.inl (CoC.symm h)
  · exact Or.inr ⟨c, by rw [add_comm]; exact h1, by rw [add_comm]; exact h2⟩

include hω hk hH hG in
theorem cst_es {x : VV} {c r : ℝ} (hx : Cst G (xiRay χ k) (fun v => ht hn cs χ ω H (xiRay χ k v)) x c) (hr : 0 ≤ r) (m : ℤ) (T : Finset (Fin (n + 1))) :
    Cst G (xiRay χ k) (fun v => ht hn cs χ ω H (xiRay χ k v)) (r • Z m (E T) + x) (r * H T.card + c) := by
  have hle : T.card ≤ n + 1 := by have := T.card_le_univ; rwa [Fintype.card_fin] at this
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · rw [h0, hH.h0, Finset.card_eq_zero.1 h0, es_empty, map_zero, smul_zero, mul_zero, zero_add, zero_add]; exact hx
  · rcases Nat.lt_or_ge n T.card with h1 | h1
    · have h2 : T = Finset.univ := by rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]; omega
      rw [show T.card = n + 1 by omega, hH.hN, h2, es_univ, map_zero, smul_zero, mul_zero, zero_add, zero_add]; exact hx
    · obtain ⟨u, hu, e⟩ := isR_es hn hω hk m h0 h1
      have h3 := hx.step hr ((hG u).2 hu)
      rwa [e, ht_es hn cs χ hω hH m h0 h1] at h3

include hω hk hH hG in
/-- **two rays that are not in one cone**: the exchange -/
theorem good_ex {S S' : Finset (Fin (n + 1))} {d : ℕ} (h1 : 1 ≤ S.card) (h2 : S.card ≤ n) (h3 : 1 ≤ S'.card) (h4 : S'.card ≤ n)
    (hp : 1 ≤ (S \ S').card) (hq : 1 ≤ (S' \ S).card) (hd : d ≤ (S \ S').card + (S' \ S).card) (a : ℤ) : Good hn cs χ ω k H G (Z a (E S)) (Z (a + d) (E S')) := by
  have c1 := Finset.card_sdiff_add_card_inter S S'
  have c2 := Finset.card_sdiff_add_card_inter S' S
  have c3 := Finset.card_union_add_card_inter S S'
  have c4 : (S ∪ S').card ≤ n + 1 := by have := (S ∪ S').card_le_univ; rwa [Fintype.card_fin] at this
  rw [Finset.inter_comm S' S] at c2
  obtain ⟨P, Q, s, e1, e2, e3, e4⟩ := hH.ex (S \ S').card (S' \ S).card (S ∩ S').card (n + 1 - (S ∪ S').card) d hp hq (by omega) hd
  rw [show (S \ S').card + (S' \ S).card + (S ∩ S').card = (S ∪ S').card by omega, c1, c2] at e4
  obtain ⟨u, hu, eu⟩ := isR_es hn hω hk a h1 h2
  obtain ⟨u', hu', eu'⟩ := isR_es hn hω hk (a + d) h3 h4
  have t := cst_es hn hω hk hH hG (cst_es hn hω hk hH hG (cst_es hn hω hk hH hG (cst_es hn hω hk hH hG Cst.zero (sg_nonneg (n := n) (k := P) (by omega)) (a + d + s) (S' \ S))
    (sg_nonneg (n := n) (k := Q) (by omega)) (a - s) (S \ S')) (sg_nonneg (n := n) (k := s + d) (by omega)) (a + P) (S ∩ S')) (sg_nonneg (n := n) (k := s) (by omega)) (a + Q) (S ∪ S')
  rw [← exch hn cs χ S S' e1 a, ← eu, ← eu'] at t
  have r1 := ht_es hn cs χ hω hH a h1 h2
  have r2 := ht_es hn cs χ hω hH (a + d) h3 h4
  obtain ⟨c, l1, l2⟩ := t.norm (sg_pos (by omega) (by omega)) (sg_pos (by omega) (by omega)) ((hG u).2 hu) ((hG u').2 hu') (by
    simp only [eu, eu', r1, r2, add_zero]; exact e4)
  simp only [eu, eu'] at l1 l2
  exact Or.inr ⟨c, l1, l2⟩

theorem coc_self {z : VV} (h : IsR cs χ ω k z) : CoC cs χ ω k z z := by
  obtain ⟨v, hv, rfl⟩ := h
  have : xiRay χ k v ∈ coneOf (xiRay χ k) {v} := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  exact ⟨_, hv, this, this⟩

include hω hk hH hG in
theorem good_near {S S' : Finset (Fin (n + 1))} {d : ℕ} (h1 : 1 ≤ S.card) (h2 : S.card ≤ n) (h3 : 1 ≤ S'.card) (h4 : S'.card ≤ n) (hd : 2 * d ≤ n + 3) (a : ℤ) :
    Good hn cs χ ω k H G (Z a (E S)) (Z (a + d) (E S')) := by
  have c1 := Finset.card_sdiff_add_card_inter S S'
  have c2 := Finset.card_sdiff_add_card_inter S' S
  have c3 := Finset.card_union_add_card_inter S S'
  have c4 : (S ∪ S').card ≤ n + 1 := by have := (S ∪ S').card_le_univ; rwa [Fintype.card_fin] at this
  rw [Finset.inter_comm S' S] at c2
  by_cases hI : 1 ≤ (S \ S').card ∧ 1 ≤ (S' \ S).card ∧ d ≤ (S \ S').card + (S' \ S).card
  · exact good_ex hn hω hk hH hG h1 h2 h3 h4 hI.1 hI.2.1 hI.2.2 a
  · by_cases hII : 1 ≤ (S ∩ S').card ∧ 1 ≤ n + 1 - (S ∪ S').card ∧ (S \ S').card + (S' \ S).card + 2 ≤ d
    · have d1 : S' \ Sᶜ = S ∩ S' := by ext y; simp only [Finset.mem_sdiff, Finset.mem_compl, not_not, Finset.mem_inter]; tauto
      have d2 : Sᶜ \ S' = (S ∪ S')ᶜ := by ext y; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]; tauto
      have d3 : (S ∪ S')ᶜ.card = n + 1 - (S ∪ S').card := by rw [Finset.card_compl, Fintype.card_fin]
      have d4 : Sᶜ.card = n + 1 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have g := good_ex hn hω hk hH hG (S := S') (S' := Sᶜ) (d := n + 3 - d) h3 h4 (by omega) (by omega) (by rw [d1]; exact hII.1) (by rw [d2, d3]; exact hII.2.1) (by rw [d1, d2, d3]; omega) (a + d)
      rw [show a + (d : ℤ) + ((n + 3 - d : ℕ) : ℤ) = a + ((n + 3 : ℕ) : ℤ) by omega, zL_compl hn cs χ] at g
      exact g.symm
    · by_cases h00 : (S \ S').card = 0 ∧ (S' \ S).card = 0 ∧ d = 0
      · obtain ⟨x1, x2, rfl⟩ := h00
        have : S = S' := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 x1)) (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 x2))
        subst this
        rw [Nat.cast_zero, add_zero]
        exact Or.inl (coc_self (isR_es hn hω hk a h1 h2))
      · exact Or.inl (joined hn cs χ hω hk rfl rfl rfl (w := n + 1 - (S ∪ S').card) (by omega) (by omega) (by omega) (by omega) (by omega) hd hI hII h00 a)

theorem shift_set (x t : ℤ) {S : Finset (Fin (n + 1))} (h1 : 1 ≤ S.card) (h2 : S.card ≤ n) :
    ∃ S' : Finset (Fin (n + 1)), 1 ≤ S'.card ∧ S'.card ≤ n ∧ Z (x + ((n + 3 : ℕ) : ℤ) * t) (E S) = Z x (E S') := by
  have per : ∀ (x t : ℤ) (v : Fin n →₀ ℝ), Z (x + 2 * ((n + 3 : ℕ) : ℤ) * t) v = Z x v := fun x t v => zpw_per hn cs χ x t (v, 0)
  rcases Int.even_or_odd' t with ⟨s, rfl | rfl⟩
  · exact ⟨S, h1, h2, by rw [show x + ((n + 3 : ℕ) : ℤ) * (2 * s) = x + 2 * ((n + 3 : ℕ) : ℤ) * s by ring, per]⟩
  · have d4 : Sᶜ.card = n + 1 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    refine ⟨Sᶜ, by omega, by omega, ?_⟩
    rw [show x + ((n + 3 : ℕ) : ℤ) * (2 * s + 1) = (x + ((n + 3 : ℕ) : ℤ)) + 2 * ((n + 3 : ℕ) : ℤ) * s by ring, per]
    have := zL_compl hn cs χ (ω := ω) x Sᶜ
    rwa [compl_compl] at this

include hω hk hH hG in
/-- **each two rays** lie in one cone, or their sum has an exchange of smaller cost -/
theorem good_all {S S' : Finset (Fin (n + 1))} (h1 : 1 ≤ S.card) (h2 : S.card ≤ n) (h3 : 1 ≤ S'.card) (h4 : S'.card ≤ n) (m m' : ℤ) : Good hn cs χ ω k H G (Z m (E S)) (Z m' (E S')) := by
  have r1 := Int.emod_nonneg (m' - m) (show ((n + 3 : ℕ) : ℤ) ≠ 0 by omega)
  have r2 := Int.emod_lt_of_pos (m' - m) (show (0 : ℤ) < ((n + 3 : ℕ) : ℤ) by omega)
  have r3 := Int.emod_add_mul_ediv (m' - m) ((n + 3 : ℕ) : ℤ)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le r1
  rw [hd] at r2 r3
  obtain ⟨S1, s1, s2, e⟩ := shift_set hn (cs := cs) (χ := χ) (ω := ω) (m + d) ((m' - m) / ((n + 3 : ℕ) : ℤ)) h3 h4
  rw [show m + (d : ℤ) + ((n + 3 : ℕ) : ℤ) * ((m' - m) / ((n + 3 : ℕ) : ℤ)) = m' by linarith] at e
  rw [e]
  rcases Nat.lt_or_ge (n + 3) (2 * d) with h | h
  · have d4 : Sᶜ.card = n + 1 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have g := good_near hn hω hk hH hG (S := S1) (S' := Sᶜ) (d := n + 3 - d) s1 s2 (by omega) (by omega) (by omega) (m + d)
    rw [show m + (d : ℤ) + ((n + 3 - d : ℕ) : ℤ) = m + ((n + 3 : ℕ) : ℤ) by omega, zL_compl hn cs χ] at g
    exact g.symm
  · exact good_near hn hω hk hH hG h1 h2 s1 s2 h m

end Rays

end FANATYPEA

/-! ## The heights for n = 1, 2, 3, 4 -/

namespace FANATYPEA

section Num
variable {n : ℕ}

theorem sg_zero : sg n 0 = 0 := by unfold sg; simp

theorem sg_sym {i j : ℕ} (h : i + j = n + 3) : sg n i = sg n j := by
  unfold sg
  have h' : (i : ℝ) = n + 3 - j := by have : ((i + j : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := by rw [h]
                                      push_cast at this; linarith
  rw [h', sub_mul, mul_div_cancel₀ _ (by positivity), Real.sin_pi_sub]

theorem sg_two : sg n 2 = 2 * Real.cos (Real.pi / ((n : ℝ) + 3)) * sg n 1 := by
  unfold sg; push_cast; rw [Real.sin_two_mul, one_mul]; ring

theorem sg_three : sg n 3 = ((2 * Real.cos (Real.pi / ((n : ℝ) + 3))) ^ 2 - 1) * sg n 1 := by
  unfold sg; push_cast; rw [Real.sin_three_mul, one_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi / ((n : ℝ) + 3))
  linear_combination (-(4 * Real.sin (Real.pi / ((n : ℝ) + 3)))) * this

theorem sg_four : sg n 4 = ((2 * Real.cos (Real.pi / ((n : ℝ) + 3))) ^ 3 - 2 * (2 * Real.cos (Real.pi / ((n : ℝ) + 3)))) * sg n 1 := by
  have e : sg n 4 = 2 * Real.cos (Real.pi / ((n : ℝ) + 3)) * sg n 3 - sg n 2 := by
    unfold sg; push_cast
    have h1 := Real.sin_add (3 * (Real.pi / ((n : ℝ) + 3))) (Real.pi / ((n : ℝ) + 3))
    have h2 := Real.sin_sub (3 * (Real.pi / ((n : ℝ) + 3))) (Real.pi / ((n : ℝ) + 3))
    rw [show 3 * (Real.pi / ((n : ℝ) + 3)) + Real.pi / ((n : ℝ) + 3) = 4 * (Real.pi / ((n : ℝ) + 3)) by ring] at h1
    rw [show 3 * (Real.pi / ((n : ℝ) + 3)) - Real.pi / ((n : ℝ) + 3) = 2 * (Real.pi / ((n : ℝ) + 3)) by ring] at h2
    linarith
  rw [e, sg_three, sg_two]; ring

end Num

/-- the heights: `1` for `n = 1`; `1, 1` for `n = 2`; `1, 7/5, 1` for `n = 3`; `1, 8/5, 8/5, 1` for `n = 4` -/
noncomputable def HH : ℕ → ℕ → ℝ
  | 1, 1 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 1 => 1
  | 3, 2 => 7 / 5
  | 3, 3 => 1
  | 4, 1 => 1
  | 4, 2 => 8 / 5
  | 4, 3 => 8 / 5
  | 4, 4 => 1
  | _, _ => 0

theorem hok1 : HOk 1 (HH 1) := by
  have p1 : 0 < sg 1 1 := sg_pos (by norm_num) (by norm_num)
  have e0 : sg 1 0 = 0 := sg_zero
  have e3 : sg 1 3 = sg 1 1 := sg_sym (by norm_num)
  have h2 : sg 1 1 < sg 1 2 := by
    have h := sg_two (n := 1)
    have h3 := sg_three (n := 1)
    rw [e3] at h3
    set a := 2 * Real.cos (Real.pi / (((1 : ℕ) : ℝ) + 3)) with ha
    have q : a ^ 2 = 2 := by have : (a ^ 2 - 2) * sg 1 1 = 0 := by linarith
                             rcases mul_eq_zero.1 this with h | h <;> linarith
    have a0 : 0 < a := by
      have := sg_pos (n := 1) (k := 2) (by norm_num) (by norm_num)
      rw [h] at this; exact (mul_pos_iff_of_pos_right p1).1 this
    have : 1 < a := by nlinarith
    rw [h]; nlinarith
  refine ⟨rfl, rfl, fun j h1 h2 => ?_, fun i j h => ?_, fun p q u w d h1 h2 h3 h4 => ?_⟩
  · interval_cases j; norm_num [HH]
  · have : i ≤ 2 := by omega
    obtain rfl : j = 2 - i := by omega
    interval_cases i <;> rfl
  · refine ⟨d - min d q, min d q, if u ≤ w then u + 1 else 3 - d - w, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    have b1 : p ≤ 2 := by omega
    have b2 : q ≤ 2 := by omega
    have b3 : u ≤ 2 := by omega
    have b4 : w ≤ 2 := by omega
    interval_cases p <;> interval_cases q <;> interval_cases u <;> first
      | (exfalso; omega)
      | (interval_cases w <;> first
          | (exfalso; omega)
          | (interval_cases d <;> norm_num [HH] <;> linarith))

theorem hok2 : HOk 2 (HH 2) := by
  have p1 : 0 < sg 2 1 := sg_pos (by norm_num) (by norm_num)
  have e0 : sg 2 0 = 0 := sg_zero
  have e4 : sg 2 4 = sg 2 1 := sg_sym (by norm_num)
  have e3 : sg 2 3 = sg 2 2 := sg_sym (by norm_num)
  have h2 : 1.6 * sg 2 1 < sg 2 2 ∧ sg 2 2 < 1.63 * sg 2 1 := by
    have h := sg_two (n := 2)
    have h3 := sg_three (n := 2)
    rw [e3] at h3
    set a := 2 * Real.cos (Real.pi / (((2 : ℕ) : ℝ) + 3)) with ha
    have q : a ^ 2 = a + 1 := by have : (a ^ 2 - a - 1) * sg 2 1 = 0 := by linarith
                                 rcases mul_eq_zero.1 this with h | h <;> linarith
    have a0 : 0 < a := by
      have := sg_pos (n := 2) (k := 2) (by norm_num) (by norm_num)
      rw [h] at this; exact (mul_pos_iff_of_pos_right p1).1 this
    have l1 : 1.6 < a := by nlinarith
    have l2 : a < 1.63 := by nlinarith
    rw [h]; exact ⟨mul_lt_mul_of_pos_right l1 p1, mul_lt_mul_of_pos_right l2 p1⟩
  obtain ⟨h2, h2'⟩ := h2
  refine ⟨rfl, rfl, fun j h1 h2 => ?_, fun i j h => ?_, fun p q u w d h1 h2 h3 h4 => ?_⟩
  · interval_cases j <;> norm_num [HH]
  · have : i ≤ 3 := by omega
    obtain rfl : j = 3 - i := by omega
    interval_cases i <;> rfl
  · refine ⟨d - min d q, min d q, if u ≤ w then u + 1 else 4 - d - w, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    have b1 : p ≤ 3 := by omega
    have b2 : q ≤ 3 := by omega
    have b3 : u ≤ 3 := by omega
    have b4 : w ≤ 3 := by omega
    interval_cases p <;> interval_cases q <;> interval_cases u <;> first
      | (exfalso; omega)
      | (interval_cases w <;> first
          | (exfalso; omega)
          | (interval_cases d <;> norm_num [HH] <;> linarith))

theorem hok3 : HOk 3 (HH 3) := by
  have p1 : 0 < sg 3 1 := sg_pos (by norm_num) (by norm_num)
  have e0 : sg 3 0 = 0 := sg_zero
  have e5 : sg 3 5 = sg 3 1 := sg_sym (by norm_num)
  have e4 : sg 3 4 = sg 3 2 := sg_sym (by norm_num)
  have h2 : (1.732 * sg 3 1 < sg 3 2 ∧ sg 3 2 < 1.7321 * sg 3 1) ∧ sg 3 3 = 2 * sg 3 1 := by
    have h := sg_two (n := 3)
    have h3 := sg_three (n := 3)
    have h4 := sg_four (n := 3)
    rw [e4, h] at h4
    set a := 2 * Real.cos (Real.pi / (((3 : ℕ) : ℝ) + 3)) with ha
    have a0 : 0 < a := by
      have := sg_pos (n := 3) (k := 2) (by norm_num) (by norm_num)
      rw [h] at this; exact (mul_pos_iff_of_pos_right p1).1 this
    have q : a ^ 2 = 3 := by have : (a ^ 2 - 3) * (a * sg 3 1) = 0 := by linarith
                             rcases mul_eq_zero.1 this with h | h
                             · linarith
                             · exact absurd h (mul_pos a0 p1).ne'
    have l1 : 1.732 < a := by nlinarith
    have l2 : a < 1.7321 := by nlinarith
    rw [h, h3, q]; exact ⟨⟨mul_lt_mul_of_pos_right l1 p1, mul_lt_mul_of_pos_right l2 p1⟩, by ring⟩
  obtain ⟨⟨h2, h2'⟩, e3⟩ := h2
  refine ⟨rfl, rfl, fun j h1 h2 => ?_, fun i j h => ?_, fun p q u w d h1 h2 h3 h4 => ?_⟩
  · interval_cases j <;> norm_num [HH]
  · have : i ≤ 4 := by omega
    obtain rfl : j = 4 - i := by omega
    interval_cases i <;> rfl
  · refine ⟨d - min d q, min d q, if u ≤ w then u + 1 else 5 - d - w, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    have b1 : p ≤ 4 := by omega
    have b2 : q ≤ 4 := by omega
    have b3 : u ≤ 4 := by omega
    have b4 : w ≤ 4 := by omega
    interval_cases p <;> interval_cases q <;> interval_cases u <;> first
      | (exfalso; omega)
      | (interval_cases w <;> first
          | (exfalso; omega)
          | (interval_cases d <;> norm_num [HH] <;> linarith))

set_option maxHeartbeats 1600000 in
theorem hok4 : HOk 4 (HH 4) := by
  have p1 : 0 < sg 4 1 := sg_pos (by norm_num) (by norm_num)
  have e0 : sg 4 0 = 0 := sg_zero
  have e6 : sg 4 6 = sg 4 1 := sg_sym (by norm_num)
  have e5 : sg 4 5 = sg 4 2 := sg_sym (by norm_num)
  have e4 : sg 4 4 = sg 4 3 := sg_sym (by norm_num)
  have h2 : (1.80193 * sg 4 1 < sg 4 2 ∧ sg 4 2 < 1.80194 * sg 4 1) ∧ 2.24695 * sg 4 1 < sg 4 3 ∧ sg 4 3 < 2.24699 * sg 4 1 := by
    have h := sg_two (n := 4)
    have h3 := sg_three (n := 4)
    have h4 := sg_four (n := 4)
    rw [e4, h3] at h4
    have hc : (Real.sqrt 3) / 2 < Real.cos (Real.pi / (((4 : ℕ) : ℝ) + 3)) := by
      rw [← Real.cos_pi_div_six]
      have := Real.pi_pos
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
      push_cast; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    have hs : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    set a := 2 * Real.cos (Real.pi / (((4 : ℕ) : ℝ) + 3)) with ha
    have a0 : 1.7 < a := by linarith
    have q : a ^ 3 - a ^ 2 - 2 * a + 1 = 0 := by have : (a ^ 3 - a ^ 2 - 2 * a + 1) * sg 4 1 = 0 := by linarith
                                                 rcases mul_eq_zero.1 this with h | h
                                                 · exact h
                                                 · exact absurd h p1.ne'
    have fac : ∀ c : ℝ, (a - c) * (a ^ 2 + a * c + c ^ 2 - a - c - 2) = -(c ^ 3 - c ^ 2 - 2 * c + 1) := fun c => by linear_combination q
    have l1 : 1.80193 < a := by
      by_contra h; push Not at h
      have := fac 1.80193
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ a ^ 2 + a * 1.80193 + 1.80193 ^ 2 - a - 1.80193 - 2 by nlinarith)]
    have l2 : a < 1.80194 := by
      by_contra h; push Not at h
      have := fac 1.80194
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ a ^ 2 + a * 1.80194 + 1.80194 ^ 2 - a - 1.80194 - 2 by nlinarith)]
    have m1 : 2.24695 < a ^ 2 - 1 := by nlinarith
    have m2 : a ^ 2 - 1 < 2.24699 := by nlinarith
    rw [h, h3]; exact ⟨⟨mul_lt_mul_of_pos_right l1 p1, mul_lt_mul_of_pos_right l2 p1⟩, mul_lt_mul_of_pos_right m1 p1, mul_lt_mul_of_pos_right m2 p1⟩
  obtain ⟨⟨h2, h2'⟩, h3, h3'⟩ := h2
  refine ⟨rfl, rfl, fun j h1 h2 => ?_, fun i j h => ?_, fun p q u w d h1 h2 h3 h4 => ?_⟩
  · interval_cases j <;> norm_num [HH]
  · have : i ≤ 5 := by omega
    obtain rfl : j = 5 - i := by omega
    interval_cases i <;> rfl
  · refine ⟨d - min d q, min d q, if u ≤ w then u + 1 else 6 - d - w, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    have b1 : p ≤ 5 := by omega
    have b2 : q ≤ 5 := by omega
    have b3 : u ≤ 5 := by omega
    have b4 : w ≤ 5 := by omega
    interval_cases p <;> interval_cases q <;> interval_cases u <;> first
      | (exfalso; omega)
      | (interval_cases w <;> first
          | (exfalso; omega)
          | (interval_cases d <;> norm_num [HH] <;> linarith))

theorem hok {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) : HOk n (HH n) := by
  interval_cases n
  exacts [hok1, hok2, hok3, hok4]

end FANATYPEA

/-! ## Sets of rays that are joined in pairs, and the assembly -/

namespace FANATYPEA

open F1 F16 F74 FANREAL FANPOLY FANZETA
open VIII93U (xw cl nd nd_val ang zL zL_apply)
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Clique
variable {n : ℕ} (hn : 0 < n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs)
variable {ω : Fin n → Fin n →₀ ℝ} (hω : IsFundamentalWeights (_root_.CoxeterMatrix.A n) ω)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "𝔟" => F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.A n)
local notation "E" => es hn ω

include hω in
/-- each label is at one place -/
theorem lab_form {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : ∃ t j, 1 ≤ j ∧ j ≤ n ∧ t ≤ n + 2 ∧ bit χ (nd hn j) = t % 2 ∧ a = lab cs χ (t / 2) (nd hn j) := by
  have ho := order cs χ hn
  obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cs (irr hn) χ ha
  rcases Nat.even_or_odd' (levIdx χ a) with ⟨q, hq | hq⟩
  · rw [hq] at h1 h2
    obtain ⟨i, hc, e, -⟩ := HXT42.lev_even cs (irr hn) χ hω h1 h2
    refine ⟨2 * q, (i : ℕ) + 1, by omega, i.2, by omega, ?_, ?_⟩
    · rw [nd_succ]; unfold bit; rw [hc]; simp
    · rw [nd_succ, show 2 * q / 2 = q by omega]; unfold lab; rw [hc]; simpa using e
  · rw [hq] at h1 h2
    obtain ⟨i, hc, e, -⟩ := HXT42.lev_odd cs (irr hn) χ hω h1 h2
    refine ⟨2 * q + 1, (i : ℕ) + 1, by omega, i.2, by omega, ?_, ?_⟩
    · rw [nd_succ]; unfold bit; rw [hc]; simp
    · rw [nd_succ, show (2 * q + 1) / 2 = q by omega]; unfold lab; rw [hc]; simpa using e

include hω in
/-- the sets of letters of the labels; the sets of two compatible labels are nested, or disjoint, or cover all letters -/
theorem exists_sets : ∃ SS : (Fin n →₀ ℝ) → Finset (Fin (n + 1)), ∀ a ∈ aPos cs, xv χ a = E (SS a) ∧ ∀ b ∈ aPos cs, (a = b ∨ Compat χ a b) → Lam (SS a) (SS b) := by
  have ho := order cs χ hn
  have h : ∀ a : Fin n →₀ ℝ, ∃ q : ℕ × ℕ, a ∈ aPos cs → 1 ≤ q.2 ∧ q.2 ≤ n ∧ q.1 ≤ n + 2 ∧ bit χ (nd hn q.2) = q.1 % 2 ∧ a = lab cs χ (q.1 / 2) (nd hn q.2) := fun a => by
    by_cases ha : a ∈ aPos cs
    · obtain ⟨t, j, h⟩ := lab_form hn cs χ hω ha
      exact ⟨(t, j), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h ha⟩
  choose q hq using h
  have hxv : ∀ a ∈ aPos cs, xv χ a = (1 / 2 : ℝ) • ϱ (xw cs χ (q a).1) (ω (nd hn (q a).2)) := fun a ha => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq a ha
    have h6 := lab_xv cs χ (irr hn) hω ((q a).1 / 2) (nd hn (q a).2) (by omega)
    rwa [← h5, VIII93U.wt_xw cs χ h4] at h6
  have key : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, (q a).1 ≤ (q b).1 → Compat χ a b →
      Lam (cy (b0 hn cs χ) n (pa (b0 hn cs χ) (q a).1 (q a).2) (q a).2) (cy (b0 hn cs χ) n (pa (b0 hn cs χ) (q b).1 (q b).2) (q b).2) := by
    intro a ha b hb hab hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := hq a ha
    obtain ⟨b1, b2, b3, b4, b5⟩ := hq b hb
    have l1 := lab_lev cs χ (irr hn) ((q a).1 / 2) (nd hn (q a).2) (by omega)
    have l2 := lab_lev cs χ (irr hn) ((q b).1 / 2) (nd hn (q b).2) (by omega)
    rw [show 2 * ((q a).1 / 2) + bit χ (nd hn (q a).2) = (q a).1 by omega, ← a5] at l1
    rw [show 2 * ((q b).1 / 2) + bit χ (nd hn (q b).2) = (q b).1 by omega, ← b5] at l2
    have h1 := (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs (irr hn) χ) (F49.compat_c1 cs χ) hab (by omega) l1 l2).1 hc
    have h2 : a = ϱ (xw cs χ (q a).1) (simpleRoot (nd hn (q a).2)) := by
      conv_lhs => rw [a5]
      exact VIII93U.lab_xw cs χ hω a4
    refine cy_lam a2 b2 ((orth_iff hn cs χ hω ⟨a1, a2⟩ ⟨b1, b2⟩ a4 b4).1 ?_)
    rw [← VIII93U.two_root cs χ hω a4, ← h2, map_smul, smul_eq_mul]
    rw [hxv b hb, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    linarith
  refine ⟨fun a => cy (b0 hn cs χ) n (pa (b0 hn cs χ) (q a).1 (q a).2) (q a).2, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hq a ha
    rw [hxv a ha, place hn cs χ hω a1 a2 a4, smul_smul]; norm_num
  · rcases hab with rfl | hab
    · exact Or.inl subset_rfl
    · rcases le_total (q a).1 (q b).1 with h | h
      · exact key a ha b hb h hab
      · exact (key b hb a ha h (((F49.compat_c1 cs χ).1 a ha b hb).1 hab)).symm

variable (ω) (k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2)))

/-- the vertices of a face lie in the two halves of a facet -/
theorem face_data {s : Finset (XiVtx (Fin n))} (hs : s ∈ Xi cs χ ω k) : ∃ p1 ∈ F1.facets (cpf cs χ), ∃ p2 ∈ F1.facets (cpf cs χ),
    (∀ v ∈ p1, ∀ w ∈ p2, mixedAdj cs χ ω k v w) ∧ (∀ x, (⟨false, x⟩ : XiVtx (Fin n)) ∈ s → x ∈ p1) ∧ ∀ x, (⟨true, x⟩ : XiVtx (Fin n)) ∈ s → x ∈ p2 := by
  classical
  unfold Xi at hs
  obtain ⟨c, hc, hsc⟩ := Finset.mem_biUnion.1 hs
  rw [Finset.mem_powerset] at hsc
  unfold xiFacets at hc
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  rw [F76.XiBase.mem_filter_inst, Finset.mem_product] at hp
  refine ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, fun x hx => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_union.1 (hsc hx) with h | h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      rwa [← (XiVtx.mk.inj e).2]
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact absurd (XiVtx.mk.inj e).1 (by decide)
  · rcases Finset.mem_union.1 (hsc hx) with h | h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact absurd (XiVtx.mk.inj e).1 (by decide)
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      rwa [← (XiVtx.mk.inj e).2]

variable {ω}

include hn hω in
/-- a set of vertices of the parking complex in which each two lie in one facet has at most `n` elements, and it is a facet if it has `n` -/
theorem half_clique {T : Finset (CPFVtx (Fin n))} (hT : ∀ x ∈ T, ∀ y ∈ T, ∃ p ∈ F1.facets (cpf cs χ), x ∈ p ∧ y ∈ p) :
    T.card ≤ n ∧ (T.card = n → T ∈ F1.facets (cpf cs χ)) := by
  classical
  have pair : ∀ x ∈ T, ∀ y ∈ T, ∃ C, IsCluster χ C ∧ ∃ u : W, x.root ∈ C ∧ y.root ∈ C ∧ x.pt = ϱ u (xv χ x.root) ∧ y.pt = ϱ u (xv χ y.root) := by
    intro x hx y hy
    obtain ⟨p, hp, h1, h2⟩ := hT x hx y hy
    obtain ⟨C, hC, u, rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ p).1 hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h2
    exact ⟨C, hC, u, ha, hb, rfl, rfl⟩
  have hinj : Set.InjOn CPFVtx.root (T : Set (CPFVtx (Fin n))) := by
    intro x hx y hy h
    obtain ⟨C, -, u, -, -, e1, e2⟩ := pair x hx y hy
    have : x.pt = y.pt := by rw [e1, e2, h]
    cases x; cases y; simp_all
  have hap : ∀ x ∈ T, x.root ∈ aPos cs := fun x hx => by
    obtain ⟨C, hC, u, h1, -⟩ := pair x hx x hx
    exact ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).1 h1
  have hcp : ∀ x ∈ T, ∀ y ∈ T, x.root ≠ y.root → Compat χ x.root y.root := fun x hx y hy hab => by
    obtain ⟨C, hC, u, h1, h2, -⟩ := pair x hx y hy
    exact ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).2 _ h1 _ h2 hab
  have hg : T.image CPFVtx.root ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact hap x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      exact hcp x hx y hy hab
  have hcard : (T.image CPFVtx.root).card = T.card := Finset.card_image_of_injOn hinj
  have hle := (F60.gamma_pure cs χ _ hg).1
  rw [hcard, Fintype.card_fin] at hle
  refine ⟨hle, fun hT3 => ?_⟩
  -- the sets of letters of the labels and of the points
  obtain ⟨SS, hSS⟩ := exists_sets hn cs χ hω
  have hTT : ∀ x, ∃ R : Finset (Fin (n + 1)), x ∈ T → R.card = (SS x.root).card ∧ x.pt = E R := fun x => by
    by_cases hx : x ∈ T
    · obtain ⟨C, -, u, -, -, e1, -⟩ := pair x hx x hx
      obtain ⟨σ, hσ⟩ := act_w hn cs χ hω u
      exact ⟨(SS x.root).image σ, fun _ => ⟨Finset.card_image_of_injective _ σ.injective, by rw [e1, (hSS _ (hap x hx)).1, es_act hn cs hσ]⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose TT hTT using hTT
  obtain ⟨σ, hσ⟩ := conj_lam (fun x : CPFVtx (Fin n) => SS x.root) TT T
    (fun x hx y hy => (hSS _ (hap x hx)).2 _ (hap y hy) (by by_cases h : x.root = y.root; exacts [Or.inl h, Or.inr (hcp x hx y hy h)]))
    (fun x hx y hy => by
      obtain ⟨C, -, u, -, -, e1, e2⟩ := pair x hx y hy
      obtain ⟨σ, hσ⟩ := act_w hn cs χ hω u
      have one : ∀ z ∈ T, z.pt = ϱ u (xv χ z.root) → (SS z.root).image σ = TT z := fun z hz e => by
        refine es_inj hn cs χ hω (by rw [Finset.card_image_of_injective _ σ.injective, (hTT z hz).1]) ?_
        rw [← es_act hn cs hσ, ← (hSS _ (hap z hz)).1, ← e, (hTT z hz).2]
      exact ⟨σ, one x hx e1, one y hy e2⟩)
  obtain ⟨u, hu⟩ := act_perm hn cs χ hω σ
  have hall : ∀ x ∈ T, x.pt = ϱ u (xv χ x.root) := fun x hx => by
    rw [(hSS _ (hap x hx)).1, es_act hn cs hu, hσ x hx]; exact (hTT x hx).2
  refine (F74.Act.mem_facets_cpf_iff cs χ T).2 ⟨T.image CPFVtx.root, ⟨hg, fun D hD hCD => Finset.eq_of_subset_of_card_le hCD ?_⟩, u, ?_⟩
  · rw [hcard, hT3]; simpa using (F60.gamma_pure cs χ D hD).1
  · rw [Finset.image_image]
    refine (Finset.image_congr (g := id) fun x hx => ?_).trans Finset.image_id |>.symm
    show (⟨x.root, ϱ u (xv χ x.root)⟩ : CPFVtx (Fin n)) = x
    rw [← hall x hx]

include hn hω in
/-- a set of vertices of the doubled complex in which each two are joined has at most `2 n` elements, and it is a face if it has `2 n` -/
theorem clique {S : Finset (XiVtx (Fin n))} (hS : ∀ v ∈ S, ∀ w ∈ S, ({v, w} : Finset (XiVtx (Fin n))) ∈ Xi cs χ ω k) :
    S.card ≤ n + n ∧ (S.card = n + n → S ∈ Xi cs χ ω k) := by
  classical
  let T : Bool → Finset (CPFVtx (Fin n)) := fun b => (S.filter fun v => v.half = b).image XiVtx.vtx
  have hTm : ∀ b x, x ∈ T b ↔ (⟨b, x⟩ : XiVtx (Fin n)) ∈ S := by
    intro b x
    refine ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩⟩
    obtain ⟨⟨b', x'⟩, hv, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    have : b' = b := h2
    subst this; exact h1
  have hTf : ∀ b, (T b).card ≤ n ∧ ((T b).card = n → T b ∈ F1.facets (cpf cs χ)) := fun b => half_clique hn cs χ hω (T := T b) fun x hx y hy => by
    obtain ⟨p1, h1, p2, h2, -, h4, h5⟩ := face_data cs χ ω k (hS _ ((hTm b x).1 hx) _ ((hTm b y).1 hy))
    cases b
    · exact ⟨p1, h1, h4 x (by simp), h4 y (by simp)⟩
    · exact ⟨p2, h2, h5 x (by simp), h5 y (by simp)⟩
  have hSeq : S = (T false).image (XiVtx.mk false) ∪ (T true).image (XiVtx.mk true) := by
    ext ⟨b, x⟩
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      cases b
      · exact Or.inl ⟨x, (hTm _ _).2 h, rfl⟩
      · exact Or.inr ⟨x, (hTm _ _).2 h, rfl⟩
    · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩) <;> rw [← e] <;> exact (hTm _ _).1 hy
  have hinj : ∀ b : Bool, Function.Injective (XiVtx.mk (B := Fin n) b) := fun b x y h => (XiVtx.mk.inj h).2
  have hcard : S.card = (T false).card + (T true).card := by
    conv_lhs => rw [hSeq]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _)]
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, -, e⟩ := Finset.mem_image.1 h2
    exact absurd (XiVtx.mk.inj e).1 (by decide)
  have h1 := (hTf false).1
  have h2 := (hTf true).1
  refine ⟨by omega, fun h6 => ?_⟩
  unfold Xi
  refine Finset.mem_biUnion.2 ⟨S, ?_, Finset.mem_powerset_self S⟩
  unfold xiFacets
  refine Finset.mem_image.2 ⟨(T false, T true), ?_, hSeq.symm⟩
  rw [F76.XiBase.mem_filter_inst, Finset.mem_product]
  refine ⟨⟨(hTf false).2 (by omega), (hTf true).2 (by omega)⟩, fun x hx y hy => ?_⟩
  obtain ⟨p1, -, p2, -, h3, h4, h5⟩ := face_data cs χ ω k (hS _ ((hTm false x).1 hx) _ ((hTm true y).1 hy))
  exact h3 x (h4 x (by simp)) y (h5 y (by simp))

variable {k}

include hn hω in
/-- **The criterion for type `A_n`, every `n ≥ 1`.** Heights with the exchange inequality give a strictly convex function that is linear on the cones of the fan. -/
theorem polytopal_of (hk : IsDecoration cs χ k) {H : ℕ → ℝ} (hH : HOk n H) :
    ∃ f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f ∧
      (∀ (m : ℤ) (w : W) (i : Fin n), f (zpw χ m (wmul cs w ((1 / 2 : ℝ) • ω i, 0))) = H ((i : ℕ) + 1)) ∧
      (∃ S : Set ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)), S.Finite ∧ {z | f z ≤ 1} = convexHull ℝ S) ∧
      (∀ z, ∃ t : ℝ, 0 < t ∧ f (t • z) ≤ 1) ∧ IsFaceFanOf cs χ ω k {z | f z ≤ 1} ∧
      ∃ Q : Set (((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ), Q.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ Q) := by
  classical
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((Fin n →₀ ℝ) × (Fin n →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 (Fin n) W _ cs (irr hn) χ ω hω k hk
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  have hcount := ((FANCOUNT.unitProof_FANCOUNT (Fin n) W _ cs (irr hn) χ).2 ω hω k hk).2.1.1
  have hcover : ∀ t ∈ Xi cs χ ω k, ∃ c ∈ facets (Xi cs χ ω k), t ⊆ c := fun t ht => by
    rw [hfx]; unfold Xi at ht
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 ht
    exact ⟨c, hc, Finset.mem_powerset.1 htc⟩
  have hdim : Module.finrank ℝ ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) = n + n := by rw [Module.finrank_prod, Module.finrank_finsupp_self]; simp
  have hcard : ∀ c ∈ facets (Xi cs χ ω k), c.card = n + n := fun c hc => by rw [hcount c hc]; simp; ring
  have hcne : ∀ c ∈ facets (Xi cs χ ω k), c.Nonempty := fun c hc => Finset.card_pos.1 (by rw [hcard c hc]; omega)
  have hpt : ∀ z, ∃ c ∈ facets (Xi cs χ ω k), z ∈ coneOf (xiRay χ k) c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := hcover c hc
    exact ⟨d, hd, FTDIH.cone_mono hcd hz⟩
  have hne : (facets (Xi cs χ ω k)).Nonempty := by obtain ⟨c, hc, -⟩ := hpt 0; exact ⟨c, hc⟩
  -- the vertices of the fan
  let G : Finset (XiVtx (Fin n)) := (Xi cs χ ω k).biUnion id
  have hG : ∀ v, v ∈ G ↔ {v} ∈ Xi cs χ ω k := fun v =>
    ⟨fun h => by obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.1 h; exact xi_down hc (Finset.singleton_subset_iff.2 hv),
      fun h => Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self v⟩⟩
  have hin : ∀ v ∈ G, ∀ c ∈ Xi cs χ ω k, xiRay χ k v ∈ coneOf (xiRay χ k) c → v ∈ c := fun v hv c hc h => ray_in hF.2.2.1 hF.2.2.2.1 ((hG v).1 hv) hc h
  -- each pair is joined or has an exchange of smaller cost
  have hEx : ∀ v ∈ G, ∀ w ∈ G, (∃ s ∈ Xi cs χ ω k, v ∈ s ∧ w ∈ s) ∨ ∃ m : XiVtx (Fin n) → ℝ, (∀ x, 0 ≤ m x) ∧ (∀ x, x ∉ G → m x = 0) ∧
      xiRay χ k v + xiRay χ k w = ∑ x ∈ G, m x • xiRay χ k x ∧ ∑ x ∈ G, m x * ht hn cs χ ω H (xiRay χ k x) < ht hn cs χ ω H (xiRay χ k v) + ht hn cs χ ω H (xiRay χ k w) := by
    intro v hv w hw
    obtain ⟨S, m, ⟨s1, s2⟩, e⟩ := ray_form hn hω hk ((hG v).1 hv) (Finset.mem_singleton_self v)
    obtain ⟨S', m', ⟨s3, s4⟩, e'⟩ := ray_form hn hω hk ((hG w).1 hw) (Finset.mem_singleton_self w)
    have g := good_all hn hω hk hH hG s1 s2 s3 s4 m m'
    rw [← e, ← e'] at g
    rcases g with ⟨c, hc, h1, h2⟩ | ⟨c, hc, r, r1, r2, r3, r4⟩
    · exact Or.inl ⟨c, hc, hin _ hv c hc h1, hin _ hw c hc h2⟩
    · exact Or.inr ⟨r, r1, r2, r3, by rw [r4]; exact hc⟩
  have hclq : ∀ S ⊆ G, (∀ v ∈ S, ∀ w ∈ S, ∃ s ∈ Xi cs χ ω k, v ∈ s ∧ w ∈ s) → S.card ≤ Module.finrank ℝ ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) ∧
      (S.card = Module.finrank ℝ ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) → S ∈ Xi cs χ ω k) := by
    intro S _ hS
    rw [hdim]
    refine clique hn cs χ hω k fun v hv w hw => ?_
    obtain ⟨s, hs, h1, h2⟩ := hS v hv w hw
    refine xi_down hs fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, Q, q1, q2⟩ := heights hG (fun s hs t ht => xi_down hs ht) (fun v => ht_pos hn cs χ hH (xiRay χ k v)) hF.2.2.1 hF.2.2.2.1
    hclq hEx hne (fun c hc => hXi hc) (fun c hc => by rw [hcard c hc, hdim]) hcne hcover hpt
  refine ⟨f, ?_, ⟨f2, fun z z' h => ?_⟩, fun m w i => ?_, f5, f6, f7, Q, q1, q2⟩
  · rintro K ⟨c, hc, rfl⟩
    exact f1 c hc
  · obtain ⟨c, hc, h1, h4⟩ := f3 z z' h
    exact ⟨_, ⟨c, hc, rfl⟩, h1, h4⟩
  · obtain ⟨S, hS, eS⟩ := om_es hn cs χ hω i
    obtain ⟨σ, hσ⟩ := act_w hn cs χ hω w
    have hc : (S.image σ).card = (i : ℕ) + 1 := by rw [Finset.card_image_of_injective _ σ.injective, hS]
    have e : zpw χ m (wmul cs w ((1 / 2 : ℝ) • ω i, 0)) = zL χ m (E (S.image σ)) := by
      have e1 : wmul cs w ((1 / 2 : ℝ) • ω i, 0) = (E (S.image σ), 0) := by
        unfold wmul
        rw [eS, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, es_act hn cs hσ, map_zero]
      rw [e1]; rfl
    obtain ⟨v, hv, ev⟩ := isR_es hn hω hk m (S := S.image σ) (by omega) (by rw [hc]; exact i.2)
    rw [e, ← ev, f4 v ((hG v).2 hv), ev, ht_es hn cs χ hω hH m (by omega) (by rw [hc]; exact i.2), hc]

end Clique

end FANATYPEA

namespace FANATYPEA

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem hgt_eq {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) (i : Fin n) : HH n ((i : ℕ) + 1) = hgt n ((i : ℕ) + 1) := by
  interval_cases n <;> fin_cases i <;> norm_num [HH, hgt]

theorem unitProof_FANATYPEA : UNIT_FANATYPEA := by
  intro n hn W _ _ cs χ ω hω k hk
  have main : n ≤ 4 → ∃ f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f ∧
      (∀ (m : ℤ) (w : W) (i : Fin n), f (zpw χ m (wmul cs w ((1 / 2 : ℝ) • ω i, 0))) = hgt n ((i : ℕ) + 1)) ∧
      IsPolytope0 {z | f z ≤ 1} ∧ IsFaceFanOf cs χ ω k {z | f z ≤ 1} ∧
      ∃ Q : Set (((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ), Q.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ Q) := fun h4 => by
    obtain ⟨f, f1, f2, f3, f4, f5, f6, f7⟩ := polytopal_of hn cs χ hω hk (hok hn h4)
    exact ⟨f, f1, f2, fun m w i => by rw [f3, hgt_eq hn h4], ⟨f4, f5⟩, f6, f7⟩
  have no : ¬n ≤ 4 → (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P := fun h =>
    (VIII93U.unitProof_VIII93U.2.1 n (by omega) W cs χ ω hω k hk).2
  refine ⟨main, ⟨fun h => ?_, fun h4 => ?_⟩, ⟨fun h => ?_, fun h4 => ?_⟩, ⟨fun h => ?_, fun h4 => ?_⟩⟩
  · by_contra h4; exact (no h4).1 h
  · obtain ⟨f, f1, f2, -⟩ := main h4; exact ⟨f, f1, f2⟩
  · by_contra h4; obtain ⟨P, -, hP⟩ := h; exact (no h4).2.1 ⟨P, hP⟩
  · obtain ⟨f, -, -, -, f4, f5, -⟩ := main h4; exact ⟨_, f4, f5⟩
  · by_contra h4; obtain ⟨Q, -, hQ⟩ := h; exact (no h4).2.2 ⟨_, hQ⟩
  · obtain ⟨f, -, -, -, -, -, f6⟩ := main h4; exact f6

end FANATYPEA
